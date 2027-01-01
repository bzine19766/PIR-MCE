#!/bin/bash
# Genuine multi-node run of PIR's lease/coordinator mode over TCP.
# Rank 0 is the coordinator; ranks 1..N are workers, spread across the allocated nodes.
# The graph must sit on the shared filesystem (e.g. your home) so every rank can read it.
#
# Submit, e.g.:
#   sbatch --nodes=4 --ntasks=17 --export=ALL,GRAPH=$HOME/pir/graphs/as-skitter.pir,PIR=$HOME/pir/pir run_multinode.slurm
#   # fault tests (the result must still be exact):
#   #   DIEAFTER=3      worker rank 1 crashes after 3 leases
#   #   HANGAFTER=3     worker rank 2 freezes at its 3rd lease and keeps its connection open (needs 2 workers)
#   #   CRASHCOMMIT=50  the coordinator is killed after 50 commits and restarted (needs STATE)
#   # STATE=$HOME/pir/run.state saves the coordinator's state there. A coordinator that is killed is restarted, and a
#   # job that is submitted again with the same STATE continues the run. Remove the file to start afresh.
#
#SBATCH --job-name=pir-multinode
#SBATCH --nodes=4
#SBATCH --ntasks=17
#SBATCH --time=02:00:00
#SBATCH --exclusive
#SBATCH --output=pir_multinode_%j.out

set -eu
GRAPH=${GRAPH:?set GRAPH=/shared/path/graph.pir}
PIR=${PIR:-./pir}
PORT=${PORT:-9137}
Q=${Q:-1000000}
DIEAFTER=${DIEAFTER:-0}
HANGAFTER=${HANGAFTER:-0}
CRASHCOMMIT=${CRASHCOMMIT:-0}
STATE=${STATE:-}                 # empty => nothing is saved
# Seconds between two saves. In a CRASHCOMMIT test the default is 0 (after every round of commits): with 10 s the
# coordinator would die before its first real save, and the restart would begin from nothing.
if [ "$CRASHCOMMIT" -gt 0 ]; then SAVE=${SAVE:-0}; else SAVE=${SAVE:-10}; fi
TIMEOUT=${TIMEOUT:-60}           # seconds after which a lease is taken back; must exceed the time of one lease
export GRAPH PIR PORT Q NW DIEAFTER HANGAFTER CRASHCOMMIT STATE SAVE TIMEOUT COORD

COORD=$(scontrol show hostnames "$SLURM_JOB_NODELIST" | head -1)
NW=$(( SLURM_NTASKS - 1 ))
echo "coordinator=$COORD  workers=$NW  graph=$GRAPH  port=$PORT  dieafter=$DIEAFTER  hangafter=$HANGAFTER  crashcommit=$CRASHCOMMIT  state=$STATE  save=$SAVE"

# --kill-on-bad-exit=0 so a deliberately-crashing worker does not tear down the job.
srun --kill-on-bad-exit=0 bash -c '
  if [ "$SLURM_PROCID" = "0" ]; then
    for try in 1 2 3 4 5; do
      set -- "$GRAPH" coord --workers "$NW" --port "$PORT" --quantum "$Q" --timeout "$TIMEOUT"
      [ -n "$STATE" ] && set -- "$@" --state "$STATE" --resume 1 --save "$SAVE"
      [ "$try" = 1 ] && set -- "$@" --crashcommit "$CRASHCOMMIT"
      rc=0; "$PIR" "$@" || rc=$?
      # only a coordinator killed by a signal is restarted, and only if it has a saved state
      if [ $rc -le 128 ] || [ -z "$STATE" ]; then exit $rc; fi
      echo "coordinator killed (exit $rc), restarting" >&2
    done; exit $rc
  else
    d=0; h=0; [ "$SLURM_PROCID" = "1" ] && d=$DIEAFTER; [ "$SLURM_PROCID" = "2" ] && h=$HANGAFTER
    # a worker that is frozen for ever would keep the job alive, so it thaws after twice the timeout
    exec "$PIR" "$GRAPH" worker --host "$COORD" --port "$PORT" --quantum "$Q" --dieafter $d --hangafter $h --hangfor $((2*TIMEOUT))
  fi
'
# The coordinator prints one JSON line: cliques, finger, workers, reissued, crashes, hung, late, saves, t_save, resumed, maxpool.
