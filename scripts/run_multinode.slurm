#!/bin/bash
# Genuine multi-node run of PIR's lease/coordinator mode over TCP.
# Rank 0 is the coordinator; ranks 1..N are workers, spread across the allocated nodes.
# The graph must sit on the shared filesystem (e.g. your home) so every rank can read it.
#
# Submit, e.g.:
#   sbatch --nodes=4 --ntasks=17 --export=ALL,GRAPH=$HOME/pir/graphs/as-skitter.pir,PIR=$HOME/pir/pir run_multinode.slurm
#   # fault test: add ,DIEAFTER=3   (worker rank 1 crashes after 3 leases; coordinator must still finish exact)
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
DIEAFTER=${DIEAFTER:-0}          # >0 => worker rank 1 crashes after this many leases (fault test)

COORD=$(scontrol show hostnames "$SLURM_JOB_NODELIST" | head -1)
NW=$(( SLURM_NTASKS - 1 ))
echo "coordinator=$COORD  workers=$NW  graph=$GRAPH  port=$PORT  dieafter=$DIEAFTER"

# --kill-on-bad-exit=0 so a deliberately-crashing worker does not tear down the job.
srun --kill-on-bad-exit=0 bash -c '
  if [ "$SLURM_PROCID" = "0" ]; then
    exec "'"$PIR"'" "'"$GRAPH"'" coord --workers '"$NW"' --port '"$PORT"' --quantum '"$Q"'
  else
    d=0; [ "$SLURM_PROCID" = "1" ] && d='"$DIEAFTER"'
    exec "'"$PIR"'" "'"$GRAPH"'" worker --host "'"$COORD"'" --port '"$PORT"' --quantum '"$Q"' --dieafter $d
  fi
'
# The coordinator prints one JSON line with cliques, finger, workers, reissued, crashes, maxpool.
