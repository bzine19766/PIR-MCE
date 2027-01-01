# Cluster experiments for the PIR JPDC revision

Binaries needed on the node (shared filesystem):
  - `pir`    : build with  `g++ -std=c++20 -O3 -march=native -DUSE_TBB src/pir.cpp -o pir -ltbb -lpthread`
               (or run `python3 src/benchmark.py`, which builds it)
  - `qc`     : Eppstein-Loffler-Strash baseline — `git clone https://github.com/darrenstrash/quick-cliques && cd quick-cliques && make` (binary in `bin/qc`)

Graphs must be in PIR format: first line `n m`, then one `u v` edge per line (0-indexed).

## 1. Fault tolerance + absolute baseline (single node)
    python3 src/ft_els_sweep.py --pir ./pir --qc ./quick-cliques/bin/qc \
        --threads 16 --reps 3 --kills 0,1,2,3 --out ft_els_results.csv \
        graphs/*.pir
Produces `ft_els_results.csv` with three experiments per graph:
  - `dist`        : crash recovery (kills 0..3) — exact count+fingerprint, recovery overhead %, reissued leases;
  - `ckpt_resume` : stop-and-restart — exact count+fingerprint, checkpoint bytes/items, work saved;
  - `els_vs_pir`  : ELS degeneracy time and count vs PIR single-thread (absolute baseline).

## 2. Genuine multi-node lease run (TCP coordinator + workers)
    sbatch --nodes=4 --ntasks=17 \
        --export=ALL,GRAPH=$HOME/pir/graphs/as-skitter.pir,PIR=$HOME/pir/pir \
        scripts/run_multinode.slurm
The coordinator (rank 0) prints one JSON line: cliques, finger, workers, reissued, crashes, maxpool.
Cross-check `cliques`/`finger` against a single-node `pir graph pir` run — they must match.
Fault tests, whose result must still be exact: `,DIEAFTER=3` (worker rank 1 crashes), `,HANGAFTER=3,TIMEOUT=10`
(worker rank 2 freezes with its connection open), `,CRASHCOMMIT=50,STATE=$HOME/pir/run.state` (the coordinator is
killed and restarted from its saved state). Remove the state file before each new experiment.
A `CRASHCOMMIT` run tests recovery only if something was saved before the crash: `resumed_commits` in the JSON line must be
above 0. The script therefore saves after every round of commits in such a run (`SAVE=0`) unless `SAVE` is given; with
`SAVE=10` the crash usually comes before the first save and the run merely starts again. (Builds without `resumed_commits`:
`divisions`, the commits in all, must exceed `leases` - `reissued`, those of the last coordinator.)
After a restart the counters in the JSON line (leases, crashes, hung, saves, times) are those of the last coordinator only;
cliques, finger and configs are totals.

## 3. Cost of saving the coordinator's state, recovery time (single node)
    python3 src/ft_state_sweep.py --pir ./pir --threads 16 --reps 5 --dir $HOME/pir/state --out ft_state.csv \
        graphs/DSJC500_5.pir graphs/p_hat300-2.pir graphs/egoTwitter.pir gnp:700:0.5:1
Keep `--dir` on the shared filesystem, where a real run would save. Before any timing:
    python3 src/test_faults.py --pir ./pir --jobs 4      # exactness under failures, about a minute

Notes: pick a free `PORT`; increase `--time`/`--nodes`/`--ntasks` for big graphs; the coordinator
needs one core, so `--ntasks` = workers + 1.
