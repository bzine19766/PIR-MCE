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
killed and restarted from its saved state). Run them as separate jobs, not together: the coordinator usually dies before the timeout has passed, and the last line then
shows `hung` 0 and `crashes` 0 although nothing about the workers was tested. A test counts only if its own field is above
0: `crashes` for DIEAFTER, `hung` for HANGAFTER, `resumed_commits` for CRASHCOMMIT. The run must last clearly longer than TIMEOUT.
Remove the state file before each new experiment.
A `CRASHCOMMIT` run tests recovery only if something was saved before the crash: `resumed_commits` in the JSON line must be
above 0. The script therefore saves after every round of commits in such a run (`SAVE=0`) unless `SAVE` is given; with
`SAVE=10` the crash usually comes before the first save and the run merely starts again. (Builds without `resumed_commits`:
`divisions`, the commits in all, must exceed `leases` - `reissued`, those of the last coordinator.)
After a restart the counters in the JSON line (leases, crashes, hung, saves, times) are those of the last coordinator only;
cliques, finger and configs are totals.

## 3. Cost of saving the coordinator's state, recovery time (single node)
    python3 src/ft_state_sweep.py --pir ./pir --threads 16 --reps 5 --dir $HOME/pir/state --out ft_state.csv \
        graphs/DSJC500_5.pir graphs/p_hat300-2.pir graphs/egoTwitter.pir gnp:700:0.5:1
Choosing `SAVE`: workers wait while the coordinator saves, so the cost is about (time of one save) / (time between saves),
plus one save at the start and one at the end. On the shared filesystem of the Constantine cluster a save takes about 75 ms
(about 1 ms on a local disk). On a run of 19.1 s with 16 workers (gnp:700:0.5:1, median of 5):

| `SAVE` (s) | 10 | 1 | 0.1 | 0 (every round of commits) |
|---|---|---|---|---|
| added time | 0.6% | 4.4% | 46% | 146% |

Keep 10 s or more for real runs on a shared filesystem; a crash then repeats at most about that much work. Smaller values are for tests,
or for a local disk, which does not help if the node itself is lost. Crashes must be further apart than saves.

Keep `--dir` on the shared filesystem, where a real run would save. Before any timing:
    python3 src/test_faults.py --pir ./pir --jobs 4      # exactness under failures, about a minute

Notes: pick a free `PORT`; increase `--time`/`--nodes`/`--ntasks` for big graphs; the coordinator
needs one core, so `--ntasks` = workers + 1.
