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
Fault test: add `,DIEAFTER=3` to crash worker rank 1 after 3 leases; the result must still be exact.

Notes: pick a free `PORT`; increase `--time`/`--nodes`/`--ntasks` for big graphs; the coordinator
needs one core, so `--ntasks` = workers + 1.
