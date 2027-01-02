# PIR-MCE — Pivoted Iterative Refinement for Maximal Clique Enumeration

Exactly-once, space-bounded and fault-tolerant **parallel maximal clique enumeration**
(see "What is machine-checked" and "Fault model" below for the exact scope).
Instead of leaving the pending work of the search in the frames of a task scheduler,
PIR keeps it as **data** — *items*: a clique, its candidates, its exclusions, and the
branching vertices not yet tried. An item can be divided on request, leased to a worker,
checkpointed, and recomputed after a crash.

This repository accompanies the paper
*"Pivoted Iterative Refinement: Exactly-Once, Space-Bounded and Fault-Tolerant Parallel
Enumeration of Maximal Cliques"* by **Zine El Abidine Bouneb** (University of
Oum El Bouaghi) and **Jim Woodcock** (University of York).

## What is here
    src/        the program and the experiment scripts
      pir.cpp       single-file C++ implementation (modes: pir, parmce, root, ttt, dist, sim, ckpt/resume, coord/worker)
      benchmark.py  PIR vs ParMCE (all cut-off variants and the authors' released program)
      campaign.py   full experimental campaign used for the paper's tables
      calculus_check.py   checks the bound on pending items (Theorem 14a) on the abstract rules; standard library only
      convert.py    converts the public graph files to the program's format
      tables.py     turns results/runs.jsonl into the paper's tables and figures
      ft_els_tables.py    tables of the shared-nothing runs and of the comparison with ELS (quick-cliques)
      onenode_tables.py   tables of lease size, two processes, periodic failures and vertex order; saved coordinator state; grain, spread and checkpoints (jobs 5479-5496)
      test.py       exactness tests against brute force / networkx
      test_faults.py      exactness when the coordinator or workers crash or freeze
      ft_state_sweep.py   cost of saving the coordinator's state, recovery times
    isabelle/   self-contained Isabelle/HOL proof session PIR_Standalone (PIR_Framework.thy, PIR.thy) — checks under Isabelle2025-2, HOL-Library only
    results/    runs.jsonl, and results/cluster_constantine/ (16-core raw data); results/README.md says which data and script make each table
    gpu/        CUDA/CuPy GPU prototype for Keller-4 (related work, not part of the CPU paper)
    legacy/     earlier single-file prototypes, kept for reference
    GRAPHS.md   where to get every graph used in the experiments

## Build and run
    g++ -std=c++20 -O3 -march=native -DUSE_TBB src/pir.cpp -o pir -ltbb -lpthread
    ./pir <edgelist> pir --threads 16          # enumerate with 16 workers
    ./pir <edgelist> parmce --threads 16 --cutx 100   # ParMCE with the authors' task cut-off
    python3 src/benchmark.py                    # reproduce the comparison

The first line of a graph file is `n m`; then one edge `u v` per line, vertices numbered from 0 (see GRAPHS.md).

## Experiments
The 16-core results were produced on one node of the HPC cluster of the
**University Frères Mentouri Constantine 1** (UCI-UFMC, https://rs.umc.edu.dz/hpc):
two Intel Xeon E5-2660 (16 physical cores, 2 NUMA nodes), 32 GB.
`results/cluster_constantine/` holds the raw per-run data; every PIR run is exact.

## Checking the proofs
    cd isabelle && ./build.sh        # or: isabelle build -v -d . PIR_Standalone
The session depends only on the Isabelle2025-2 distribution (HOL-Library); build_log.txt is a passing run.

## What is machine-checked
| result of the paper | status |
|---|---|
| each maximal clique reported exactly once | machine-checked for a pool that splits a configuration into all its children, or evaluates it whole, in any order, for runs that have ended; on paper for divisible items |
| schedule invariance | paper proof only |
| fault tolerance (leases) | paper proof only |
| bounds on configurations, time and pending work | paper proof only |

`isabelle/README.md` maps each lemma to its Isabelle name. No theorem is about the C++ program.

## Fault model
`dist` (local processes) and `coord`/`worker` (TCP) share one coordinator.
- **Commit.** A lease is committed in one step after its answer has been read completely; a worker that dies leaves no trace.
- **Dead or frozen worker.** A lease is taken back when the connection closes, or when no complete answer has arrived
  `--timeout` seconds (default 60, 0 = never) after it was sent. Each lease has a fresh number and only the current holder's answer is
  committed, so a late or repeated answer is discarded. The time doubles at each timeout of the same lease: a value that is
  too small wastes work but cannot make the result wrong or stop the run. In `dist` the worker is killed and replaced; over TCP it
  may return, and new workers may join at any time.
- **Dead coordinator.** With `--state FILE` the coordinator saves the pool, the leased work and the answer so far as one
  file every `--save` seconds (default 10; 0 = after every round of commits). On a shared filesystem keep 10 s or more
  (measured costs: `scripts/README_cluster.md`). The new file is synced to disk and then takes the
  name of the old one, so a crash during a save leaves one of the two intact. `--resume 1` continues from it, with any number of
  workers; the work since the last save is repeated, and counted once. TCP workers reconnect for `--reconnect`
  seconds (default 60), and a resumed coordinator starts with the first one. A state of another graph or vertex order, or a damaged one, is refused.
- **Still assumed.** Someone restarts the coordinator (`scripts/run_multinode.slurm` does); there is no replica and nothing
  detects a coordinator that is frozen. Crashes are further apart than saves, or the run does not advance. The disk holding
  the state survives. Workers that answer, answer correctly.

    ./pir G dist --threads 16 --state run.state               # save every 10 s
    ./pir G dist --threads 16 --state run.state --resume 1    # continue after a crash
    python3 src/test_faults.py --pir ./pir                    # exactness under these failures

## Citation
See `CITATION.cff`. The earlier release v1.0.1 is archived on Zenodo: https://doi.org/10.5281/zenodo.25279969.
It predates version 1.1.0, which is what this README describes, and lists the authors in the other order.
The paper is a manuscript in preparation for submission.

## Use of AI
The program and the Isabelle theories were written with the assistance of Claude (Anthropic), which was also used to run
experiments. The proofs are checked by Isabelle; the exactness tests of the program are `src/test.py` and `src/test_faults.py`.
The ideas are the authors' own.

## License
MIT (see `LICENSE`). PIR is our own code. The ParMCE comparison builds the authors'
released program, which is fetched separately by `benchmark.py` and is **not** redistributed here.
