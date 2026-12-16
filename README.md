# PIR-MCE — Pivoted Iterative Refinement for Maximal Clique Enumeration

Exactly-once, space-bounded and fault-tolerant **parallel maximal clique enumeration**.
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
      pir.cpp       single-file C++ implementation (modes: pir, parmce, root, ttt, dist, sim, space)
      benchmark.py  PIR vs ParMCE (all cut-off variants and the authors' released program)
      campaign.py   full experimental campaign used for the paper's tables
      tables.py     turns results into the paper's tables and figures
      test.py       exactness tests against brute force / networkx
    isabelle/   self-contained Isabelle/HOL proof session PIR_Standalone (PIR_Framework.thy, PIR.thy) — checks under Isabelle2025-2, HOL-Library only
    results/    runs.jsonl, and results/cluster_constantine/ (16-core raw data)
    gpu/        CUDA/CuPy GPU prototype for Keller-4 (related work, not part of the CPU paper)
    legacy/     earlier single-file prototypes, kept for reference
    GRAPHS.md   where to get every graph used in the experiments

## Build and run
    g++ -std=c++20 -O3 -march=native -DUSE_TBB src/pir.cpp -o pir -ltbb -lpthread
    ./pir <edgelist> pir --threads 16          # enumerate with 16 workers
    ./pir <edgelist> parmce --threads 16 --cutx 100   # ParMCE with the authors' task cut-off
    python3 src/benchmark.py                    # reproduce the comparison

Edge lists are whitespace-separated "u v" pairs, one per line (see GRAPHS.md).

## Experiments
The 16-core results were produced on one node of the HPC cluster of the
**University Frères Mentouri Constantine 1** (UCI-UFMC, https://rs.umc.edu.dz/hpc):
two Intel Xeon E5-2660 (16 physical cores, 2 NUMA nodes), 32 GB.
`results/cluster_constantine/` holds the raw per-run data; every PIR run is exact.

## Checking the proofs
    cd isabelle && ./build.sh        # or: isabelle build -v -d . PIR_Standalone
The session depends only on the Isabelle2025-2 distribution (HOL-Library); build_log.txt is a passing run.

## Citation
See `CITATION.cff`. An archived release is deposited on Zenodo with a DOI.

## License
MIT (see `LICENSE`). PIR is our own code. The ParMCE comparison builds the authors'
released program, which is fetched separately by `benchmark.py` and is **not** redistributed here.
