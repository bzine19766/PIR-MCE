16-core measurements for the paper (Evaluation section).
Machine: one node of the HPC cluster of University Freres Mentouri Constantine 1
(UCI-UFMC, https://rs.umc.edu.dz/hpc): two Intel Xeon E5-2660 (16 physical cores,
2 NUMA nodes), 32 GB, Linux. Produced by ../../src/benchmark.py (3 repetitions, shuffled).
  results.csv  median time, speedup, efficiency, peak memory per (graph, algorithm, workers)
  raw.jsonl    every individual run (exact clique counts and fingerprints)
  cpu.txt      lscpu and free of the node
All PIR runs are exact. The authors' released ParMCE program reports 4,213,596 on
and12 (3 of 3 runs, 16 threads) where the graph has 4,213,597 maximal cliques. This
comes from our input conversion, not from a race or a fault shown in ParMCE: and12 has
one isolated vertex (4094, the integer 4095), which is a maximal clique of size 1. The
program reads a plain edge list, which cannot name an isolated vertex, so it was given
a graph with 4094 vertices, whose exact count is 4,213,596. No other graph here has an
isolated vertex. raw.jsonl and results.csv keep the numbers as recorded; benchmark.py
now adds the isolated vertices to that program's count.
