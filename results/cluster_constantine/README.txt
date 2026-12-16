16-core measurements for the paper (Evaluation section).
Machine: one node of the HPC cluster of University Freres Mentouri Constantine 1
(UCI-UFMC, https://rs.umc.edu.dz/hpc): two Intel Xeon E5-2660 (16 physical cores,
2 NUMA nodes), 32 GB, Linux. Produced by ../../src/benchmark.py (3 repetitions, shuffled).
  results.csv  median time, speedup, efficiency, peak memory per (graph, algorithm, workers)
  raw.jsonl    every individual run (exact clique counts and fingerprints)
  cpu.txt      lscpu and free of the node
All PIR runs are exact. The only count discrepancy is the authors' released ParMCE
program on and12 at 16 threads (4,213,596 vs the true 4,213,597), a race in its
parallel counter.
