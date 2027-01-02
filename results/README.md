# Where each number of the paper comes from

Run the table scripts from the top folder of the repository. They write LaTeX files; the head of each script says where.

| paper | script | data |
|---|---|---|
| Tables 2, 3, 6, 8 (orders and simulation), Figures 5 to 7 | `src/tables.py` | `runs.jsonl` |
| Tables 4, 7 | `src/scaling_mem_tables.py` | `cluster_constantine/results.csv` |
| Tables 5, 9 | `src/ft_els_tables.py` | `cluster_constantine/ft_els_results.csv` (job 5476, medians of 3) |
| Table 8 (times) | `src/onenode_tables.py` | `cluster_constantine/job5496_vertex_order.jsonl` |
| Table 10 | `src/onenode_tables.py` | `cluster_constantine/job5482_two_workers.jsonl` |
| Table 11 | `src/onenode_tables.py` | `cluster_constantine/job5485_lease_size.jsonl` |
| Table 12, grain, spread, cost of checkpoints | `src/onenode_tables.py` | `cluster_constantine/job5479_spread_grain_ckpt_failures.jsonl` |
| Table 13, recovery of the coordinator | `src/onenode_tables.py` | `cluster_constantine/job5494_coordinator_recovery.csv` |
| Exactness on 300 random graphs: 9,000 runs and 300 resumed checkpoints | `src/test.py FILE` | `correctness/random_graphs.jsonl.gz` |
| Theorem 14(a) on the abstract rules | `src/calculus_check.py` | none, prints its result |

## The timing campaign

`cluster_constantine/raw.jsonl` holds all 3,807 single runs: 27 graph labels, 3 repetitions each. Twenty labels are the graphs of Table 2.
`as-skitter`, `wiki-Talk`, `soc-Pokec` and `G(600,0.5)` appear in Table 4. `G(300,0.5)` and `G(200,0.7)` are in no table.
`Keller-4` and `kellerG4` are the same graph, with the same edges in the same order, run in two series; the tables use `kellerG4`.
