# PIR_Standalone

Self-contained Isabelle/HOL proof of Pivoted Iterative Refinement (Bouneb & Woodcock). It contains no `sorry`,
no added axioms and no oracles; `PIR_Check.thy` makes the build fail if a main theorem depends on an oracle.
Needs only the Isabelle2025-2 distribution (HOL, HOL-Library).

    ./build.sh          # or: isabelle build -v -d . PIR_Standalone

`build_log.txt` is the log of a clean build in the official Docker image `makarius/isabelle:Isabelle2025-2`.

| file | content |
|---|---|
| PIR_Framework.thy | transition systems with a measure, valuation, local-to-global exactness, coarse work pool |
| PIR.thy | configurations, Tomita pivot, children, canonical roots, pool that splits into all children |
| PIR_Items.thy | items, the rules Close, Open, Step, Divide, Drop, exactness and termination of the calculus |
| PIR_Leases.thy | coordinator with leases, commits, revocations, save and restore |
| PIR_Schedule.thy | fixed strategies, trace of configurations, schedule invariance |
| PIR_Space.thy | branch budget, number of configurations, pending work, the K3,3 example |
| PIR_Check.thy | check that the main theorems use no oracle |

## Results of the paper

| paper | Isabelle | remarks |
|---|---|---|
| Def. 1 configuration, Sem | `wfc`, `semc`, `wfc_iff_common_neighbours`, `semc_paper` | the last two state that they are the paper's definitions |
| Def. 2 item, Sem | `elem`, `wfe`, `seme` | |
| Lemma 3 Closing | `terminal_exact` | |
| Lemma 4 Pivoting | `pivot_hits`, `open_exact` | every pivot in P or X |
| Lemma 5 Division | `divide_exact` | |
| Lemma 6 Branching | `branch_exact` (one vertex); `wfc_child`, `split_exact`, `children_disjoint` (all children) | |
| The five rules | `repl`, `repl_exact`, `pstep` | |
| Theorem 7 Exactness | `items_exactly_once`, `pool_terminates`, `items_safe`; any starting pool: `items_exact_from` | every pivot, branching vertex, division and order; no infinite execution |
| Cor. 8 Roots | `items_exactly_once_roots`, `semc_croot` | |
| Theorem 9 Schedule invariance | `trace_determined`, `schedule_invariant`; each configuration once: `each_once`, `each_once_roots` | fixed pivot function; branches in vertex order; smaller vertices in the first fragment |
| Theorem 10 Leases, safety | `lease_safe`, `lease_safe_roots`, `commit_simulates` | no assumption on the workers' timing or on progress |
| Theorem 10 Leases, termination | `lease_finitely_many_steps`, `lease_exact`, `lease_exact_roots` | finitely many revocations and restores; the last two also assume `progress` |
| why progress is assumed | `progress_is_needed` | a coordinator that never leases |
| Lemma 11 Branch budget | `budget_step`, `branch_budget` | pivot with most neighbours among the candidates |
| Theorem 12 Configurations | `configuration_count`, `tomita_strategy` | |
| Theorem 14(a), branching vertices | `untried_bound`; q workers: `workers_untried` | also if a worker keeps both fragments; the shared queue is not counted |
| Theorem 14(a), items | `item_bound`; q workers: `workers_items` | only if a division gives one fragment away |
| why one fragment must be given away | `item_bound_needs_giving` | K3,3: three nonempty items, omega = 2 |
| Theorem 14(b) | `lifo_bound` | |

The older theorems about the coarse pool (`pool_exact`, `pool_exactly_once`, `pool_counts_maximal_cliques`,
`pool_canonical_roots`) are still in PIR.thy. Theorem 7 and Corollary 8 above are stronger.

## What the lease model contains

A commit replaces a leased element by what one or more rules have left and reported, in one indivisible step. A
worker's crash is not a step; its lease can be revoked. Replies to revoked leases are ignored. `Save` stores the
pool (waiting and leased elements) with the answer, and `Restore` starts again from the stored pair, as after a
failure of the coordinator. The model assumes that saving is indivisible, that the stored pair is not lost, and that a
committed result follows the rules. It does not cover cliques that were already written to the outside before a restore.

## Not formalised

Theorem 13 (time), Theorem 14(c) (oldest first), Propositions 15 and 16 (parallel time), sizes in words of memory, and the
C++ program, including its removal of exclusions without neighbours among the candidates.
