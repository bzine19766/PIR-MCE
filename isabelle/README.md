# PIR_Standalone

Self-contained Isabelle/HOL proof of Pivoted Iterative Refinement (Bouneb & Woodcock), covering what
Section 9 of the paper lists as machine-checked. Needs only the Isabelle2025-2 distribution (HOL-Library).

    ./build.sh          # or: isabelle build -v -d . PIR_Standalone

| file | content |
|---|---|
| PIR_Framework.thy | transition systems with a measure, valuation, local-to-global exactness, work pool (trimmed from CTS_Core, CTS_Valuation, CTS_Exactness, CTS_Parallel) |
| PIR.thy | Inst_PIR_Full unchanged, plus `pool_reports_maximal_cliques` and `pool_exactly_once` |

| paper | Isabelle |
|---|---|
| Def. 1 configuration, Sem | `wfc`, `semc` |
| Lemma 3 Closing | `terminal_exact` |
| Lemma 4 Pivoting | `pivot_hits` |
| Lemma 6 Branching (ordered children) | `wfc_child`, `owner`, `child_sem_sub` |
| Split of a configuration into all children | `split_exact`, `children_disjoint` |
| Termination | `child_measure` |
| Valuation counts M(G) | `pir_counts_maximal_cliques`, `pir_value_root` |
| Cor. 8 Roots | `canonical_roots`, `canonical_roots_all`, `pool_canonical_roots` |
| Work pool, any order (Thm 7, coarse pool) | `pool_exact`, `pool_counts_maximal_cliques`, `pool_reports_maximal_cliques`, `pool_exactly_once` |

Not formalised (paper proof only, as Section 9 says): items and Divide/Drop, Lemma 5, Theorems 9-16.
