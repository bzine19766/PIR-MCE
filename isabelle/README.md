# Self-contained Isabelle/HOL formalisation of the PIR calculus

A standalone session (it depends on `HOL` only) that mechanises the core of the paper:

- the Tomita pivot lemma (`pivot_hits`);
- the exact, disjoint split of a configuration into all its children
  (`split_exact`, `children_disjoint`);
- the closing lemma for terminal configurations (`terminal_exact`);
- the canonical roots (`canonical_roots_all`);
- the work-pool theorem: splitting or evaluating configurations in any order counts
  each maximal clique exactly once (`pool_exact`, `pool_counts_maximal_cliques`).

Build:

    isabelle build -D .

Theories: `PIR_Cliques.thy`, `PIR_Pivot.thy`, `PIR_Pool.thy` (referenced by `ROOT`).
