(* PIR_Check: the build fails here if a main theorem depends on an oracle; every unfinished proof
   counts as an oracle. *)
theory PIR_Check
  imports PIR_Leases PIR_Space
begin

ML \<open>
  val main_theorems =
    @{thms pir_graph.pool_exactly_once pir_graph.pool_canonical_roots
      pir_graph.divide_exact pir_graph.branch_exact pir_graph.repl_exact pir_graph.pool_terminates
      pir_graph.items_exactly_once pir_graph.items_exactly_once_roots pir_graph.items_safe
      pir_graph.lease_safe pir_graph.lease_safe_roots pir_graph.lease_finitely_many_steps
      pir_graph.lease_exact pir_graph.lease_exact_roots pir_graph.progress_is_needed
      pir_strategy.trace_determined pir_strategy.schedule_invariant pir_strategy.each_once
      pir_strategy.each_once_roots
      pir_graph.branch_budget pir_max_strategy.configuration_count pir_graph.tomita_strategy
      pir_graph.dfs_refines pir_graph.untried_bound pir_graph.item_bound item_bound_needs_giving
      pir_graph.workers_untried pir_graph.workers_items pir_graph.lifo_bound};
  val oracles = Thm_Deps.all_oracles main_theorems;
  val _ = if null oracles then writeln ("No oracles in " ^ string_of_int (length main_theorems) ^ " theorems")
    else error "A main theorem depends on an oracle";
\<close>

end
