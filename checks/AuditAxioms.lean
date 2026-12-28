import IndexRecall
import IndexRecall.Headline
import Lloyd
import Lean.Util.CollectAxioms

/-! Audit every theorem declared in a project module, including private declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let declarations := env.constants.fold (fun selected name info =>
    match env.getModuleIdxFor? name with
    | some index =>
      let module := modules[index.toNat]!
      if module == `Lloyd || (`IndexRecall).isPrefixOf module then
        match info with
        | .thmInfo _ => selected.push (module, name, false)
        | .axiomInfo _ => selected.push (module, name, true)
        | _ => selected
      else selected
    | none => selected) (#[] : Array (Name × Name × Bool))
  let declarations := declarations.qsort (fun a b => a.2.1.toString < b.2.1.toString)
  -- Every theorem the docs cite must still exist (a deleted or renamed one fails the audit).
  for expected in [`IndexRecall.Stopping.safe_prefix_stop_instance_optimal_exact_three,
      `IndexRecall.Stopping.safe_prefix_stop_instance_optimal_exact_ne_two,
      `IndexRecall.Stopping.voronoi_safe_prefix_stop_instance_optimal_exact_three,
      `IndexRecall.Stopping.ball_rule_characterization_three,
      `IndexRecall.Stopping.voronoi_region_characterization_three,
      `IndexRecall.Stopping.exact_radius_two_counterexample,
      `IndexRecall.FlatScan.fixed_vs_perquery_strict,
      `IndexRecall.SphericalGap.EasyQueries.cosine_gap_fixed_vs_perquery,
      `IndexRecall.Stopping.price_of_certainty_rational,
      `IndexRecall.GapFamily.total_ratio, `IndexRecall.PlanarGap.total_ratio,
      `IndexRecall.GapFamily.optimal_partition, `IndexRecall.GapFamily.probe_thresholds,
      `IndexRecall.GapFamily.distance_counts,
      `IndexRecall.PlanarGap.strict_optimal, `IndexRecall.PlanarGap.probe_thresholds,
      `IndexRecall.PlanarGap.distance_counts,
      `IndexRecall.PlanarGap.exists_power_bias, `IndexRecall.PlanarGap.power_router_one_probe,
      `IndexRecall.PostingLists.miss_iff, `IndexRecall.PostingLists.recall_improves_iff,
      `IndexRecall.same_round_opposite_recall, `Lloyd.sharp_ratio,
      `IndexRecall.RobustPruneFailure.beam_search_robustPrune_failure,
      `IndexRecall.GraphConic.greedy_mips_exact_from_any_start,
      `IndexRecall.GraphConic.greedy_sharded_terminates_with_bound,
      `IndexRecall.FlatScan.balanced_work_cap, `IndexRecall.SphericalGap.cosine_gap,
      `IndexRecall.SphericalGap.many_query_ivf_gap,
      `IndexRecall.SphericalGap.EMeans.emeans_gap, `IndexRecall.SphericalGap.EMeans.random_start_training,
      `IndexRecall.SphericalGap.EMeans.uniformSeedProbability_seedEvent,
      `IndexRecall.SphericalGap.EMeans.tendsto_seedProbability,
      `IndexRecall.SphericalGap.EMeans.random_start_last_probability,
      `IndexRecall.RobustPruneFailure.bidirectional_robustPrune_failure,
      `IndexRecall.GraphConic.mem_finCone_iff_dual,
      `IndexRecall.GraphConic.universal_mips_navigable_iff,
      `IndexRecall.GraphConic.sharded_conic_navigable_iff,
      `IndexRecall.GraphConic.approximate_sharded_conic_bound,
      `IndexRecall.GraphConic.exact_shard_recovery_under_margin,
      `IndexRecall.OneVectorImpossibility.twoTip_returns_all,
      `IndexRecall.OneVectorImpossibility.affine_answered_le,
      `IndexRecall.OneVectorImpossibility.affine_fullRecall_budget_ge,
      `IndexRecall.OneVectorImpossibility.affine_sum_tieRank_ge,
      `IndexRecall.OneVectorImpossibility.affine_sum_work_ge,
      `IndexRecall.OneVectorImpossibility.powerDist_sum_work_ge,
      `IndexRecall.OneVectorImpossibility.balanced_affine_vs_twoTip_separation,
      `IndexRecall.OneVectorImpossibility.linear_recall_le_half,
      `IndexRecall.OneVectorImpossibility.linear_sum_work_ge,
      `IndexRecall.OneVectorImpossibility.witness_sum_tieRank_eq,
      `IndexRecall.OneVectorImpossibility.witness_sum_work_eq,
      `IndexRecall.OneVectorImpossibility.affine_min_fullRecall_budget,
      `IndexRecall.OneVectorCircle.antipodal_sum_tieRank_ge,
      `IndexRecall.OneVectorCircle.antipodal_fullRecall_budget_ge,
      `IndexRecall.OneVectorCircle.circle_doc_injective,
      `IndexRecall.OneVectorCircle.circle_query_margin,
      `IndexRecall.OneVectorCircle.circle_twoTip_returns_all,
      `IndexRecall.OneVectorCircle.circle_affine_sum_work_ge,
      `IndexRecall.OneVectorCircle.circle_powerDist_sum_work_ge,
      `IndexRecall.OneVectorCircle.circle_affine_vs_twoTip,
      `IndexRecall.OneVectorCircle.circle_witness_sum_tieRank_eq,
      `IndexRecall.LloydExample.update, `IndexRecall.LloydExample.query_result,
      `IndexRecall.OneVectorImpossibility.query_margin,
      `IndexRecall.OneVectorImpossibility.affine_sum_minProbedCount_ge,
      `IndexRecall.OneVectorImpossibility.linear_pair_minProbedCount_ge,
      `IndexRecall.OneVectorImpossibility.twoTip_totalWork,
      `IndexRecall.OneVectorImpossibility.powerDist_eq_negAffine,
      `IndexRecall.RobustPruneFailure.robustPrune_from_winner_keeps_pStar,
      `IndexRecall.RobustPruneFailure.winner_symNeighbors_eq_pStar,
      `IndexRecall.RobustPruneFailure.beamStep_visited_card_lt,
      `IndexRecall.OneVectorImpossibility.zero_router_perQuery_ties,
      `IndexRecall.FlatScan.balanced_work_cap_sharp, `IndexRecall.FlatScan.sharp_cap_gap,
      `IndexRecall.Stopping.l2_ball_lower_bound,
      `IndexRecall.Stopping.ip_ball_upper_bound,
      `IndexRecall.Stopping.spherical_cap_inner_bound,
      `IndexRecall.Stopping.voronoi_bisector_lower_bound,
      `IndexRecall.Stopping.safe_stop_exact_top1,
      `IndexRecall.Stopping.safe_stop_exact_topk,
      `IndexRecall.Stopping.safe_stop_ip_top1,
      `IndexRecall.Stopping.safe_stop_ip_topk,
      `IndexRecall.Stopping.mem_voronoi_of_inscribed_ball,
      `IndexRecall.Stopping.exists_list_with_mean_and_point,
      `IndexRecall.Stopping.exists_voronoi_list_with_mean_and_point,
      `IndexRecall.Stopping.safe_prefix_stop_instance_optimal,
      `IndexRecall.Stopping.voronoi_safe_prefix_stop_instance_optimal,
      `IndexRecall.Stopping.fixed_vs_oracle_balanced_gap,
      `IndexRecall.Stopping.spherical_hard_query_work,
      `IndexRecall.Stopping.fixed_vs_oracle_unbalanced_gap,
      `IndexRecall.Stopping.price_of_certainty,
      `IndexRecall.Stopping.price_of_certainty_distinct,
      `IndexRecall.Stopping.balanced_ratio_eq,
      `IndexRecall.Stopping.balanced_ratio_hard_one,
      `IndexRecall.Stopping.balanced_separation_eps,
      `IndexRecall.Stopping.balanced_separation_one_add_sqrt,
      `IndexRecall.Stopping.sqrt_one_sub_sq_mul_le,
      `IndexRecall.Stopping.price_of_certainty_exact,
      `IndexRecall.Stopping.price_of_certainty_exact_all_classes,
      `IndexRecall.Stopping.price_of_certainty_exact_top,
      `IndexRecall.Stopping.randomized_price_of_certainty,
      `IndexRecall.Stopping.twin_errors_ge,
      `Headline.randomized_price_of_certainty,
      `IndexRecall.Stopping.safe_prefix_stop_instance_optimal_exact,
      `IndexRecall.Stopping.voronoi_safe_prefix_stop_instance_optimal_exact,
      `IndexRecall.Stopping.safe_prefix_stop_instance_optimal_exact_of_lower_bound,
      `IndexRecall.Stopping.ball_rule_characterization,
      `IndexRecall.Stopping.voronoi_region_characterization,
      `IndexRecall.Stopping.voronoi_region_safe_stop,
      `IndexRecall.Stopping.bisector_imp_region,
      `IndexRecall.Stopping.spherical_cap_inner_bound_cases,
      `IndexRecall.Stopping.spherical_cap_bound_attained,
      `IndexRecall.Stopping.voronoi_bisector_attained,
      `IndexRecall.Stopping.DD_radius_exact,
      `IndexRecall.FlatScan.fixed_vs_perquery_along_router,
      `IndexRecall.FlatScan.fixed_vs_perquery_balanced] do
    unless declarations.any (fun d => d.2.1 == expected) do
      throwError m!"expected proof missing from audit: {expected}"
  for (module, name, isAxiom) in declarations do
    if isAxiom then throwError m!"project axiom {module}.{name}"
    let axioms ← collectAxioms name
    IO.println s!"{module}\t{name}\t{axioms.map Name.toString}"
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError m!"{name} depends on unexpected axiom {axiomName}"
  -- Equation lemmas, structure `inj`/`injEq`/`sizeOf_spec`/`ctorIdx` lemmas, and auxiliary
  -- proofs (`_proof_*`, `_simp_*`, `match_*`), structure-field projections and `brecOn` that Lean creates on its own
  -- (private names also start with `_private`, but those are written by hand).
  let generated := declarations.filter (fun d => (env.getProjectionFnInfo? d.2.1).isSome ||
    d.2.1.components.any (fun c =>
    let t := c.toString
    t.startsWith "eq_" || t == "injEq" || t == "inj" || t == "sizeOf_spec" || t.endsWith "ctorIdx" ||
      t.startsWith "_simp" || t == "brecOn" || t == "binductionOn" || t == "congr_simp" || t.startsWith "_proof" || t.startsWith "proof_" ||
      t.startsWith "match_" || t.startsWith "_auxLemma" || t == "_sunfold" || t == "_unfold"))
  IO.println s!"Audited {declarations.size} theorem declarations ({generated.size} generated by Lean, {declarations.size - generated.size} others)."
