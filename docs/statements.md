# Statement changes

Every change to the statement or hypotheses of a headline theorem (those pinned in `src/Check/Axioms.lean`) is
recorded here with its reason.

## Headlines

None. The five original headlines, `Regret.cumRegret_le`, `Normal.Reward.isNash_solve`, `Game.decomposes`,
`Extensive.isNash_average` and `Extensive.mean_exploit_le`, have the statements and hypotheses they had at commit
`50b43f7`, up to two renamings that leave their types unchanged in meaning:

- `cfactual` is `counterfactual` (Phase 1): the binder of `Regret.cumRegret_le` and the fold inside
  `Game.Decomposes`.
- `Normal.Reward.isNash_solve` is stated over a matrix game whose players are `Turn Row Col` itself, a change made
  on `master` (commit `40b8113`), not here. Its statement does not mention the players.

Seven headlines were added (Phase 7); none replaced an earlier one.

## Other statements that changed

Not headlines, recorded because other work may depend on them.

- `Game.ReachAverages`, `Game.Averages` and `Game.averages` take a `weights : ℕ → ℝ` argument: the average of the
  epochs is weighted, so that CFR+ and Linear CFR prove it once. `average_density_mul_sum`, `mul_value_average` and
  `isNash_average_of_weighted` keep their statements and follow from the general versions.
  `Weighted.weight_nonneg`, `Weighted.sum_weight` and `mul_reach_average` are replaced by their `Scaled.` versions.
- `Extensive.walk`, `record` and `trace` take a `Sampler`; `Extensive.train` is `learn` at external sampling.
  `mean_sample`, `abs_sample_le` and `diam_range_sample_le` are replaced by `samples_sample`, `mean_total_fst`,
  `abs_total_fst_le` and `diam_range_le_of_samples`; `contained_train` is `contained_learn`;
  `memory_mem_support_train` is `memory_mem_support_learn`. `Extensive.mean_exploit_le` and `sum_mean_gain_le`
  keep their statements.
- `Example.Kuhn.Spot` and `Edge` moved to `Example/Kuhn/Spot.lean`, free of Mathlib, so the executable runs on the
  library's own types.
