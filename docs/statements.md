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

Seven headlines were added (Phase 7); none replaced an earlier one. Later, the executable headline
`Compute.Kuhn.cast_solve`, an instance on Kuhn poker, was replaced by `Compute.casts_solve`, the same statement for
any game whose rational rules are lawful and whose rational tree stands for it; the Kuhn instance is pinned with the
other games' in `src/Check/Examples.lean`.

An `Info` carries the finiteness of its edges and players and the decidable equality of its infosets and players,
as instance fields: every headline over a game drops the binders `[Fintype E] [Fintype P] [DecidableEq P]
[DecidableEq I]` and keeps `[Info I E P]`, which supplies them. The hypotheses are the same ones, held by the
class; a headline that did not ask for `[DecidableEq I]` now has it from its `Info`, which costs nothing
classically.

For readability (branch `r5-flag`), with no change in meaning:

- Each sum over the players of a per-player bound is named: `Extensive.regretBound` sums `Extensive.blackwell`,
  `Extensive.expectedBound` sums `Extensive.rate`, `Extensive.confidenceBound` sums `Extensive.confidence`. Each is
  equal by `rfl` to the sum it replaces in `Extensive.isNash_average`, `isNash_average_plus`,
  `isNash_average_linear`, `mean_exploit_le`, `prob_lt_exploit_le` and `mean_exploit_outcome_le`.
- The implicit `{bound}` sits just before `bounded` in every headline, and the implicit `{choice}`, `{upper}` and
  `{lower}` of `Extensive.posPart_regret_prune` just after `start`. Explicit arguments keep their order.

For precision and parity (2026-12-19), names only; no statement or hypothesis changed:

| Before | After |
|---|---|
| `Regret.cumRegret_le` | `Regret.cumulativeRegret_le` |
| `Normal.Reward.isNash_solve` | `Normal.Reward.isNash_selfPlay` |
| `Extensive.isNash_average` | `Extensive.isNash_averageStrategy` |
| `Extensive.isNash_average_plus` | `Extensive.isNash_averageStrategy_cfrPlus` |
| `Extensive.isNash_average_linear` | `Extensive.isNash_averageStrategy_cfrLinear` |
| `Extensive.posPart_regret_prune` | `Extensive.posPart_regret_cfrPruning` |
| `Extensive.mean_exploit_outcome_le` | `Extensive.mean_exploit_outcomeSampling_le` |
| `Compute.casts_solve` | `Compute.casts_cfrVanilla` |
| `Bridge.isNash_cfr` | `Bridge.isNash_cfrVanilla` |
| `Bridge.mean_exploit_mccfr` | `Bridge.mean_exploit_mccfrExternal` |
| `Bridge.remembers` | `Bridge.remembersAtNode` |

The definitions they name were renamed with them: `Regret.cumRegret`, `floored`, `gain` and `current` are
`cumulativeRegret`, `flooredRegret`, `instantaneousRegret` and `matching`; `Memory.current` and `average` are
`currentStrategy` and `averageStrategy`; `Extensive.gain`, `gains`, `flow`, `myturn`, `solve`, `plus`, `linear`,
`prune`, `learn` and `train` are `deviationGain`, `totalDeviationGain`, `counterfactualTable`, `infosetsOf`,
`cfrVanilla`, `cfrPlus`, `cfrLinear`, `cfrPruning`, `mccfr` and `mccfrExternal`; `Extensive.regretBound`,
`expectedBound` and `confidenceBound` are `summedBlackwell`, `summedRate` and `summedConfidence`;
`Extensive.Samples` is `Estimates`; `Extensive.Scaled` and `Weighted` are `AccumulatesWeighted` and `Accumulates`;
`Game.sample` and `outcome` are `externalSampling` and `outcomeSampling`; `Past` is `InfosetPast`. The headlines of
`src/Mccfr/Statement.lean` follow the algorithm first: `cfr_vanilla_nash`, `cfr_linear_nash`,
`mccfr_external_exploit_in_expectation`, `mccfr_external_exploit_with_high_probability`,
`mccfr_outcome_exploit_in_expectation`, `regret_matching_cumulativeRegret_le`, `cfr_vanilla_coarse_correlated` and
`cfr_vanilla_exact`.

## Main headlines and domain headlines (2026-12-20)

No statement changed. `src/Mccfr/Statement.lean` restates only the two main headlines, `Statement.cfr_vanilla_nash`
and `Statement.mccfr_external_exploit_in_expectation`. Each other headline moved to the `Statement.lean` of its
domain, and into that domain's namespace:

| Was | Is | File |
|---|---|---|
| `Statement.regret_matching_cumulativeRegret_le` | `Regret.regret_matching_cumulativeRegret_le` | `src/Mccfr/Regret/Statement.lean` |
| `Statement.self_play_nash` | `Normal.self_play_nash` | `src/Mccfr/Normal/Statement.lean` |
| `Statement.regret_decomposition` | `Game.regret_decomposition` | `src/Mccfr/Game/Statement.lean` |
| `Statement.cfr_vanilla_coarse_correlated` | `Extensive.cfr_vanilla_coarse_correlated` | `src/Mccfr/Extensive/CfrVanilla/Statement.lean` |
| `Statement.cfr_plus_nash` | `Extensive.cfr_plus_nash` | `src/Mccfr/Extensive/CfrPlus/Statement.lean` |
| `Statement.cfr_linear_nash` | `Extensive.cfr_linear_nash` | `src/Mccfr/Extensive/CfrLinear/Statement.lean` |
| `Statement.cfr_pruning_safe` | `Extensive.cfr_pruning_safe` | `src/Mccfr/Extensive/CfrPruning/Statement.lean` |
| `Statement.mccfr_external_exploit_with_high_probability` | `Extensive.mccfr_external_exploit_with_high_probability` | `src/Mccfr/Extensive/Trace/Statement.lean` |
| `Statement.mccfr_outcome_exploit_in_expectation` | `Extensive.mccfr_outcome_exploit_in_expectation` | `src/Mccfr/Extensive/OutcomeSampling/Statement.lean` |
| `Statement.cfr_vanilla_exact` | `Compute.cfr_vanilla_exact` | `src/Mccfr/Compute/Statement.lean` |

## Headlines added (2026-12-27)

Twelve headlines on solving during play were added; none replaced or changed an earlier one: `Horizon.mean_exploit_limited_le`,
`value_limited_of_pure` and `isNash_limited`; `Extensive.sum_localResponse_le_exploit`, `mean_exploit_importanceSampling_le`
and `mean_exploit_favor_le`; `Nesting.mean_exploit_augmented_le`, `exists_original` and `exploit_original_le`;
`Subgame.value_resolve`, `isNash_dealt` and `mean_exploit_dealt_le`.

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
- `Normal.Turn`, its `DecidableEq`, `row`, `col` and `col_ne_row` stay in `Normal/Turn.lean`, now free of Mathlib
  (`Type _` for `Type*`), so `lake exe rps` runs on the library's own types; the rest of the file, its `Fintype`,
  `Info`, menus, `rows`, `cols` and `policy`, moved unchanged to `Normal/Turn/Info.lean`. `Compute.RockPaperScissors`
  is over `Normal.Turn (Fin 3) (Fin 3)` and `Fin 3 ⊕ Fin 3`, and its `tree` takes the payoff matrix.
  `Compute.RockPaperScissors.cast_solve` and `Compute.Leduc.cast_solve` are pinned in `src/Check/Examples.lean`;
  `Compute.Kuhn.cast_solve` was then the one executable headline in `src/Check/Axioms.lean`.
- A deduplication pass (after the merge to `master`) removed or renamed these, none a headline:
  `Extensive.reach_mul_cumRegret_le`, `reach_mul_cumRegret_smul_le` and `reach_mul_cumRegret_smul_le_sqrt` are
  replaced by `Extensive.sum_gain_le_of_forall_cumRegret_le` and its weighted form, and
  `Extensive/Solve/Blackwell.lean` is gone; `confidence_nonneg` and `budget_le_confidence` are `allowance_nonneg`
  and `budget_le_allowance`, with `rate` and `confidence` both defined as an `Extensive.allowance`;
  `Normal.Reward.paid` and `Example.Kuhn.paid` are one `Game.paid`; the uniform `Extensive.mul_value_average` is
  dropped, unused beside `Scaled.mul_value_average`; `sum_range_add_one` and `sum_range_add_one_sq` moved to
  `Extensive/Scaled/Linear.lean`.
- A second pass folded each variant's chain into one file (`Linear/Nash`, `Plus/Nash`, `Solve/Regret`,
  `Prune/Regret`, `Weighted/Nash`) and made external and outcome sampling abbrevs of one fold, `Game.walk`, whose
  `Game.unbiased` and `Game.draws` are proved once. Renamed: the sample-specific `unbiased` and `draws` are
  `Game.sample_unbiased` and `Game.sample_draws`; `Game.reweighted`, `outcomes` and `outcomes_mine` are
  `Game.outcome_unbiased`, `outcome_draws` and `outcome_keeps`; `budget_le_allowance` is `add_sum_le_allowance`.
  `Scaled.mul_value_average` no longer takes `other` or `rival`. No headline changed.
- A third pass merged files: `Trace/Moment`, `Variance` and `Tail` into `Trace/Noise`; `Trace/Markov` and `Coarse` into
  `Trace/Converge`; `Trace/Weighted` into `Trace`; `Train/Potential` into `Train` and `Train/Expected` into
  `Train/Stored`; `Scaled/Average` and `Scaled/Linear` into `Scaled`; `Cumulative` into `Credit` and `Bounded` into
  `Flow`. `Regret.potential_le`, in `Regret/Blackwell.lean`, is one potential bound for regret matching, matching+ and
  the linear weights; `Regret.potential_cumRegret_smul_le` and `potential_floored_le` are gone. Also gone:
  `Scaled.mul_gain_average_le`, `Extensive.rate_div`; many `Game` closure lemmas, now lambdas (`silent_*`, `scales_*`,
  and cases of `pruned`, `unseen`, `capped`, `hidden`, `dominated`, `skips`, `draws`, `decomposes`, `averages` and
  `unbiased`); and `Normal.Reward.game`, `game_extensive`, `Turn.card_menu`, `Turn.headsUp`,
  `Example.Kuhn.leaves_showdown`, `leaves_branch`, `value_branch`, `recalls_hand`, `Compute.Kuhn.game_paid`,
  `game_showdown`, `game_branch`, `game_hand` and `cast_odds`. No headline changed.
