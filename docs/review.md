# Review guide

Read the files top to bottom; each one uses only what comes before it. Put your cursor at the end of each tactic
line and watch the goal change in the Lean Infoview.

Columns carry meaning. When two lines are aligned, the aligned parts are the same, and the column that moves is the
difference: in `value_splice_sub`, the gap under `(comparator.splice` shows that the deviation is the only change.

Names read their statement left to right: `abs_value_le` is `|value| ≤ _`, `mean_le_of_forall_le` takes a pointwise
bound, `exists_of_mem_support_bind` takes a draw apart and `mem_support_bind_of_mem` builds one.

```mermaid
flowchart TB
  subgraph simplex["1 · Simplex"]
    Weights --> Simplex --> Uniform & Normalize & SAverage[average] & Dot[dotProduct_le_of_forall_le]
  end
  subgraph regret["2 · Regret matching"]
    Potential[potential] --> Blackwell[cumRegret_le]
    Current[current] --> Orthogonal[posPart_dotProduct_gain_current] --> Blackwell
    Gain[gain] --> Orthogonal
    Gain --> CumRegret[cumRegret] --> Matched --> Blackwell
  end
  subgraph normal["3–5 · Matrix games"]
    View --> Seat --> SBlackwell[Seat.cumRegret_le]
    Game[Game: keep, flip] --> Play --> Folk[Play.isNash_average]
    SBlackwell --> Solve[isNash_solve]
    Folk --> Solve
  end
  subgraph tree["6 · Infosets and the tree"]
    Info --> Menu --> Strategy & Table & Form
    Form --> Induction[seat_induction] & Value[value] & Recalls
    Strategy --> Reach[reach] & Splice[splice]
  end
  subgraph decompose["7 · Regret decomposition"]
    Cfactual[cfactual] --> Decomposes[decomposes] --> Splice2[value_splice_sub]
    Advantage[advantage] --> Decomposes
    Mass[mass] --> Capped[capped] --> AbsCfactual[abs_cfactual_le]
    Mass --> Unseen[unseen] --> Capped
  end
  subgraph cfr["8 · Vanilla CFR"]
    Memory --> MSolve[solve] --> MatchedC[matched_current] --> XBlackwell[reach_mul_cumRegret_le]
    XBlackwell --> RegretLe[regret_le]
    Cumulative[sum_gain_eq_sum_cumRegret] --> RegretLe
  end
  subgraph average["9 · Average strategy"]
    Valid --> Averages[averages] --> MulValue[mul_value_average]
    Weighted --> MulReach[mul_reach_average] --> MulValue
    MulValue --> OfWeighted[isNash_average_of_weighted] --> NashAvg[isNash_average]
  end
  subgraph lottery["10 · Lotteries"]
    Lottery --> LPure[pure] & LMap[map] & LBind[bind] --> Total[total]
    LPure & LMap & LBind --> Expect[expect_pure, expect_map_of_isLinearMap, expect_bind]
    LPure & LMap & LBind --> Mean[mean_pure, mean_map, mean_bind]
    LPure & LMap & LBind --> Support[eq_of_mem_support_pure, exists_of_mem_support_map, exists_of_mem_support_bind]
    Mean --> Square[mean_const_add_sq_of_mean_eq_zero, mean_abs_le_sqrt_mean_sq]
  end
  subgraph sample["11 · Sampling"]
    CSample[sample] --> Unbiased[unbiased] --> ExpectSample[expect_sample]
    CSample --> Draws[draws] --> AbsSample[abs_sample_le]
    ExpectSample --> Credit[credit_flow] --> SumMeanGain[sum_mean_gain_le]
    AbsSample --> PotTrain[potential_train_le] --> SumMeanGain
  end
  subgraph noise["12 · MCCFR → Nash"]
    Trace --> Noise[noise] --> Error[mean_error_eq_zero, abs_error_le] --> Variance[mean_noise_sq_le]
    Variance --> AbsNoise[mean_abs_noise_le] --> MeanBudget[mean_budget_le]
    Budget[sum_gain_le_budget] --> NashTrace[isNash_trace] --> Exploit[mean_exploit_le]
    MeanBudget --> Exploit
  end
  simplex --> regret --> normal
  simplex --> tree --> decompose --> cfr --> average
  regret --> cfr
  simplex --> lottery --> sample
  decompose --> sample
  sample & average --> noise
```

## 1 · Simplex

- [ ] [`Weights.lean`](../Mccfr/Weights.lean): a value per edge of any sign, `E → ℝ`.
- [ ] [`Simplex.lean`](../Mccfr/Simplex.lean): Mathlib's `Convexity.StdSimplex`; the reference file for an alias.
- [ ] [`Simplex/Uniform.lean`](../Mccfr/Simplex/Uniform.lean)
- [ ] [`Simplex/Normalize.lean`](../Mccfr/Simplex/Normalize.lean): the reference file for a definition and its
  theorems; `0 < weights` is Mathlib's pointwise order.
- [ ] [`Simplex/Average.lean`](../Mccfr/Simplex/Average.lean): note `[NeZero epochs]`.
- [ ] [`Simplex/DotProduct.lean`](../Mccfr/Simplex/DotProduct.lean): averages respect bounds; reused everywhere.
- [ ] [`Simplex/Density.lean`](../Mccfr/Simplex/Density.lean): Mathlib's `weights_apply_le_one`, renamed.

## 2 · Regret matching and Blackwell

- [ ] [`Regret/Potential.lean`](../Mccfr/Regret/Potential.lean): **exercises 1 and 2**, solved; the hints remain.
- [ ] [`Regret/Current.lean`](../Mccfr/Regret/Current.lean): regret matching in three lines.
- [ ] [`Regret/Gain.lean`](../Mccfr/Regret/Gain.lean)
- [ ] [`Regret/Orthogonal.lean`](../Mccfr/Regret/Orthogonal.lean): the key fact, `regret⁺ ⬝ᵥ gain = 0`.
- [ ] [`Regret/CumRegret.lean`](../Mccfr/Regret/CumRegret.lean): `eq_cumRegret` recognizes any running sum.
- [ ] [`Regret/Matched.lean`](../Mccfr/Regret/Matched.lean)
- [ ] [`Regret/Blackwell.lean`](../Mccfr/Regret/Blackwell.lean): **`cumRegret_le`**, regret grows like `√epochs`.
- [ ] [`Regret/Normalize.lean`](../Mccfr/Regret/Normalize.lean): on nonnegative weights, matching normalizes.

## 3 · Views: one seat's side

A view has every per-seat method. You only get one from `keep` or `flip` in section 4.

- [ ] [`Normal/View.lean`](../Mccfr/Normal/View.lean): one seat's payoff, a `Matrix`.
- [ ] [`Normal/View/Bounded.lean`](../Mccfr/Normal/View/Bounded.lean)
- [ ] [`Normal/View/Cfactual.lean`](../Mccfr/Normal/View/Cfactual.lean): `Matrix.mulVec`.
- [ ] [`Normal/View/Expected.lean`](../Mccfr/Normal/View/Expected.lean)
- [ ] [`Normal/Seat.lean`](../Mccfr/Normal/Seat.lean): a `View` plus own and other policies per epoch.
- [ ] [`Normal/Seat/CumRegret.lean`](../Mccfr/Normal/Seat/CumRegret.lean)
- [ ] [`Normal/Seat/Value.lean`](../Mccfr/Normal/Seat/Value.lean): `cumRegret_eq_sum_sub_value`.
- [ ] [`Normal/Seat/Average.lean`](../Mccfr/Normal/Seat/Average.lean)
- [ ] [`Normal/Seat/Matched.lean`](../Mccfr/Normal/Seat/Matched.lean)
- [ ] [`Normal/Seat/Blackwell.lean`](../Mccfr/Normal/Seat/Blackwell.lean)

## 4 · Games and plays: both seats

Stored types have no per-seat methods: read them through `keep` (row player) or `flip` (column player).

- [ ] [`Normal/Game.lean`](../Mccfr/Normal/Game.lean): `flip` is the negated transpose, so zero-sum is a theorem.
- [ ] [`Normal/Game/Zerosum.lean`](../Mccfr/Normal/Game/Zerosum.lean): `flip_apply`, zero-sum as a rewrite.
- [ ] [`Normal/Game/Swap.lean`](../Mccfr/Normal/Game/Swap.lean): exchange seats; `keep_swap`, `flip_swap` by `rfl`.
- [ ] [`Normal/Game/Bounded.lean`](../Mccfr/Normal/Game/Bounded.lean)
- [ ] [`Normal/Game/Expected.lean`](../Mccfr/Normal/Game/Expected.lean)
- [ ] [`Normal/Game/Nash.lean`](../Mccfr/Normal/Game/Nash.lean): `keep` gain plus `flip` gain.
- [ ] [`Normal/Play.lean`](../Mccfr/Normal/Play.lean)
- [ ] [`Normal/Play/Keep.lean`](../Mccfr/Normal/Play/Keep.lean): the row player's side.
- [ ] [`Normal/Play/Flip.lean`](../Mccfr/Normal/Play/Flip.lean): the column player's side, line for line.
- [ ] [`Normal/Play/Swap.lean`](../Mccfr/Normal/Play/Swap.lean): every column-side fact comes from here.
- [ ] [`Normal/Play/Value.lean`](../Mccfr/Normal/Play/Value.lean)
- [ ] [`Normal/Play/Average.lean`](../Mccfr/Normal/Play/Average.lean)
- [ ] [`Normal/Play/Folk.lean`](../Mccfr/Normal/Play/Folk.lean): the folk theorem, `isNash_average`.

## 5 · Self-play convergence

- [ ] [`Normal/Game/Regrets.lean`](../Mccfr/Normal/Game/Regrets.lean): the simultaneous update.
- [ ] [`Normal/Game/Solve.lean`](../Mccfr/Normal/Game/Solve.lean): self-play as a `Play`.
- [ ] [`Normal/Game/Convergence.lean`](../Mccfr/Normal/Game/Convergence.lean): **`isNash_solve`, the headline**.

## 6 · Infosets and the tree

- [ ] [`State/Information/Info.lean`](../Mccfr/State/Information/Info.lean): each infoset's `menu` and `seat`.
- [ ] [`State/Information/Menu.lean`](../Mccfr/State/Information/Menu.lean): the menu as a type, so policies stay legal.
- [ ] [`State/Steps/Choice.lean`](../Mccfr/State/Steps/Choice.lean): an infoset and its edge.
- [ ] [`Strategy.lean`](../Mccfr/Strategy.lean) and [`Table.lean`](../Mccfr/Table.lean): one simplex, or one weights,
  per infoset.
- [ ] [`State/Spec/Form.lean`](../Mccfr/State/Spec/Form.lean): the inductive tree: `ending`, `chance`, `choice`.
- [ ] [`State/Spec/Form/Induction.lean`](../Mccfr/State/Spec/Form/Induction.lean): `seat_induction`, the four
  shapes from one seat's side; every tree theorem below applies it.
- [ ] [`State/Spec/Form/Value.lean`](../Mccfr/State/Spec/Form/Value.lean): a fold, bottom-up.
- [ ] [`State/Spec/Form/Zerosum.lean`](../Mccfr/State/Spec/Form/Zerosum.lean): `value_one`.
- [ ] [`State/Spec/Form/Recall.lean`](../Mccfr/State/Spec/Form/Recall.lean): perfect recall, top-down.
- [ ] [`Strategy/Reach.lean`](../Mccfr/Strategy/Reach.lean): the product of a strategy over choices.
- [ ] [`Strategy/Splice.lean`](../Mccfr/Strategy/Splice.lean): one seat deviates, the other keeps playing.
- [ ] [`Strategy/Uniform.lean`](../Mccfr/Strategy/Uniform.lean): uniform play, so `Strategy` is never empty.

## 7 · Regret decomposition

- [ ] [`State/Spec/Form/Cfactual.lean`](../Mccfr/State/Spec/Form/Cfactual.lean): reach flows down, values up;
  one equation per shape, then `Silent` and `Scales`.
- [ ] [`Strategy/Advantage.lean`](../Mccfr/Strategy/Advantage.lean): additive in the table, so the fold splits.
- [ ] [`State/Spec/Form/Weighted.lean`](../Mccfr/State/Spec/Form/Weighted.lean): sums over children.
- [ ] [`State/Spec/Form/Decompose.lean`](../Mccfr/State/Spec/Form/Decompose.lean): **one lemma per
  shape**; recall enters only at `decomposes_owned`.
- [ ] [`State/Steps/Choice/Suffix.lean`](../Mccfr/State/Steps/Choice/Suffix.lean): a history extends a past by one
  edge at most.
- [ ] [`State/Spec/Form/Mass.lean`](../Mccfr/State/Spec/Form/Mass.lean): the reference file for a fold;
  **`capped`: perfect recall caps an infoset's reach at one**, the second place recall is used.
- [ ] [`State/Spec/Form/Bounded.lean`](../Mccfr/State/Spec/Form/Bounded.lean): `abs_value_le` and
  `abs_cfactual_le`.
- [ ] [`Extensive.lean`](../Mccfr/Extensive.lean): a tree, each infoset's past, and the recall proof.
- [ ] [`Extensive/Owned.lean`](../Mccfr/Extensive/Owned.lean) and [`Flow.lean`](../Mccfr/Extensive/Flow.lean)
- [ ] [`Extensive/Gain.lean`](../Mccfr/Extensive/Gain.lean): a deviation's value gain.
- [ ] [`Extensive/Decompose.lean`](../Mccfr/Extensive/Decompose.lean): `value_splice_sub` at the root.

## 8 · Vanilla CFR

- [ ] [`Memory.lean`](../Mccfr/Memory.lean): `regret` and `weight` at every infoset.
- [ ] [`Memory/Current.lean`](../Mccfr/Memory/Current.lean): `current` and `average`.
- [ ] [`Memory/Update.lean`](../Mccfr/Memory/Update.lean)
- [ ] [`Extensive/Solve.lean`](../Mccfr/Extensive/Solve.lean): one epoch walks the tree, then updates.
- [ ] [`Extensive/Matched.lean`](../Mccfr/Extensive/Matched.lean): `matched_current`, every infoset is a regret
  matcher.
- [ ] [`Extensive/Bounded.lean`](../Mccfr/Extensive/Bounded.lean): `abs_flow_sub_le`.
- [ ] [`Extensive/Blackwell.lean`](../Mccfr/Extensive/Blackwell.lean): Blackwell at one infoset.
- [ ] [`Extensive/Cumulative.lean`](../Mccfr/Extensive/Cumulative.lean): summed gains are cumulative regrets.
- [ ] [`Extensive/Regret.lean`](../Mccfr/Extensive/Regret.lean): **`regret_le`, vanilla CFR's regret headline**.

## 9 · Average strategy

- [ ] [`State/Steps/Choice/Valid.lean`](../Mccfr/State/Steps/Choice/Valid.lean): histories a seat can have.
- [ ] [`State/Spec/Form/Average.lean`](../Mccfr/State/Spec/Form/Average.lean): **value against an average
  is the average of values**; `averaged_ending` through `averaged_other`, then `averages`.
- [ ] [`Extensive/Weighted.lean`](../Mccfr/Extensive/Weighted.lean): a memory whose weight is a run of strategies,
  each weighted by its own reach.
- [ ] [`Extensive/Average.lean`](../Mccfr/Extensive/Average.lean): `mul_reach_average` and `mul_value_average`;
  `weighted_solve` for vanilla CFR.
- [ ] [`Extensive/Nash.lean`](../Mccfr/Extensive/Nash.lean): `isNash_average_of_weighted`, then
  **`isNash_average`, vanilla CFR's Nash headline**.

## 10 · Lotteries

A lottery is Mathlib's `Convexity.StdSimplex`. Each operation has an `expect_`, a `mean_` and a support law.

- [ ] [`Lottery.lean`](../Mccfr/Lottery.lean) and [`Lottery/Expect.lean`](../Mccfr/Lottery/Expect.lean)
- [ ] [`Lottery/Pure.lean`](../Mccfr/Lottery/Pure.lean), [`Map.lean`](../Mccfr/Lottery/Map.lean),
  [`Bind.lean`](../Mccfr/Lottery/Bind.lean), [`Draw.lean`](../Mccfr/Lottery/Draw.lean): each with its `expect_` law.
- [ ] [`Lottery/Total.lean`](../Mccfr/Lottery/Total.lean): independent draws, summed; expectations add.
- [ ] [`Lottery/Support.lean`](../Mccfr/Lottery/Support.lean): what a draw can be; `exists_of_mem_support_*` take a
  draw apart, `mem_support_*` build one.
- [ ] [`Lottery/Mean.lean`](../Mccfr/Lottery/Mean.lean): the mean of any measure; linear like Mathlib's integral.
- [ ] [`Lottery/Square.lean`](../Mccfr/Lottery/Square.lean): a centered measure is orthogonal to any shift;
  `mean_abs_le_sqrt_mean_sq`.

## 11 · Sampling

- [ ] [`State/Spec/Form/Sample.lean`](../Mccfr/State/Spec/Form/Sample.lean): external sampling as a fold.
- [ ] [`State/Spec/Form/Unbiased.lean`](../Mccfr/State/Spec/Form/Unbiased.lean): **one lemma per
  shape**; `cfactual_mul` carries chance and the other seat.
- [ ] [`State/Spec/Form/Sampled.lean`](../Mccfr/State/Spec/Form/Sampled.lean) and
  [`Draws.lean`](../Mccfr/State/Spec/Form/Draws.lean): perfect recall puts each infoset on a walk at most once.
- [ ] [`Extensive/Sample.lean`](../Mccfr/Extensive/Sample.lean): `expect_sample`, the sampled flow is the flow on
  average; `abs_sample_le`, every draw stays within the payoff bound.
- [ ] [`Extensive/Train.lean`](../Mccfr/Extensive/Train.lean): MCCFR as a lottery over memories.
- [ ] [`Extensive/Stored.lean`](../Mccfr/Extensive/Stored.lean) and [`Credit.lean`](../Mccfr/Extensive/Credit.lean):
  stored regret, and what each flow adds to it.
- [ ] [`Extensive/Potential.lean`](../Mccfr/Extensive/Potential.lean): Blackwell on every draw.
- [ ] [`Extensive/Expected.lean`](../Mccfr/Extensive/Expected.lean): **`sum_mean_gain_le`, MCCFR's regret
  headline**.

## 12 · MCCFR → Nash

- [ ] [`Trace.lean`](../Mccfr/Trace.lean) and [`Trace/Played.lean`](../Mccfr/Trace/Played.lean): a memory and the
  strategy each epoch played; `sum_range_succ_update` adds one term to any sum over the epochs.
- [ ] [`Extensive/Trace.lean`](../Mccfr/Extensive/Trace.lean): `train` with its history recorded; `mean_trace` and
  `memory_mem_support_train` say recording changes nothing.
- [ ] [`Extensive/Traced.lean`](../Mccfr/Extensive/Traced.lean): every run's weight is what it played.
- [ ] [`Extensive/Noise.lean`](../Mccfr/Extensive/Noise.lean): exact minus stored regret; each epoch adds its error.
- [ ] [`Extensive/Error.lean`](../Mccfr/Extensive/Error.lean): `mean_error_eq_zero` and `abs_error_le`.
- [ ] [`Extensive/Variance.lean`](../Mccfr/Extensive/Variance.lean): **mean square noise grows by `(4 bound)²`
  per epoch**, so `mean_abs_noise_le` grows like `√epochs`.
- [ ] [`Strategy/DotProduct.lean`](../Mccfr/Strategy/DotProduct.lean): through any reach and policy, weights are at
  most their total size.
- [ ] [`Extensive/Budget.lean`](../Mccfr/Extensive/Budget.lean): on every run, Blackwell plus noise bounds regret,
  so the run's average is Nash up to its budget.
- [ ] [`Extensive/Exploit.lean`](../Mccfr/Extensive/Exploit.lean): exploitability, the least Nash `epsilon`.
- [ ] [`Extensive/Converge.lean`](../Mccfr/Extensive/Converge.lean): **`mean_exploit_le`, MCCFR's Nash headline**.

## Done check

This should list only `propext`, `Classical.choice` and `Quot.sound`:

```lean
#print axioms Regret.cumRegret_le
#print axioms Normal.Game.isNash_solve
#print axioms Form.decomposes
#print axioms Extensive.regret_le
#print axioms Extensive.isNash_average
#print axioms Extensive.sum_mean_gain_le
#print axioms Extensive.mean_exploit_le
```
