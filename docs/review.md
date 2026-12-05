# Review guide

Read the files top to bottom; each one uses only what comes before it. Put your cursor at the end of each tactic
line and watch the goal change in the Lean Infoview.

Columns carry meaning. When two lines are aligned, the aligned parts are the same, and the column that moves is the
difference: in `value_splice_sub`, the gap under `(comparator.splice` shows that the deviation is the only change.

Names read their statement left to right: `abs_value_le` is `|value| ≤ _`, `mean_le_of_forall_le` takes a pointwise
bound, `exists_of_mem_support_bind` takes a draw apart and `mem_support_bind_of_mem` builds one.

```mermaid
flowchart TB
  subgraph simplex["Simplex.lean · Simplex/"]
    SUniform[Uniform]
    SNormalize[Normalize]
    SAverage[Average]
    SDot[DotProduct]
    SDensity[Density]
  end
  subgraph regret["Regret/"]
    RPotential[Potential] & RCurrent[Current] & RGain[Gain] --> ROrthogonal[Orthogonal]
    RGain --> RCumRegret[CumRegret] --> RMatched[Matched]
    ROrthogonal & RMatched & RPotential --> RBlackwell["Blackwell · cumRegret_le"]
    RCurrent --> RNormalize[Normalize]
  end
  subgraph normal["Normal/"]
    NView["View · View/"] --> NSeat["Seat · Seat/"] --> NPlay["Play · Play/ · isNash_average"]
    NView --> NGame["Game · Game/ · isNash_solve"]
    NPlay --> NGame
  end
  subgraph lottery["Lottery.lean · Lottery/"]
    LExpect[Expect] --> LPure[Pure] & LMap[Map] --> LBind[Bind] --> LDraw[Draw] & LTotal[Total] --> LSupport[Support]
    LSupport --> LMean[Mean] --> LSquare[Square]
  end
  subgraph types["Root types"]
    Info["Info · Info/Menu"] --> Choice["Choice · Choice/{Suffix, Valid}"]
    Info --> Strategy["Strategy · Strategy/{Reach, Splice, Advantage, Uniform, DotProduct}"]
    Info --> Table --> Memory["Memory · Memory/{Current, Update}"] --> TraceT["Trace · Trace/Played"]
  end
  subgraph form["Form.lean · Form/"]
    FCore["Induction · Recall · Value · Zerosum · Weighted"]
    FCore --> FCfactual[Cfactual]
    subgraph FCfDir["Cfactual/"]
      FMass[Mass] --> FBounded[Bounded]
      FDecompose["Decompose · decomposes"]
    end
    FCore --> FAverage["Average · averages"]
    FCfactual --> FSample[Sample]
    subgraph FSDir["Sample/"]
      FUnbiased["Unbiased · unbiased"]
      FSampled[Sampled] --> FDraws["Draws · draws"]
    end
  end
  subgraph extensive["Extensive.lean · Extensive/"]
    XCore["Myturn · Flow · Gain · Decompose · Cumulative · Bounded"]
    XCore --> XSolve[Solve]
    subgraph XSolveDir["Solve/"]
      XMatched[Matched] --> XBlackwell[Blackwell] --> XRegret["Regret · regret_le"]
    end
    XSolve --> XWeighted[Weighted]
    subgraph XWeightedDir["Weighted/"]
      XAverage[Average] --> XNash["Nash · isNash_average"] --> XExploit[Exploit]
    end
    XCore --> XSample["Sample · expect_sample"] --> XTrain[Train]
    subgraph XTrainDir["Train/"]
      XStored[Stored] --> XCredit[Credit] --> XExpected["Expected · sum_mean_gain_le"]
      XPotential[Potential] --> XExpected
    end
    XTrain --> XTrace[Trace]
    subgraph XTraceDir["Trace/"]
      XTraced[Traced]
      XNoise[Noise] --> XError[Error] --> XVariance[Variance] --> XConverge["Converge · mean_exploit_le"]
      XBudget[Budget] --> XConverge
    end
  end
  FCfactual --> FCfDir
  FSample --> FSDir
  XSolve --> XSolveDir
  XWeighted --> XWeightedDir
  XTrain --> XTrainDir
  XTrace --> XTraceDir
  simplex --> regret & lottery & types
  regret --> normal
  types --> form
  lottery --> FSample
  FCfDir --> XCore
  FSDir --> XSample
  FAverage --> XWeightedDir
  regret --> XSolveDir
  XWeightedDir & XTrainDir --> XTraceDir
```

## 1 · Simplex

- [ ] [`Weights.lean`](../Mccfr/Weights.lean): a value per edge of any sign, `E → ℝ`;
  `diam_range_le_of_forall_abs_le` and `abs_sub_le_diam_range` bridge to `Metric.diam`.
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

- [ ] [`Info.lean`](../Mccfr/Info.lean): each infoset's `menu` and `seat`.
- [ ] [`Info/Menu.lean`](../Mccfr/Info/Menu.lean): the menu as a type, so policies stay legal.
- [ ] [`Choice.lean`](../Mccfr/Choice.lean): an infoset and its edge.
- [ ] [`Strategy.lean`](../Mccfr/Strategy.lean) and [`Table.lean`](../Mccfr/Table.lean): one simplex, or one weights,
  per infoset.
- [ ] [`Form.lean`](../Mccfr/Form.lean): the inductive tree: `ending`, `chance`, `choice`.
- [ ] [`Form/Induction.lean`](../Mccfr/Form/Induction.lean): `seat_induction`, the four
  shapes from one seat's side; every tree theorem below applies it.
- [ ] [`Form/Value.lean`](../Mccfr/Form/Value.lean): a fold, bottom-up.
- [ ] [`Form/Zerosum.lean`](../Mccfr/Form/Zerosum.lean): `value_one`.
- [ ] [`Form/Recall.lean`](../Mccfr/Form/Recall.lean): perfect recall, top-down.
- [ ] [`Strategy/Reach.lean`](../Mccfr/Strategy/Reach.lean): the product of a strategy over choices.
- [ ] [`Strategy/Splice.lean`](../Mccfr/Strategy/Splice.lean): one seat deviates, the other keeps playing.
- [ ] [`Strategy/Uniform.lean`](../Mccfr/Strategy/Uniform.lean): uniform play, so `Strategy` is never empty.

## 7 · Regret decomposition

- [ ] [`Form/Cfactual.lean`](../Mccfr/Form/Cfactual.lean): reach flows down, values up;
  one equation per shape, then `Silent` and `Scales`.
- [ ] [`Strategy/Advantage.lean`](../Mccfr/Strategy/Advantage.lean): additive in the table, so the fold splits.
- [ ] [`Form/Weighted.lean`](../Mccfr/Form/Weighted.lean): sums over children.
- [ ] [`Form/Cfactual/Decompose.lean`](../Mccfr/Form/Cfactual/Decompose.lean): **one lemma per
  shape**; recall enters only at `decomposes_myturn`.
- [ ] [`Choice/Suffix.lean`](../Mccfr/Choice/Suffix.lean): a history extends a past by one
  edge at most.
- [ ] [`Form/Cfactual/Mass.lean`](../Mccfr/Form/Cfactual/Mass.lean): the reference file for a fold;
  **`capped`: perfect recall caps an infoset's reach at one**, the second place recall is used.
- [ ] [`Form/Cfactual/Bounded.lean`](../Mccfr/Form/Cfactual/Bounded.lean): `abs_value_le` and
  `abs_cfactual_le`.
- [ ] [`Extensive.lean`](../Mccfr/Extensive.lean): a tree, each infoset's past, and the recall proof.
- [ ] [`Extensive/Myturn.lean`](../Mccfr/Extensive/Myturn.lean) and [`Flow.lean`](../Mccfr/Extensive/Flow.lean)
- [ ] [`Extensive/Gain.lean`](../Mccfr/Extensive/Gain.lean): a deviation's value gain.
- [ ] [`Extensive/Decompose.lean`](../Mccfr/Extensive/Decompose.lean): `value_splice_sub` at the root.

## 8 · Vanilla CFR

- [ ] [`Memory.lean`](../Mccfr/Memory.lean): `regret` and `weight` at every infoset.
- [ ] [`Memory/Current.lean`](../Mccfr/Memory/Current.lean): `current` and `average`.
- [ ] [`Memory/Update.lean`](../Mccfr/Memory/Update.lean)
- [ ] [`Extensive/Solve.lean`](../Mccfr/Extensive/Solve.lean): one epoch walks the tree, then updates.
- [ ] [`Extensive/Solve/Matched.lean`](../Mccfr/Extensive/Solve/Matched.lean): `matched_current`, every infoset is a
  regret matcher.
- [ ] [`Extensive/Bounded.lean`](../Mccfr/Extensive/Bounded.lean): `diam_range_flow_le`.
- [ ] [`Extensive/Solve/Blackwell.lean`](../Mccfr/Extensive/Solve/Blackwell.lean): Blackwell at one infoset.
- [ ] [`Extensive/Cumulative.lean`](../Mccfr/Extensive/Cumulative.lean): summed gains are cumulative regrets.
- [ ] [`Extensive/Solve/Regret.lean`](../Mccfr/Extensive/Solve/Regret.lean): **`regret_le`, vanilla CFR's regret
  headline**.

## 9 · Average strategy

- [ ] [`Choice/Valid.lean`](../Mccfr/Choice/Valid.lean): histories a seat can have.
- [ ] [`Form/Average.lean`](../Mccfr/Form/Average.lean): **value against an average
  is the average of values**; `averaged_ending` through `averaged_urturn`, then `averages`.
- [ ] [`Extensive/Weighted.lean`](../Mccfr/Extensive/Weighted.lean): a memory whose weight is a run of strategies,
  each weighted by its own reach.
- [ ] [`Extensive/Weighted/Average.lean`](../Mccfr/Extensive/Weighted/Average.lean): `mul_reach_average` and
  `mul_value_average`; `weighted_solve` for vanilla CFR.
- [ ] [`Extensive/Weighted/Nash.lean`](../Mccfr/Extensive/Weighted/Nash.lean): `isNash_average_of_weighted`, then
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

- [ ] [`Form/Sample.lean`](../Mccfr/Form/Sample.lean): external sampling as a fold.
- [ ] [`Form/Sample/Unbiased.lean`](../Mccfr/Form/Sample/Unbiased.lean): **one lemma per
  shape**; `cfactual_mul` carries chance and the other seat.
- [ ] [`Form/Sample/Sampled.lean`](../Mccfr/Form/Sample/Sampled.lean) and
  [`Draws.lean`](../Mccfr/Form/Sample/Draws.lean): perfect recall puts each infoset on a walk at most once.
- [ ] [`Extensive/Sample.lean`](../Mccfr/Extensive/Sample.lean): `expect_sample`, the sampled flow is the flow on
  average; `abs_sample_le`, every draw stays within the payoff bound.
- [ ] [`Extensive/Train.lean`](../Mccfr/Extensive/Train.lean): MCCFR as a lottery over memories.
- [ ] [`Extensive/Train/Stored.lean`](../Mccfr/Extensive/Train/Stored.lean) and
  [`Credit.lean`](../Mccfr/Extensive/Train/Credit.lean): stored regret, and what each flow adds to it.
- [ ] [`Extensive/Train/Potential.lean`](../Mccfr/Extensive/Train/Potential.lean): Blackwell on every draw.
- [ ] [`Extensive/Train/Expected.lean`](../Mccfr/Extensive/Train/Expected.lean): **`sum_mean_gain_le`, MCCFR's regret
  headline**.

## 12 · MCCFR → Nash

- [ ] [`Trace.lean`](../Mccfr/Trace.lean) and [`Trace/Played.lean`](../Mccfr/Trace/Played.lean): a memory and the
  strategy each epoch played; `sum_range_succ_update` adds one term to any sum over the epochs.
- [ ] [`Extensive/Trace.lean`](../Mccfr/Extensive/Trace.lean): `train` with its history recorded; `mean_trace` and
  `memory_mem_support_train` say recording changes nothing.
- [ ] [`Extensive/Trace/Traced.lean`](../Mccfr/Extensive/Trace/Traced.lean): every run's weight is what it played.
- [ ] [`Extensive/Trace/Noise.lean`](../Mccfr/Extensive/Trace/Noise.lean): exact minus stored regret; each epoch adds
  its error.
- [ ] [`Extensive/Trace/Error.lean`](../Mccfr/Extensive/Trace/Error.lean): `mean_error_eq_zero` and `abs_error_le`.
- [ ] [`Extensive/Trace/Variance.lean`](../Mccfr/Extensive/Trace/Variance.lean): **mean square noise grows by `(4
  bound)²` per epoch**, so `mean_abs_noise_le` grows like `√epochs`.
- [ ] [`Strategy/DotProduct.lean`](../Mccfr/Strategy/DotProduct.lean): through any reach and policy, weights are at
  most their total size.
- [ ] [`Extensive/Trace/Budget.lean`](../Mccfr/Extensive/Trace/Budget.lean): on every run, Blackwell plus noise bounds
  regret, so the run's average is Nash up to its budget.
- [ ] [`Extensive/Weighted/Exploit.lean`](../Mccfr/Extensive/Weighted/Exploit.lean): exploitability, the least Nash
  `epsilon`.
- [ ] [`Extensive/Trace/Converge.lean`](../Mccfr/Extensive/Trace/Converge.lean): **`mean_exploit_le`, MCCFR's Nash
  headline**.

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
