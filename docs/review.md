# Review guide

Read the files top to bottom; each one uses only what comes before it. Put your cursor at the end of each tactic
line and watch the goal change in the Lean Infoview.

Columns carry meaning. When two lines are aligned, the aligned parts are the same, and the column that moves is the
difference: in `gain`, the gap under `(comparator.splice` shows that the deviation is the only change.

Names read their statement left to right: `abs_value_le` is `|value| ≤ _`, `mean_le_of_forall_le` takes a pointwise
bound, `exists_of_mem_support_bind` takes a draw apart and `mem_support_bind_of_mem` builds one.

```mermaid
flowchart TB
  subgraph simplex["Simplex"]
    SUniform[Uniform]
    SNormalize[Normalize]
    SAverage[Average]
    SDot[DotProduct]
    SDensity[Density]
  end
  subgraph regret["Regret"]
    RPotential[Potential] & RCurrent[Current] & RGain[Gain] --> ROrthogonal[Orthogonal]
    RGain --> RCumRegret[CumRegret] --> RMatched[Matched]
    ROrthogonal & RMatched & RPotential --> RBlackwell["Blackwell · cumRegret_le"]
    RCurrent --> RNormalize[Normalize]
  end
  subgraph normal["Normal"]
    NGame["Game · Game/{Bounded, Cfactual, Expected, Flip, Nash}"] --> NPlay["Play · Play/ · isNash_average"]
    NPlay --> NSolve["Game/{Nash, Regrets, Solve, Convergence} · isNash_solve"]
  end
  subgraph lottery["Simplicial Monad"]
    LPure[Pure] & LMap[Map] --> LBind[Bind] --> LMean[Mean] --> LTotal[Total] --> LSupport[Support]
    LMean --> LSquare[Square]
  end
  subgraph types["Root types"]
    Info["Info · Info/Menu"] --> Choice["Choice · Choice/{Suffix, Valid}"]
    Info --> Strategy["Strategy · Strategy/{Reach, Splice, Advantage, Uniform, DotProduct}"]
    Info --> Table --> Memory["Memory · Memory/{Current, Update}"] --> TraceT["Trace · Trace/Played"]
  end
  subgraph form["Form"]
    FCore["Induction · Recall · Value · Endings · Zerosum"]
    subgraph FCfDir["Cfactual"]
      FMass[Mass] --> FBounded[Bounded]
      FDecompose["Decompose · decomposes"]
    end
    FCore --> FAverage["Average · averages"]
    subgraph FSDir["Sample"]
      FUnbiased["Unbiased · unbiased"]
      FSampled[Sampled] --> FDraws["Draws · draws"]
    end
  end
  subgraph extensive["Extensive"]
    XCore["Myturn · Flow · Gain · Credit · Decompose · Cumulative · Bounded"]
    subgraph XSolveDir["Solve"]
      XMatched[Matched] --> XBlackwell[Blackwell] --> XRegret["Regret · regret_le"]
    end
    subgraph XWeightedDir["Weighted"]
      XAverage[Average] --> XNash["Nash · isNash_average"] --> XExploit[Exploit]
    end
    XCore --> XSample["Sample · mean_sample"]
    subgraph XTrainDir["Train"]
      XStored[Stored] --> XExpected["Expected · sum_mean_gain_le"]
      XPotential[Potential] --> XExpected
    end
    subgraph XTraceDir["Trace"]
      XTraced[Weighted]
      XError[Error] --> XNoise[Noise] --> XVariance[Variance] --> XConverge["Converge · mean_exploit_le"]
      XBudget[Budget] --> XConverge
    end
  end
  FCore --> FCfDir --> FSDir
  XCore --> XSolveDir --> XWeightedDir
  XSample --> XTrainDir --> XTraceDir
  simplex --> regret & lottery & types
  regret --> normal
  types --> form
  lottery --> FSDir
  FCfDir --> XCore
  FSDir --> XSample
  FAverage --> XWeightedDir
  regret --> XSolveDir
  XWeightedDir & XTrainDir --> XTraceDir
```

## 1 · Simplex

- [ ] [`Weights.lean`](../src/Mccfr/Weights.lean): a value per edge of any sign, `E → ℝ`;
  `diam_range_le_of_forall_abs_le` and `abs_sub_le_diam_range` bridge to `Metric.diam`.
- [ ] [`Simplex.lean`](../src/Mccfr/Simplex.lean): Mathlib's `Convexity.StdSimplex`; the reference file for an alias.
- [ ] [`Simplex/Uniform.lean`](../src/Mccfr/Simplex/Uniform.lean)
- [ ] [`Simplex/Normalize.lean`](../src/Mccfr/Simplex/Normalize.lean): the reference file for a definition and its
  theorems; `0 < weights` is Mathlib's pointwise order.
- [ ] [`Simplex/Average.lean`](../src/Mccfr/Simplex/Average.lean): note `[NeZero epochs]`.
- [ ] [`Simplex/DotProduct.lean`](../src/Mccfr/Simplex/DotProduct.lean): averages respect bounds; reused everywhere.
- [ ] [`Simplex/Density.lean`](../src/Mccfr/Simplex/Density.lean): Mathlib's `weights_apply_le_one`, renamed.

## 2 · Regret matching and Blackwell

- [ ] [`Regret/Potential.lean`](../src/Mccfr/Regret/Potential.lean): **exercises 1 and 2**, solved; the hints remain.
- [ ] [`Regret/Current.lean`](../src/Mccfr/Regret/Current.lean): regret matching in three lines.
- [ ] [`Regret/Gain.lean`](../src/Mccfr/Regret/Gain.lean)
- [ ] [`Regret/Orthogonal.lean`](../src/Mccfr/Regret/Orthogonal.lean): the key fact, `regret⁺ ⬝ᵥ gain = 0`.
- [ ] [`Regret/CumRegret.lean`](../src/Mccfr/Regret/CumRegret.lean): `eq_cumRegret` recognizes any running sum.
- [ ] [`Regret/Matched.lean`](../src/Mccfr/Regret/Matched.lean)
- [ ] [`Regret/Blackwell.lean`](../src/Mccfr/Regret/Blackwell.lean): **`cumRegret_le`**, regret grows like `√epochs`.
- [ ] [`Regret/Normalize.lean`](../src/Mccfr/Regret/Normalize.lean): on nonnegative weights, matching normalizes.

## 3 · Games: the row player's payoffs

A game is the row player's matrix; `flip` is the column player's, so every per-player fact is proved once.

- [ ] [`Normal/Game.lean`](../src/Mccfr/Normal/Game.lean): the row player's payoffs, a `Matrix`.
- [ ] [`Normal/Game/Bounded.lean`](../src/Mccfr/Normal/Game/Bounded.lean)
- [ ] [`Normal/Game/Cfactual.lean`](../src/Mccfr/Normal/Game/Cfactual.lean): `Matrix.mulVec`.
- [ ] [`Normal/Game/Expected.lean`](../src/Mccfr/Normal/Game/Expected.lean)
- [ ] [`Normal/Game/Flip.lean`](../src/Mccfr/Normal/Game/Flip.lean): the negated transpose, so zero-sum is a theorem.
- [ ] [`Normal/Game/Nash.lean`](../src/Mccfr/Normal/Game/Nash.lean): the game's gain plus its `flip`'s gain.

## 4 · Plays: a game and both players' policies

A play's methods speak for the row player; `flip` hands the play to the column player.

- [ ] [`Normal/Play.lean`](../src/Mccfr/Normal/Play.lean): a `Game` plus each player's policy per epoch.
- [ ] [`Normal/Play/Flip.lean`](../src/Mccfr/Normal/Play/Flip.lean): every column-side fact comes from here.
- [ ] [`Normal/Play/CumRegret.lean`](../src/Mccfr/Normal/Play/CumRegret.lean)
- [ ] [`Normal/Play/Value.lean`](../src/Mccfr/Normal/Play/Value.lean): `cumRegret_eq_sum_sub_value`, `value_flip`.
- [ ] [`Normal/Play/Average.lean`](../src/Mccfr/Normal/Play/Average.lean)
- [ ] [`Normal/Play/Matched.lean`](../src/Mccfr/Normal/Play/Matched.lean)
- [ ] [`Normal/Play/Blackwell.lean`](../src/Mccfr/Normal/Play/Blackwell.lean)
- [ ] [`Normal/Play/Folk.lean`](../src/Mccfr/Normal/Play/Folk.lean): the folk theorem, `isNash_average`.

## 5 · Self-play convergence

- [ ] [`Normal/Game/Regrets.lean`](../src/Mccfr/Normal/Game/Regrets.lean): the simultaneous update.
- [ ] [`Normal/Game/Solve.lean`](../src/Mccfr/Normal/Game/Solve.lean): self-play as a `Play`.
- [ ] [`Normal/Game/Convergence.lean`](../src/Mccfr/Normal/Game/Convergence.lean): **`isNash_solve`, the headline**.

## 6 · Infosets and the tree

- [ ] [`HeadsUp.lean`](../src/Mccfr/HeadsUp.lean): exactly two players; every opponent is the other one.
- [ ] [`Info.lean`](../src/Mccfr/Info.lean): each infoset's `menu` and `player`.
- [ ] [`Info/Menu.lean`](../src/Mccfr/Info/Menu.lean): the menu as a type, so policies stay legal.
- [ ] [`Choice.lean`](../src/Mccfr/Choice.lean): an infoset and its edge.
- [ ] [`Strategy.lean`](../src/Mccfr/Strategy.lean) and [`Table.lean`](../src/Mccfr/Table.lean): one simplex, or one weights,
  per infoset.
- [ ] [`Form.lean`](../src/Mccfr/Form.lean): the inductive tree: `ending`, `chance`, `choice`.
- [ ] [`Form/Induction.lean`](../src/Mccfr/Form/Induction.lean): `player_induction`, the four
  shapes from one player's side, and `info_induction`, which also splits out one infoset; every tree theorem
  below applies one.
- [ ] [`Form/Value.lean`](../src/Mccfr/Form/Value.lean): a fold, bottom-up.
- [ ] [`Form/Endings.lean`](../src/Mccfr/Form/Endings.lean): a claim about every ending; `Bounded` and `Zerosum` are
  two.
- [ ] [`Form/Zerosum.lean`](../src/Mccfr/Form/Zerosum.lean): endings sum to zero, so values do: `sum_value_eq_zero`.
- [ ] [`Form/Recall.lean`](../src/Mccfr/Form/Recall.lean): perfect recall, top-down.
- [ ] [`Strategy/Reach.lean`](../src/Mccfr/Strategy/Reach.lean): the product of a strategy over choices.
- [ ] [`Strategy/Splice.lean`](../src/Mccfr/Strategy/Splice.lean): one player deviates, the other keeps playing.
- [ ] [`Strategy/Uniform.lean`](../src/Mccfr/Strategy/Uniform.lean): uniform play, so `Strategy` is never empty.

## 7 · Regret decomposition

- [ ] [`Form/Cfactual.lean`](../src/Mccfr/Form/Cfactual.lean): reach flows down, values up;
  one equation per shape, then `Silent` and `Scales`.
- [ ] [`Strategy/Advantage.lean`](../src/Mccfr/Strategy/Advantage.lean): additive in the table, so the fold splits.
- [ ] [`Form/Cfactual/Decompose.lean`](../src/Mccfr/Form/Cfactual/Decompose.lean): **one lemma per
  shape**; recall enters only at `decomposes_myturn`.
- [ ] [`Choice/Suffix.lean`](../src/Mccfr/Choice/Suffix.lean): a history extends a past by one
  edge at most.
- [ ] [`Form/Cfactual/Mass.lean`](../src/Mccfr/Form/Cfactual/Mass.lean): the reference file for a fold;
  **`capped`: perfect recall caps an infoset's reach at one**, the second place recall is used.
- [ ] [`Form/Cfactual/Bounded.lean`](../src/Mccfr/Form/Cfactual/Bounded.lean): `abs_value_le` and
  `dominated`.
- [ ] [`Extensive.lean`](../src/Mccfr/Extensive.lean): a tree, each infoset's past, and the recall proof.
- [ ] [`Extensive/Myturn.lean`](../src/Mccfr/Extensive/Myturn.lean) and [`Flow.lean`](../src/Mccfr/Extensive/Flow.lean)
- [ ] [`Extensive/Gain.lean`](../src/Mccfr/Extensive/Gain.lean): a deviation's value gain.
- [ ] [`Extensive/Blackwell.lean`](../src/Mccfr/Extensive/Blackwell.lean): Blackwell's bound on a player's regret,
  summed over its infosets; every regret headline ends here.
- [ ] [`Extensive/Credit.lean`](../src/Mccfr/Extensive/Credit.lean): a table's credit for a deviation, a linear map.
- [ ] [`Extensive/Decompose.lean`](../src/Mccfr/Extensive/Decompose.lean): `credit_flow`, the decomposition at the root.

## 8 · Vanilla CFR

- [ ] [`Memory.lean`](../src/Mccfr/Memory.lean): `regret` and `weight` at every infoset.
- [ ] [`Memory/Current.lean`](../src/Mccfr/Memory/Current.lean): `current` and `average`.
- [ ] [`Memory/Update.lean`](../src/Mccfr/Memory/Update.lean)
- [ ] [`Extensive/Solve.lean`](../src/Mccfr/Extensive/Solve.lean): one epoch walks the tree, then updates.
- [ ] [`Extensive/Solve/Matched.lean`](../src/Mccfr/Extensive/Solve/Matched.lean): `matched_current`, every infoset is a
  regret matcher.
- [ ] [`Extensive/Bounded.lean`](../src/Mccfr/Extensive/Bounded.lean): `diam_range_flow_le`.
- [ ] [`Extensive/Solve/Blackwell.lean`](../src/Mccfr/Extensive/Solve/Blackwell.lean): Blackwell at one infoset.
- [ ] [`Extensive/Cumulative.lean`](../src/Mccfr/Extensive/Cumulative.lean): summed gains are cumulative regrets.
- [ ] [`Extensive/Solve/Regret.lean`](../src/Mccfr/Extensive/Solve/Regret.lean): **`regret_le`, vanilla CFR's regret
  headline**.

## 9 · Average strategy

- [ ] [`Choice/Valid.lean`](../src/Mccfr/Choice/Valid.lean): histories a player can have.
- [ ] [`Form/Average.lean`](../src/Mccfr/Form/Average.lean): **value against an average
  is the average of values**; `averages_ending` through `averages_urturn`, then `averages`.
- [ ] [`Extensive/Weighted.lean`](../src/Mccfr/Extensive/Weighted.lean): a memory whose weight is a run of strategies,
  each weighted by its own reach.
- [ ] [`Extensive/Weighted/Average.lean`](../src/Mccfr/Extensive/Weighted/Average.lean): `mul_reach_average` and
  `mul_value_average`; `weighted_solve` for vanilla CFR.
- [ ] [`Extensive/Weighted/Nash.lean`](../src/Mccfr/Extensive/Weighted/Nash.lean): `isNash_average_of_weighted`, then
  **`isNash_average`, vanilla CFR's Nash headline**.

## 10 · Simplices as random variables

The same `Simplex`, over outcomes instead of edges: a monad. One `mean` takes any measure into any real vector
space, so the expected flow and an expected bound are the same operation.

- [ ] [`Simplex/Pure.lean`](../src/Mccfr/Simplex/Pure.lean), [`Map.lean`](../src/Mccfr/Simplex/Map.lean),
  [`Bind.lean`](../src/Mccfr/Simplex/Bind.lean): the monad.
- [ ] [`Simplex/Mean.lean`](../src/Mccfr/Simplex/Mean.lean): `mean` and its law for each operation; linear like
  Mathlib's integral.
- [ ] [`Simplex/Total.lean`](../src/Mccfr/Simplex/Total.lean): independent draws, summed; means add.
- [ ] [`Simplex/Support.lean`](../src/Mccfr/Simplex/Support.lean): what a draw can be; `exists_of_mem_support_*` take a
  draw apart, `mem_support_*` build one; `mean_mono` needs only the support.
- [ ] [`Simplex/Square.lean`](../src/Mccfr/Simplex/Square.lean): a centered measure is orthogonal to any shift;
  `mean_abs_le_sqrt_mean_sq`.

## 11 · Sampling

- [ ] [`Form/Sample.lean`](../src/Mccfr/Form/Sample.lean): external sampling as a fold.
- [ ] [`Form/Sample/Unbiased.lean`](../src/Mccfr/Form/Sample/Unbiased.lean): **one lemma per
  shape**; `scales` carries chance and the other player.
- [ ] [`Form/Sample/Sampled.lean`](../src/Mccfr/Form/Sample/Sampled.lean) and
  [`Draws.lean`](../src/Mccfr/Form/Sample/Draws.lean): perfect recall puts each infoset on a walk at most once.
- [ ] [`Extensive/Sample.lean`](../src/Mccfr/Extensive/Sample.lean): `mean_sample`, the sampled flow is the flow on
  average; `abs_sample_le`, every draw stays within the payoff bound.
- [ ] [`Extensive/Train.lean`](../src/Mccfr/Extensive/Train.lean): MCCFR as a distribution over memories.
- [ ] [`Extensive/Train/Stored.lean`](../src/Mccfr/Extensive/Train/Stored.lean): stored regret; each update adds the
  flow's credit.
- [ ] [`Extensive/Train/Potential.lean`](../src/Mccfr/Extensive/Train/Potential.lean): Blackwell on every draw.
- [ ] [`Extensive/Train/Expected.lean`](../src/Mccfr/Extensive/Train/Expected.lean): **`sum_mean_gain_le`, MCCFR's regret
  headline**.

## 12 · MCCFR → Nash

- [ ] [`Trace.lean`](../src/Mccfr/Trace.lean) and [`Trace/Played.lean`](../src/Mccfr/Trace/Played.lean): a memory and the
  strategy each epoch played; `sum_range_succ_update` adds one term to any sum over the epochs.
- [ ] [`Extensive/Trace.lean`](../src/Mccfr/Extensive/Trace.lean): `train` with its history recorded; `mean_trace` and
  `memory_mem_support_train` say recording changes nothing.
- [ ] [`Extensive/Trace/Weighted.lean`](../src/Mccfr/Extensive/Trace/Weighted.lean): every run's weight is what it played.
- [ ] [`Extensive/Trace/Error.lean`](../src/Mccfr/Extensive/Trace/Error.lean): `error`, what a sampled flow misses; `mean_error_eq_zero`, `abs_error_le`.
- [ ] [`Extensive/Trace/Noise.lean`](../src/Mccfr/Extensive/Trace/Noise.lean): exact minus stored regret; each epoch adds
  its error.
- [ ] [`Extensive/Trace/Variance.lean`](../src/Mccfr/Extensive/Trace/Variance.lean): **mean square noise grows by `(4
  bound)²` per epoch**, so `mean_abs_noise_le` grows like `√epochs`.
- [ ] [`Strategy/DotProduct.lean`](../src/Mccfr/Strategy/DotProduct.lean): through any reach and policy, weights are at
  most their total size.
- [ ] [`Extensive/Trace/Budget.lean`](../src/Mccfr/Extensive/Trace/Budget.lean): on every run, Blackwell plus noise bounds
  regret, so the run's average is Nash up to its budget.
- [ ] [`Extensive/Weighted/Exploit.lean`](../src/Mccfr/Extensive/Weighted/Exploit.lean): exploitability, the least Nash
  `epsilon`.
- [ ] [`Extensive/Trace/Rate.lean`](../src/Mccfr/Extensive/Trace/Rate.lean): what a run's budget averages to.
- [ ] [`Extensive/Trace/Converge.lean`](../src/Mccfr/Extensive/Trace/Converge.lean): **`mean_exploit_le`, MCCFR's Nash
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
