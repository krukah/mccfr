# Review guide

To audit what is proved without reading a proof, read `Statement.lean` (chapter 18): the two main headlines,
vanilla CFR's Nash bound and MCCFR's bound in expectation, each restated with its full type and proved by the
theorem it restates, so the page cannot drift from the library. Each of the twenty-one other headlines is restated
the same way in the `Statement.lean` of its domain, read at the end of its chapter: Regret, Game, Trace,
OutcomeSampling, Normal, CfrPlus, CfrLinear, CfrPruning, CfrVanilla, and in chapter 15 Horizon, LocalResponse,
ImportanceSampling, Nesting and Subgame. The definitions they name are the chapters' files below.

Read the files top to bottom; each one uses only what comes before it, but for the three coarse theorems marked as
waiting for chapter 14. Put your cursor at the end of each tactic
line and watch the goal change in the Lean Infoview.

Columns carry meaning. When two lines are aligned, the aligned parts are the same, and the column that moves is the
difference: in `deviationGain`, the gap under `(comparator.splice` shows that the deviation is the only change.

Names read their statement left to right: `abs_value_le` is `|value| ≤ _`, `mean_le_of_forall_le` takes a pointwise
bound, `exists_of_mem_support_bind` takes a draw apart and `mem_support_bind_of_mem` builds one.

```mermaid
flowchart TB
  subgraph simplex["Simplex"]
    SUniform[Uniform]
    SNormalize[Normalize]
    SDot[DotProduct]
    SDensity[Density]
    SWeights[Weights]
  end
  subgraph regret["Regret"]
    RGain[InstantaneousRegret] --> RCurrent[Matching]
    RGain --> RCumRegret[CumulativeRegret] --> RMatched[Matched]
    RCurrent & RMatched & RPotential[Potential] --> RBlackwell["Blackwell · potential_le · cumulativeRegret_le · Statement"]
    RCumRegret --> RFloored[FlooredRegret] --> RMatchedPlus[MatchedPlus] --> RPlus["Plus · cumulativeRegret_le_of_matchedPlus"]
    RBlackwell --> RPlus
    RBlackwell --> RLinear["Linear · cumulativeRegret_smul_le"]
  end
  subgraph normal["Normal"]
    NReward["Reward · Reward/{Bounded, Expected, Flip, Nash}"] --> NGame["Turn · Turn/Info · Reward/Game"] --> NSolve["Reward/{SelfPlay, Average, Convergence} · isNash_selfPlay · Statement"]
    NGame --> NAgree["Reward/Agree · isNash_extensive_iff"]
    NAgree --> NSolve
  end
  subgraph lottery["Monadics"]
    LPure[Pure] & LMap[Map] --> LBind[Bind] --> LMean[Mean] --> LTotal[Total] --> LSupport[Support]
    LMean --> LSquare[Square]
    LSupport --> LOutcome["Outcome · Outcome/Law"] --> LProb["Prob · Prob/Hoeffding"]
    LMap --> LEmpirical[Empirical]
  end
  subgraph types["Root types"]
    Info["Info · Info/{Menu, Each}"] --> Choice["Choice · Choice/{Suffix, Below}"] --> History["History · History/Valid"] --> InfosetPast
    HeadsUp
    Info --> Strategy["Strategy · Strategy/{Reach, Splice, Advantage, Uniform, DotProduct, Graft, Prunes}"]
    Info --> Table --> Memory["Memory · Memory/{Strategies, Update, Weigh, Contained, AgreesOutside}"] --> TraceT["Trace · Trace/Played"]
    Table --> Draw["Draw · Draw/Single"]
    Table --> Sampler
  end
  subgraph game["Game"]
    FCore["Induction · Recall · Value · Leaves · Zerosum · Paid"]
    FCore --> FSampled[Confined]
    subgraph FCfDir["Counterfactual"]
      FMass[Mass] --> FBounded[Bounded]
      FDecompose["Decompose · decomposes · Game/Statement"]
      FSkips["Unchanged · counterfactualUnchanged"]
    end
    FCore --> FAverage["Average · averages"]
    FCore --> FPruned["ValueUnchanged · valueUnchanged"] --> FSkips
    subgraph FWDir["Walk"]
      FWUnbiased["Unbiased · unbiased"]
      FSampled --> FWDraws["DrawsConfined · drawsConfined"]
    end
    subgraph FSDir["ExternalSampling"]
      FUnbiased["Unbiased · externalSampling_unbiased"]
      FWDraws --> FDraws["DrawsConfined · externalSampling_drawsConfined"]
    end
    subgraph FODir["OutcomeSampling"]
      FOUnbiased["Unbiased · outcomeSampling_unbiased"]
      FOSampled[Confined] --> FODraws["DrawsConfined · outcomeSampling_drawsConfined"]
    end
  end
  subgraph example["Example"]
    ERps["RockPaperScissors · isNash_iff"] --> ERpsWeighted["RockPaperScissors/Weighted · isNash_iff"]
    subgraph EKuhnDir["Kuhn"]
      EKSpot[Spot] --> EKBranch[Branch] --> EKGame[Game] --> EKRecall[Recall] --> EKChance[Betting]
      EKChance --> EKNash["Nash · value_nash"]
      EKChance --> EKExploit["Exploit · exploit_pos"]
      EKRecall --> EKBlackwell[Blackwell]
    end
    subgraph ELeducDir["Leduc"]
      ELSpot[Spot] --> ELBranch[Branch] --> ELGame[Game] --> ELRecall[Recall] --> ELBlackwell[Blackwell]
      ELStrength[Strength] & ELDeal[Deal] --> ELGame
    end
  end
  subgraph audit["Statement"]
    AStatement["Statement · cfr_vanilla_nash · mccfr_external_exploit_in_expectation"]
  end
  subgraph extensive["Extensive"]
    XCore["InfosetsOf · CounterfactualTable · DeviationGain · Credit"]
    XCore --> XAllowance["Blackwell · Blackwell/Allowance"]
    XCore --> XIsNash["Nash · Exploit"] --> XCoarse[Coarse]
    subgraph XSolveDir["CfrVanilla"]
      XRegret["Regret · sum_deviationGain_played_le · isCoarse_empirical · Statement"]
    end
    XScaled[AccumulatesWeighted]
    subgraph XWeightedDir["Accumulates"]
      XNash["Nash · isNash_averageStrategy · isNash_averageStrategy_of_isCoarse"]
    end
    subgraph XPlusDir["CfrPlus"]
      XPlusNash["Nash · isNash_averageStrategy_cfrPlus · Statement"]
    end
    subgraph XLinearDir["CfrLinear"]
      XLinearNash["Nash · isNash_averageStrategy_cfrLinear · Statement"]
    end
    subgraph XPruneDir["CfrPruning"]
      XPruneRegret["Regret · posPart_regret_cfrPruning · Statement"]
    end
    XCore --> XSamples["Estimates"] --> XSample["ExternalSampling · estimates_externalSampling"]
    XSamples --> XOutcome["OutcomeSampling · estimates_outcomeSampling"]
    subgraph XTrainDir["Mccfr"]
      XStored["Stored · sum_mean_deviationGain_le"]
    end
    subgraph XTraceDir["Trace"]
      XError[Error] & XDeviation[AzumaDeviation] --> XNoise[Noise] --> XBudget[Budget]
      XBudget --> XRate[Rate] --> XConverge["Converge · mean_exploit_le · prob_le_exploit_le · Converge/Coarse · isCoarse_trace"]
      XBudget --> XConfidence[Confidence] --> XAzuma["Azuma · prob_lt_exploit_le · Statement"]
    end
    XOutcome & XConverge & XAzuma --> XOutcomeConverge["OutcomeSampling/Converge · mean_exploit_outcomeSampling_le · OutcomeSampling/Statement"]
  end
  subgraph solving["Solving during play"]
    PLimited["Trunk · Depth · Trunk/Limited"] --> PHorizon["Horizon · mean_exploit_limited_le · value_limited_of_pure · isNash_limited · Statement"]
    PRespond["Unordered · Respond · LocalGain"] --> PLocal["LocalResponse · sum_localResponse_le_exploit · Statement"]
    PRatio["Ratio · Favor · Game/ImportanceSampling"] --> PImportance["ImportanceSampling · mean_exploit_importanceSampling_le · Statement"]
    PNest["Nest · Sprout"] --> PNesting["Nesting · exists_original · exploit_original_le · Statement"]
    PTrunk["Trunk/Value · Deal"] --> PSubgame["Subgame · value_resolve · isNash_dealt · Statement"]
  end
  XTraceDir --> solving --> example
  FCore --> FCfDir --> FWDir --> FSDir --> FODir
  FODir --> XOutcome
  XCore --> XSolveDir --> XWeightedDir
  XSample --> XTrainDir --> XTraceDir
  simplex --> regret & lottery & types
  types --> game
  lottery --> FWDir
  FCfDir --> XCore
  FSDir --> XSample
  FAverage --> XScaled
  regret --> XSolveDir
  XWeightedDir & XTrainDir --> XTraceDir
  XWeightedDir --> normal
  XCoarse --> XRegret & XConverge
  XAllowance --> XTraceDir
  XScaled --> XWeightedDir --> XPlusDir & XLinearDir
  regret --> XPlusDir & XLinearDir
  XSolveDir --> XPruneDir
  FSkips --> XPruneDir
  normal & XWeightedDir --> example
  example --> compute
  XWeightedDir & XTraceDir --> audit
```

## 1 · Simplex

- [ ] [`Weights.lean`](../src/Mccfr/Weights.lean): a value per edge of any sign, `E → ℝ`;
      `diam_range_le_of_forall_abs_le` and `abs_sub_le_diam_range` bridge to `Metric.diam`.
- [ ] [`Simplex.lean`](../src/Mccfr/Simplex.lean): Mathlib's `Convexity.StdSimplex`; the reference file for an alias.
- [ ] [`Simplex/Uniform.lean`](../src/Mccfr/Simplex/Uniform.lean)
- [ ] [`Simplex/Normalize.lean`](../src/Mccfr/Simplex/Normalize.lean): the reference file for a definition and its
      theorems; `0 < weights` is Mathlib's pointwise order.
- [ ] [`Simplex/DotProduct.lean`](../src/Mccfr/Simplex/DotProduct.lean): averages respect bounds; reused everywhere.
- [ ] [`Simplex/Density.lean`](../src/Mccfr/Simplex/Density.lean): Mathlib's `weights_apply_le_one`, renamed.

## 2 · Regret matching and Blackwell

- [ ] [`Regret/Potential.lean`](../src/Mccfr/Regret/Potential.lean): **exercises 1 and 2**, solved; the hints remain.
- [ ] [`Regret/InstantaneousRegret.lean`](../src/Mccfr/Regret/InstantaneousRegret.lean)
- [ ] [`Regret/Matching.lean`](../src/Mccfr/Regret/Matching.lean): regret matching in three lines; the key fact
  `regret⁺ ⬝ᵥ instantaneousRegret = 0`; on nonnegative weights it only normalizes.
- [ ] [`Regret/CumulativeRegret.lean`](../src/Mccfr/Regret/CumulativeRegret.lean): `eq_cumulativeRegret` recognizes any running sum.
- [ ] [`Regret/Matched.lean`](../src/Mccfr/Regret/Matched.lean)
- [ ] [`Regret/Blackwell.lean`](../src/Mccfr/Regret/Blackwell.lean): `potential_le`, one potential bound for regret
      matching, matching+ and the linear weights; **`cumulativeRegret_le`**, regret grows like `√epochs`.
- [ ] [`Regret/Statement.lean`](../src/Mccfr/Regret/Statement.lean): headline **`Regret.regret_matching_cumulativeRegret_le`**, `cumulativeRegret_le` restated.

## 3 · Infosets and the tree

- [ ] [`HeadsUp.lean`](../src/Mccfr/HeadsUp.lean): exactly two players; every opponent is the other one.
- [ ] [`Info.lean`](../src/Mccfr/Info.lean): each infoset's `menu` and `player`; it carries its edges' and players'
      finiteness and its infosets' and players' decidable equality, so `[Info I E P]` is the one binder a game needs.
- [ ] [`Info/Menu.lean`](../src/Mccfr/Info/Menu.lean) and [`Info/Each.lean`](../src/Mccfr/Info/Each.lean): the menu as a
      type, so policies stay legal, and one value over it at every infoset.
- [ ] [`Choice.lean`](../src/Mccfr/Choice.lean): an infoset and its edge.
- [ ] [`History.lean`](../src/Mccfr/History.lean) and [`InfosetPast.lean`](../src/Mccfr/InfosetPast.lean): one player's choices, most
      recent first, and the history each infoset remembers.
- [ ] [`Strategy.lean`](../src/Mccfr/Strategy.lean) and [`Table.lean`](../src/Mccfr/Table.lean): one simplex, or one weights,
      per infoset.
- [ ] [`Game.lean`](../src/Mccfr/Game.lean): the inductive tree: `leaf`, `roll`, `move`.
- [ ] [`Game/Induction.lean`](../src/Mccfr/Game/Induction.lean): `player_induction`, the four
      shapes from one player's side, and `info_induction`, which also splits out one infoset; every tree theorem
      below applies one.
- [ ] [`Game/Value.lean`](../src/Mccfr/Game/Value.lean): a fold, bottom-up.
- [ ] [`Game/Paid.lean`](../src/Mccfr/Game/Paid.lean): a reward between two sides; the matrix tree's and Kuhn's.
- [ ] [`Game/Leaves.lean`](../src/Mccfr/Game/Leaves.lean): a claim about every leaf; `Bounded` and `Zerosum` are
      two.
- [ ] [`Game/Zerosum.lean`](../src/Mccfr/Game/Zerosum.lean): leaves sum to zero, so values do: `sum_value_eq_zero`.
- [ ] [`Game/Recall.lean`](../src/Mccfr/Game/Recall.lean): perfect recall, top-down.
- [ ] [`Strategy/Reach.lean`](../src/Mccfr/Strategy/Reach.lean): the product of a strategy over choices.
- [ ] [`Strategy/Splice.lean`](../src/Mccfr/Strategy/Splice.lean): one player deviates, the other keeps playing.
- [ ] [`Strategy/Uniform.lean`](../src/Mccfr/Strategy/Uniform.lean): uniform play, so `Strategy` is never empty.

## 4 · Regret decomposition

- [ ] [`Game/Gather.lean`](../src/Mccfr/Game/Gather.lean): the reference file for a fold. `gather` sums a payload
      over a player's nodes, weighted by the others' reach; one equation per shape, then `unreached`: nothing is
      gathered at an infoset whose past does not extend what its player has seen.
- [ ] [`Game/Counterfactual.lean`](../src/Mccfr/Game/Counterfactual.lean): reach flows down, values up:
      `gather` of each edge's value; then `Silent` and `Scales`.
- [ ] [`Strategy/Advantage.lean`](../src/Mccfr/Strategy/Advantage.lean): additive in the table, so the fold splits.
- [ ] [`Game/Counterfactual/Decompose.lean`](../src/Mccfr/Game/Counterfactual/Decompose.lean): **one case per
      shape**; recall enters only at the player's own choice.
- [ ] [`Game/Statement.lean`](../src/Mccfr/Game/Statement.lean): headline **`Game.regret_decomposition`**, `decomposes` restated.
- [ ] [`Choice/Suffix.lean`](../src/Mccfr/Choice/Suffix.lean): a history extends a past by one
      edge at most.
- [ ] [`Game/Counterfactual/Mass.lean`](../src/Mccfr/Game/Counterfactual/Mass.lean): `gather` of the reach itself;
      **`capped`: perfect recall caps an infoset's reach at one**, the second place recall is used.
- [ ] [`Game/Counterfactual/Bounded.lean`](../src/Mccfr/Game/Counterfactual/Bounded.lean): `abs_value_le` and
      `dominated`.
- [ ] [`Extensive.lean`](../src/Mccfr/Extensive.lean): a tree, each infoset's past, and the recall proof.
- [ ] [`Extensive/InfosetsOf.lean`](../src/Mccfr/Extensive/InfosetsOf.lean) and [`Extensive/CounterfactualTable.lean`](../src/Mccfr/Extensive/CounterfactualTable.lean):
      the counterfactual table, and `diam_range_counterfactualTable_le`.
- [ ] [`Extensive/DeviationGain.lean`](../src/Mccfr/Extensive/DeviationGain.lean): a deviation's value gain.
- [ ] [`Extensive/Blackwell.lean`](../src/Mccfr/Extensive/Blackwell.lean): Blackwell's bound on a player's regret,
      summed over its infosets; every regret headline ends here.
- [ ] [`Extensive/Blackwell/Summed.lean`](../src/Mccfr/Extensive/Blackwell/Summed.lean): `summedBlackwell`,
      the players' Blackwell bounds summed: CFR's, CFR+'s and Linear CFR's `ε` is it over the epochs or weights.
- [ ] [`Strategy/DotProduct.lean`](../src/Mccfr/Strategy/DotProduct.lean): through any reach and policy, weights are at
      most their total size.
- [ ] [`Extensive/Credit.lean`](../src/Mccfr/Extensive/Credit.lean): a table's credit for a deviation, a linear map;
      `credit_counterfactualTable`, the decomposition at the root. Summed gains are cumulative regrets:
      `sum_mul_deviationGain_le_of_forall_cumulativeRegret_le` lifts any bound at one decision to the tree, for every variant, and
      `sum_mul_deviationGain_le_mul_blackwell` is its last step under Blackwell.

## 5 · Vanilla CFR

- [ ] [`Memory.lean`](../src/Mccfr/Memory.lean): `regret` and `weight` at every infoset.
- [ ] [`Memory/Strategies.lean`](../src/Mccfr/Memory/Strategies.lean): `currentStrategy` and `averageStrategy`.
- [ ] [`Memory/Update.lean`](../src/Mccfr/Memory/Update.lean)
- [ ] [`Extensive/CfrVanilla.lean`](../src/Mccfr/Extensive/CfrVanilla.lean): one epoch walks the tree, then updates.
- [ ] [`Extensive/CfrVanilla/Regret.lean`](../src/Mccfr/Extensive/CfrVanilla/Regret.lean): **`sum_deviationGain_played_le`, vanilla CFR's regret
      headline**; `isCoarse_empirical`, its reading for any number of players, waits for chapter 14.

## 6 · Average strategy

- [ ] [`History/Valid.lean`](../src/Mccfr/History/Valid.lean): histories a player can have.
- [ ] [`Game/Average.lean`](../src/Mccfr/Game/Average.lean): **value against an average
      is the average of values**; one case per shape, then `averages`.
- [ ] [`Extensive/AccumulatesWeighted.lean`](../src/Mccfr/Extensive/AccumulatesWeighted.lean): a memory whose weight is a run of strategies,
      each weighted by its epoch's weight and its own reach; `AccumulatesWeighted.mul_reach_averageStrategy` and `AccumulatesWeighted.mul_value_averageStrategy`
      under any non-negative weights, and the linear weights' totals, shared by CFR+ and Linear CFR.
- [ ] [`Extensive/Accumulates.lean`](../src/Mccfr/Extensive/Accumulates.lean): `AccumulatesWeighted` with every epoch weighted one.
- [ ] [`Extensive/Nash.lean`](../src/Mccfr/Extensive/Nash.lean): `IsNash`, no deviation per player gains more than
      `epsilon` in total.
- [ ] [`Extensive/Accumulates/Nash.lean`](../src/Mccfr/Extensive/Accumulates/Nash.lean): the whole chain, from
      `accumulates_cfrVanilla` through `isNash_averageStrategy_of_accumulatesWeighted` and its uniform case `isNash_averageStrategy_of_accumulates` to
      **`isNash_averageStrategy`, vanilla CFR's Nash headline**; `isNash_averageStrategy_of_isCoarse` waits for chapter 14.

## 7 · Simplices as random variables

The same `Simplex`, over outcomes instead of edges: a monad. One `mean` takes any measure into any real vector
space, so the expected counterfactual table and an expected bound are the same operation.

- [ ] [`Simplex/Pure.lean`](../src/Mccfr/Simplex/Pure.lean), [`Map.lean`](../src/Mccfr/Simplex/Map.lean),
      [`Bind.lean`](../src/Mccfr/Simplex/Bind.lean): the monad;
      [`Monad.lean`](../src/Mccfr/Simplex/Monad.lean): Lean's `Monad` and `LawfulMonad` on it, so MCCFR's epochs read as
      `do` blocks. `>>=` keeps one universe, so draws of an edge into a deeper walk stay `bind`.
- [ ] [`Simplex/Mean.lean`](../src/Mccfr/Simplex/Mean.lean): `mean` and its law for each operation; linear like
      Mathlib's integral.
- [ ] [`Simplex/Total.lean`](../src/Mccfr/Simplex/Total.lean): independent draws, summed; means add.
- [ ] [`Simplex/Support.lean`](../src/Mccfr/Simplex/Support.lean): what a draw can be; `exists_of_mem_support_*` take a
      draw apart, `mem_support_*` build one; `mean_mono` needs only the support.
- [ ] [`Simplex/Square.lean`](../src/Mccfr/Simplex/Square.lean): a centered measure is orthogonal to any shift;
      `mean_abs_le_sqrt_mean_sq`.
- [ ] [`Simplex/Prob.lean`](../src/Mccfr/Simplex/Prob.lean): `prob`, the mean of an event's indicator;
      `mul_prob_le_mean` is Markov's inequality.
- [ ] [`Simplex/Outcome.lean`](../src/Mccfr/Simplex/Outcome.lean): a lottery's draws as a sample space, finite,
      every set an event.
- [ ] [`Simplex/Outcome/Law.lean`](../src/Mccfr/Simplex/Outcome/Law.lean): `law`, the lottery as Mathlib's `PMF` on its
      draws; `integral_law` and `measureReal_law` say its integral is `mean` and its measure is `prob`.
- [ ] [`Simplex/Prob/Hoeffding.lean`](../src/Mccfr/Simplex/Prob/Hoeffding.lean): `mean_exp_le`, Hoeffding's lemma,
      Mathlib's on the lottery's `law`.

## 8 · Sampling

- [ ] [`Draw.lean`](../src/Mccfr/Draw.lean) and [`Draw/Single.lean`](../src/Mccfr/Draw/Single.lean): what one sampled walk
      yields, and how an explored edge records its child's draw; linear.
- [ ] [`Game/Walk.lean`](../src/Mccfr/Game/Walk.lean): every sampled walk as one fold, `walk branch strategy player`:
      chance by odds, the others by `strategy`, and `branch` combines the walks below the player's own nodes.
- [ ] [`Game/Walk/Unbiased.lean`](../src/Mccfr/Game/Walk/Unbiased.lean): **one lemma per shape**; any `branch` that
      `lifts` each child's mean makes the walk unbiased, proved once for every sampler.
- [ ] [`Game/Confined.lean`](../src/Mccfr/Game/Confined.lean): `Confined`, what one draw satisfies below a
      history.
- [ ] [`Game/Walk/DrawsConfined.lean`](../src/Mccfr/Game/Walk/DrawsConfined.lean): **one lemma per shape**; a `branch` that `grows` the
      `scale` and `keeps` draws `Confined` keeps every draw within the reward bound times the scale; perfect recall
      puts each infoset on a walk at most once.
- [ ] [`Game/ExternalSampling.lean`](../src/Mccfr/Game/ExternalSampling.lean): external sampling, the walk that explores every edge of the
      player's own.
- [ ] [`Game/ExternalSampling/Unbiased.lean`](../src/Mccfr/Game/ExternalSampling/Unbiased.lean) and
      [`DrawsConfined.lean`](../src/Mccfr/Game/ExternalSampling/DrawsConfined.lean): `externalSampling_unbiased` and `externalSampling_drawsConfined`,
      the walk's two facts at scale one.
- [ ] [`Sampler.lean`](../src/Mccfr/Sampler.lean): how an epoch estimates the counterfactual table, a distribution over tables for
      each strategy.
- [ ] [`Extensive/Estimates.lean`](../src/Mccfr/Extensive/Estimates.lean): `Estimates`, the two facts the rest uses of a
      sampler: its mean is the counterfactual table, and every draw stays within a bound. `estimates_total`
      combines one unbiased, bounded walk per player.
- [ ] [`Extensive/ExternalSampling.lean`](../src/Mccfr/Extensive/ExternalSampling.lean): `estimates_externalSampling`, external sampling is such a
      sampler, within the reward bound.
- [ ] [`Memory/Contained.lean`](../src/Mccfr/Memory/Contained.lean): Blackwell's potential bound, as a claim about a
      memory.
- [ ] [`Extensive/Mccfr.lean`](../src/Mccfr/Extensive/Mccfr.lean): MCCFR as a distribution over memories: `mccfr` under
      any sampler, and `mccfrExternal`, `mccfr` under external sampling; `contained_mccfr`, Blackwell on every draw.
- [ ] [`Extensive/Mccfr/Stored.lean`](../src/Mccfr/Extensive/Mccfr/Stored.lean): stored regret; each update adds the
      table's credit; **`sum_mean_deviationGain_le`, MCCFR's regret headline**, `sum_mean_deviationGain_le_of_estimates` at external
      sampling.

## 9 · MCCFR → Nash

- [ ] [`Trace.lean`](../src/Mccfr/Trace.lean) and [`Trace/Played.lean`](../src/Mccfr/Trace/Played.lean): a memory and the
      strategy each epoch played; `sum_range_succ_update` adds one term to any sum over the epochs.
- [ ] [`Extensive/Trace.lean`](../src/Mccfr/Extensive/Trace.lean): `mccfr` with its history recorded; `mean_trace`,
      `prob_trace` and `memory_mem_support_mccfr` say recording changes nothing; `weighted_trace`, every run's
      weight is what it played.
- [ ] [`Extensive/Trace/Error.lean`](../src/Mccfr/Extensive/Trace/Error.lean): `error`, what a sampled table misses; `mean_error_eq_zero`, `abs_error_le`.
- [ ] [`Extensive/Trace/AzumaDeviation.lean`](../src/Mccfr/Extensive/Trace/AzumaDeviation.lean): each edge's Azuma–Hoeffding
      deviation at `risk`; at it, the tails of every edge and both signs add up to `risk`.
- [ ] [`Extensive/Trace/Noise.lean`](../src/Mccfr/Extensive/Trace/Noise.lean): exact minus stored regret; each epoch adds
      its error. **Mean square noise grows by `(4 bound)²` per epoch**, so `mean_abs_noise_le` grows like `√epochs`;
      `mean_exp_noise_le`, the exponential supermartingale, the same step with `exp` for the square.
- [ ] [`Extensive/Trace/Tail.lean`](../src/Mccfr/Extensive/Trace/Tail.lean): read on the runs' `law`, the
      supermartingale says each edge's noise is sub-Gaussian (`hasSubgaussianMGF_noise`); Mathlib's Chernoff bound,
      both signs, over every edge, gives `prob_lt_abs_noise_le`.
- [ ] [`Extensive/Trace/Budget.lean`](../src/Mccfr/Extensive/Trace/Budget.lean): on every run, Blackwell plus noise bounds
      regret, so the run's average is Nash up to its budget.
- [ ] [`Extensive/Exploit.lean`](../src/Mccfr/Extensive/Exploit.lean): exploitability, the least Nash
      `epsilon`; `isNash_exploit` shows a bounded game makes it a true supremum, so the headline bounds a real
      `epsilon`.
- [ ] [`Extensive/Blackwell/Allowance.lean`](../src/Mccfr/Extensive/Blackwell/Allowance.lean): Blackwell's bound plus
      a slack per edge; `rate` and `confidence` are both allowances.
- [ ] [`Extensive/Trace/Rate.lean`](../src/Mccfr/Extensive/Trace/Rate.lean): what a run's budget averages to;
      `add_sum_le_allowance` bounds any run.
- [ ] [`Extensive/Trace/Rate/Summed.lean`](../src/Mccfr/Extensive/Trace/Rate/Summed.lean):
      `summedRate`, the players' rates summed.
- [ ] [`Extensive/Trace/Converge.lean`](../src/Mccfr/Extensive/Trace/Converge.lean): **`mean_exploit_le`, MCCFR's Nash
      headline**, `mean_exploit_le_of_estimates` at external sampling; **`prob_le_exploit_le`**, Markov's inequality on
      it: the `1 / p` tail of Lanctot et al.; `isCoarse_trace`, MCCFR's coarse equilibrium, waits for chapter 14.

## 10 · With high probability

- [ ] [`Extensive/Trace/Confidence.lean`](../src/Mccfr/Extensive/Trace/Confidence.lean): what a run's budget stays
      within, except with probability `risk`.
- [ ] [`Extensive/Trace/Confidence/Summed.lean`](../src/Mccfr/Extensive/Trace/Confidence/Summed.lean):
      `summedConfidence`, the players' confidence bounds summed.
- [ ] [`Extensive/Trace/Azuma.lean`](../src/Mccfr/Extensive/Trace/Azuma.lean): **`prob_lt_exploit_le`**, the
      `√(log (1 / p))` tail of Farina et al.
- [ ] [`Extensive/Trace/Statement.lean`](../src/Mccfr/Extensive/Trace/Statement.lean): headline **`Extensive.mccfr_external_exploit_with_high_probability`**, `prob_lt_exploit_le` restated.

## 11 · Outcome sampling

- [ ] [`Game/OutcomeSampling.lean`](../src/Mccfr/Game/OutcomeSampling.lean): the walk with one edge at every node; the player's own
      by an exploration strategy, weighted by the inverse of its chance.
- [ ] [`Game/OutcomeSampling/Unbiased.lean`](../src/Mccfr/Game/OutcomeSampling/Unbiased.lean): `outcomeSampling_unbiased`; at the player's
      node the chance cancels its inverse.
- [ ] [`Game/OutcomeSampling/Confined.lean`](../src/Mccfr/Game/OutcomeSampling/Confined.lean) and
      [`DrawsConfined.lean`](../src/Mccfr/Game/OutcomeSampling/DrawsConfined.lean): `outcomeSampling_drawsConfined`, every draw stays
      within the reward bound over `floor`, the least chance the exploration has of any history of a player.
- [ ] [`Extensive/OutcomeSampling.lean`](../src/Mccfr/Extensive/OutcomeSampling.lean): `estimates_outcomeSampling`, outcome sampling is a sampler
      within `bound / floor`; `pow_le_reach_cons_past` gives a `floor` from a chance on every edge.
- [ ] [`Extensive/OutcomeSampling/Converge.lean`](../src/Mccfr/Extensive/OutcomeSampling/Converge.lean): **`mean_exploit_outcomeSampling_le`**,
      external sampling's rate over `floor`, and both tails.
- [ ] [`Extensive/OutcomeSampling/Statement.lean`](../src/Mccfr/Extensive/OutcomeSampling/Statement.lean): headline **`Extensive.mccfr_outcome_exploit_in_expectation`**, `mean_exploit_outcomeSampling_le` restated.

## 12 · Matrix games: a special case

A matrix game is a two-level tree: the row player picks, then the column player picks in one infoset that cannot
see the row. Vanilla CFR on that tree is simultaneous regret matching, so the matrix headline is `isNash_averageStrategy`
read back through the tree.

- [ ] [`Normal/Reward.lean`](../src/Mccfr/Normal/Reward.lean): the row player's rewards, a `Matrix`.
- [ ] [`Normal/Reward/Bounded.lean`](../src/Mccfr/Normal/Reward/Bounded.lean),
      [`Expected.lean`](../src/Mccfr/Normal/Reward/Expected.lean),
      [`Flip.lean`](../src/Mccfr/Normal/Reward/Flip.lean): the negated transpose, so zero-sum is a theorem.
- [ ] [`Normal/Reward/Nash.lean`](../src/Mccfr/Normal/Reward/Nash.lean): Nash in matrix terms.
- [ ] [`Normal/Turn.lean`](../src/Mccfr/Normal/Turn.lean): the two infosets, free of Mathlib so the executable runs
      on them; [`Turn/Info.lean`](../src/Mccfr/Normal/Turn/Info.lean): their menus, their `Info`, and `rows`/`cols`,
      the equivalences between edges and rows or columns.
- [ ] [`Normal/Reward/Game.lean`](../src/Mccfr/Normal/Reward/Game.lean): `extensive`, the two-level tree with its perfect recall, and `value_game_row`.
- [ ] [`Normal/Reward/SelfPlay.lean`](../src/Mccfr/Normal/Reward/SelfPlay.lean): self-play, each epoch's strategies as vanilla
      CFR plays them on the tree.
- [ ] [`Normal/Reward/Average.lean`](../src/Mccfr/Normal/Reward/Average.lean): self-play's average, a uniform draw of an
      epoch; `policy_averageStrategy` is the bridge from the tree.
- [ ] [`Normal/Reward/Convergence.lean`](../src/Mccfr/Normal/Reward/Convergence.lean): **`isNash_selfPlay`, the matrix
      headline**, from `isNash_averageStrategy`.
- [ ] [`Normal/Statement.lean`](../src/Mccfr/Normal/Statement.lean): headline **`Normal.self_play_nash`**, `isNash_selfPlay` restated.
- [ ] [`Normal/Reward/Agree.lean`](../src/Mccfr/Normal/Reward/Agree.lean): **`isNash_extensive_iff`**, the tree's
      Nash is the matrix's.

## 13 · CFR+ and Linear CFR

Two variants reuse everything above: each changes one line of the update, and one lemma about a single decision.

- [ ] [`Regret/FlooredRegret.lean`](../src/Mccfr/Regret/FlooredRegret.lean): regret floored at zero every epoch;
      `cumulativeRegret_le_flooredRegret`, and `cumulativeRegret_smul_le_smul_flooredRegret` under non-decreasing weights.
- [ ] [`Regret/MatchedPlus.lean`](../src/Mccfr/Regret/MatchedPlus.lean): regret matching+.
- [ ] [`Regret/Plus.lean`](../src/Mccfr/Regret/Plus.lean): **`cumulativeRegret_le_of_matchedPlus`**, by Blackwell's
      `potential_le`; `cumulativeRegret_smul_le_of_matchedPlus` for weighted regret.
- [ ] [`Memory/Weigh.lean`](../src/Mccfr/Memory/Weigh.lean) and [`Extensive/CfrPlus.lean`](../src/Mccfr/Extensive/CfrPlus.lean):
      CFR+, with a weight per epoch in the average.
- [ ] [`Extensive/CfrPlus/Nash.lean`](../src/Mccfr/Extensive/CfrPlus/Nash.lean): the whole chain for CFR+, its weighted
      regret `sum_mul_deviationGain_cfrPlus_le`, then **`isNash_averageStrategy_cfrPlus`** under any non-decreasing weights;
      `isNash_averageStrategy_cfrPlus_uniform` and `isNash_averageStrategy_cfrPlus_linear`.
- [ ] [`Extensive/CfrPlus/Statement.lean`](../src/Mccfr/Extensive/CfrPlus/Statement.lean): headline **`Extensive.cfr_plus_nash`**, `isNash_averageStrategy_cfrPlus` restated.
- [ ] [`Regret/Linear.lean`](../src/Mccfr/Regret/Linear.lean): regret matching on weighted values;
      `cumulativeRegret_smul_le`.
- [ ] [`Memory/Weigh.lean`](../src/Mccfr/Memory/Weigh.lean), [`Extensive/CfrLinear.lean`](../src/Mccfr/Extensive/CfrLinear.lean)
      : Linear CFR, weighted in regret and in the average.
- [ ] [`Extensive/CfrLinear/Nash.lean`](../src/Mccfr/Extensive/CfrLinear/Nash.lean): the whole chain for Linear CFR, its
      weighted regret `sum_mul_deviationGain_cfrLinear_le`, then **`isNash_averageStrategy_cfrLinear`** and its weights `t + 1`,
      `isNash_averageStrategy_cfrLinear_succ`.
- [ ] [`Extensive/CfrLinear/Statement.lean`](../src/Mccfr/Extensive/CfrLinear/Statement.lean): headline **`Extensive.cfr_linear_nash`**, `isNash_averageStrategy_cfrLinear` restated.

## 14 · Any number of players, and pruning

- [ ] [`Extensive/Coarse.lean`](../src/Mccfr/Extensive/Coarse.lean): `IsCoarse`, a coarse correlated equilibrium up
      to `epsilon`; at one profile it is Nash player by player.
- [ ] [`Simplex/Empirical.lean`](../src/Mccfr/Simplex/Empirical.lean): one of the first `epochs` values, uniformly.

**`isCoarse_empirical`**, in `CfrVanilla/Regret.lean`, holds for any finite players and no zero-sum hypothesis, and
`isNash_averageStrategy_of_isCoarse`, in `Accumulates/Nash.lean`, recovers Nash from it for two players and zero sum;
`isCoarse_trace`, in `Trace/Converge/Coarse.lean`, is MCCFR's analogue.

- [ ] [`Choice/Below.lean`](../src/Mccfr/Choice/Below.lean), [`Strategy/Prunes.lean`](../src/Mccfr/Strategy/Prunes.lean),
      [`Strategy/Graft.lean`](../src/Mccfr/Strategy/Graft.lean): the subtree below an edge, named by the past.
- [ ] [`Game/ValueUnchanged.lean`](../src/Mccfr/Game/ValueUnchanged.lean),
      [`Game/Counterfactual/Unchanged.lean`](../src/Mccfr/Game/Counterfactual/Unchanged.lean): **one lemma per shape**;
      values outside the subtree do not see what is played inside.
- [ ] [`Extensive/CfrPruning.lean`](../src/Mccfr/Extensive/CfrPruning.lean), [`Memory/AgreesOutside.lean`](../src/Mccfr/Memory/AgreesOutside.lean):
      CFR that plays anything below a pruned edge, and what its memory keeps.
- [ ] [`Extensive/CfrPruning/Regret.lean`](../src/Mccfr/Extensive/CfrPruning/Regret.lean): the whole chain, the counterfactual table and gain
      outside the subtree (`counterfactualTable_eq_of_prunes`), the pruned memory (`agreesOutside_cfrPruning`), then
      **`posPart_regret_cfrPruning`**.
- [ ] [`Extensive/CfrPruning/Statement.lean`](../src/Mccfr/Extensive/CfrPruning/Statement.lean): headline **`Extensive.cfr_pruning_safe`**, `posPart_regret_cfrPruning` restated.
- [ ] [`Extensive/CfrVanilla/Statement.lean`](../src/Mccfr/Extensive/CfrVanilla/Statement.lean): headline **`Extensive.cfr_vanilla_coarse_correlated`**, `isCoarse_empirical` restated.

## 15 · Solving during play

What a program does at the table, on top of a strategy trained beforehand, the blueprint. Each part builds a game, or a
sampler, that the chapters above already cover: the work is to show its hypotheses hold and what its solution means.

**Depth-limited games.** The tree is cut at a horizon, where every player picks a continuation in secret.

- [ ] [`Trunk.lean`](../src/Mccfr/Trunk.lean), [`Trunk/Whole.lean`](../src/Mccfr/Trunk/Whole.lean): the tree with a fourth
      shape, `stop`, a state of the cut, and the whole game once each state has the `rest` it goes on to.
- [ ] [`Game/Nodes.lean`](../src/Mccfr/Game/Nodes.lean), [`Trunk/Nodes.lean`](../src/Mccfr/Trunk/Nodes.lean) and
      [`Trunk/Recalls.lean`](../src/Mccfr/Trunk/Recalls.lean): a claim about every infoset met, `value_congr`, and recall
      above the cut; both hold throughout the whole game if they do above the cut and past it.
- [ ] [`Info/Relabel.lean`](../src/Mccfr/Info/Relabel.lean), [`Depth.lean`](../src/Mccfr/Depth.lean),
      [`Depth/Info.lean`](../src/Mccfr/Depth/Info.lean), [`Depth/Strategy.lean`](../src/Mccfr/Depth/Strategy.lean) and
      [`Depth/Past.lean`](../src/Mccfr/Depth/Past.lean): the infosets of the depth-limited game, the whole game's above
      the horizon and one per player and label at it; `played` and `picked` read a strategy apart, `follow` puts one
      together.
- [ ] [`Strategy/Combine.lean`](../src/Mccfr/Strategy/Combine.lean) and [`Strategy/Resume.lean`](../src/Mccfr/Strategy/Resume.lean):
      one plan per player, and one strategy above the horizon with a continuation past it.
- [ ] [`Depth/Choose.lean`](../src/Mccfr/Depth/Choose.lean) and [`Trunk/Limited.lean`](../src/Mccfr/Trunk/Limited.lean): the
      players pick in turn, none seeing the others' picks, and a leaf pays what the rest is worth under them; the game
      stays zero-sum and bounded.
- [ ] [`Trunk/Limited/Recalls.lean`](../src/Mccfr/Trunk/Limited/Recalls.lean): it stays of perfect recall.
- [ ] [`Simplex/Pi.lean`](../src/Mccfr/Simplex/Pi.lean), [`Swap.lean`](../src/Mccfr/Simplex/Swap.lean) and
      [`Exists.lean`](../src/Mccfr/Simplex/Exists.lean): independent draws as one draw of a function; means commute; some
      draw is worth at least the mean.
- [ ] [`Game/Value/Mean.lean`](../src/Mccfr/Game/Value/Mean.lean), [`Depth/Choose/Value.lean`](../src/Mccfr/Depth/Choose/Value.lean)
      and [`Trunk/Limited/Value.lean`](../src/Mccfr/Trunk/Limited/Value.lean): a node's value as a mean, then **one case per
      shape**; the depth-limited game is worth the whole game's value, on average over the picks.
- [ ] [`Horizon.lean`](../src/Mccfr/Horizon.lean), [`Horizon/Limited.lean`](../src/Mccfr/Horizon/Limited.lean) and
      [`Horizon/Placed.lean`](../src/Mccfr/Horizon/Placed.lean): a trunk, the rest and what each player knows at the cut, its
      label, with their recall proofs, read as two games, `whole` and `limited`; and no player forgets its label past the
      horizon.
- [ ] [`Horizon/Converge.lean`](../src/Mccfr/Horizon/Converge.lean): **`mean_exploit_limited_le`**, chapter 9 on the
      depth-limited game.
- [ ] [`Horizon/Value.lean`](../src/Mccfr/Horizon/Value.lean): **`value_limited_of_pure`**.
- [ ] [`Horizon/Nash.lean`](../src/Mccfr/Horizon/Nash.lean): **`isNash_limited`**; a deviation there is one in the whole
      game, its picks settled to the best draw.
- [ ] [`Horizon/Statement.lean`](../src/Mccfr/Horizon/Statement.lean): headlines **`Horizon.depth_limited_exploit_in_expectation`**,
      **`depth_limited_value`** and **`depth_limited_nash`**, the three above restated.

**Local best response.** The best single answer against the others' ranges bounds exploitability from below.

- [ ] [`InfosetPast/Unordered.lean`](../src/Mccfr/InfosetPast/Unordered.lean) and
      [`Strategy/Respond.lean`](../src/Mccfr/Strategy/Respond.lean): a front of infosets none below another, and the
      strategy that answers once at it and goes on as each answer says.
- [ ] [`Game/LocalGain.lean`](../src/Mccfr/Game/LocalGain.lean): `gather` of what each edge wins over the strategy's own play.
- [ ] [`Game/Nodes/Recalls.lean`](../src/Mccfr/Game/Nodes/Recalls.lean), [`Game/LocalGain/Responds.lean`](../src/Mccfr/Game/LocalGain/Responds.lean),
      [`Responds/Mem.lean`](../src/Mccfr/Game/LocalGain/Responds/Mem.lean) and
      [`Responds/Front.lean`](../src/Mccfr/Game/LocalGain/Responds/Front.lean): **one case per shape**; answering once gains
      the local gains, each as often as the player plays to it.
- [ ] [`Extensive/LocalResponse.lean`](../src/Mccfr/Extensive/LocalResponse.lean) and
      [`LocalResponse/Exploit.lean`](../src/Mccfr/Extensive/LocalResponse/Exploit.lean): the best edge and continuation, and
      **`sum_localResponse_le_exploit`**.
- [ ] [`Extensive/LocalResponse/Statement.lean`](../src/Mccfr/Extensive/LocalResponse/Statement.lean): headline
      **`Extensive.local_best_response_le_exploit`**, restated.

**Importance-corrected sampling.** The other player's edges are drawn by a proposal, not its strategy.

- [ ] [`Game/ImportanceSampling.lean`](../src/Mccfr/Game/ImportanceSampling.lean) and
      [`ImportanceSampling/Unbiased.lean`](../src/Mccfr/Game/ImportanceSampling/Unbiased.lean): the ratio corrects each
      drawn edge; unbiased if the proposal can take every edge the strategy can.
- [ ] [`Strategy/Ratio.lean`](../src/Mccfr/Strategy/Ratio.lean) and
      [`ImportanceSampling/DrawsConfined.lean`](../src/Mccfr/Game/ImportanceSampling/DrawsConfined.lean): the ratios along a
      history multiply up, and cap every draw.
- [ ] [`Simplex/Favor.lean`](../src/Mccfr/Simplex/Favor.lean) and [`Strategy/Favor.lean`](../src/Mccfr/Strategy/Favor.lean): a
      fair coin between the edge really played and the strategy keeps half of every edge's probability.
- [ ] [`Extensive/ImportanceSampling.lean`](../src/Mccfr/Extensive/ImportanceSampling.lean) and
      [`ImportanceSampling/Converge.lean`](../src/Mccfr/Extensive/ImportanceSampling/Converge.lean): such a sampler
      `Estimates` the counterfactual table; **`mean_exploit_importanceSampling_le`** and **`mean_exploit_favor_le`**.
- [ ] [`Extensive/ImportanceSampling/Statement.lean`](../src/Mccfr/Extensive/ImportanceSampling/Statement.lean): headlines
      **`Extensive.mccfr_importance_exploit_in_expectation`** and **`mccfr_favor_exploit_in_expectation`**, restated.

**Nesting.** Menus gain the off-tree actions really taken.

- [ ] [`Nest.lean`](../src/Mccfr/Nest.lean), [`Nest/Info.lean`](../src/Mccfr/Nest/Info.lean) and
      [`Nest/Strategy.lean`](../src/Mccfr/Nest/Strategy.lean): an infoset, what a blueprint is `told` it is, and what it may
      `offer`; `pull` reads a blueprint there, legal by its type.
- [ ] [`Sprout.lean`](../src/Mccfr/Sprout.lean), [`Sprout/Game.lean`](../src/Mccfr/Sprout/Game.lean) and
      [`Sprout/Trim.lean`](../src/Mccfr/Sprout/Trim.lean): the tree with its off-tree branches, read as the game to solve or
      trimmed to the blueprint's.
- [ ] [`Sprout/Preserves.lean`](../src/Mccfr/Sprout/Preserves.lean), [`Sprout/Nodes.lean`](../src/Mccfr/Sprout/Nodes.lean) and
      [`Sprout/Value.lean`](../src/Mccfr/Sprout/Value.lean): it stays zero-sum and bounded; **`value_game`**, a strategy that
      takes no off-tree action is worth the same in both.
- [ ] [`Simplex/Onto.lean`](../src/Mccfr/Simplex/Onto.lean) and [`Nest/Drop.lean`](../src/Mccfr/Nest/Drop.lean): a strategy
      that never takes one is some blueprint.
- [ ] [`Nesting.lean`](../src/Mccfr/Nesting.lean), [`Nesting/Nash.lean`](../src/Mccfr/Nesting/Nash.lean) and
      [`Nesting/Converge.lean`](../src/Mccfr/Nesting/Converge.lean): **`exists_original`**, **`exploit_original_le`** and
      **`mean_exploit_augmented_le`**.
- [ ] [`Nesting/Statement.lean`](../src/Mccfr/Nesting/Statement.lean): headlines **`Nesting.nested_exploit_in_expectation`**,
      **`nested_never_taken`** and **`nested_translation_exploit`**, restated.

**Subgames dealt by reach.** Chance deals exact hands in proportion to how often play brings them.

- [ ] [`Trunk/Arrival.lean`](../src/Mccfr/Trunk/Arrival.lean) and [`Trunk/Value.lean`](../src/Mccfr/Trunk/Value.lean): how
      often play comes to each state of the cut, and **`value_whole`**, the value split state by state.
- [ ] [`Deal.lean`](../src/Mccfr/Deal.lean), [`Deal/Info.lean`](../src/Mccfr/Deal/Info.lean),
      [`Deal/Past.lean`](../src/Mccfr/Deal/Past.lean), [`Deal/Strategy.lean`](../src/Mccfr/Deal/Strategy.lean) and
      [`Deal/Game.lean`](../src/Mccfr/Deal/Game.lean): the same game after chance deals a state; nothing else changes.
- [ ] [`Game/Nodes/Forget.lean`](../src/Mccfr/Game/Nodes/Forget.lean) and [`Strategy/Resolve.lean`](../src/Mccfr/Strategy/Resolve.lean):
      recall inside the subgame alone, and a strategy replaced there.
- [ ] [`Subgame.lean`](../src/Mccfr/Subgame.lean), [`Subgame/Dealt.lean`](../src/Mccfr/Subgame/Dealt.lean),
      [`Subgame/Reach.lean`](../src/Mccfr/Subgame/Reach.lean) and [`Subgame/Value.lean`](../src/Mccfr/Subgame/Value.lean): a
      trunk and the subgame below it, `dealt` by a strategy's reach, and **`value_resolve`**.
- [ ] [`Subgame/Nash.lean`](../src/Mccfr/Subgame/Nash.lean) and [`Subgame/Converge.lean`](../src/Mccfr/Subgame/Converge.lean):
      **`isNash_dealt`**, whose converse fails, and **`mean_exploit_dealt_le`**.
- [ ] [`Subgame/Statement.lean`](../src/Mccfr/Subgame/Statement.lean): headlines **`Subgame.subgame_value`**,
      **`subgame_nash`** and **`subgame_exploit_in_expectation`**, restated.

## 16 · Computing it

The program that runs exact vanilla CFR over the rationals, and the proof that what it computes, cast to the reals,
is what the library defines (`casts_cfrVanilla`), live in [krukah/nlhe](https://github.com/krukah/nlhe).

## 17 · Concrete games

[krukah/nlhe](https://github.com/krukah/nlhe) runs the program on Kuhn poker, Leduc hold'em and weighted rock-paper-scissors; each run
exits `0` when the exploitability of its average strategy is within the bound of `isNash_averageStrategy`.

- [ ] [`Example/RockPaperScissors.lean`](../src/Mccfr/Example/RockPaperScissors.lean): **`isNash_iff`**, the unique
      Nash is uniform.
- [ ] [`Example/RockPaperScissors/Weighted.lean`](../src/Mccfr/Example/RockPaperScissors/Weighted.lean): a win
      involving scissors pays two; **`isNash_iff`**, the unique Nash plays rock and paper two times in five each and
      scissors one time in five.
- [ ] [`Example/Kuhn/Spot.lean`](../src/Mccfr/Example/Kuhn/Spot.lean) and [`Example/Kuhn.lean`](../src/Mccfr/Example/Kuhn.lean):
      Kuhn poker's infosets and edges, free of Mathlib, and their `Info`.
- [ ] [`Example/Kuhn/Branch.lean`](../src/Mccfr/Example/Kuhn/Branch.lean), [`Game.lean`](../src/Mccfr/Example/Kuhn/Game.lean),
      [`Recall.lean`](../src/Mccfr/Example/Kuhn/Recall.lean): the tree, `zerosum`, `bounded`, `recalls`.
- [ ] [`Example/Kuhn/Betting.lean`](../src/Mccfr/Example/Kuhn/Betting.lean), [`Nash.lean`](../src/Mccfr/Example/Kuhn/Nash.lean),
      [`Exploit.lean`](../src/Mccfr/Example/Kuhn/Exploit.lean): a hand's value by its betting chances; **`value_nash`**
      (`-1/18`) at `isNash_nash`; `exploit_pos`.
- [ ] [`Example/Kuhn/Nodes.lean`](../src/Mccfr/Example/Kuhn/Nodes.lean), [`Horizon.lean`](../src/Mccfr/Example/Kuhn/Horizon.lean)
      and [`Subgame.lean`](../src/Mccfr/Example/Kuhn/Subgame.lean): chapter 15's hypotheses met: Kuhn poker cut after
      player 0's first action, `isNash_limited_nash`, and its subgame after a bet, `game_subgame`.
- [ ] [`Example/Leduc/Spot.lean`](../src/Mccfr/Example/Leduc/Spot.lean) and [`Example/Leduc.lean`](../src/Mccfr/Example/Leduc.lean):
      Leduc hold'em's 288 infosets, its cards and edges, the actions a round allows, free of Mathlib, and their
      `Info`, whose menu has three actions facing one bet and two otherwise; `act`, `forall_menu`, `sum_menu`.
- [ ] [`Example/Leduc/Strength.lean`](../src/Mccfr/Example/Leduc/Strength.lean), free of Mathlib, and
      [`Deal.lean`](../src/Mccfr/Example/Leduc/Deal.lean): how a hole card plays against the board, and chance's deals.
- [ ] [`Example/Leduc/Branch.lean`](../src/Mccfr/Example/Leduc/Branch.lean), [`Game.lean`](../src/Mccfr/Example/Leduc/Game.lean),
      [`Recall.lean`](../src/Mccfr/Example/Leduc/Recall.lean): a betting round of at most two bets, the tree,
      `zerosum`, `bounded` by thirteen chips, `recalls`.
- [ ] [`Example/Kuhn/Blackwell.lean`](../src/Mccfr/Example/Kuhn/Blackwell.lean): the bound it checks,
      `isNash_averageStrategy`, is `48 √(2 epochs) / epochs`.
- [ ] [`Example/Leduc/Blackwell.lean`](../src/Mccfr/Example/Leduc/Blackwell.lean): the bound it checks,
      `isNash_averageStrategy`, is `(4992 √(2 epochs) + 2496 √(3 epochs)) / epochs` over 288 infosets, 96 with three
      actions and 192 with two.

## 18 · The statements

- [ ] [`Statement.lean`](../src/Mccfr/Statement.lean): the two main headlines, **`Statement.cfr_vanilla_nash`** and
      **`Statement.mccfr_external_exploit_in_expectation`**, restated with their full types and proved by the
      theorems they restate.

## Outside the chapters

- [`Mccfr.lean`](../src/Mccfr.lean), [`Regret.lean`](../src/Mccfr/Regret.lean),
  [`Normal.lean`](../src/Mccfr/Normal.lean) and [`Example.lean`](../src/Mccfr/Example.lean): imports only.
- [`Check.lean`](../src/Check.lean): [`Axioms.lean`](../src/Check/Axioms.lean) pins the headlines' axioms,
  [`Examples.lean`](../src/Check/Examples.lean) the examples', and [`Lint.lean`](../src/Check/Lint.lean) tests the
  linters.
- [`Style.lean`](https://github.com/krukah/lint/blob/main/lean/Style.lean): the linters. [`Style/Vocabulary.lean`](https://github.com/krukah/lint/blob/main/lean/Style/Vocabulary.lean) is the vocabulary
  that [`Allowlist.lean`](https://github.com/krukah/lint/blob/main/lean/Style/Allowlist.lean) enforces; [`Casing.lean`](https://github.com/krukah/lint/blob/main/lean/Style/Casing.lean),
  [`Header.lean`](https://github.com/krukah/lint/blob/main/lean/Style/Header.lean), [`Layout.lean`](https://github.com/krukah/lint/blob/main/lean/Style/Layout.lean),
  [`Pattern.lean`](https://github.com/krukah/lint/blob/main/lean/Style/Pattern.lean) and [`Shape.lean`](https://github.com/krukah/lint/blob/main/lean/Style/Shape.lean) each check one form, on
  the lines [`Page.lean`](https://github.com/krukah/lint/blob/main/lean/Style/Page.lean) reads.

## Done check

This should list only `propext`, `Classical.choice` and `Quot.sound`:

```lean
#print axioms Regret.cumulativeRegret_le
#print axioms Normal.Reward.isNash_selfPlay
#print axioms Game.decomposes
#print axioms Extensive.sum_deviationGain_played_le
#print axioms Extensive.isNash_averageStrategy
#print axioms Extensive.sum_mean_deviationGain_le
#print axioms Extensive.mean_exploit_le
#print axioms Extensive.prob_lt_exploit_le
#print axioms Extensive.mean_exploit_outcomeSampling_le
#print axioms Extensive.isNash_averageStrategy_cfrPlus
#print axioms Extensive.isNash_averageStrategy_cfrLinear
#print axioms Extensive.isCoarse_empirical
#print axioms Extensive.posPart_regret_cfrPruning
#print axioms Extensive.mean_exploit_importanceSampling_le
#print axioms Extensive.mean_exploit_favor_le
#print axioms Extensive.sum_localResponse_le_exploit
#print axioms Horizon.mean_exploit_limited_le
#print axioms Horizon.value_limited_of_pure
#print axioms Horizon.isNash_limited
#print axioms Nesting.mean_exploit_augmented_le
#print axioms Nesting.exists_original
#print axioms Nesting.exploit_original_le
#print axioms Subgame.value_resolve
#print axioms Subgame.isNash_dealt
#print axioms Subgame.mean_exploit_dealt_le
```
