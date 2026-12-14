# Review guide

To audit what is proved without reading a proof, read `Statement.lean` (chapter 17): the twelve
headline theorems, each restated with its full type and proved by the headline itself, so the page cannot drift
from the library; `scripts/check.sh 3` checks that the types are identical. The definitions they name are the
chapters' files below.

Read the files top to bottom; each one uses only what comes before it, but for the three coarse theorems marked as
waiting for chapter 14. Put your cursor at the end of each tactic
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
    SDot[DotProduct]
    SDensity[Density]
    SWeights[Weights]
  end
  subgraph regret["Regret"]
    RGain[Gain] --> RCurrent[Current]
    RGain --> RCumRegret[CumRegret] --> RMatched[Matched]
    RCurrent & RMatched & RPotential[Potential] --> RBlackwell["Blackwell · potential_le · cumRegret_le"]
    RCumRegret --> RFloored[Floored] --> RMatchedPlus[MatchedPlus] --> RPlus["Plus · cumRegret_le_of_matchedPlus"]
    RBlackwell --> RPlus
    RBlackwell --> RLinear["Linear · cumRegret_smul_le"]
  end
  subgraph normal["Normal"]
    NReward["Reward · Reward/{Bounded, Expected, Flip, Nash}"] --> NGame["Turn · Turn/Info · Reward/Game"] --> NSolve["Reward/{Solve, Average, Convergence} · isNash_solve"]
    NGame --> NAgree["Reward/Agree · isNash_extensive_iff"]
    NAgree --> NSolve
  end
  subgraph lottery["Monadics"]
    LPure[Pure] & LMap[Map] --> LBind[Bind] --> LMean[Mean] --> LTotal[Total] --> LSupport[Support]
    LMean --> LSquare[Square]
    LSupport --> LProb[Prob]
    LSupport --> LOutcome["Outcome · Outcome/{Law, Heads}"]
    LMap --> LEmpirical[Empirical]
  end
  subgraph types["Root types"]
    Info["Info · Info/{Menu, Each}"] --> Choice["Choice · Choice/{Suffix, Below}"] --> History["History · History/Valid"] --> Past
    HeadsUp
    Info --> Strategy["Strategy · Strategy/{Reach, Splice, Advantage, Uniform, DotProduct, Graft, Prunes}"]
    Info --> Table --> Memory["Memory · Memory/{Current, Update, Contained, Plus, Linear, Pruned}"] --> TraceT["Trace · Trace/Played"]
    Table --> Draw["Draw · Draw/Single"]
    Table --> Sampler
  end
  subgraph game["Game"]
    FCore["Induction · Recall · Value · Leaves · Zerosum · Paid"]
    subgraph FCfDir["Counterfactual"]
      FMass[Mass] --> FBounded[Bounded]
      FDecompose["Decompose · decomposes"]
      FHidden[Hidden] --> FSkips["Skips · skips"]
    end
    FCore --> FAverage["Average · averages"]
    FCore --> FPruned["Pruned · pruned"] --> FSkips
    subgraph FWDir["Walk"]
      FWUnbiased["Unbiased · unbiased"]
      FWDraws["Draws · draws"]
    end
    subgraph FSDir["Sample"]
      FUnbiased["Unbiased · sample_unbiased"]
      FSampled[Sampled] --> FWDraws --> FDraws["Draws · sample_draws"]
    end
    subgraph FODir["Outcome"]
      FOUnbiased["Unbiased · outcome_unbiased"]
      FOSampled[Sampled] --> FODraws["Draws · outcome_draws"]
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
  subgraph compute["Compute"]
    CLists["Lists · Lawful"] --> CWalk["Game · Value · Reach · Walks"]
    CWalk --> CStep["Gain · Matching · Update"] --> CSolve["Solve · casts_solve"] --> CKuhn["Kuhn · cast_solve"]
    CSolve --> CRps["RockPaperScissors · cast_solve"]
    CSolve --> CLeduc["Leduc · cast_solve"]
  end
  subgraph audit["Statement"]
    AStatement[Statement]
  end
  subgraph extensive["Extensive"]
    XCore["Myturn · Flow · Gain · Credit"]
    XCore --> XAllowance["Blackwell · Blackwell/Allowance"]
    XCore --> XIsNash["Nash · Exploit"] --> XCoarse[Coarse]
    subgraph XSolveDir["Solve"]
      XRegret["Regret · sum_gain_played_le · isCoarse_empirical"]
    end
    XScaled[Scaled]
    subgraph XWeightedDir["Weighted"]
      XNash["Nash · isNash_average · isNash_average_of_isCoarse"]
    end
    subgraph XPlusDir["Plus"]
      XPlusNash["Nash · isNash_average_plus"]
    end
    subgraph XLinearDir["Linear"]
      XLinearNash["Nash · isNash_average_linear"]
    end
    subgraph XPruneDir["Prune"]
      XPruneRegret["Regret · posPart_regret_prune"]
    end
    XCore --> XSamples["Samples"] --> XSample["Sample · samples_sample"]
    XSamples --> XOutcome["Outcome · samples_outcome"]
    subgraph XTrainDir["Train"]
      XStored["Stored · sum_mean_gain_le"]
    end
    subgraph XTraceDir["Trace"]
      XError[Error] & XDeviation[Deviation] --> XNoise[Noise] --> XBudget[Budget]
      XBudget --> XRate[Rate] --> XConverge["Converge · mean_exploit_le · prob_le_exploit_le · isCoarse_trace"]
      XBudget --> XConfidence[Confidence] --> XAzuma["Azuma · prob_lt_exploit_le"]
    end
    XOutcome & XConverge & XAzuma --> XOutcomeConverge["Outcome/Converge · mean_exploit_outcome_le"]
  end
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
  XTraceDir & XPlusDir & XLinearDir & XPruneDir & compute --> audit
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
- [ ] [`Regret/Gain.lean`](../src/Mccfr/Regret/Gain.lean)
- [ ] [`Regret/Current.lean`](../src/Mccfr/Regret/Current.lean): regret matching in three lines; the key fact
  `regret⁺ ⬝ᵥ gain = 0`; on nonnegative weights it only normalizes.
- [ ] [`Regret/CumRegret.lean`](../src/Mccfr/Regret/CumRegret.lean): `eq_cumRegret` recognizes any running sum.
- [ ] [`Regret/Matched.lean`](../src/Mccfr/Regret/Matched.lean)
- [ ] [`Regret/Blackwell.lean`](../src/Mccfr/Regret/Blackwell.lean): `potential_le`, one potential bound for regret
      matching, matching+ and the linear weights; **`cumRegret_le`**, regret grows like `√epochs`.

## 3 · Infosets and the tree

- [ ] [`HeadsUp.lean`](../src/Mccfr/HeadsUp.lean): exactly two players; every opponent is the other one.
- [ ] [`Info.lean`](../src/Mccfr/Info.lean): each infoset's `menu` and `player`.
- [ ] [`Info/Menu.lean`](../src/Mccfr/Info/Menu.lean) and [`Info/Each.lean`](../src/Mccfr/Info/Each.lean): the menu as a
      type, so policies stay legal, and one value over it at every infoset.
- [ ] [`Choice.lean`](../src/Mccfr/Choice.lean): an infoset and its edge.
- [ ] [`History.lean`](../src/Mccfr/History.lean) and [`Past.lean`](../src/Mccfr/Past.lean): one player's choices, most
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

- [ ] [`Game/Counterfactual.lean`](../src/Mccfr/Game/Counterfactual.lean): reach flows down, values up;
      one equation per shape, then `Silent` and `Scales`.
- [ ] [`Strategy/Advantage.lean`](../src/Mccfr/Strategy/Advantage.lean): additive in the table, so the fold splits.
- [ ] [`Game/Counterfactual/Decompose.lean`](../src/Mccfr/Game/Counterfactual/Decompose.lean): **one case per
      shape**; recall enters only at the player's own choice.
- [ ] [`Choice/Suffix.lean`](../src/Mccfr/Choice/Suffix.lean): a history extends a past by one
      edge at most.
- [ ] [`Game/Counterfactual/Mass.lean`](../src/Mccfr/Game/Counterfactual/Mass.lean): the reference file for a fold;
      **`capped`: perfect recall caps an infoset's reach at one**, the second place recall is used.
- [ ] [`Game/Counterfactual/Bounded.lean`](../src/Mccfr/Game/Counterfactual/Bounded.lean): `abs_value_le` and
      `dominated`.
- [ ] [`Extensive.lean`](../src/Mccfr/Extensive.lean): a tree, each infoset's past, and the recall proof.
- [ ] [`Extensive/Myturn.lean`](../src/Mccfr/Extensive/Myturn.lean) and [`Flow.lean`](../src/Mccfr/Extensive/Flow.lean):
      the flow, and `diam_range_flow_le`.
- [ ] [`Extensive/Gain.lean`](../src/Mccfr/Extensive/Gain.lean): a deviation's value gain.
- [ ] [`Extensive/Blackwell.lean`](../src/Mccfr/Extensive/Blackwell.lean): Blackwell's bound on a player's regret,
      summed over its infosets; every regret headline ends here.
- [ ] [`Extensive/Blackwell/RegretBound.lean`](../src/Mccfr/Extensive/Blackwell/RegretBound.lean): `regretBound`,
      the players' Blackwell bounds summed: CFR's, CFR+'s and Linear CFR's `ε` is it over the epochs or weights.
- [ ] [`Strategy/DotProduct.lean`](../src/Mccfr/Strategy/DotProduct.lean): through any reach and policy, weights are at
      most their total size.
- [ ] [`Extensive/Credit.lean`](../src/Mccfr/Extensive/Credit.lean): a table's credit for a deviation, a linear map;
      `credit_flow`, the decomposition at the root. Summed gains are cumulative regrets:
      `sum_mul_gain_le_of_forall_cumRegret_le` lifts any bound at one decision to the tree, for every variant, and
      `sum_mul_gain_le_mul_blackwell` is its last step under Blackwell.

## 5 · Vanilla CFR

- [ ] [`Memory.lean`](../src/Mccfr/Memory.lean): `regret` and `weight` at every infoset.
- [ ] [`Memory/Current.lean`](../src/Mccfr/Memory/Current.lean): `current` and `average`.
- [ ] [`Memory/Update.lean`](../src/Mccfr/Memory/Update.lean)
- [ ] [`Extensive/Solve.lean`](../src/Mccfr/Extensive/Solve.lean): one epoch walks the tree, then updates.
- [ ] [`Extensive/Solve/Regret.lean`](../src/Mccfr/Extensive/Solve/Regret.lean): **`sum_gain_played_le`, vanilla CFR's regret
      headline**; `isCoarse_empirical`, its reading for any number of players, waits for chapter 14.

## 6 · Average strategy

- [ ] [`History/Valid.lean`](../src/Mccfr/History/Valid.lean): histories a player can have.
- [ ] [`Game/Average.lean`](../src/Mccfr/Game/Average.lean): **value against an average
      is the average of values**; one case per shape, then `averages`.
- [ ] [`Extensive/Scaled.lean`](../src/Mccfr/Extensive/Scaled.lean): a memory whose weight is a run of strategies,
      each weighted by its epoch's weight and its own reach; `Scaled.mul_reach_average` and `Scaled.mul_value_average`
      under any non-negative weights, and the linear weights' totals, shared by CFR+ and Linear CFR.
- [ ] [`Extensive/Weighted.lean`](../src/Mccfr/Extensive/Weighted.lean): `Scaled` with every epoch weighted one.
- [ ] [`Extensive/Nash.lean`](../src/Mccfr/Extensive/Nash.lean): `IsNash`, no deviation per player gains more than
      `epsilon` in total.
- [ ] [`Extensive/Weighted/Nash.lean`](../src/Mccfr/Extensive/Weighted/Nash.lean): the whole chain, from
      `weighted_solve` through `isNash_average_of_scaled` and its uniform case `isNash_average_of_weighted` to
      **`isNash_average`, vanilla CFR's Nash headline**; `isNash_average_of_isCoarse` waits for chapter 14.

## 7 · Simplices as random variables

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
- [ ] [`Simplex/Prob.lean`](../src/Mccfr/Simplex/Prob.lean): `prob`, the mean of an event's indicator;
      `mul_prob_le_mean` is Markov's inequality.
- [ ] [`Simplex/Outcome.lean`](../src/Mccfr/Simplex/Outcome.lean): a lottery's draws as a sample space, finite and
      discrete, so standard Borel.
- [ ] [`Simplex/Outcome/Law.lean`](../src/Mccfr/Simplex/Outcome/Law.lean): `law`, the lottery as Mathlib's `PMF` on its
      draws; `integral_law` and `measureReal_law` say its integral is `mean` and its measure is `prob`.
- [ ] [`Simplex/Outcome/Heads.lean`](../src/Mccfr/Simplex/Outcome/Heads.lean): `heads`, the natural filtration of a
      lottery over sequences; `stronglyAdapted_heads` for a process that [`Reads`](../src/Mccfr/Reads.lean) only past
      terms.
- [ ] [`Azuma.lean`](../src/Mccfr/Azuma.lean): Mathlib-generic. Hoeffding's lemma conditionally
      (`hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`), from Mathlib's on each conditional law; then
      Mathlib's Azuma–Hoeffding for bounded differences centered given the past, both sides
      (`measureReal_le_abs_sum_le`).

## 8 · Sampling

- [ ] [`Draw.lean`](../src/Mccfr/Draw.lean) and [`Draw/Single.lean`](../src/Mccfr/Draw/Single.lean): what one sampled walk
      yields, and how an explored edge records its child's draw; linear.
- [ ] [`Game/Walk.lean`](../src/Mccfr/Game/Walk.lean): every sampled walk as one fold, `walk branch strategy player`:
      chance by odds, the others by `strategy`, and `branch` combines the walks below the player's own nodes.
- [ ] [`Game/Walk/Unbiased.lean`](../src/Mccfr/Game/Walk/Unbiased.lean): **one lemma per shape**; any `branch` that
      `lifts` each child's mean makes the walk unbiased, proved once for every sampler.
- [ ] [`Game/Sample/Sampled.lean`](../src/Mccfr/Game/Sample/Sampled.lean): `Sampled`, what one draw satisfies below a
      history.
- [ ] [`Game/Walk/Draws.lean`](../src/Mccfr/Game/Walk/Draws.lean): **one lemma per shape**; a `branch` that `grows` the
      `scale` and `keeps` draws `Sampled` keeps every draw within the reward bound times the scale; perfect recall
      puts each infoset on a walk at most once.
- [ ] [`Game/Sample.lean`](../src/Mccfr/Game/Sample.lean): external sampling, the walk that explores every edge of the
      player's own.
- [ ] [`Game/Sample/Unbiased.lean`](../src/Mccfr/Game/Sample/Unbiased.lean) and
      [`Draws.lean`](../src/Mccfr/Game/Sample/Draws.lean): `sample_unbiased` and `sample_draws`,
      the walk's two facts at scale one.
- [ ] [`Sampler.lean`](../src/Mccfr/Sampler.lean): how an epoch estimates the flow, a distribution over tables for
      each strategy.
- [ ] [`Extensive/Samples.lean`](../src/Mccfr/Extensive/Samples.lean): `Samples`, the two facts the rest uses of a
      sampler: its mean is the flow, and every draw stays within a bound. `samples_total`
      combines one unbiased, bounded walk per player.
- [ ] [`Extensive/Sample.lean`](../src/Mccfr/Extensive/Sample.lean): `samples_sample`, external sampling is such a
      sampler, within the reward bound.
- [ ] [`Memory/Contained.lean`](../src/Mccfr/Memory/Contained.lean): Blackwell's potential bound, as a claim about a
      memory.
- [ ] [`Extensive/Train.lean`](../src/Mccfr/Extensive/Train.lean): MCCFR as a distribution over memories: `learn` under
      any sampler, and `train`, `learn` under external sampling; `contained_learn`, Blackwell on every draw.
- [ ] [`Extensive/Train/Stored.lean`](../src/Mccfr/Extensive/Train/Stored.lean): stored regret; each update adds the
      flow's credit; **`sum_mean_gain_le`, MCCFR's regret headline**, `sum_mean_gain_le_of_samples` at external
      sampling.

## 9 · MCCFR → Nash

- [ ] [`Trace.lean`](../src/Mccfr/Trace.lean) and [`Trace/Played.lean`](../src/Mccfr/Trace/Played.lean): a memory and the
      strategy each epoch played; `sum_range_succ_update` adds one term to any sum over the epochs.
- [ ] [`Extensive/Trace.lean`](../src/Mccfr/Extensive/Trace.lean): `learn` with its history recorded; `mean_trace`,
      `prob_trace` and `memory_mem_support_learn` say recording changes nothing; `weighted_trace`, every run's
      weight is what it played.
- [ ] [`Extensive/Trace/Error.lean`](../src/Mccfr/Extensive/Trace/Error.lean): `error`, what a sampled flow misses; `mean_error_eq_zero`, `abs_error_le`.
- [ ] [`Extensive/Trace/Deviation.lean`](../src/Mccfr/Extensive/Trace/Deviation.lean): each edge's Azuma–Hoeffding
      deviation at `risk`; at it, the tails of every edge and both signs add up to `risk`.
- [ ] [`Extensive/Trace/Noise.lean`](../src/Mccfr/Extensive/Trace/Noise.lean): exact minus stored regret; each epoch adds
      its error. **Mean square noise grows by `(4 bound)²` per epoch**, so `mean_abs_noise_le` grows like `√epochs`.
- [ ] [`Extensive/Path.lean`](../src/Mccfr/Extensive/Path.lean): `path`, the runs epoch by epoch as one sequence, so
      each epoch can be conditioned on the ones before; a measure of the last term means the same as on `trace`.
- [ ] [`Extensive/Trace/Increment.lean`](../src/Mccfr/Extensive/Trace/Increment.lean): `increment`, each epoch's move
      of an edge's noise; within `4 bound`, centered on any event the past decides (`mean_path_ite_increment`),
      and summing to the noise.
- [ ] [`Extensive/Trace/Tail.lean`](../src/Mccfr/Extensive/Trace/Tail.lean): the moves are martingale differences on
      the path's `law`, so Mathlib's Azuma–Hoeffding bounds each edge's noise; a union over every edge and both
      signs gives `prob_lt_abs_noise_le`.
- [ ] [`Extensive/Trace/Budget.lean`](../src/Mccfr/Extensive/Trace/Budget.lean): on every run, Blackwell plus noise bounds
      regret, so the run's average is Nash up to its budget.
- [ ] [`Extensive/Exploit.lean`](../src/Mccfr/Extensive/Exploit.lean): exploitability, the least Nash
      `epsilon`; `isNash_exploit` shows a bounded game makes it a true supremum, so the headline bounds a real
      `epsilon`.
- [ ] [`Extensive/Blackwell/Allowance.lean`](../src/Mccfr/Extensive/Blackwell/Allowance.lean): Blackwell's bound plus
      a slack per edge; `rate` and `confidence` are both allowances.
- [ ] [`Extensive/Trace/Rate.lean`](../src/Mccfr/Extensive/Trace/Rate.lean): what a run's budget averages to;
      `add_sum_le_allowance` bounds any run.
- [ ] [`Extensive/Trace/Rate/ExpectedBound.lean`](../src/Mccfr/Extensive/Trace/Rate/ExpectedBound.lean):
      `expectedBound`, the players' rates summed.
- [ ] [`Extensive/Trace/Converge.lean`](../src/Mccfr/Extensive/Trace/Converge.lean): **`mean_exploit_le`, MCCFR's Nash
      headline**, `mean_exploit_le_of_samples` at external sampling; **`prob_le_exploit_le`**, Markov's inequality on
      it: the `1 / p` tail of Lanctot et al.; `isCoarse_trace`, MCCFR's coarse equilibrium, waits for chapter 14.

## 10 · With high probability

- [ ] [`Extensive/Trace/Confidence.lean`](../src/Mccfr/Extensive/Trace/Confidence.lean): what a run's budget stays
      within, except with probability `risk`.
- [ ] [`Extensive/Trace/Confidence/ConfidenceBound.lean`](../src/Mccfr/Extensive/Trace/Confidence/ConfidenceBound.lean):
      `confidenceBound`, the players' confidence bounds summed.
- [ ] [`Extensive/Trace/Azuma.lean`](../src/Mccfr/Extensive/Trace/Azuma.lean): **`prob_lt_exploit_le`**, the
      `√(log (1 / p))` tail of Farina et al.

## 11 · Outcome sampling

- [ ] [`Game/Outcome.lean`](../src/Mccfr/Game/Outcome.lean): the walk with one edge at every node; the player's own
      by an exploration strategy, weighted by the inverse of its chance.
- [ ] [`Game/Outcome/Unbiased.lean`](../src/Mccfr/Game/Outcome/Unbiased.lean): `outcome_unbiased`; at the player's
      node the chance cancels its inverse.
- [ ] [`Game/Outcome/Sampled.lean`](../src/Mccfr/Game/Outcome/Sampled.lean) and
      [`Draws.lean`](../src/Mccfr/Game/Outcome/Draws.lean): `outcome_draws`, every draw stays
      within the reward bound over `floor`, the least chance the exploration has of any history of a player.
- [ ] [`Extensive/Outcome.lean`](../src/Mccfr/Extensive/Outcome.lean): `samples_outcome`, outcome sampling is a sampler
      within `bound / floor`; `pow_le_reach_cons_past` gives a `floor` from a chance on every edge.
- [ ] [`Extensive/Outcome/Converge.lean`](../src/Mccfr/Extensive/Outcome/Converge.lean): **`mean_exploit_outcome_le`**,
      external sampling's rate over `floor`, and both tails.

## 12 · Matrix games: a special case

A matrix game is a two-level tree: the row player picks, then the column player picks in one infoset that cannot
see the row. Vanilla CFR on that tree is simultaneous regret matching, so the matrix headline is `isNash_average`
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
- [ ] [`Normal/Reward/Solve.lean`](../src/Mccfr/Normal/Reward/Solve.lean): self-play, each epoch's strategies as vanilla
      CFR plays them on the tree.
- [ ] [`Normal/Reward/Average.lean`](../src/Mccfr/Normal/Reward/Average.lean): self-play's average, a uniform draw of an
      epoch; `policy_average` is the bridge from the tree.
- [ ] [`Normal/Reward/Convergence.lean`](../src/Mccfr/Normal/Reward/Convergence.lean): **`isNash_solve`, the matrix
      headline**, from `isNash_average`.
- [ ] [`Normal/Reward/Agree.lean`](../src/Mccfr/Normal/Reward/Agree.lean): **`isNash_extensive_iff`**, the tree's
      Nash is the matrix's.

## 13 · CFR+ and Linear CFR

Two variants reuse everything above: each changes one line of the update, and one lemma about a single decision.

- [ ] [`Regret/Floored.lean`](../src/Mccfr/Regret/Floored.lean): regret floored at zero every epoch;
      `cumRegret_le_floored`, and `cumRegret_smul_le_smul_floored` under non-decreasing weights.
- [ ] [`Regret/MatchedPlus.lean`](../src/Mccfr/Regret/MatchedPlus.lean): regret matching+.
- [ ] [`Regret/Plus.lean`](../src/Mccfr/Regret/Plus.lean): **`cumRegret_le_of_matchedPlus`**, by Blackwell's
      `potential_le`; `cumRegret_smul_le_of_matchedPlus` for weighted regret.
- [ ] [`Memory/Plus.lean`](../src/Mccfr/Memory/Plus.lean) and [`Extensive/Plus.lean`](../src/Mccfr/Extensive/Plus.lean):
      CFR+, with a weight per epoch in the average.
- [ ] [`Extensive/Plus/Nash.lean`](../src/Mccfr/Extensive/Plus/Nash.lean): the whole chain for CFR+, its weighted
      regret `sum_mul_gain_plusPlayed_le`, then **`isNash_average_plus`** under any non-decreasing weights;
      `isNash_average_plus_uniform` and `isNash_average_plus_linear`.
- [ ] [`Regret/Linear.lean`](../src/Mccfr/Regret/Linear.lean): regret matching on weighted values;
      `cumRegret_smul_le`.
- [ ] [`Memory/Linear.lean`](../src/Mccfr/Memory/Linear.lean), [`Extensive/Linear.lean`](../src/Mccfr/Extensive/Linear.lean)
      : Linear CFR, weighted in regret and in the average.
- [ ] [`Extensive/Linear/Nash.lean`](../src/Mccfr/Extensive/Linear/Nash.lean): the whole chain for Linear CFR, its
      weighted regret `sum_mul_gain_linearPlayed_le`, then **`isNash_average_linear`** and its weights `t + 1`,
      `isNash_average_linear_succ`.

## 14 · Any number of players, and pruning

- [ ] [`Extensive/Coarse.lean`](../src/Mccfr/Extensive/Coarse.lean): `IsCoarse`, a coarse correlated equilibrium up
      to `epsilon`; at one profile it is Nash player by player.
- [ ] [`Simplex/Empirical.lean`](../src/Mccfr/Simplex/Empirical.lean): one of the first `epochs` values, uniformly.

**`isCoarse_empirical`**, in `Solve/Regret.lean`, holds for any finite players and no zero-sum hypothesis, and
`isNash_average_of_isCoarse`, in `Weighted/Nash.lean`, recovers Nash from it for two players and zero sum;
`isCoarse_trace`, in `Trace/Converge.lean`, is MCCFR's analogue.

- [ ] [`Choice/Below.lean`](../src/Mccfr/Choice/Below.lean), [`Strategy/Prunes.lean`](../src/Mccfr/Strategy/Prunes.lean),
      [`Strategy/Graft.lean`](../src/Mccfr/Strategy/Graft.lean): the subtree below an edge, named by the past.
- [ ] [`Game/Counterfactual/Hidden.lean`](../src/Mccfr/Game/Counterfactual/Hidden.lean),
      [`Game/Pruned.lean`](../src/Mccfr/Game/Pruned.lean),
      [`Game/Counterfactual/Skips.lean`](../src/Mccfr/Game/Counterfactual/Skips.lean): **one lemma per shape**;
      values outside the subtree do not see what is played inside.
- [ ] [`Extensive/Prune.lean`](../src/Mccfr/Extensive/Prune.lean), [`Memory/Pruned.lean`](../src/Mccfr/Memory/Pruned.lean):
      CFR that plays anything below a pruned edge, and what its memory keeps.
- [ ] [`Extensive/Prune/Regret.lean`](../src/Mccfr/Extensive/Prune/Regret.lean): the whole chain, the flow and gain
      outside the subtree (`flow_eq_of_prunes`), the pruned memory (`pruned_prune`), then
      **`posPart_regret_prune`**.

## 15 · Computing it

A program with no Mathlib and no reals runs exact vanilla CFR over the rationals. The proofs say that what it
computes, cast to the reals, is what the library defines, on any game whose rational rules are lawful and whose
rational tree stands for it.

- [ ] [`src/Compute/`](../src/Compute): the program. [`Rules.lean`](../src/Compute/Rules.lean) lists the infosets and
      edges and holds regret matching, gain and reach; [`Tree.lean`](../src/Compute/Tree.lean) is the rational tree,
      its value and its walk, one pass per player that returns the value and every counterfactual term, gathered by
      infoset;
      [`Solve.lean`](../src/Compute/Solve.lean) is CFR, one walk per player an epoch;
      [`Exploit.lean`](../src/Compute/Exploit.lean) is the best pure deviation, found infoset by infoset, one walk a
      depth;
      [`Report.lean`](../src/Compute/Report.lean) runs CFR on a `Spec` and checks the proved bound.
- [ ] [`Compute/Lists.lean`](../src/Mccfr/Compute/Lists.lean): a list `Lists` a finite type when summing over one is
      summing over the other; `cast_sum`.
- [ ] [`Compute/Matching.lean`](../src/Mccfr/Compute/Matching.lean), [`Gain.lean`](../src/Mccfr/Compute/Gain.lean),
      [`Reach.lean`](../src/Mccfr/Compute/Reach.lean): the cast commutes with regret matching, gain and reach.
- [ ] [`Compute/Lawful.lean`](../src/Mccfr/Compute/Lawful.lean): the program's lists are the library's `Info`, and a
      stored table reads back what was stored; `Casts`, a rational table that is a real one at every legal edge.
- [ ] [`Compute/Game.lean`](../src/Mccfr/Compute/Game.lean): `Tree.game`, the game a rational tree stands for.
- [ ] [`Compute/Walk.lean`](../src/Mccfr/Compute/Walk.lean): over the rationals, a walk's value is the tree's,
      gathering terms by infoset keeps their tally, its counterfactual values have one equation per shape, and each
      player's walk is picked from the list walked once.
- [ ] [`Compute/Value.lean`](../src/Mccfr/Compute/Value.lean) and [`Walks.lean`](../src/Mccfr/Compute/Walks.lean): the
      cast commutes with the value and with the walk's counterfactual values, one lemma per shape.
- [ ] [`Compute/Update.lean`](../src/Mccfr/Compute/Update.lean) and [`Solve.lean`](../src/Mccfr/Compute/Solve.lean):
      one update, one epoch, then **`casts_solve`: the rational iterate, cast, is `Extensive.solve`**.

## 16 · Concrete games

`lake exe kuhn` runs the program on Kuhn poker, `lake exe leduc` on Leduc hold'em and `lake exe rps` on weighted
rock-paper-scissors; each exits `0` when the exploitability of its average strategy is within the bound of
`isNash_average`.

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
- [ ] [`Example/Leduc/Spot.lean`](../src/Mccfr/Example/Leduc/Spot.lean) and [`Example/Leduc.lean`](../src/Mccfr/Example/Leduc.lean):
      Leduc hold'em's 288 infosets, its cards and edges, the actions a round allows, free of Mathlib, and their
      `Info`, whose menu has three actions facing one bet and two otherwise; `act`, `forall_menu`, `sum_menu`.
- [ ] [`Example/Leduc/Strength.lean`](../src/Mccfr/Example/Leduc/Strength.lean), free of Mathlib, and
      [`Deal.lean`](../src/Mccfr/Example/Leduc/Deal.lean): how a hole card plays against the board, and chance's deals.
- [ ] [`Example/Leduc/Branch.lean`](../src/Mccfr/Example/Leduc/Branch.lean), [`Game.lean`](../src/Mccfr/Example/Leduc/Game.lean),
      [`Recall.lean`](../src/Mccfr/Example/Leduc/Recall.lean): a betting round of at most two bets, the tree,
      `zerosum`, `bounded` by thirteen chips, `recalls`.
- [ ] [`src/Compute/Kuhn.lean`](../src/Compute/Kuhn.lean), [`Leduc.lean`](../src/Compute/Leduc.lean) and
      [`RockPaperScissors.lean`](../src/Compute/RockPaperScissors.lean) (plain and weighted, on `Normal.Turn`'s types):
      the games' rules and trees over `ℚ`, and [`Kuhn/Main.lean`](../src/Compute/Kuhn/Main.lean), [`Leduc/Main.lean`](../src/Compute/Leduc/Main.lean) and
      [`RockPaperScissors/Main.lean`](../src/Compute/RockPaperScissors/Main.lean) their executables.
- [ ] [`Compute/Kuhn.lean`](../src/Mccfr/Compute/Kuhn.lean): the rational Kuhn tree is `Example.Kuhn.extensive`, so
      **`cast_solve`**, `cast_average` and `cast_value` are about what `lake exe kuhn` runs.
- [ ] [`Compute/RockPaperScissors.lean`](../src/Mccfr/Compute/RockPaperScissors.lean): the rational rules are lawful
      and the rational tree of any 3×3 matrix is `Normal.Reward.extensive`'s, so **`cast_solve`**, `cast_average`
      and `cast_value` are about what `lake exe rps` runs on weighted rock-paper-scissors.
- [ ] [`Example/Kuhn/Blackwell.lean`](../src/Mccfr/Example/Kuhn/Blackwell.lean): the bound it checks,
      `isNash_average`, is `48 √(2 epochs) / epochs`.
- [ ] [`Compute/Leduc.lean`](../src/Mccfr/Compute/Leduc.lean): the rational Leduc tree is
      `Example.Leduc.extensive`, so `cast_solve`, `cast_average` and `cast_value` are about what `lake exe leduc` runs.
- [ ] [`Example/Leduc/Blackwell.lean`](../src/Mccfr/Example/Leduc/Blackwell.lean): the bound it checks,
      `isNash_average`, is `(4992 √(2 epochs) + 2496 √(3 epochs)) / epochs` over 288 infosets, 96 with three
      actions and 192 with two.

## 17 · The statements

- [ ] [`Statement.lean`](../src/Mccfr/Statement.lean): every headline, restated with its full type and proved by
      itself.

## Outside the chapters

- [`src/Mccfr.lean`](../src/Mccfr.lean), [`Regret.lean`](../src/Mccfr/Regret.lean),
  [`Normal.lean`](../src/Mccfr/Normal.lean), [`Example.lean`](../src/Mccfr/Example.lean),
  [`Compute.lean`](../src/Mccfr/Compute.lean) and [`src/Compute.lean`](../src/Compute.lean): imports only.
- [`src/Check.lean`](../src/Check.lean): [`Axioms.lean`](../src/Check/Axioms.lean) pins the headlines' axioms,
  [`Examples.lean`](../src/Check/Examples.lean) the examples', and [`Lint.lean`](../src/Check/Lint.lean) tests the
  linters.
- [`src/Style.lean`](../src/Style.lean): the linters. [`Allowed.lean`](../src/Style/Allowed.lean) is the vocabulary
  that [`Allowlist.lean`](../src/Style/Allowlist.lean) enforces; [`Casing.lean`](../src/Style/Casing.lean),
  [`Header.lean`](../src/Style/Header.lean), [`Layout.lean`](../src/Style/Layout.lean),
  [`Pattern.lean`](../src/Style/Pattern.lean) and [`Shape.lean`](../src/Style/Shape.lean) each check one form, on
  the lines [`Page.lean`](../src/Style/Page.lean) reads.

## Done check

This should list only `propext`, `Classical.choice` and `Quot.sound`:

```lean
#print axioms Regret.cumRegret_le
#print axioms Normal.Reward.isNash_solve
#print axioms Game.decomposes
#print axioms Extensive.sum_gain_played_le
#print axioms Extensive.isNash_average
#print axioms Extensive.sum_mean_gain_le
#print axioms Extensive.mean_exploit_le
#print axioms Extensive.prob_lt_exploit_le
#print axioms Extensive.mean_exploit_outcome_le
#print axioms Extensive.isNash_average_plus
#print axioms Extensive.isNash_average_linear
#print axioms Extensive.isCoarse_empirical
#print axioms Extensive.posPart_regret_prune
#print axioms Compute.casts_solve
```
