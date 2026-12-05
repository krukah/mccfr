# Review guide

Read the files top to bottom; each one uses only what comes before it. Put your cursor at the end of each tactic
line and watch the goal change in the Lean Infoview.

Columns carry meaning. When two lines are aligned, the aligned parts are the same, and the column that moves is the
difference: in `value_splice_sub`, the gap under `(comparator.splice` shows that the deviation is the only change.

```mermaid
flowchart TB
  subgraph spec["1 · Spec"]
    CfrEdge
    CfrTurn
    Weights
  end
  subgraph simplex["2 · Measure, Nonzero, Simplex"]
    Measure --> Denom[Measure.denom]
    Measure --> Nonzero --> DenomPos[Nonzero.denom_pos]
    Nonzero --> Simplex
    Simplex --> Uniform & Normalize & Average[average] & Dot[dotProduct_le_of_forall_le]
    Denom --> DenomPos --> Normalize
  end
  subgraph regret["3 · Regret matching"]
    RWeights[Regret.measure] --> Iterated[current]
    Gain[gain] --> Orthogonal
    Iterated --> Orthogonal
    Gain --> CumRegret[cumRegret]
    Potential --> Blackwell
    Orthogonal --> Blackwell
    CumRegret --> Blackwell
  end
  subgraph view["4 · Views: one seat's side"]
    View --> VBounded[Bounded] & Cfactual & EV[expected]
    Seat --> SCum[cumRegret] --> SValue[value] & Matched
    Seat --> SAvg[average]
    Matched --> SBlackwell[Blackwell]
  end
  subgraph stored["5 · Games and plays: both seats"]
    Game[Game: keep, flip, zerosum] --> Zerosum[flip_apply] & GSwap[swap] & Nash
    Play --> PKeep[keep] & PFlip[flip] --> PSwap[swap]
    Nash & PSwap --> Folk
  end
  subgraph solve["6 · Self-play"]
    Regrets --> Solve --> Convergence[nash_solve]
  end
  subgraph tree["7 · Infosets and the tree"]
    CfrInfo --> Menu --> Choice & Strategy & Table
    Menu --> CfrGame --> Turn & Value & Recall
    Strategy --> Reach & Splice
  end
  subgraph decompose["8 · Regret decomposition"]
    Advantage --> Decomposes
    CfrGame --> Cfactual --> Decomposes
    Recall --> Decomposes --> Extensive --> Flow --> SpliceSub[value_splice_sub]
    Recall --> Mass[capped] --> CBounded[abs_cfactual_le]
  end
  subgraph cfr["9 · Vanilla CFR"]
    Memory --> Current & Update --> Step[solve] --> XMatched[matched] --> XBlackwell[Blackwell] --> RegretLe[regret_le]
    SpliceSub --> RegretLe
    CBounded --> XBlackwell
  end
  spec --> simplex --> regret
  simplex --> view --> stored --> solve
  regret --> view
  subgraph sample["10 · Sampling"]
    Lottery --> LPure[pure] & Draw & Bind & LMap[map] --> Total --> CSample[sample]
    CSample --> Unbiased --> ExpectSample[expect_sample] --> Expected[sum_mean_gain_le]
    CSample --> Draws --> Expected
  end
  subgraph average["11 · Average strategy"]
    Valid --> AvgTree[Averages] --> Weighted --> AvgCfr[averaged] --> NashW[nash_weighted] --> Nash[nash_average]
  end
  subgraph noise["12 · MCCFR → Nash"]
    Trace --> TraceX[trace] --> Noise[noise] --> Variance[mean_noise_sq_le] --> Budget[budget]
    Square[mean_const_add_sq] --> Variance
    Budget --> NashT[nash_trace] --> Exploit[mean_exploit_le]
  end
  simplex --> tree --> decompose --> cfr
  decompose --> sample
  cfr --> average
  sample & average --> noise
  regret --> cfr
```

## 1 · Spec types

- [ ] [`State/Spec/CfrEdge.lean`](../Mccfr/State/Spec/CfrEdge.lean): a finite edge type, Rust's `CfrEdge`.
- [ ] [`State/Spec/CfrTurn.lean`](../Mccfr/State/Spec/CfrTurn.lean): `choice`, `chance`, `ending`.
- [ ] [`Weights.lean`](../Mccfr/Weights.lean): a value per edge of any sign, `Edge → ℝ`.

## 2 · Measure, Nonzero and Simplex

- [ ] [`Measure.lean`](../Mccfr/Measure.lean): `density` plus `semipos`.
- [ ] [`Measure/Denom.lean`](../Mccfr/Measure/Denom.lean): total weight; the reference file for layout.
- [ ] [`Nonzero.lean`](../Mccfr/Nonzero.lean): `Measure` plus `nonzero`, the input to `normalize`.
- [ ] [`Nonzero/Denom.lean`](../Mccfr/Nonzero/Denom.lean): a nonzero measure has positive total.
- [ ] [`Simplex.lean`](../Mccfr/Simplex.lean): `Nonzero` plus `unitary`, which proves `nonzero`.
- [ ] [`Simplex/Uniform.lean`](../Mccfr/Simplex/Uniform.lean)
- [ ] [`Simplex/Normalize.lean`](../Mccfr/Simplex/Normalize.lean)
- [ ] [`Simplex/Average.lean`](../Mccfr/Simplex/Average.lean): note `[NeZero epochs]`.
- [ ] [`Simplex/DotProduct.lean`](../Mccfr/Simplex/DotProduct.lean): averages respect bounds; reused everywhere.
- [ ] [`Simplex/Density.lean`](../Mccfr/Simplex/Density.lean): no edge carries more than all the mass.

## 3 · Regret matching and Blackwell

- [ ] [`Regret/Measure.lean`](../Mccfr/Regret/Measure.lean): positive regret as `Measure`.
- [ ] [`Regret/Current.lean`](../Mccfr/Regret/Current.lean): regret matching in three lines.
- [ ] [`Regret/Gain.lean`](../Mccfr/Regret/Gain.lean)
- [ ] [`Regret/Orthogonal.lean`](../Mccfr/Regret/Orthogonal.lean): the key fact, `regret⁺ ⬝ᵥ gain = 0`.
- [ ] [`Regret/CumRegret.lean`](../Mccfr/Regret/CumRegret.lean): `eq_cumRegret` recognizes any running sum.
- [ ] [`Regret/Matched.lean`](../Mccfr/Regret/Matched.lean)
- [ ] [`Regret/Potential.lean`](../Mccfr/Regret/Potential.lean): **exercises 1 and 2**.
- [ ] [`Regret/Blackwell.lean`](../Mccfr/Regret/Blackwell.lean): regret grows like `√epochs`.

## 4 · Views: one seat's side

A view has every per-seat method. You only get one from `keep` or `flip` in section 5.

- [ ] [`Normal/View.lean`](../Mccfr/Normal/View.lean): one seat's payoff.
- [ ] [`Normal/View/Bounded.lean`](../Mccfr/Normal/View/Bounded.lean)
- [ ] [`Normal/View/Cfactual.lean`](../Mccfr/Normal/View/Cfactual.lean)
- [ ] [`Normal/View/Expected.lean`](../Mccfr/Normal/View/Expected.lean)
- [ ] [`Normal/Seat.lean`](../Mccfr/Normal/Seat.lean): a `View` plus own and other policies per epoch.
- [ ] [`Normal/Seat/CumRegret.lean`](../Mccfr/Normal/Seat/CumRegret.lean)
- [ ] [`Normal/Seat/Value.lean`](../Mccfr/Normal/Seat/Value.lean)
- [ ] [`Normal/Seat/Average.lean`](../Mccfr/Normal/Seat/Average.lean)
- [ ] [`Normal/Seat/Matched.lean`](../Mccfr/Normal/Seat/Matched.lean)
- [ ] [`Normal/Seat/Blackwell.lean`](../Mccfr/Normal/Seat/Blackwell.lean)

## 5 · Games and plays: both seats

Stored types have no per-seat methods: read them through `keep` (row player) or `flip` (column player).

- [ ] [`Normal/Game.lean`](../Mccfr/Normal/Game.lean): both seats' views and the `zerosum` invariant.
- [ ] [`Normal/Game/Zerosum.lean`](../Mccfr/Normal/Game/Zerosum.lean): `flip_apply`, the invariant as a rewrite.
- [ ] [`Normal/Game/Matrix.lean`](../Mccfr/Normal/Game/Matrix.lean): a game from one payoff matrix.
- [ ] [`Normal/Game/Swap.lean`](../Mccfr/Normal/Game/Swap.lean): exchange seats; `keep_swap`, `flip_swap` by `rfl`.
- [ ] [`Normal/Game/Bounded.lean`](../Mccfr/Normal/Game/Bounded.lean)
- [ ] [`Normal/Game/Expected.lean`](../Mccfr/Normal/Game/Expected.lean): **exercise 3**.
- [ ] [`Normal/Game/Nash.lean`](../Mccfr/Normal/Game/Nash.lean): `keep` gain plus `flip` gain.
- [ ] [`Normal/Play.lean`](../Mccfr/Normal/Play.lean)
- [ ] [`Normal/Play/Keep.lean`](../Mccfr/Normal/Play/Keep.lean): the row player's side.
- [ ] [`Normal/Play/Flip.lean`](../Mccfr/Normal/Play/Flip.lean): the column player's side, line for line.
- [ ] [`Normal/Play/Swap.lean`](../Mccfr/Normal/Play/Swap.lean): every column-side fact comes from here.
- [ ] [`Normal/Play/Value.lean`](../Mccfr/Normal/Play/Value.lean)
- [ ] [`Normal/Play/Average.lean`](../Mccfr/Normal/Play/Average.lean)
- [ ] [`Normal/Play/Folk.lean`](../Mccfr/Normal/Play/Folk.lean): the core argument.

## 6 · Self-play convergence

- [ ] [`Normal/Game/Regrets.lean`](../Mccfr/Normal/Game/Regrets.lean): the simultaneous update.
- [ ] [`Normal/Game/Solve.lean`](../Mccfr/Normal/Game/Solve.lean): self-play as a `Play`.
- [ ] [`Normal/Game/Convergence.lean`](../Mccfr/Normal/Game/Convergence.lean): **`nash_solve`, the headline**.

## 7 · Infosets and the tree

- [ ] [`State/Information/CfrInfo.lean`](../Mccfr/State/Information/CfrInfo.lean): each infoset's `menu` and `seat`.
- [ ] [`State/Information/Menu.lean`](../Mccfr/State/Information/Menu.lean): the menu as a type, so policies stay legal.
- [ ] [`State/Steps/Choice.lean`](../Mccfr/State/Steps/Choice.lean): an infoset and its edge.
- [ ] [`Strategy.lean`](../Mccfr/Strategy.lean) and [`Table.lean`](../Mccfr/Table.lean): one simplex, or one weights,
  per infoset.
- [ ] [`State/Spec/CfrGame.lean`](../Mccfr/State/Spec/CfrGame.lean): the inductive tree: `ending`, `chance`, `choice`.
- [ ] [`State/Spec/CfrGame/Turn.lean`](../Mccfr/State/Spec/CfrGame/Turn.lean): the tree forgets into `CfrTurn`.
- [ ] [`State/Spec/CfrGame/Value.lean`](../Mccfr/State/Spec/CfrGame/Value.lean): a fold, bottom-up.
- [ ] [`State/Spec/CfrGame/Recall.lean`](../Mccfr/State/Spec/CfrGame/Recall.lean): perfect recall, top-down.
- [ ] [`Strategy/Reach.lean`](../Mccfr/Strategy/Reach.lean): the product of a strategy over choices.
- [ ] [`Strategy/Splice.lean`](../Mccfr/Strategy/Splice.lean): one seat deviates, the other keeps playing.
- [ ] [`Strategy/Uniform.lean`](../Mccfr/Strategy/Uniform.lean): uniform play, so `Strategy` is never empty.

## 8 · Regret decomposition

- [ ] [`State/Spec/CfrGame/Cfactual.lean`](../Mccfr/State/Spec/CfrGame/Cfactual.lean): reach flows down, values up.
- [ ] [`Strategy/Advantage.lean`](../Mccfr/Strategy/Advantage.lean): additive in the table, so the fold splits.
- [ ] [`State/Spec/CfrGame/Weighted.lean`](../Mccfr/State/Spec/CfrGame/Weighted.lean)
- [ ] [`State/Spec/CfrGame/Decompose.lean`](../Mccfr/State/Spec/CfrGame/Decompose.lean): **one lemma per
  constructor**; recall enters only at `decomposes_owned`.
- [ ] [`State/Steps/Choice/Suffix.lean`](../Mccfr/State/Steps/Choice/Suffix.lean): a history extends a past by one
  edge at most.
- [ ] [`State/Spec/CfrGame/Mass.lean`](../Mccfr/State/Spec/CfrGame/Mass.lean): **perfect recall caps an infoset's
  reach at one**; the second place recall is used.
- [ ] [`State/Spec/CfrGame/Bounded.lean`](../Mccfr/State/Spec/CfrGame/Bounded.lean): bounded payoffs bound values
  and counterfactual values.
- [ ] [`Extensive.lean`](../Mccfr/Extensive.lean): a tree, each infoset's past, and the recall proof.
- [ ] [`Extensive/Flow.lean`](../Mccfr/Extensive/Flow.lean) and [`Owned.lean`](../Mccfr/Extensive/Owned.lean)
- [ ] [`Extensive/Gain.lean`](../Mccfr/Extensive/Gain.lean): a deviation's value gain, the left side of the next
  file's equation.
- [ ] [`Extensive/Decompose.lean`](../Mccfr/Extensive/Decompose.lean): `value_splice_sub` at the root.

## 9 · Vanilla CFR

- [ ] [`Memory.lean`](../Mccfr/Memory.lean): `regret` and `weight` at every infoset.
- [ ] [`Memory/Current.lean`](../Mccfr/Memory/Current.lean): `current` and `average`.
- [ ] [`Memory/Update.lean`](../Mccfr/Memory/Update.lean)
- [ ] [`Extensive/Solve.lean`](../Mccfr/Extensive/Solve.lean): one epoch walks the tree, then updates.
- [ ] [`Extensive/Matched.lean`](../Mccfr/Extensive/Matched.lean): every infoset is a regret matcher.
- [ ] [`Extensive/Bounded.lean`](../Mccfr/Extensive/Bounded.lean): payoffs bound the flow's spread.
- [ ] [`Extensive/Blackwell.lean`](../Mccfr/Extensive/Blackwell.lean): Blackwell at one infoset.
- [ ] [`Extensive/Regret.lean`](../Mccfr/Extensive/Regret.lean): **`regret_le`, the headline**.

## 10 · Sampling

- [ ] [`Lottery.lean`](../Mccfr/Lottery.lean): a finite random variable; `expect` in
  [`Lottery/Expect.lean`](../Mccfr/Lottery/Expect.lean).
- [ ] [`Lottery/Pure.lean`](../Mccfr/Lottery/Pure.lean), [`Draw.lean`](../Mccfr/Lottery/Draw.lean),
  [`Bind.lean`](../Mccfr/Lottery/Bind.lean), [`Map.lean`](../Mccfr/Lottery/Map.lean): each with its `expect_` law.
- [ ] [`Lottery/Total.lean`](../Mccfr/Lottery/Total.lean): independent draws, summed; expectations add.
- [ ] [`State/Spec/CfrGame/Sample.lean`](../Mccfr/State/Spec/CfrGame/Sample.lean): external sampling as a fold.
- [ ] [`State/Spec/CfrGame/Unbiased.lean`](../Mccfr/State/Spec/CfrGame/Unbiased.lean): **one lemma per
  constructor**; `cfactual_mul` carries chance and the other seat.
- [ ] [`Extensive/Sample.lean`](../Mccfr/Extensive/Sample.lean): `expect_sample`, the sampled flow is the flow;
  `abs_sample_le`, every draw stays within the payoff bound.
- [ ] [`Lottery/Support.lean`](../Mccfr/Lottery/Support.lean) and [`Lottery/Mean.lean`](../Mccfr/Lottery/Mean.lean):
  what a draw can be, and the mean of any measure.
- [ ] [`State/Spec/CfrGame/Sampled.lean`](../Mccfr/State/Spec/CfrGame/Sampled.lean) and
  [`Draws.lean`](../Mccfr/State/Spec/CfrGame/Draws.lean): perfect recall puts each infoset on a walk at most once.
- [ ] [`Extensive/Train.lean`](../Mccfr/Extensive/Train.lean): MCCFR as a lottery over memories.
- [ ] [`Extensive/Stored.lean`](../Mccfr/Extensive/Stored.lean) and [`Credit.lean`](../Mccfr/Extensive/Credit.lean):
  stored regret, and what each flow adds to it.
- [ ] [`Extensive/Potential.lean`](../Mccfr/Extensive/Potential.lean): Blackwell on every draw.
- [ ] [`Extensive/Expected.lean`](../Mccfr/Extensive/Expected.lean): **`sum_mean_gain_le`, MCCFR's headline**.

## 11 · Average strategy

- [ ] [`State/Steps/Choice/Valid.lean`](../Mccfr/State/Steps/Choice/Valid.lean): histories a seat can have.
- [ ] [`State/Spec/CfrGame/Average.lean`](../Mccfr/State/Spec/CfrGame/Average.lean): **value against an average
  is the average of values**, one lemma per constructor.
- [ ] [`State/Spec/CfrGame/Zerosum.lean`](../Mccfr/State/Spec/CfrGame/Zerosum.lean)
- [ ] [`Regret/Normalize.lean`](../Mccfr/Regret/Normalize.lean): on nonnegative weights, matching normalizes.
- [ ] [`Extensive/Weighted.lean`](../Mccfr/Extensive/Weighted.lean): a memory whose weight is a run of strategies,
  each weighted by its own reach.
- [ ] [`Extensive/Average.lean`](../Mccfr/Extensive/Average.lean): such a memory's average reach averages the
  strategies' reaches; `weighted_solve` for vanilla CFR.
- [ ] [`Extensive/Cumulative.lean`](../Mccfr/Extensive/Cumulative.lean): summed gains are cumulative regrets.
- [ ] [`Extensive/Nash.lean`](../Mccfr/Extensive/Nash.lean): `nash_weighted`, then **`nash_average`, vanilla CFR's
  headline**.

## 12 · MCCFR → Nash

- [ ] [`Lottery/Square.lean`](../Mccfr/Lottery/Square.lean): a centered measure is orthogonal to any shift;
  `mean_abs_le_sqrt_mean_sq`, the mean size is at most the root mean square.
- [ ] [`Trace.lean`](../Mccfr/Trace.lean) and [`Trace/Played.lean`](../Mccfr/Trace/Played.lean): a memory and the
  strategy each epoch played; recording one more adds one term to any sum over the epochs.
- [ ] [`Extensive/Trace.lean`](../Mccfr/Extensive/Trace.lean): `train` with its history recorded; `mean_trace` and
  `memory_mem_support_train` say recording changes nothing.
- [ ] [`Extensive/Traced.lean`](../Mccfr/Extensive/Traced.lean): every run's weight is what it played.
- [ ] [`Extensive/Noise.lean`](../Mccfr/Extensive/Noise.lean): exact minus stored regret; each epoch adds its error.
- [ ] [`Extensive/Error.lean`](../Mccfr/Extensive/Error.lean): the error is centered and within `4 bound`.
- [ ] [`Extensive/Variance.lean`](../Mccfr/Extensive/Variance.lean): **mean square noise grows by `(4 bound)²`
  per epoch**, so its mean size grows like `√epochs`.
- [ ] [`Strategy/DotProduct.lean`](../Mccfr/Strategy/DotProduct.lean): through any reach and policy, weights are at
  most their total size.
- [ ] [`Extensive/Budget.lean`](../Mccfr/Extensive/Budget.lean): on every run, Blackwell plus noise bounds regret,
  so the run's average is Nash up to its budget.
- [ ] [`Extensive/Exploit.lean`](../Mccfr/Extensive/Exploit.lean): exploitability, the least Nash `epsilon`.
- [ ] [`Extensive/Converge.lean`](../Mccfr/Extensive/Converge.lean): **`mean_exploit_le`, MCCFR's Nash headline**.

## Done check

With all three exercises filled in, this should list only `propext`, `Classical.choice` and `Quot.sound`:

```lean
#print axioms Normal.Game.nash_solve
#print axioms Extensive.regret_le
#print axioms Extensive.sum_mean_gain_le
#print axioms Extensive.nash_average
#print axioms Extensive.mean_exploit_le
```
