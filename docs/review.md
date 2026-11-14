# Review guide

Read the files top to bottom; each one uses only what comes before it. Put your cursor at the end of each tactic
line and watch the goal change in the Lean Infoview.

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
    Simplex --> Uniform & Normalize & Average[averagedStrategy] & Dot[dotProduct_le]
    Denom --> DenomPos --> Normalize
  end
  subgraph regret["3 · Regret matching"]
    RWeights[Regret.measure] --> Iterated[iteratedStrategy]
    Gain[gain] --> Orthogonal
    Iterated --> Orthogonal
    Gain --> CumRegret[cumRegret]
    Potential --> Blackwell
    Orthogonal --> Blackwell
    CumRegret --> Blackwell
  end
  subgraph game["4 · Game"]
    Game --> Keep --> Flip
    Flip --> Bounded & Cfactual & EV[expectedValue] & Nash
  end
  subgraph play["5 · Play"]
    Play --> PKeep[keep] --> PFlip[flip]
    Play --> PFlip & PCum[cumRegret] & Value & PAvg[averagedStrategy] & Matched
    Value & PAvg --> Folk
    Matched --> PBlackwell[Blackwell]
  end
  subgraph solve["6 · Self-play"]
    Regrets --> Solve --> Convergence[nash_solve]
  end
  spec --> simplex --> regret
  simplex --> game --> play --> solve
  regret --> play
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
- [ ] [`Simplex/AveragedStrategy.lean`](../Mccfr/Simplex/AveragedStrategy.lean): note `[NeZero epochs]`.
- [ ] [`Simplex/DotProduct.lean`](../Mccfr/Simplex/DotProduct.lean): averages respect bounds; reused everywhere.

## 3 · Regret matching and Blackwell

- [ ] [`Regret/Measure.lean`](../Mccfr/Regret/Measure.lean): positive regret as `Measure`.
- [ ] [`Regret/IteratedStrategy.lean`](../Mccfr/Regret/IteratedStrategy.lean): regret matching in three lines.
- [ ] [`Regret/Gain.lean`](../Mccfr/Regret/Gain.lean)
- [ ] [`Regret/Orthogonal.lean`](../Mccfr/Regret/Orthogonal.lean): the key fact, `regret⁺ ⬝ᵥ gain = 0`.
- [ ] [`Regret/CumRegret.lean`](../Mccfr/Regret/CumRegret.lean)
- [ ] [`Regret/Potential.lean`](../Mccfr/Regret/Potential.lean): **exercises 1 and 2**.
- [ ] [`Regret/Blackwell.lean`](../Mccfr/Regret/Blackwell.lean): regret grows like `√epochs`.

## 4 · Normal-form games

- [ ] [`Normal/Game.lean`](../Mccfr/Normal/Game.lean)
- [ ] [`Normal/Game/Keep.lean`](../Mccfr/Normal/Game/Keep.lean): the hero's view, the identity.
- [ ] [`Normal/Game/Flip.lean`](../Mccfr/Normal/Game/Flip.lean): the vill's view.
- [ ] [`Normal/Game/Bounded.lean`](../Mccfr/Normal/Game/Bounded.lean)
- [ ] [`Normal/Game/Cfactual.lean`](../Mccfr/Normal/Game/Cfactual.lean)
- [ ] [`Normal/Game/ExpectedValue.lean`](../Mccfr/Normal/Game/ExpectedValue.lean): **exercise 3**.
- [ ] [`Normal/Game/Nash.lean`](../Mccfr/Normal/Game/Nash.lean)

## 5 · Plays and the folk theorem

- [ ] [`Normal/Play.lean`](../Mccfr/Normal/Play.lean): a game plus each seat's policy per epoch.
- [ ] [`Normal/Play/Keep.lean`](../Mccfr/Normal/Play/Keep.lean)
- [ ] [`Normal/Play/Flip.lean`](../Mccfr/Normal/Play/Flip.lean): every vill-side fact comes from here.
- [ ] [`Normal/Play/CumRegret.lean`](../Mccfr/Normal/Play/CumRegret.lean)
- [ ] [`Normal/Play/Value.lean`](../Mccfr/Normal/Play/Value.lean)
- [ ] [`Normal/Play/AveragedStrategy.lean`](../Mccfr/Normal/Play/AveragedStrategy.lean)
- [ ] [`Normal/Play/Folk.lean`](../Mccfr/Normal/Play/Folk.lean): the core argument.
- [ ] [`Normal/Play/Matched.lean`](../Mccfr/Normal/Play/Matched.lean)
- [ ] [`Normal/Play/Blackwell.lean`](../Mccfr/Normal/Play/Blackwell.lean)

## 6 · Self-play convergence

- [ ] [`Normal/Game/Regrets.lean`](../Mccfr/Normal/Game/Regrets.lean): the simultaneous update.
- [ ] [`Normal/Game/Solve.lean`](../Mccfr/Normal/Game/Solve.lean): self-play as a `Play`.
- [ ] [`Normal/Game/Convergence.lean`](../Mccfr/Normal/Game/Convergence.lean): **`nash_solve`, the headline**.

## Done check

With all three exercises filled in, this should list only `propext`, `Classical.choice` and `Quot.sound`:

```lean
#print axioms Normal.Game.nash_solve
```
