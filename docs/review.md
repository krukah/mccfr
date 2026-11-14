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
    Simplex --> Uniform & Normalize & Average[average] & Dot[dotProduct_le]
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
  subgraph view["4 · Views: one seat's side"]
    View --> VBounded[Bounded] & Cfactual & EV[expectedValue]
    Seat --> SCum[cumRegret] --> SValue[value] & Matched
    Seat --> SAvg[average]
    Matched --> SBlackwell[Blackwell]
  end
  subgraph stored["5 · Games and plays: both seats"]
    Game[Game: keep, flip, zerosum] --> Zerosum[flip_payoff] & GSwap[swap] & Nash
    Play --> PKeep[keep] & PFlip[flip] --> PSwap[swap]
    Nash & PSwap --> Folk
  end
  subgraph solve["6 · Self-play"]
    Regrets --> Solve --> Convergence[nash_solve]
  end
  spec --> simplex --> regret
  simplex --> view --> stored --> solve
  regret --> view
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

## 3 · Regret matching and Blackwell

- [ ] [`Regret/Measure.lean`](../Mccfr/Regret/Measure.lean): positive regret as `Measure`.
- [ ] [`Regret/IteratedStrategy.lean`](../Mccfr/Regret/IteratedStrategy.lean): regret matching in three lines.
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
- [ ] [`Normal/View/ExpectedValue.lean`](../Mccfr/Normal/View/ExpectedValue.lean)
- [ ] [`Normal/Seat.lean`](../Mccfr/Normal/Seat.lean): a `View` plus own and other policies per epoch.
- [ ] [`Normal/Seat/CumRegret.lean`](../Mccfr/Normal/Seat/CumRegret.lean)
- [ ] [`Normal/Seat/Value.lean`](../Mccfr/Normal/Seat/Value.lean)
- [ ] [`Normal/Seat/Average.lean`](../Mccfr/Normal/Seat/Average.lean)
- [ ] [`Normal/Seat/Matched.lean`](../Mccfr/Normal/Seat/Matched.lean)
- [ ] [`Normal/Seat/Blackwell.lean`](../Mccfr/Normal/Seat/Blackwell.lean)

## 5 · Games and plays: both seats

Stored types have no per-seat methods: read them through `keep` (hero) or `flip` (vill).

- [ ] [`Normal/Game.lean`](../Mccfr/Normal/Game.lean): both seats' views and the `zerosum` invariant.
- [ ] [`Normal/Game/Zerosum.lean`](../Mccfr/Normal/Game/Zerosum.lean): `flip_payoff`, the invariant as a rewrite.
- [ ] [`Normal/Game/Matrix.lean`](../Mccfr/Normal/Game/Matrix.lean): a game from one payoff matrix.
- [ ] [`Normal/Game/Swap.lean`](../Mccfr/Normal/Game/Swap.lean): exchange seats; `keep_swap`, `flip_swap` by `rfl`.
- [ ] [`Normal/Game/Bounded.lean`](../Mccfr/Normal/Game/Bounded.lean)
- [ ] [`Normal/Game/ExpectedValue.lean`](../Mccfr/Normal/Game/ExpectedValue.lean): **exercise 3**.
- [ ] [`Normal/Game/Nash.lean`](../Mccfr/Normal/Game/Nash.lean): `keep` gain plus `flip` gain.
- [ ] [`Normal/Play.lean`](../Mccfr/Normal/Play.lean)
- [ ] [`Normal/Play/Keep.lean`](../Mccfr/Normal/Play/Keep.lean): the hero's side.
- [ ] [`Normal/Play/Flip.lean`](../Mccfr/Normal/Play/Flip.lean): the vill's side, line for line.
- [ ] [`Normal/Play/Swap.lean`](../Mccfr/Normal/Play/Swap.lean): every vill-side fact comes from here.
- [ ] [`Normal/Play/Value.lean`](../Mccfr/Normal/Play/Value.lean)
- [ ] [`Normal/Play/Average.lean`](../Mccfr/Normal/Play/Average.lean)
- [ ] [`Normal/Play/Folk.lean`](../Mccfr/Normal/Play/Folk.lean): the core argument.

## 6 · Self-play convergence

- [ ] [`Normal/Game/Regrets.lean`](../Mccfr/Normal/Game/Regrets.lean): the simultaneous update.
- [ ] [`Normal/Game/Solve.lean`](../Mccfr/Normal/Game/Solve.lean): self-play as a `Play`.
- [ ] [`Normal/Game/Convergence.lean`](../Mccfr/Normal/Game/Convergence.lean): **`nash_solve`, the headline**.

## Done check

With all three exercises filled in, this should list only `propext`, `Classical.choice` and `Quot.sound`:

```lean
#print axioms Normal.Game.nash_solve
```
