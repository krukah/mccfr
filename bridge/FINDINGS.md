# Findings: where the two libraries' definitions differ

The bridge compiles every `Game I` to a `GameTheory.Languages.EFG.Game P` (GameTheory at commit
`8aab006efb7d7242bf1920856443fdfca25f1f43`) and compares definitions on the compiled game. Value, exact Nash and
exploitability agree outright, and so do counterfactual values, regret and the single-site decomposition under
recall. Three definitions do not line up one to one. Neither library was changed; each
entry gives the counterexample and the relation the bridge proves instead.

Counterexamples below are worked by hand, not formalized; the relations named are proved in `Bridge/Bridge/`.

## 1. ε-Nash: ours sums the players' gains, theirs bounds each player's

- Ours, `Extensive.IsNash ε σ`: for every family of deviations, one per player, the gains **summed over the
  players** are at most `ε`.
- Theirs, `GameTheory.IsεNash F u ε σ`: every **single** player's unilateral replacement gains that player at
  most `ε`.

**Counterexample (general sum).** Two players move once each, neither seeing the other; each has edges `a`, `b`,
and each is paid `1` for playing `b` and `0` for `a`, whatever the other does. At the profile "both play `a`"
each player gains exactly `1` by deviating. Theirs: `IsεNash 1` holds. Ours: `IsNash 1` fails, since the two
deviations together gain `2`; `IsNash 2` holds.

**Counterexample (zero sum).** Matching pennies as a tree: player 0 picks `H`/`T`, player 1 picks `H`/`T` without
seeing it, player 0 is paid `+1` on a match and `-1` otherwise. Both play `H` with probability `3/4`. Player 0's
value is `1/4`; its best deviation (always `H`) is worth `1/2`, a gain of `1/4`. Player 1's value is `-1/4`; its
best deviation (always `T`) is worth `1/2`, a gain of `3/4`. Theirs: `IsεNash (3/4)` holds. Ours: `IsNash (3/4)`
fails (the gains sum to `1`); `IsNash 1` holds.

**Proved instead.**
- `Bridge.isNash_compile_iff`: at `ε = 0` they coincide: `extensive.IsNash 0 σ ↔ GameTheory.IsNash (behavioral
  form of the compiled game) (euPreference utility) (behavioral σ)`.
- `Bridge.isεNash_of_isNash`: ours at `ε` implies theirs at `ε`.
- `Bridge.isNash_of_isεNash`: theirs at `ε` implies ours at `Fintype.card P * ε`. The first counterexample shows
  the factor cannot be dropped.

So the transferred theorems conclude GameTheory's `IsεNash` at exactly our `ε` (the stronger direction), and
`Bridge.mean_exploit_mccfrExternal` bounds the supremum of the *summed* gains, which dominates each player's.

## 2. Perfect recall: ours constrains every chance edge, theirs only histories of positive probability

- Ours, `Game.Recalls past seen game`: quantifies over **every** child of a chance node, including edges whose
  odds are `0`.
- Theirs, `InformationModel.DecisionRecall` (and `PerfectRecall`): quantifies over `Trace`s, which hold only
  **realized** transitions (the target is in the support of the step law).

**Counterexample.** `E = {x, y}`. The root is `roll odds child` with `odds x = 1`, `odds y = 0`; `child x` is a
leaf; `child y` is `move i (fun _ => move i (fun _ => leaf 0))`, the same infoset `i` twice in a row. Ours: no
`past` makes `Recalls past (fun _ => [])` hold, since the second visit has seen one more choice than the first.
Theirs: no history enters `child y`, so `DecisionRecall` of the compiled game holds vacuously.

**Proved instead.** `Bridge.remembersAtNode`: GameTheory's `DecisionRecall` on the compiled game gives our `Recalls`
for `Bridge.cutZeroOdds game`, the game with each zero-odds chance edge replaced by a leaf paying nothing.
`Bridge.value_cutZeroOdds`: cutting changes no value, under any strategy. The transferred theorems therefore take
GameTheory's `DecisionRecall` as their recall hypothesis and run CFR on the cut tree (`Bridge.extensive`),
so they cover the counterexample above, which our own headlines do not.

**Which of their recall predicates.** Their headline `PerfectRecall` also constrains information states at which
a player does not move. In the compiled game a player who is not the mover sees nothing (`none`), so two
histories where it has played differently and is now idle share an information state, and `PerfectRecall` fails
for nearly every game. That is a property of this compilation, not a disagreement: their own `DecisionRecall`
("recall only where a player can act, which suffices wherever recall is used at decisions") is the predicate
that corresponds to ours, and it is the one the bridge uses.

## 3. Exploitability: GameTheory has no extensive-form saddle gap to match

GameTheory defines no exploitability or saddle gap for extensive forms. "Saddle gap" appears only in theorem
names for matrix games (`GameTheory.MatrixGame.saddleGap_eq_externalRegret_add`), as the expression
`expectedPayoff A (pure row) colMarginal - expectedPayoff A rowMarginal (pure col)`, which that theorem shows is
the sum of the two players' unilateral gains.

**Proved instead.** `Bridge.exploit_compile`: our `Extensive.exploit σ` equals the supremum, over one
replacement behavioral policy per player, of the sum over players of
`expectedUtility (update profile who replacement) - expectedUtility profile` in GameTheory's own vocabulary. With
two players and zero sum this is the saddle gap `max_x u(x, σ₁) - min_y u(σ₀, y)`.

## 4. Histories are fuelled; our value is structural

Their run law takes a horizon (`runBehavioral profile horizon`). Every agreement theorem carries
`depth game ≤ horizon`, with `Bridge.depth` the longest path to a leaf; below that horizon their expected
utility reads `0` at unfinished histories and does not equal our value. This is a parameter to supply, not a
disagreement.

## 5. Counterfactual values agree; the scope of the comparison

No disagreement was found. For the record, what is compared and under which hypotheses:

- **Reach weighting is the same.** `Bridge.sum_weight` (no recall needed): our `Game.counterfactual σ p 1 info a` is
  the sum, over GameTheory's histories at the infoset, of their `counterfactualReachProbability` (chance and the
  other players, never `p`) times our value of the node the edge leads to. Histories through a zero-odds chance
  edge do not exist on their side and carry reach `0` on ours.
- **Regret.** `Bridge.counterfactualRegret_compile` compares their `counterfactualRegret` for a replacement
  policy that differs from the profile **at one infoset** with our advantage `(π - σ info) ⬝ counterfactual` there.
  It needs their `DecisionRecall`: without it their continuation re-enters the infoset under the replacement, where
  ours keeps `σ` below the edge. For a replacement that differs at several infosets the two quantities are different
  objects (theirs evaluates the whole replaced continuation, ours is local by definition); the bridge does not
  compare them.
- **Decomposition.** Their D48 theorem (`rootGain_eq_ownReach_mul_counterfactualRegret`) is single-site and assumes
  the infoset's histories share one depth; whole policies are reached by telescoping a chain of such sites. Ours
  (`Game.decomposes`) is one identity over all infosets, weighted by the comparator's own reach, with no depth
  assumption. `Bridge.decomposes_compile` derives their single-site identity from ours on every compiled game with
  decision recall, **without** common depth; the own-reach factor is spelled as our reach of the infoset's past
  under the replacement (`(strategy game (update profile who alternative)).reach (past game info)`), which is the
  weighting D48 prescribes. That this equals their `playerReachProbability` along a history of the fiber is not
  proved in the bridge.
