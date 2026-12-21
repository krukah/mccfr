# Bridge

Compiles every `Game I` to a `GameTheory.Languages.EFG.Game P` (GameTheory at
`8aab006efb7d7242bf1920856443fdfca25f1f43`) and compares definitions there. Value, exact Nash, exploitability,
counterfactual values, regret and the decomposition agree. Where they differ, the bridge proves the relation below;
the counterexamples are worked by hand.

## ε-Nash: ours sums the players' gains, theirs bounds each one

`Extensive.IsNash ε σ` bounds the gains of one deviation per player, summed; `GameTheory.IsεNash` bounds each
player's gain alone. Two players each paid `1` for `b`, at "both play `a`": theirs holds at `1`, ours at `2`.

- `Bridge.isNash_compile_iff`: equal at `ε = 0`.
- `Bridge.isεNash_of_isNash`: ours at `ε` gives theirs at `ε`.
- `Bridge.isNash_of_isεNash`: theirs at `ε` gives ours at `Fintype.card P * ε`; the example shows the factor is needed.

## Perfect recall: ours constrains zero-odds chance edges, theirs does not

`Game.Recalls` quantifies over every chance child; `InformationModel.DecisionRecall` over realized traces only. A
zero-odds edge into an infoset visited twice in a row breaks ours and not theirs.

- `Bridge.remembersAtNode`: their `DecisionRecall` gives our `Recalls` on `Bridge.cutZeroOdds game`, each zero-odds
  edge cut to a leaf paying nothing.
- `Bridge.value_cutZeroOdds`: cutting changes no value. The transferred theorems run CFR on the cut tree.

Their `PerfectRecall` also constrains idle players, who see nothing in the compiled game, so it fails almost
always; `DecisionRecall` is the predicate that matches ours.

## Exploitability

GameTheory has no extensive-form saddle gap. `Bridge.exploit_compile`: `Extensive.exploit σ` is the supremum, over
one replacement policy per player, of the summed `expectedUtility` gains; with two players and zero sum, the saddle
gap.

## Horizon

Their run law takes a horizon; every agreement theorem assumes `Bridge.depth game ≤ horizon`.

## Counterfactual values, regret, decomposition

- `Bridge.sum_weight`: our `Game.counterfactual` is their `counterfactualReachProbability` times our value of the
  child, summed over the infoset's histories. No recall needed.
- `Bridge.counterfactualRegret_compile`: their `counterfactualRegret` for a replacement at one infoset is our
  advantage there, under `DecisionRecall`. Replacements at several infosets are not compared.
- `Bridge.decomposes_compile`: their single-site D48 identity follows from `Game.decomposes`, without their
  common-depth assumption. That our own-reach weight equals their `playerReachProbability` is not proved.
