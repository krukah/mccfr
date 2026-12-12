import Mccfr.Regret.Blackwell
import Mccfr.Normal.Reward.Convergence
import Mccfr.Game.Counterfactual.Decompose
import Mccfr.Extensive.Weighted.Nash
import Mccfr.Extensive.Trace.Converge
import Mccfr.Extensive.Plus.Nash
import Mccfr.Extensive.Linear.Nash
import Mccfr.Extensive.Solve.Regret
import Mccfr.Extensive.Prune.Regret
import Mccfr.Extensive.Trace.Azuma
import Mccfr.Extensive.Outcome.Converge
import Mccfr.Compute.Solve

namespace Statement

/-- **Headline 1.** Regret matching's cumulative regret grows no faster than `√epochs`.

[Hart & Mas-Colell 2000] [Blackwell 1956]. Against any values that spread within `range` at every epoch, every
edge's cumulative regret stays below `range √(|E| epochs)`. -/
theorem
  Regret.cumRegret_le
    {E              : Type*}
    [Fintype E]
    [Nonempty E]
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : Regret.Matched policies counterfactual)
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    Regret.cumRegret policies counterfactual epochs edge ≤ Regret.blackwell E range epochs
  :=
    _root_.Regret.cumRegret_le policies counterfactual matched bounded epochs edge

/-- **Headline 2.** In a matrix game, the average of regret-matching self-play is `ε`-Nash, `ε = O(1 / √epochs)`.

[Freund & Schapire 1999]. For rewards within `bound`, `ε` is the two players' regret bounds over `epochs`. -/
theorem
  Normal.Reward.isNash_solve
    {Row     : Type*}
    {Col     : Type*}
    [Fintype Row]
    [Fintype Col]
    [Nonempty Row]
    [Nonempty Col]
    (reward  : Normal.Reward Row Col)
    {bound   : ℝ}
    (bounded : reward.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    reward.IsNash
      ((Regret.blackwell Row (2 * bound) epochs + Regret.blackwell Col (2 * bound) epochs) / epochs)
      (reward.average epochs).1
      (reward.average epochs).2
  :=
    _root_.Normal.Reward.isNash_solve reward bounded epochs

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- **Headline 3.** Under perfect recall, a deviation's gain is the sum of its counterfactual advantages, infoset by
infoset.

[Zinkevich et al. 2007], Theorem 3, as an equality: what a player gains by deviating to any comparator is the
comparator's advantage on the counterfactual values, summed over the infosets. -/
theorem
  Game.decomposes
    [Fintype I]
    [DecidableEq I]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (past       : Past I)
    (game       : Game I)
  :
    Game.Decomposes comparator strategy player past game
  :=
    _root_.Game.decomposes comparator strategy player past game

/-- **Headline 4.** Vanilla CFR's average strategy is `ε`-Nash, `ε = O(1 / √epochs)`.

[Zinkevich et al. 2007], Theorems 2 to 4. In a two-player zero-sum game with perfect recall and rewards within
`bound`, `ε` is the regret bound over `epochs`. As an audit of these definitions against an independently built
library, the package in `bridge/` compiles every `Game` to an extensive-form game of elazarg/GameTheory, proves that
value, exact Nash, exploitability and counterfactual regret agree there, and restates this theorem and Headline 5
over GameTheory's objects; `bridge/FINDINGS.md` records where the two libraries' definitions differ. -/
theorem
  Extensive.isNash_average
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash (Extensive.regretBound I bound epochs / epochs) (extensive.solve epochs).average
  :=
    _root_.Extensive.isNash_average extensive heads zerosum bounded epochs

/-- **Headline 5.** MCCFR's average strategy has expected exploitability `O(1 / √epochs)`.

[Lanctot et al. 2009], with external sampling. In a two-player zero-sum game with perfect recall and rewards within
`bound`, the expected exploitability is at most the expected bound over `epochs`. The bound is in expectation over
the sampling; Headline 10 is its high-probability form. -/
theorem
  Extensive.mean_exploit_le
    [Fintype I]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.train epochs).mean (fun memory => extensive.exploit memory.average) ≤
    Extensive.expectedBound I bound epochs / epochs
  :=
    _root_.Extensive.mean_exploit_le extensive heads zerosum bounded epochs

/-- **Headline 6.** CFR+'s weighted average strategy is `ε`-Nash under any non-decreasing positive weights;
`ε = O(1 / √epochs)` for the linear average.

[Tammelin et al. 2015], Theorems 1 and 3; [Brown & Sandholm 2019a], Theorem 1. `ε` is the last weight times the
regret bound, over the total weight. Weights `t + 1` give the linear average. -/
theorem
  Extensive.isNash_average_plus
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {weights   : ℕ → ℝ}
    (monotone  : Monotone weights)
    (positive  : 0 < weights 0)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      (weights (epochs - 1) * Extensive.regretBound I bound epochs / ∑ t ∈ Finset.range epochs, weights t)
      (extensive.plus weights epochs).average
  :=
    _root_.Extensive.isNash_average_plus extensive heads zerosum bounded monotone positive epochs

/-- **Headline 7.** Linear CFR's weighted average strategy is `ε`-Nash under any non-negative weights;
`ε = O(1 / √epochs)` at weights `t + 1`.

[Brown & Sandholm 2019a]. `ε` is the root of the squared weights times the one-epoch regret bound, over the total
weight. At weights `t + 1` it is `2 / √3` times vanilla CFR's in the limit. -/
theorem
  Extensive.isNash_average_linear
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {weights   : ℕ → ℝ}
    (semipos   : 0 ≤ weights)
    (epochs    : ℕ)
    (positive  : 0 < ∑ t ∈ Finset.range epochs, weights t)
  :
    extensive.IsNash
      (√(∑ t ∈ Finset.range epochs, weights t ^ 2) * Extensive.regretBound I bound 1 /
       ∑ t ∈ Finset.range epochs, weights t)
      (extensive.linear weights epochs).average
  :=
    _root_.Extensive.isNash_average_linear extensive heads zerosum bounded semipos epochs positive

/-- **Headline 8.** Among any number of players, zero-sum or not, the strategies vanilla CFR played are an
`ε`-coarse correlated equilibrium, `ε = O(1 / √epochs)`.

[Hart & Mas-Colell 2001], [Hart & Mas-Colell 2003]. `ε` is the largest player's regret bound over `epochs`. -/
theorem
  Extensive.isCoarse_empirical
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsCoarse
      ((⨆ player, Extensive.blackwell I bound epochs player) / epochs)
      (Simplex.empirical extensive.played epochs)
  :=
    _root_.Extensive.isCoarse_empirical extensive bounded epochs

/-- **Headline 9.** Pruning is safe: while regret matching cannot take an edge, whatever is played below it changes
no positive regret outside its subtree.

[Brown & Sandholm 2015], Theorem 1. The edge's regret is so negative that `span` epochs of gains within
`upper - lower` cannot make it positive, and its infoset has some positive regret to follow; then for `span` epochs
pruned CFR and vanilla CFR agree on every positive regret outside the edge's subtree. -/
theorem
  Extensive.posPart_regret_prune
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    {choice    : Choice I}
    {upper     : ℝ}
    {lower     : ℝ}
    {span      : ℕ}
    (above     : ∀ strategy, extensive.flow strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.flow strategy choice.1)
    (spread    : lower ≤ upper)
    (slack     : (extensive.solve start).regret choice.1 choice.2 + span * (upper - lower) ≤ 0)
    (live      : ∀ t, t < span → ∃ e, 0 < (extensive.solve (start + t)).regret choice.1 e)
    (epochs    : ℕ)
    (within    : epochs ≤ span)
    (info      : I)
    (outside   : ¬ choice.Below extensive.past info)
  :
    ((extensive.prune choice inside start epochs).regret info)⁺ =
    ((extensive.solve (start + epochs)).regret info)⁺
  :=
    _root_.Extensive.posPart_regret_prune extensive inside start above below spread slack live epochs within info
      outside

/-- **Headline 10.** Except with probability `risk`, MCCFR's average strategy is exploitable by at most
`ε = O(√(log (1 / risk) / epochs))`.

[Farina et al. 2020], Propositions 1 and 2, by Azuma and Hoeffding, with external sampling. `ε` is the confidence
bound over `epochs`. -/
theorem
  Extensive.prob_lt_exploit_le
    [Fintype I]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    {risk      : ℝ}
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    (extensive.train epochs).prob
      (fun memory => Extensive.confidenceBound I bound epochs risk / epochs < extensive.exploit memory.average) ≤
    risk
  :=
    _root_.Extensive.prob_lt_exploit_le extensive heads zerosum bounded epochs risky unit

/-- **Headline 11.** MCCFR with outcome sampling converges like external sampling, `1 / floor` times slower.

[Lanctot et al. 2009], Theorem 5, in expectation. If the exploration reaches every one of a player's own histories
with probability at least `floor`, the expected exploitability is at most Headline 5's bound over `floor`. -/
theorem
  Extensive.mean_exploit_outcome_le
    [Fintype I]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {explore   : Strategy I → Strategy I}
    {floor     : ℝ}
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (explores  : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.learn (extensive.outcome explore) epochs).mean (fun memory => extensive.exploit memory.average) ≤
    Extensive.expectedBound I bound epochs / epochs / floor
  :=
    _root_.Extensive.mean_exploit_outcome_le extensive heads zerosum bounded positive unit explores epochs

/-- **Headline 12.** Exact CFR over the rationals computes the library's CFR, on any game.

[Zinkevich et al. 2007]. When a rational program's infosets and menus are the library's (`lawful`) and its tree
stands for the game (`same`), the memory `Compute.solve` computes, cast to the reals, is `extensive.solve`, in
regret and in weight, at every action of every infoset, after any number of epochs. `Compute.solve` is a program
over `ℚ` with no Mathlib in it; `lake exe kuhn`, `leduc` and `rps` run it. -/
theorem
  Compute.casts_solve
    {I         : Type}
    {E         : Type}
    {P         : Type}
    [Fintype E]
    [Nonempty E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    {rules     : Compute.Rules I E P}
    {tree      : Compute.Tree I E P}
    {extensive : Extensive I}
    (lawful    : rules.Lawful extensive.past)
    (same      : tree.game = extensive.game)
    (epochs    : ℕ)
  :
    (Compute.solve rules tree epochs).Casts (extensive.solve epochs)
  :=
    _root_.Compute.casts_solve lawful same epochs

end Statement
