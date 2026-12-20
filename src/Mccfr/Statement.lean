import Mccfr.Normal.Reward.Convergence
import Mccfr.Extensive.CfrPlus.Nash
import Mccfr.Extensive.CfrLinear.Nash
import Mccfr.Extensive.CfrPruning.Regret
import Mccfr.Extensive.OutcomeSampling.Converge
import Mccfr.Compute.CfrVanilla

namespace Statement

/-- **Headline 1.** Regret matching's cumulative regret grows no faster than `√epochs`.

[Hart & Mas-Colell 2000] [Blackwell 1956]. Against any values that spread within `range` at every epoch, every
edge's cumulative regret stays below `range √(|E| epochs)`. -/
theorem
  regret_matching_cumulativeRegret_le
    {E              : Type*}
    {range          : ℝ}
    [Fintype E]
    [Nonempty E]
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : Regret.Matched policies counterfactual)
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    let ε      := Regret.blackwell E range epochs
    let regret := Regret.cumulativeRegret policies counterfactual epochs edge
    regret ≤ ε
  :=
    Regret.cumulativeRegret_le policies counterfactual matched bounded epochs edge

/-- **Headline 2.** In a matrix game, the average of regret-matching self-play is `ε`-Nash, `ε = O(1 / √epochs)`.

[Freund & Schapire 1999]. For rewards within `bound`, `ε` is the two players' regret bounds over `epochs`. -/
theorem
  self_play_nash
    {Row     : Type*}
    {Col     : Type*}
    {bound   : ℝ}
    [Fintype Row]
    [Fintype Col]
    [Nonempty Row]
    [Nonempty Col]
    (reward  : Normal.Reward Row Col)
    (bounded : reward.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    let ε   := (Regret.blackwell Row (2 * bound) epochs + Regret.blackwell Col (2 * bound) epochs) / epochs
    let row := (reward.averageStrategy epochs).1
    let col := (reward.averageStrategy epochs).2
    reward.IsNash ε row col
  :=
    Normal.Reward.isNash_selfPlay reward bounded epochs

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Headline 3.** Under perfect recall, a deviation's gain is the sum of its counterfactual advantages, infoset by
infoset.

[Zinkevich et al. 2007], Theorem 3, as an equality: what a player gains by deviating to any comparator is the
comparator's advantage on the counterfactual values, summed over the infosets. -/
theorem
  regret_decomposition
    [Fintype I]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (past       : InfosetPast I)
    (game       : Game I)
  :
    Game.Decomposes comparator strategy player past game
  :=
    Game.decomposes comparator strategy player past game

/-- **Headline 4.** Vanilla CFR's average strategy is `ε`-Nash, `ε = O(1 / √epochs)`.

[Zinkevich et al. 2007], Theorems 2 to 4. In a two-player zero-sum game with perfect recall and rewards within `bound`,
`ε` is the regret bound over `epochs`. As an audit of these definitions against an independently built library, the
package in `bridge/` compiles every `Game` to an extensive-form game of elazarg/GameTheory, proves that value, exact
Nash, exploitability and counterfactual regret agree there, and restates this theorem and
`mccfr_external_exploit_in_expectation` over GameTheory's objects; `bridge/FINDINGS.md` records where the two libraries'
definitions differ. -/
theorem
  cfr_vanilla_nash
    {bound     : ℝ}
    [Fintype I]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε       := Extensive.summedBlackwell I bound epochs / epochs
    let average := (extensive.cfrVanilla epochs).averageStrategy
    extensive.IsNash ε average
  :=
    Extensive.isNash_averageStrategy extensive heads zerosum bounded epochs

/-- **Headline 5.** MCCFR's average strategy has expected exploitability `O(1 / √epochs)`.

[Lanctot et al. 2009], with external sampling. In a two-player zero-sum game with perfect recall and rewards within
`bound`, the expected exploitability is at most the expected bound over `epochs`. The bound is in expectation over
the sampling; `mccfr_external_exploit_with_high_probability` is its high-probability form. -/
theorem
  mccfr_external_exploit_in_expectation
    {bound     : ℝ}
    [Fintype I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate I bound epochs / epochs
    let runs           := extensive.mccfrExternal epochs
    let exploitability := fun memory => extensive.exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    Extensive.mean_exploit_le extensive heads zerosum bounded epochs

/-- **Headline 6.** CFR+'s weighted average strategy is `ε`-Nash under any non-decreasing positive weights;
`ε = O(1 / √epochs)` for the linear average.

[Tammelin et al. 2015], Theorems 1 and 3; [Brown & Sandholm 2019a], Theorem 1. `ε` is the last weight times the
regret bound, over the total weight. Weights `t + 1` give the linear average. -/
theorem
  cfr_plus_nash
    {bound     : ℝ}
    {weights   : ℕ → ℝ}
    [Fintype I]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (monotone  : Monotone weights)
    (positive  : 0 < weights 0)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε       :=
      weights (epochs - 1) * Extensive.summedBlackwell I bound epochs / ∑ t ∈ Finset.range epochs, weights t
    let average := (extensive.cfrPlus weights epochs).averageStrategy
    extensive.IsNash ε average
  :=
    Extensive.isNash_averageStrategy_cfrPlus extensive heads zerosum bounded monotone positive epochs

/-- **Headline 7.** Linear CFR's weighted average strategy is `ε`-Nash under any non-negative weights;
`ε = O(1 / √epochs)` at weights `t + 1`.

[Brown & Sandholm 2019a]. `ε` is the root of the squared weights times the one-epoch regret bound, over the total
weight. At weights `t + 1` it is `2 / √3` times vanilla CFR's in the limit. -/
theorem
  cfr_linear_nash
    {bound     : ℝ}
    {weights   : ℕ → ℝ}
    [Fintype I]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (semipos   : 0 ≤ weights)
    (epochs    : ℕ)
    (positive  : 0 < ∑ t ∈ Finset.range epochs, weights t)
  :
    let ε       :=
      √(∑ t ∈ Finset.range epochs, weights t ^ 2) * Extensive.summedBlackwell I bound 1 /
        ∑ t ∈ Finset.range epochs, weights t
    let average := (extensive.cfrLinear weights epochs).averageStrategy
    extensive.IsNash ε average
  :=
    Extensive.isNash_averageStrategy_cfrLinear extensive heads zerosum bounded semipos epochs positive

/-- **Headline 8.** Among any number of players, zero-sum or not, the strategies vanilla CFR played are an
`ε`-coarse correlated equilibrium, `ε = O(1 / √epochs)`.

[Hart & Mas-Colell 2001], [Hart & Mas-Colell 2003]. `ε` is the largest player's regret bound over `epochs`. -/
theorem
  cfr_vanilla_coarse_correlated
    {bound     : ℝ}
    [Fintype I]
    (extensive : Extensive I)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε      := (⨆ player, Extensive.blackwell I bound epochs player) / epochs
    let played := Simplex.empirical extensive.played epochs
    extensive.IsCoarse ε played
  :=
    Extensive.isCoarse_empirical extensive bounded epochs

/-- **Headline 9.** Pruning is safe: while regret matching cannot take an edge, whatever is played below it changes
no positive regret outside its subtree.

[Brown & Sandholm 2015], Theorem 1. The edge's regret is so negative that `span` epochs of gains within
`upper - lower` cannot make it positive, and its infoset has some positive regret to follow; then for `span` epochs
pruned CFR and vanilla CFR agree on every positive regret outside the edge's subtree. -/
theorem
  cfr_pruning_safe
    {choice    : Choice I}
    {upper     : ℝ}
    {lower     : ℝ}
    {span      : ℕ}
    [DecidableEq E]
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    (above     : ∀ strategy, extensive.counterfactualTable strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.counterfactualTable strategy choice.1)
    (spread    : lower ≤ upper)
    (slack     : (extensive.cfrVanilla start).regret choice.1 choice.2 + span * (upper - lower) ≤ 0)
    (live      : ∀ t, t < span → ∃ e, 0 < (extensive.cfrVanilla (start + t)).regret choice.1 e)
    (epochs    : ℕ)
    (within    : epochs ≤ span)
    (info      : I)
    (outside   : ¬ choice.Below extensive.past info)
  :
    let pruned  := extensive.cfrPruning choice inside start epochs
    let vanilla := extensive.cfrVanilla (start + epochs)
    (pruned.regret info)⁺ = (vanilla.regret info)⁺
  :=
    Extensive.posPart_regret_cfrPruning extensive inside start above below spread slack live epochs within info
      outside

/-- **Headline 10.** Except with probability `risk`, MCCFR's average strategy is exploitable by at most
`ε = O(√(log (1 / risk) / epochs))`.

[Farina et al. 2020], Propositions 1 and 2, by Azuma and Hoeffding, with external sampling. `ε` is the confidence
bound over `epochs`. -/
theorem
  mccfr_external_exploit_with_high_probability
    {bound     : ℝ}
    {risk      : ℝ}
    [Fintype I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    let ε              := Extensive.summedConfidence I bound epochs risk / epochs
    let runs           := extensive.mccfrExternal epochs
    let exploitability := fun memory => extensive.exploit memory.averageStrategy
    runs.prob (fun memory => ε < exploitability memory) ≤ risk
  :=
    Extensive.prob_lt_exploit_le extensive heads zerosum bounded epochs risky unit

/-- **Headline 11.** MCCFR with outcome sampling converges like external sampling, `1 / floor` times slower.

[Lanctot et al. 2009], Theorem 5, in expectation. If the exploration reaches every one of a player's own histories with
probability at least `floor`, the expected exploitability is at most `mccfr_external_exploit_in_expectation`'s bound
over `floor`. -/
theorem
  mccfr_outcome_exploit_in_expectation
    {bound     : ℝ}
    {explore   : Strategy I → Strategy I}
    {floor     : ℝ}
    [Fintype I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (explores  : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate I bound epochs / epochs / floor
    let runs           := extensive.mccfr (extensive.outcomeSampling explore) epochs
    let exploitability := fun memory => extensive.exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    Extensive.mean_exploit_outcomeSampling_le extensive heads zerosum bounded positive unit explores epochs

/-- **Headline 12.** Exact CFR over the rationals computes the library's CFR, on any game.

[Zinkevich et al. 2007]. When a rational program's infosets and menus are the library's (`lawful`) and its tree
stands for the game (`same`), the memory `Compute.cfrVanilla` computes, cast to the reals, is `extensive.cfrVanilla`, in
regret and in weight, at every action of every infoset, after any number of epochs. `Compute.cfrVanilla` is a program
over `ℚ` with no Mathlib in it; `lake exe kuhn`, `leduc` and `rps` run it. -/
theorem
  cfr_vanilla_exact
    {I         : Type}
    {E         : Type}
    {P         : Type}
    [Nonempty E]
    [Info I E P]
    [DecidableEq E]
    {rules     : Compute.Rules I E P}
    {tree      : Compute.Tree I E P}
    {extensive : Extensive I}
    (lawful    : rules.Lawful extensive.past)
    (same      : tree.game = extensive.game)
    (epochs    : ℕ)
  :
    let exact := Compute.cfrVanilla rules tree epochs
    let real  := extensive.cfrVanilla epochs
    exact.Casts real
  :=
    Compute.casts_cfrVanilla lawful same epochs

end Statement
