import Mccfr.Extensive.CfrPlus.Nash

namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Headline.** CFR+'s weighted average strategy is `ε`-Nash under any non-decreasing positive weights;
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

end Extensive
