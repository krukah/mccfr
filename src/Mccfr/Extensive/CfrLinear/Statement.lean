import Mccfr.Extensive.CfrLinear.Nash

namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Headline.** Linear CFR's weighted average strategy is `ε`-Nash under any non-negative weights;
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

end Extensive
