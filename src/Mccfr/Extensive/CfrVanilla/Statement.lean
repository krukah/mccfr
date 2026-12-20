import Mccfr.Extensive.CfrVanilla.Regret

namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Headline.** Among any number of players, zero-sum or not, the strategies vanilla CFR played are an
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

end Extensive
