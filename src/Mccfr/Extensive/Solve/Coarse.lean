import Mccfr.Extensive.Coarse
import Mccfr.Extensive.Solve.Regret
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]
  [DecidableEq I]

/-- Vanilla CFR among any finite number of players, zero-sum or not: regret matching leaves every player without
regret [Hart & Mas-Colell 2001], so the empirical distribution of the strategies played is a coarse correlated
equilibrium up to the largest player's regret bound over `epochs`. -/
theorem
  isCoarse_empirical
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsCoarse
      ((⨆ player, blackwell I bound epochs player) / epochs)
      (Simplex.empirical extensive.played epochs)
  :=
    isCoarse_empirical_of_le fun comparator player =>
      (extensive.sum_gain_played_le comparator player bounded epochs).trans
      (le_ciSup (Set.finite_range (blackwell I bound epochs)).bddAbove player)

end Extensive
