import Mccfr.Extensive.CfrVanilla
import Mccfr.Extensive.Credit
import Mccfr.Extensive.Coarse
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  (extensive : Extensive I)
  {bound : ℝ}

/-- Vanilla CFR: no fixed deviation gains a player more than its infosets' Blackwell bounds. -/
theorem
  sum_deviationGain_played_le
    (comparator : Strategy I)
    (player     : P)
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, extensive.deviationGain comparator player (extensive.played t) ≤
    blackwell I bound epochs player
  :=
    by
    have spread  := fun info t => extensive.diam_range_counterfactualTable_le (extensive.played t) bounded info
    have matched := fun info =>
      Regret.matched_of_eq_matching (fun t => (extensive.cfrVanilla t).regret info) rfl (fun _ => rfl) fun _ => rfl
    simpa using extensive.sum_mul_deviationGain_le_mul_blackwell comparator player extensive.played (fun _ => 1) epochs
      bounded zero_le_one epochs
      fun info a => by simpa [played] using Regret.cumulativeRegret_le _ _ (matched info) (spread info) epochs a

/-- Vanilla CFR among any finite number of players, zero-sum or not: regret matching leaves every player without
regret [Hart & Mas-Colell 2001], so the empirical distribution of the strategies played is a coarse correlated
equilibrium up to the largest player's regret bound over `epochs`. -/
theorem
  isCoarse_empirical
    (bounded : extensive.game.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    extensive.IsCoarse
      ((⨆ player, blackwell I bound epochs player) / epochs)
      (Simplex.empirical extensive.played epochs)
  :=
    isCoarse_empirical_of_le fun comparator player =>
      (extensive.sum_deviationGain_played_le comparator player bounded epochs).trans
      (le_ciSup (Set.finite_range (blackwell I bound epochs)).bddAbove player)

end Extensive
