import Mccfr.Extensive.Trace.Converge
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  [DecidableEq E]
  {bound : ℝ}

/-- MCCFR with external sampling among any finite number of players, zero-sum or not: draw a run, then one of its
epochs; the strategy played is a coarse correlated equilibrium up to the largest player's rate over `epochs`. -/
theorem
  isCoarse_trace
    (extensive : Extensive I)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsCoarse
      ((⨆ player, rate I bound epochs player) / epochs)
      ((extensive.trace extensive.externalSampling epochs).bind fun run => Simplex.empirical run.played epochs)
  :=
    by
    intro comparator player
    have estimates := extensive.estimates_externalSampling bounded
    simp only [Simplex.mean_bind, Simplex.mean_empirical]
    refine (Simplex.mean_mono _ fun run drawn => div_le_div_of_nonneg_right
      (extensive.sum_deviationGain_le_budget comparator player bounded estimates epochs drawn)
      (Nat.cast_nonneg epochs)).trans ?_
    rw [Simplex.mean_div]
    gcongr
    exact (extensive.mean_budget_le bounded estimates epochs player).trans
      (le_ciSup (Set.finite_range (rate I bound epochs)).bddAbove player)

end Extensive
