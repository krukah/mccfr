import Mccfr.Extensive.Coarse
import Mccfr.Extensive.Trace.Converge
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
  [DecidableEq E]

/-- MCCFR with external sampling among any finite number of players, zero-sum or not: draw a run, then one of its
epochs; the strategy played is a coarse correlated equilibrium up to the largest player's rate over `epochs`. -/
theorem
  isCoarse_trace
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsCoarse
      ((⨆ player, rate I bound epochs player) / epochs)
      ((extensive.trace extensive.sample epochs).bind fun run => Simplex.empirical run.played epochs)
  :=
    by
    intro comparator player
    have samples := extensive.samples_sample bounded
    rw [Simplex.mean_bind]
    simp only [Simplex.mean_empirical]
    calc (extensive.trace extensive.sample epochs).mean
          (fun run => (∑ t ∈ Finset.range epochs, extensive.gain comparator player (run.played t)) / epochs)
      _ ≤ (extensive.trace extensive.sample epochs).mean
          (fun run => extensive.budget bound epochs run player / epochs) :=
        Simplex.mean_mono _ fun run drawn =>
          div_le_div_of_nonneg_right
            (extensive.sum_gain_le_budget comparator player bounded samples epochs drawn)
            (Nat.cast_nonneg epochs)
      _ = (extensive.trace extensive.sample epochs).mean
          (fun run => extensive.budget bound epochs run player) / epochs :=
        Simplex.mean_div _ _ _
      _ ≤ _ :=
        div_le_div_of_nonneg_right
          ((extensive.mean_budget_le bounded samples epochs player).trans
           (le_ciSup (Set.finite_range (rate I bound epochs)).bddAbove player))
          (Nat.cast_nonneg epochs)

end Extensive
