import Mccfr.Extensive.Coarse
import Mccfr.Extensive.Weighted.Nash
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Between two players at zero sum, a coarse correlated equilibrium of the epochs is worth a Nash equilibrium:
the weighted average of the strategies played is Nash up to twice its `epsilon`. -/
theorem
  isNash_average_of_isCoarse
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {epochs     : ℕ}
    [NeZero epochs]
    {epsilon    : ℝ}
    (heads      : HeadsUp P)
    (zerosum    : extensive.game.Zerosum)
    (weighted   : extensive.Weighted memory strategies epochs)
    (coarse     : extensive.IsCoarse epsilon (Simplex.empirical strategies epochs))
  :
    extensive.IsNash (2 * epsilon) memory.average
  :=
    by
    have positive : (0 : ℝ) < epochs := Nat.cast_pos.mpr (NeZero.pos epochs)
    have nash     := isNash_average_of_weighted heads zerosum weighted (fun _ => epsilon * epochs)
      fun comparator player => by
        have drawn := coarse comparator player
        rw [Simplex.mean_empirical] at drawn
        exact (div_le_iff₀ positive).mp drawn
    rw [
      Finset.sum_const,
      Finset.card_univ,
      heads,
      nsmul_eq_mul,
      ← mul_assoc,
      mul_div_cancel_right₀ _ positive.ne'
    ] at nash
    exact nash

end Extensive
