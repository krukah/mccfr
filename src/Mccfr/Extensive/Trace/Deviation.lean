import Mccfr.Extensive
namespace Extensive

variable
  (I : Type*)
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]

/-- Each edge's Azuma–Hoeffding deviation at `risk`, the risk split over every edge and both signs. -/
noncomputable def
  deviation
    (bound  : ℝ)
    (epochs : ℕ)
    (risk   : ℝ)
  :
    ℝ
  :=
    4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk))

theorem
  deviation_nonneg
    {bound   : ℝ}
    (semipos : 0 ≤ bound)
    (epochs  : ℕ)
    (risk    : ℝ)
  :
    0 ≤ deviation I bound epochs risk
  :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)

/-- At the deviation, Azuma–Hoeffding's exponent over `epochs` steps within `4 bound` is the log of the edges and
signs over the risk they share. -/
theorem
  neg_sq_deviation_div
    {bound    : ℝ}
    (positive : 0 < bound)
    (epochs   : ℕ)
    [NeZero epochs]
    {risk     : ℝ}
    (wide     : 0 ≤ Real.log (2 * Fintype.card (Choice I) / risk))
  :
    -deviation I bound epochs risk ^ 2 / (2 * (epochs * (4 * bound) ^ 2)) =
    -Real.log (2 * Fintype.card (Choice I) / risk)
  :=
    by
    have elapsed : (0 : ℝ) < epochs := Nat.cast_pos.mpr (NeZero.pos epochs)
    rw [
      deviation,
      mul_pow,
      Real.sq_sqrt (by positivity)
    ]
    field_simp

/-- At the deviation, the two-sided Azuma–Hoeffding tails of every edge add up to at most `risk`. -/
theorem
  card_mul_two_mul_exp_le
    {bound    : ℝ}
    (positive : 0 < bound)
    (epochs   : ℕ)
    [NeZero epochs]
    {risk     : ℝ}
    (risky    : 0 < risk)
    (unit     : risk ≤ 1)
  :
    Fintype.card (Choice I) * (2 * Real.exp (-deviation I bound epochs risk ^ 2 / (2 * (epochs * (4 * bound) ^ 2)))) ≤
    risk
  :=
    by
    obtain empty | many := Nat.eq_zero_or_pos (Fintype.card (Choice I))
    · simp [
        empty,
        risky.le
      ]
    have count : (1 : ℝ) ≤ Fintype.card (Choice I) := Nat.one_le_cast.mpr many
    rw [
      neg_sq_deviation_div I positive epochs (Real.log_nonneg ((one_le_div risky).mpr (by linarith))),
      Real.exp_neg,
      Real.exp_log (by positivity)
    ]
    field_simp
    exact le_rfl

end Extensive
