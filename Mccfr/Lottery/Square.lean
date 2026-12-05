import Mccfr.Lottery.Mean
namespace Lottery

variable
  {Value : Type*}

/-- Shifting a measure by `shift` adds `shift²` and the cross term to its mean square. -/
theorem
  mean_const_add_sq
    (lottery : Lottery Value)
    (shift   : ℝ)
    (measure : Value → ℝ)
  :
    lottery.mean (fun v => (shift + measure v) ^ 2) =
    shift ^ 2 +
    2 * shift * lottery.mean measure +
    lottery.mean (fun v => measure v ^ 2)
  :=
    by
    calc lottery.mean (fun v => (shift + measure v) ^ 2)
      _ = lottery.mean (fun v => shift ^ 2 + (2 * shift * measure v + measure v ^ 2)) := by
        congr 1
        funext v
        ring
      _ = shift ^ 2 + 2 * shift * lottery.mean measure + lottery.mean (fun v => measure v ^ 2) := by
        rw [
          mean_const_add,
          mean_add,
          mean_const_mul,
          add_assoc
        ]

/-- A centered measure adds its mean square to any shift's square: orthogonality. -/
theorem
  mean_const_add_sq_of_mean_eq_zero
    (lottery  : Lottery Value)
    (shift    : ℝ)
    {measure  : Value → ℝ}
    (centered : lottery.mean measure = 0)
  :
    lottery.mean (fun v => (shift + measure v) ^ 2)
    =                                    shift ^ 2 +
    lottery.mean (fun v =>          measure v  ^ 2)
  :=
    by
    rw [
      mean_const_add_sq,
      centered,
      mul_zero,
      add_zero
    ]

/-- The mean size of a measure is at most the root of its mean square. -/
theorem
  mean_abs_le_sqrt_mean_sq
    (lottery : Lottery Value)
    (measure : Value → ℝ)
  :
    lottery.mean (fun v => |measure v|) ≤ √(lottery.mean fun v => measure v ^ 2)
  :=
    by
    have spread  := lottery.mean_const_add_sq (-lottery.mean fun v => |measure v|) fun v => |measure v|
    have semipos := lottery.mean_nonneg fun v => sq_nonneg (-(lottery.mean fun v => |measure v|) + |measure v|)
    simp only [sq_abs] at spread
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))

end Lottery
