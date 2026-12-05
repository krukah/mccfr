import Mccfr.Simplex.Mean
namespace Simplex

variable
  {V : Type*}

/-- Shifting a measure by `shift` adds `shift²` and the cross term to its mean square. -/
theorem
  mean_const_add_sq
    (lottery : Simplex V)
    (shift   : ℝ)
    (measure : V → ℝ)
  :
    lottery.mean (fun v => (shift + measure v) ^ 2) =
    shift ^ 2 +
    2 * shift * lottery.mean measure +
    lottery.mean (fun v => measure v ^ 2)
  :=
    by
    calc lottery.mean (fun v => (shift + measure v) ^ 2)
      _ =
        lottery.mean (fun _ => shift ^ 2) +
        (2 * shift) • lottery.mean measure +
        lottery.mean (fun v => measure v ^ 2) := by
        rw [
          ← map_smul,
          ← map_add,
          ← map_add
        ]
        congr 1
        funext v
        simp only [
          Pi.add_apply,
          Pi.smul_apply,
          smul_eq_mul
        ]
        ring
      _ = shift ^ 2 + 2 * shift * lottery.mean measure + lottery.mean (fun v => measure v ^ 2) := by
        rw [
          mean_const,
          smul_eq_mul
        ]

/-- A centered measure adds its mean square to any shift's square: orthogonality. -/
theorem
  mean_const_add_sq_of_mean_eq_zero
    (lottery  : Simplex V)
    (shift    : ℝ)
    {measure  : V → ℝ}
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
    (lottery : Simplex V)
    (measure : V → ℝ)
  :
    lottery.mean (fun v => |measure v|) ≤ √(lottery.mean fun v => measure v ^ 2)
  :=
    by
    have spread  := lottery.mean_const_add_sq (-lottery.mean fun v => |measure v|) fun v => |measure v|
    have semipos := lottery.mean_nonneg fun v => sq_nonneg (-(lottery.mean fun v => |measure v|) + |measure v|)
    simp only [sq_abs] at spread
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))

end Simplex
