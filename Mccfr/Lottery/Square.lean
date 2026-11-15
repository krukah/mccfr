import Mccfr.Lottery.Mean
namespace Lottery

variable
  {Value : Type*}

/-- Shifting a measure by `shift` adds `shift²` and the cross term to its mean square. -/
theorem
  mean_add_sq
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
    have expand : ∀ s,
        lottery.odds.density s * (shift + measure (lottery.value s)) ^ 2 =
        shift ^ 2 * lottery.odds.density s +
        2 * shift * (lottery.odds.density s * measure (lottery.value s)) +
        lottery.odds.density s * measure (lottery.value s) ^ 2 := fun s => by ring
    simp only [
        mean,
        expand,
        Finset.sum_add_distrib,
      ← Finset.mul_sum,
        lottery.odds.unitary,
        mul_one
    ]

/-- A centered measure adds its mean square to any shift's square: orthogonality. -/
theorem
  mean_add_sq_of_centered
    (lottery  : Lottery Value)
    (shift    : ℝ)
    {measure  : Value → ℝ}
    (centered : lottery.mean measure = 0)
  :
    lottery.mean (fun v => (shift + measure v) ^ 2) =
    shift ^ 2 +
    lottery.mean (fun v => measure v ^ 2)
  :=
    by
    rw [
      mean_add_sq,
      centered,
      mul_zero,
      add_zero
    ]

/-- The mean size of a measure is at most the root of its mean square. -/
theorem
  mean_abs_le
    (lottery : Lottery Value)
    (measure : Value → ℝ)
  :
    lottery.mean (fun v => |measure v|) ≤ √(lottery.mean fun v => measure v ^ 2)
  :=
    by
    have spread  := lottery.mean_add_sq (-lottery.mean fun v => |measure v|) fun v => |measure v|
    have semipos := lottery.mean_nonneg fun v => sq_nonneg (-(lottery.mean fun v => |measure v|) + |measure v|)
    simp only [sq_abs] at spread
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))

end Lottery
