import Mccfr.Simplex.Support
namespace Simplex

variable
  {V : Type*}

/-- On `[-range, range]` the exponential lies below its chord. -/
theorem
  exp_mul_le_cosh_add
    {value   : ℝ}
    {range   : ℝ}
    (bounded : |value| ≤ range)
    (scale   : ℝ)
  :
    Real.exp (scale * value) ≤ Real.cosh (scale * range) + Real.sinh (scale * range) / range * value
  :=
    by
    obtain flat | positive := ((abs_nonneg value).trans bounded).eq_or_lt
    · simp [abs_nonpos_iff.mp (flat ▸ bounded)]
    · have curved := Real.exp_mul_le_cosh_add_mul_sinh (t := value / range)
        (by simpa [abs_div, abs_of_pos positive, div_le_one positive]) (scale * range)
      rw [
        div_mul_comm,
        mul_div_cancel_right₀ _ positive.ne'
      ] at curved
      exact curved.trans_eq (by ring)

/-- Hoeffding's lemma: a centered measure within `range` of zero has the moment generating function of a Gaussian
of that deviation, at most. The exponential lies below its chord, and the chord's mean is a `cosh`. -/
theorem
  mean_exp_le
    (lottery  : Simplex V)
    {measure  : V → ℝ}
    {range    : ℝ}
    (centered : lottery.mean measure = 0)
    (bounded  : ∀ v ∈ lottery.support, |measure v| ≤ range)
    (scale    : ℝ)
  :
    lottery.mean (fun v => Real.exp (scale * measure v)) ≤ Real.exp ((scale * range) ^ 2 / 2)
  :=
    by
    calc lottery.mean (fun v => Real.exp (scale * measure v))
      _ ≤ lottery.mean (fun v => Real.cosh (scale * range) + Real.sinh (scale * range) / range * measure v) :=
        lottery.mean_mono fun v drawn => exp_mul_le_cosh_add (bounded v drawn) scale
      _ = Real.cosh (scale * range) := by
        simp [
          mean_const_add,
          mean_const_mul,
          centered
        ]
      _ ≤ Real.exp ((scale * range) ^ 2 / 2) :=
        Real.cosh_le_exp_half_sq (scale * range)

end Simplex
