import Mccfr.Extensive.Trace.Budget
import Mccfr.Extensive.Trace.Confidence
import Mccfr.Extensive.Trace.Moment
import Mccfr.Extensive.Weighted.Exploit
import Mccfr.Simplex.Prob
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

/-- An exponential of a size is at most the exponentials of both signs together. -/
theorem
  exp_mul_abs_le
    (scale : ℝ)
    (value : ℝ)
  :
    Real.exp (scale * |value|) ≤ Real.exp (scale * value) + Real.exp (-scale * value)
  :=
    by
    obtain same | flipped := abs_choice value
    · rw [same]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [
        flipped,
        mul_neg,
        ← neg_mul
      ]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- Every edge's noise, both signs, has moment generating functions summing below the Gaussians'. -/
theorem
  mean_sum_exp_noise_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (scale     : ℝ)
    (epochs    : ℕ)
  :
    (extensive.trace sampler epochs).mean (fun run => ∑ choice : Choice I,
      (Real.exp ( scale * extensive.noise epochs run choice.1 choice.2) +
       Real.exp (-scale * extensive.noise epochs run choice.1 choice.2))) ≤
    Fintype.card (Choice I) * (2 * Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epochs))
  :=
    by
    have even  : (-scale * (4 * bound)) ^ 2 = (scale * (4 * bound)) ^ 2 := by ring
    have upper := fun choice : Choice I => extensive.mean_exp_noise_le bounded samples choice.1 choice.2   scale  epochs
    have lower := fun choice : Choice I => extensive.mean_exp_noise_le bounded samples choice.1 choice.2 (-scale) epochs
    rw [even] at lower
    simp only [
      ← Finset.sum_fn,
      map_sum
    ]
    calc _
      _ ≤ ∑ _ : Choice I,
          (Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epochs) +
           Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epochs)) :=
        Finset.sum_le_sum fun choice _ =>
          (map_add (extensive.trace sampler epochs).mean
            (fun run => Real.exp ( scale * extensive.noise epochs run choice.1 choice.2))
            (fun run => Real.exp (-scale * extensive.noise epochs run choice.1 choice.2))).trans_le
          (add_le_add (upper choice) (lower choice))
      _ = Fintype.card (Choice I) * (2 * Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epochs)) := by
        simp only [
          Finset.sum_const,
          Finset.card_univ,
          nsmul_eq_mul,
          two_mul
        ]

/-- Chernoff's bound, over every edge and both signs: some noise exceeds `level` with probability at most the
Gaussians' moment generating functions over `exp (scale * level)`, for any `scale`. -/
theorem
  prob_lt_abs_noise_le_div_exp
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    {scale     : ℝ}
    (semipos   : 0 ≤ scale)
    (level     : ℝ)
    (epochs    : ℕ)
  :
    (extensive.trace sampler epochs).prob
      (fun run => ∃ choice : Choice I, level < |extensive.noise epochs run choice.1 choice.2|) ≤
    Fintype.card (Choice I) * (2 * Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epochs)) / Real.exp (scale * level)
  :=
    by
    have markov := (extensive.trace sampler epochs).mul_prob_le_mean
      (measure := fun run => ∑ choice : Choice I,
        (Real.exp ( scale * extensive.noise epochs run choice.1 choice.2) +
         Real.exp (-scale * extensive.noise epochs run choice.1 choice.2)))
      (fun run => Finset.sum_nonneg fun choice _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (Real.exp (scale * level))
    rw [
      le_div_iff₀ (Real.exp_pos _),
      mul_comm
    ]
    refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)).trans
      (markov.trans (extensive.mean_sum_exp_noise_le bounded samples scale epochs))
    refine Simplex.prob_mono _ fun run _ ⟨choice, loud⟩ => ?_
    calc Real.exp (scale * level)
      _ ≤ Real.exp (scale * |extensive.noise epochs run choice.1 choice.2|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left loud.le semipos)
      _ ≤ _ :=
        exp_mul_abs_le scale _
      _ ≤ _ :=
        Finset.single_le_sum
          (f := fun choice : Choice I =>
            Real.exp ( scale * extensive.noise epochs run choice.1 choice.2) +
            Real.exp (-scale * extensive.noise epochs run choice.1 choice.2))
          (fun choice _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
          (Finset.mem_univ choice)

/-- The scale that makes Chernoff's exponent least: a Gaussian of variance `range² span` leaves `-log` at the
deviation `range √(2 span log)`, written `range * root`. -/
theorem
  sq_div_two_mul_sub_eq_neg
    {range    : ℝ}
    {span     : ℝ}
    {log      : ℝ}
    {root     : ℝ}
    (positive : range ≠ 0)
    (elapsed  : span ≠ 0)
    (squared  : root ^ 2 = 2 * span * log)
  :
    (root / span / range * range) ^ 2 / 2 * span - root / span / range * (range * root) = -log
  :=
    by
    have ratio := div_mul_cancel₀  root         elapsed
    have unit  := div_mul_cancel₀ (root / span) positive
    have cross : root / span * root = (root / span) ^ 2 * span := by
      rw [
        sq,
        mul_assoc,
        ratio
      ]
    have twice : (root / span) ^ 2 * span = 2 * log := by
      refine mul_right_cancel₀ elapsed ?_
      calc (root / span) ^ 2 * span * span
        _ = (root / span * span) ^ 2 := by ring
        _ = 2 * span * log           := by rw [ratio, squared]
        _ = 2 * log * span           := by ring
    rw [
      ← mul_assoc,
      unit,
      cross
    ]
    linarith

/-- Chernoff's bound at the deviation gives back the risk: it was split over every edge and both signs. -/
theorem
  mul_exp_neg_log
    {count  : ℝ}
    {risk   : ℝ}
    (some   : 0 < count)
    (risky  : 0 < risk)
  :
    count * (2 * Real.exp (-Real.log (2 * count / risk))) = risk
  :=
    by
    rw [
      Real.exp_neg,
      Real.exp_log (div_pos (by linarith) risky),
      inv_div,
      ← mul_assoc,
      mul_comm _ 2
    ]
    exact mul_div_cancel₀ risk (by linarith)

/-- At the least scale and the deviation `range √(2 span log (2 count / risk))`, Chernoff's bound over `count`
edges and both signs is exactly `risk`. -/
theorem
  mul_exp_div_exp_eq
    {count    : ℝ}
    {risk     : ℝ}
    {range    : ℝ}
    {span     : ℝ}
    (many     : 1 ≤ count)
    (risky    : 0 < risk)
    (unit     : risk ≤ 1)
    (positive : 0 < range)
    (elapsed  : 0 < span)
  :
    count *
    (2 * Real.exp ((√(2 * span * Real.log (2 * count / risk)) / span / range * range) ^ 2 / 2 * span)) /
    Real.exp (√(2 * span * Real.log (2 * count / risk)) / span / range *
      (range * √(2 * span * Real.log (2 * count / risk)))) =
    risk
  :=
    by
    have wide    : 0 ≤ Real.log (2 * count / risk) := Real.log_nonneg ((one_le_div risky).mpr (by linarith))
    have squared := Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two elapsed.le) wide)
    rw [
      mul_div_assoc,
      mul_div_assoc,
      ← Real.exp_sub,
      sq_div_two_mul_sub_eq_neg positive.ne' elapsed.ne' squared
    ]
    exact mul_exp_neg_log (by linarith) risky

/-- Azuma–Hoeffding, over every edge and both signs: except with probability `risk`, no edge's noise exceeds
`4 bound √(2 epochs log (2 edges / risk))`. -/
theorem
  prob_lt_abs_noise_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (positive  : 0 < bound)
    (epochs    : ℕ)
    [NeZero epochs]
    {risk      : ℝ}
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    (extensive.trace sampler epochs).prob
      (fun run => ∃ choice : Choice I,
        4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk)) <
        |extensive.noise epochs run choice.1 choice.2|) ≤
    risk
  :=
    by
    have quartic : 0 < 4 * bound := by linarith
    have elapsed : (0 : ℝ) < epochs := Nat.cast_pos.mpr (NeZero.pos epochs)
    obtain none | some := Nat.eq_zero_or_pos (Fintype.card (Choice I))
    · refine (extensive.prob_lt_abs_noise_le_div_exp bounded samples le_rfl _ epochs).trans ?_
      rw [none]
      simpa using risky.le
    · refine (extensive.prob_lt_abs_noise_le_div_exp bounded samples
        (scale := √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk)) / epochs / (4 * bound))
        (div_nonneg (div_nonneg (Real.sqrt_nonneg _) elapsed.le) quartic.le) _ epochs).trans (le_of_eq ?_)
      exact mul_exp_div_exp_eq (Nat.one_le_cast.mpr some) risky unit quartic elapsed

end Extensive
