import Mccfr.Simplex.Outcome.Law
import Mccfr.Extensive.Trace.Noise
import Mccfr.Extensive.Trace.Deviation
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  {extensive : Extensive I}
  {sampler : Sampler I}
  {bound : ℝ}

/-- Each edge's noise after `epochs` is sub-Gaussian under the law of the runs, of variance `epochs (4 bound)²`:
the exponential supermartingale, read as Mathlib's moment generating function. -/
theorem
  hasSubgaussianMGF_noise
    (bounded : extensive.game.Bounded bound)
    (samples : extensive.Samples bound sampler)
    (info    : I)
    (edge    : Menu info)
    (epochs  : ℕ)
  :
    ProbabilityTheory.HasSubgaussianMGF (fun draw => extensive.noise epochs draw.value info edge)
      (Real.toNNReal (epochs * (4 * bound) ^ 2)) (extensive.trace sampler epochs).law
  :=
    by
    refine ⟨fun _ => MeasureTheory.Integrable.of_finite, fun scale => ?_⟩
    have mean : MeasureTheory.integral (extensive.trace sampler epochs).law
        (fun draw => Real.exp (scale * extensive.noise epochs draw.value info edge)) =
        (extensive.trace sampler epochs).mean (fun run => Real.exp (scale * extensive.noise epochs run info edge)) :=
      Simplex.integral_law _ fun run => Real.exp (scale * extensive.noise epochs run info edge)
    simp only [ProbabilityTheory.mgf]
    rw [
      mean,
      Real.coe_toNNReal _ (by positivity)
    ]
    refine (extensive.mean_exp_noise_le bounded samples info edge scale epochs).trans_eq (congrArg Real.exp ?_)
    ring

/-- Chernoff's bound for one edge, both signs: its noise after `epochs` exceeds `level` in size with probability at
most `2 exp (-level² / (2 epochs (4 bound)²))`. -/
theorem
  measureReal_le_abs_noise_le
    (bounded : extensive.game.Bounded bound)
    (samples : extensive.Samples bound sampler)
    (info    : I)
    (edge    : Menu info)
    (epochs  : ℕ)
    {level   : ℝ}
    (semipos : 0 ≤ level)
  :
    (extensive.trace sampler epochs).law.real
      (Set.ofPred fun draw => level ≤ |extensive.noise epochs draw.value info edge|) ≤
    2 * Real.exp (-level ^ 2 / (2 * (epochs * (4 * bound) ^ 2)))
  :=
    by
    have gaussian := hasSubgaussianMGF_noise bounded samples info edge epochs
    have variance : (Real.toNNReal (epochs * (4 * bound) ^ 2) : ℝ) = epochs * (4 * bound) ^ 2 :=
      Real.coe_toNNReal _ (by positivity)
    have above    := gaussian.measure_ge_le semipos
    have below    := gaussian.neg.measure_ge_le semipos
    simp only [
      variance,
      Pi.neg_apply
    ] at above below
    refine (MeasureTheory.measureReal_mono
      (s₂ := Set.union (Set.ofPred fun draw => level ≤  extensive.noise epochs draw.value info edge)
                       (Set.ofPred fun draw => level ≤ -extensive.noise epochs draw.value info edge))
      (fun draw within => ?_) (MeasureTheory.measure_ne_top _ _)).trans
      ((MeasureTheory.measureReal_union_le _ _).trans (by linarith))
    rw [Set.mem_ofPred_eq] at within
    obtain sum | sum := le_abs'.mp within
    · exact Or.inr (le_neg_of_le_neg sum)
    · exact Or.inl sum

variable
  [Fintype I]

/-- Azuma–Hoeffding, over every edge and both signs: except with probability `risk`, no edge's noise exceeds
`4 bound √(2 epochs log (2 edges / risk))`. Each edge's tail is `risk` over twice the edges. -/
theorem
  prob_lt_abs_noise_le
    (bounded  : extensive.game.Bounded bound)
    (samples  : extensive.Samples bound sampler)
    (positive : 0 < bound)
    (epochs   : ℕ)
    [NeZero epochs]
    {risk     : ℝ}
    (risky    : 0 < risk)
    (unit     : risk ≤ 1)
  :
    (extensive.trace sampler epochs).prob
      (fun run => ∃ choice : Choice I,
        deviation I bound epochs risk < |extensive.noise epochs run choice.1 choice.2|) ≤
    risk
  :=
    by
    rw [← Simplex.measureReal_law]
    refine (MeasureTheory.measureReal_mono
      (s₂ := Set.iUnion fun choice : Choice I => Set.ofPred fun draw =>
        deviation I bound epochs risk ≤ |extensive.noise epochs draw.value choice.1 choice.2|)
      (fun draw drawn => by
        rw [Set.mem_ofPred_eq] at drawn
        obtain ⟨choice, loud⟩ := drawn
        exact Set.mem_iUnion.mpr ⟨choice, loud.le⟩)
      (MeasureTheory.measure_ne_top _ _)).trans
      ((MeasureTheory.measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun choice _ =>
        measureReal_le_abs_noise_le bounded samples choice.1 choice.2 epochs
          (deviation_nonneg I positive.le epochs risk)).trans ?_))
    rw [
      Finset.sum_const,
      Finset.card_univ,
      nsmul_eq_mul
    ]
    exact card_mul_two_mul_exp_le I positive epochs risky unit

end Extensive
