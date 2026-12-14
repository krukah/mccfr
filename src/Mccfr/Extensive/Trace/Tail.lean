import Mccfr.Azuma
import Mccfr.Simplex.Outcome.Law
import Mccfr.Simplex.Outcome.Heads
import Mccfr.Extensive.Trace.Increment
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

/-- The first epoch's move of an edge's noise is centered. -/
theorem
  integral_increment_zero
    (samples : extensive.Samples bound sampler)
    (epochs  : ℕ)
    (info    : I)
    (edge    : Menu info)
  :
    MeasureTheory.integral (extensive.path sampler epochs).law
      (fun draw => extensive.increment epochs info edge 0 draw.value) =
    0
  :=
    by
    have centered := mean_path_ite_increment samples epochs (epoch := 0) (holds := fun _ => True)
      (fun _ _ _ => rfl) info edge
    simp only [ite_true] at centered
    rw [Simplex.integral_law]
    exact centered

/-- Every later epoch's move of an edge's noise is centered given the terms drawn before it: its integral over any
event they decide is zero, so its conditional expectation is. -/
theorem
  condExp_increment_ae_eq_zero
    (samples : extensive.Samples bound sampler)
    (epochs  : ℕ)
    (info    : I)
    (edge    : Menu info)
    (epoch   : ℕ)
  :
    Filter.EventuallyEq (MeasureTheory.ae (extensive.path sampler epochs).law)
      (MeasureTheory.condExp ((extensive.path sampler epochs).heads epoch) (extensive.path sampler epochs).law
        fun draw => extensive.increment epochs info edge (epoch + 1) draw.value)
      0
  :=
    by
    classical
    refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq ((extensive.path sampler epochs).heads.le epoch)
      MeasureTheory.Integrable.of_finite (fun _ _ _ => MeasureTheory.integrableOn_zero) (fun event known _ => ?_)
      MeasureTheory.aestronglyMeasurable_zero).symm
    obtain ⟨holds, reads, mem⟩ := Simplex.exists_reads_of_measurableSet_heads known
    have shape : event.indicator (fun draw => extensive.increment epochs info edge (epoch + 1) draw.value) =
        fun draw => (fun ω => if holds ω then extensive.increment epochs info edge (epoch + 1) ω else 0) draw.value :=
      funext fun draw => by simp only [Set.indicator_apply, mem]
    rw [
        MeasureTheory.integral_zero,
      ← MeasureTheory.integral_indicator MeasurableSet.of_discrete,
        shape,
        Simplex.integral_law,
        mean_path_ite_increment samples epochs reads info edge
    ]

/-- Azuma–Hoeffding for one edge: its noise after `epochs` exceeds `level` in size with probability at most
`2 exp (-level² / (2 epochs (4 bound)²))`. Mathlib's martingale tail, on the path's law, with the noise's moves
as the differences. -/
theorem
  measureReal_le_abs_noise_le
    (bounded  : extensive.game.Bounded bound)
    (samples  : extensive.Samples bound sampler)
    (positive : 0 < bound)
    (epochs   : ℕ)
    (info     : I)
    (edge     : Menu info)
    {level    : ℝ}
    (semipos  : 0 ≤ level)
  :
    (extensive.path sampler epochs).law.real
      (Set.ofPred fun draw => level ≤ |extensive.noise epochs (draw.value epochs) info edge|) ≤
    2 * Real.exp (-level ^ 2 / (2 * (epochs * (4 * bound) ^ 2)))
  :=
    by
    have tail := ProbabilityTheory.measureReal_le_abs_sum_le (ℱ := (extensive.path sampler epochs).heads)
      (Simplex.stronglyAdapted_heads (extensive.reads_increment epochs info edge))
      (fun epoch draw => abs_increment_le bounded samples positive draw.mem_support info edge epoch)
      (integral_increment_zero samples epochs info edge) (condExp_increment_ae_eq_zero samples epochs info edge)
      epochs semipos
    simp only [fun draw : (extensive.path sampler epochs).Outcome => sum_increment draw.mem_support info edge] at tail
    exact tail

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
    rw [
      ← prob_path_apply,
      ← Simplex.measureReal_law
    ]
    refine (MeasureTheory.measureReal_mono
      (s₂ := Set.iUnion fun choice : Choice I => Set.ofPred fun draw =>
        deviation I bound epochs risk ≤ |extensive.noise epochs (draw.value epochs) choice.1 choice.2|)
      (fun draw drawn => by
        rw [Set.mem_ofPred_eq] at drawn
        obtain ⟨choice, loud⟩ := drawn
        exact Set.mem_iUnion.mpr ⟨choice, loud.le⟩)
      (MeasureTheory.measure_ne_top _ _)).trans
      ((MeasureTheory.measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun choice _ =>
        measureReal_le_abs_noise_le bounded samples positive epochs choice.1 choice.2
          (deviation_nonneg I positive.le epochs risk)).trans ?_))
    rw [
      Finset.sum_const,
      Finset.card_univ,
      nsmul_eq_mul
    ]
    exact card_mul_two_mul_exp_le I positive epochs risky unit

end Extensive
