import Mathlib

/-- Hoeffding's lemma, conditionally: a measure within `[a, b]` whose conditional mean is zero has a conditionally
sub-Gaussian moment generating function, of parameter `((b - a) / 2)²`. Each conditional law is a probability
measure on which the measure is centered and bounded, so Mathlib's Hoeffding lemma applies to it. -/
theorem
  ProbabilityTheory.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
    {Ω         : Type*}
    {m         : MeasurableSpace Ω}
    {mΩ        : MeasurableSpace Ω}
    [StandardBorelSpace Ω]
    {μ         : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {X         : Ω → ℝ}
    {a         : ℝ}
    {b         : ℝ}
    (coarser   : m ≤ mΩ)
    (measured  : Measurable X)
    (within    : ∀ ω, X ω ∈ Set.Icc a b)
    (centered  : Filter.EventuallyEq (MeasureTheory.ae μ) (MeasureTheory.condExp m μ X) 0)
  :
    ProbabilityTheory.HasCondSubgaussianMGF m coarser X ((nnNorm (b - a) / 2) ^ 2) μ
  :=
    by
    have kernel  := ProbabilityTheory.condExp_ae_eq_trim_integral_condExpKernel (μ := μ) coarser
      (MeasureTheory.Integrable.of_mem_Icc a b measured.aemeasurable (Filter.Eventually.of_forall within))
    have trimmed := MeasureTheory.StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable coarser
      MeasureTheory.stronglyMeasurable_condExp MeasureTheory.stronglyMeasurable_zero centered
    refine ⟨fun t => ?_, (kernel.and trimmed).mono fun ω' means => fun t =>
      (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measured.aemeasurable
        (Filter.Eventually.of_forall within) (means.1.symm.trans means.2)).mgf_le t⟩
    rw [ProbabilityTheory.condExpKernel_comp_trim]
    exact ProbabilityTheory.integrable_exp_mul_of_mem_Icc measured.aemeasurable (Filter.Eventually.of_forall within)

/-- Azuma–Hoeffding, one side: the sum of differences within `range`, each centered given the past, exceeds `level`
with probability at most `exp (-level² / (2 n range²))`. Mathlib's martingale form, with each difference's
parameter from the conditional Hoeffding lemma. -/
theorem
  ProbabilityTheory.measureReal_le_sum_le
    {Ω         : Type*}
    {mΩ        : MeasurableSpace Ω}
    [StandardBorelSpace Ω]
    {μ         : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ         : MeasureTheory.Filtration ℕ mΩ}
    {Y         : ℕ → Ω → ℝ}
    {range     : ℝ}
    (adapted   : MeasureTheory.StronglyAdapted ℱ Y)
    (bounded   : ∀ i ω, |Y i ω| ≤ range)
    (start     : MeasureTheory.integral μ (Y 0) = 0)
    (centered  : ∀ i, Filter.EventuallyEq (MeasureTheory.ae μ) (MeasureTheory.condExp (ℱ i) μ (Y (i + 1))) 0)
    (n         : ℕ)
    {level     : ℝ}
    (semipos   : 0 ≤ level)
  :
    μ.real (Set.ofPred fun ω => level ≤ ∑ i ∈ Finset.range n, Y i ω) ≤
    Real.exp (-level ^ 2 / (2 * (n * range ^ 2)))
  :=
    by
    have measured : ∀ i, Measurable (Y i) := fun i => ((adapted i).mono (ℱ.le i)).measurable
    have within   : ∀ i ω, Y i ω ∈ Set.Icc (-range) range := fun i ω => abs_le.mp (bounded i ω)
    have azuma    := ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF
      (cY := fun _ => (nnNorm (range - -range) / 2) ^ 2) adapted
      (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (measured 0).aemeasurable
        (Filter.Eventually.of_forall (within 0)) start) n
      (fun i _ => ProbabilityTheory.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (ℱ.le i) (measured _)
        (within _) (centered i)) semipos
    convert azuma using 4
    simp [
      sub_neg_eq_add,
      ← two_mul,
      mul_div_cancel_left₀
    ]

/-- Azuma–Hoeffding, both sides: the sum of differences within `range`, each centered given the past, exceeds
`level` in size with probability at most `2 exp (-level² / (2 n range²))`. The negated differences are as
centered and as bounded. -/
theorem
  ProbabilityTheory.measureReal_le_abs_sum_le
    {Ω         : Type*}
    {mΩ        : MeasurableSpace Ω}
    [StandardBorelSpace Ω]
    {μ         : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ         : MeasureTheory.Filtration ℕ mΩ}
    {Y         : ℕ → Ω → ℝ}
    {range     : ℝ}
    (adapted   : MeasureTheory.StronglyAdapted ℱ Y)
    (bounded   : ∀ i ω, |Y i ω| ≤ range)
    (start     : MeasureTheory.integral μ (Y 0) = 0)
    (centered  : ∀ i, Filter.EventuallyEq (MeasureTheory.ae μ) (MeasureTheory.condExp (ℱ i) μ (Y (i + 1))) 0)
    (n         : ℕ)
    {level     : ℝ}
    (semipos   : 0 ≤ level)
  :
    μ.real (Set.ofPred fun ω => level ≤ |∑ i ∈ Finset.range n, Y i ω|) ≤
    2 * Real.exp (-level ^ 2 / (2 * (n * range ^ 2)))
  :=
    by
    have above := ProbabilityTheory.measureReal_le_sum_le adapted bounded start centered n semipos
    have below := ProbabilityTheory.measureReal_le_sum_le (μ := μ) (Y := fun i ω => -Y i ω)
      (fun i => (adapted i).neg) (fun i ω => (abs_neg _).trans_le (bounded i ω))
      (by simp [MeasureTheory.integral_neg, start])
      (fun i => (MeasureTheory.condExp_neg _ _).trans ((centered i).neg.trans (by simp))) n semipos
    refine (MeasureTheory.measureReal_mono
      (s₂ := Set.ofPred (fun ω => level ≤ ∑ i ∈ Finset.range n, Y i ω) ∪
             Set.ofPred (fun ω => level ≤ ∑ i ∈ Finset.range n, -Y i ω))
      (fun ω within => ?_) (MeasureTheory.measure_ne_top μ _)).trans
      ((MeasureTheory.measureReal_union_le _ _).trans (by linarith))
    rw [Set.mem_ofPred_eq] at within
    obtain sum | sum := le_abs'.mp within
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using le_neg_of_le_neg sum)
    · exact Or.inl sum
