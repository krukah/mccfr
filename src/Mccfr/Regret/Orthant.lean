import Mccfr.Regret.Potential
namespace Regret

variable
  {E : Type*}

/-- The regrets Blackwell approaches: none positive, a closed convex cone in Euclidean space. -/
def
  orthant
  :
    Set (EuclideanSpace ℝ E)
  :=
    {x | ∀ e, x e ≤ 0}

theorem
  convex_orthant
  :
    Convex ℝ (orthant (E := E))
  :=
    by
    intro x below y above a b semipos nonneg sum e
    have left  := mul_nonpos_of_nonneg_of_nonpos semipos (below e)
    have right := mul_nonpos_of_nonneg_of_nonpos nonneg  (above e)
    simpa using add_nonpos left right

/-- The nearest point of the orthant to `regret` keeps its non-positive part. -/
theorem
  neg_negPart_mem_orthant
    (regret : Weights E)
  :
    WithLp.toLp 2 (-regret⁻) ∈ orthant
  :=
    fun e => by simp

/-- Off the nearest point, `regret`'s positive part points away from every other point of the orthant. -/
theorem
  inner_posPart_le_zero
    [Fintype E]
    (regret : Weights E)
    (other  : EuclideanSpace ℝ E)
    (inside : other ∈ orthant)
  :
    inner ℝ (WithLp.toLp 2 regret⁺) (other - WithLp.toLp 2 (-regret⁻)) ≤ 0
  :=
    by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun e _ => ?_
    obtain semineg | semipos := le_total (regret e) 0
    · simp [posPart_eq_zero.mpr semineg]
    · simp only [
        Pi.posPart_apply,
        WithLp.toLp_neg,
        sub_neg_eq_add,
        PiLp.add_apply,
        Pi.negPart_apply,
        negPart_eq_zero.mpr semipos,
        add_zero,
        RCLike.inner_apply,
        Real.ringHom_apply
      ]
      exact mul_nonpos_of_nonpos_of_nonneg (inside e) (posPart_nonneg _)

/-- Shifting `regret` to its nearest point in the orthant leaves its positive part. -/
theorem
  sub_neg_negPart
    (regret : Weights E)
  :
    WithLp.toLp 2 regret - WithLp.toLp 2 (-regret⁻) = WithLp.toLp 2 regret⁺
  :=
    by
    rw [
      ← WithLp.toLp_sub,
        sub_neg_eq_add,
      ← sub_eq_iff_eq_add.mp (posPart_sub_negPart regret)
    ]

/-- `regret` lies its positive part's length from the orthant. -/
theorem
  infDist_orthant
    [Fintype E]
    (regret : Weights E)
  :
    Metric.infDist (WithLp.toLp 2 regret) orthant = ‖WithLp.toLp 2 regret⁺‖
  :=
    by
    have nearest := (norm_eq_iInf_iff_real_inner_le_zero (u := WithLp.toLp 2 regret) convex_orthant
      (neg_negPart_mem_orthant regret)).mpr fun other inside => by
        rw [sub_neg_negPart]
        exact inner_posPart_le_zero regret other inside
    rw [
      Metric.infDist_eq_iInf,
      ← sub_neg_negPart,
        nearest
    ]
    simp only [dist_eq_norm]

/-- The potential is the squared distance to the orthant. -/
theorem
  potential_eq_infDist_sq
    [Fintype E]
    (regret : Weights E)
  :
    potential regret = Metric.infDist (WithLp.toLp 2 regret) orthant ^ 2
  :=
    by
    rw [
        infDist_orthant,
      ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_toLp_toLp,
        potential
    ]
    simp

/-- Blackwell's step: after moving by `delta`, the orthant is no farther than the old nearest point. -/
theorem
  potential_add_le_norm_sq
    [Fintype E]
    (regret : Weights E)
    (delta  : Weights E)
  :
    potential (regret + delta) ≤ ‖WithLp.toLp 2 (regret⁺ + delta)‖ ^ 2
  :=
    by
    have near := Metric.infDist_le_dist_of_mem (x := WithLp.toLp 2 (regret + delta)) (neg_negPart_mem_orthant regret)
    rw [
        dist_eq_norm,
      ← WithLp.toLp_sub,
        sub_neg_eq_add,
        add_right_comm,
      ← sub_eq_iff_eq_add.mp (posPart_sub_negPart regret)
    ] at near
    rw [potential_eq_infDist_sq]
    exact pow_le_pow_left₀ Metric.infDist_nonneg near 2

/-- The step, expanded: old potential, twice the push along the positive part, and the step's own square. -/
theorem
  potential_add_le
    [Fintype E]
    (regret : Weights E)
    (delta  : Weights E)
  :
    potential (regret + delta) ≤
    potential regret + 2 * (regret⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta
  :=
    by
    have step := potential_add_le_norm_sq regret delta
    rw [
      ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_toLp_toLp
    ] at step
    simp only [
      star_trivial,
      add_dotProduct,
      dotProduct_add,
      dotProduct_comm delta regret⁺
    ] at step
    have before : potential regret = regret⁺ ⬝ᵥ regret⁺ := rfl
    linarith

end Regret
