import Mccfr.Nonzero

/-- A probability distribution over finitely many edges: Mathlib's standard
simplex, so `map`, `join`, weights `≤ 1`, compactness and convex combinations
come for free. Rust: `Over<E, Policy>`. -/
abbrev
  Simplex
    (Edge : Type*)
    [CfrEdge Edge]
  :=
    Convexity.StdSimplex ℝ Edge

namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- A simplex from weights that are non-negative and sum to one. -/
noncomputable def
  mk
    (density : Weights Edge)
    (semipos : ∀ e, density e ≥ 0)
    (unitary : ∑ e, density e = 1)
  :
    Simplex Edge
  where
    weights := Finsupp.equivFunOnFinite.symm density
    nonneg  := fun e => by simpa using semipos e
    total   := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simpa using unitary

/-- The probability of each edge. -/
def
  density
    (simplex : Simplex Edge)
  :
    Weights Edge
  :=
    ⇑simplex.weights

theorem
  semipos
    (simplex : Simplex Edge)
    (e       : Edge)
  :
    simplex.density e ≥ 0
  :=
    simplex.weights_nonneg e

theorem
  unitary
    (simplex : Simplex Edge)
  :
    ∑ e, simplex.density e = 1
  :=
    simplex.total_of_fintype

@[simp]
theorem
  density_mk
    (density : Weights Edge)
    (semipos : ∀ e, density e ≥ 0)
    (unitary : ∑ e, density e = 1)
  :
    (mk density semipos unitary).density = density
  :=
    by
    funext e
    simp [mk, Simplex.density]

/-- Two simplices are equal when their densities are. -/
@[ext]
theorem
  ext
    {p q : Simplex Edge}
    (same : p.density = q.density)
  :
    p = q
  :=
    Convexity.StdSimplex.ext (DFunLike.coe_injective same)

/-- A simplex is a measure: its weights are non-negative. -/
def
  toMeasure
    (simplex : Simplex Edge)
  :
    Measure Edge
  where
    density := simplex.density
    semipos := simplex.semipos

/-- A simplex has weight: it sums to one, not zero. -/
def
  toNonzero
    (simplex : Simplex Edge)
  :
    Nonzero Edge
  where
    toMeasure := simplex.toMeasure
    nonzero zero := by
      have total := simplex.unitary
      simp [toMeasure] at zero
      simp [zero] at total

end Simplex
