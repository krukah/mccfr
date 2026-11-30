import Mccfr.Weights

/-- A probability distribution over finitely many edges: Mathlib's standard
simplex, so `map`, `join`, weights `≤ 1`, compactness and convex combinations
come for free. Rust: `Over<E, Policy>`. -/
abbrev
  Simplex
    (Edge : Type*)
    [Fintype Edge]
  :=
    Convexity.StdSimplex ℝ Edge

namespace Simplex

variable
  {Edge : Type*}
  [Fintype Edge]

/-- A simplex from weights that are non-negative and sum to one. -/
noncomputable def
  mk
    (density : Weights Edge)
    (semipos : ∀ e, 0 ≤ density e)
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
  density_nonneg
    (simplex : Simplex Edge)
    (e       : Edge)
  :
    0 ≤ simplex.density e
  :=
    simplex.weights_nonneg e

theorem
  sum_density
    (simplex : Simplex Edge)
  :
    ∑ e, simplex.density e = 1
  :=
    simplex.total_of_fintype

@[simp]
theorem
  density_mk
    (density : Weights Edge)
    (semipos : ∀ e, 0 ≤ density e)
    (unitary : ∑ e, density e = 1)
  :
    (mk density semipos unitary).density = density
  :=
    by
    funext e
    simp [
      mk,
      Simplex.density
    ]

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

end Simplex
