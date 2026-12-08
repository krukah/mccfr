import Mccfr.Weights

/-- A probability distribution with finite support: Mathlib's standard simplex, so it is a monad
(`single`, `map`, `join`) whose weights are non-negative, sum to one and are each `≤ 1`, with
compactness and convex combinations for free. Over finitely many edges it is a policy. -/
abbrev
  Simplex
    (E : Type*)
  :=
    Convexity.StdSimplex ℝ E

namespace Simplex

variable
  {E : Type*}

/-- A simplex from weights that are non-negative and sum to one. -/
noncomputable def
  mk
    [Fintype E]
    (density : Weights E)
    (semipos : ∀ e, 0 ≤ density e)
    (unitary : ∑ e, density e = 1)
  :
    Simplex E
  where
    weights := Finsupp.equivFunOnFinite.symm density
    nonneg  := fun e => by simpa using semipos e
    total   := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simpa using unitary

/-- The probability of each edge. -/
def
  density
    (simplex : Simplex E)
  :
    Weights E
  :=
    fun e => simplex.weights e

theorem
  density_nonneg
    (simplex : Simplex E)
    (e       : E)
  :
    0 ≤ simplex.density e
  :=
    simplex.weights_nonneg e

theorem
  sum_density
    [Fintype E]
    (simplex : Simplex E)
  :
    ∑ e, simplex.density e = 1
  :=
    simplex.total_of_fintype

/-- A policy's average of a constant is that constant. -/
theorem
  density_dotProduct_const
    [Fintype E]
    (simplex : Simplex E)
    (bound   : ℝ)
  :
    simplex.density ⬝ᵥ (fun _ => bound) = bound
  :=
    by
    rw [
        dotProduct,
      ← Finset.sum_mul,
        simplex.sum_density,
        one_mul
    ]

@[simp]
theorem
  density_mk
    [Fintype E]
    (density : Weights E)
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

end Simplex
