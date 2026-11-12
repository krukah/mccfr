import Mccfr.State.Spec.CfrEdge

/-- A distribution over edges. Rust: `Over<E, Policy>`. -/
structure
  Policy
    (Edge : Type*)
    [CfrEdge Edge]
  where
    density : Edge → ℝ
    nonneg : ∀ e, 0 ≤ density e
    normalized : ∑ e, density e = 1

namespace Policy

variable {Edge : Type*} [CfrEdge Edge]

instance
  :
    CoeFun (Policy Edge) (fun _ => Edge → ℝ)
  :=
    ⟨density⟩

end Policy
