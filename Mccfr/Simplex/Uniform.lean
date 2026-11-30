import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]
  [Nonempty Edge]

/-- Equal weight on every edge. -/
noncomputable def
  uniform
  :
    Simplex Edge
  :=
    .mk
      (fun _ => (Fintype.card Edge : ℝ)⁻¹)
      (fun _ => by positivity)
      (by simp)

end Simplex
