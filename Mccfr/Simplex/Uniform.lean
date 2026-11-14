import Mccfr.Simplex
namespace Simplex
open Fintype
variable {Edge : Type*} [CfrEdge Edge] [Nonempty Edge]

/-- Equal weight on every edge. -/
noncomputable def
  uniform
  :
    Simplex Edge
  where
    density _ := (card Edge : ℝ)⁻¹
    semipos _ :=
      by
      positivity
    unitary :=
      by
      simp

end Simplex
