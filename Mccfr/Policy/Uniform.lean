import Mccfr.Policy

namespace Policy

open Fintype

variable {Edge : Type*} [CfrEdge Edge] [Nonempty Edge]

noncomputable def
  uniform
  :
    Policy Edge
  where
    density _ := (card Edge : ℝ)⁻¹
    semipos _ :=
      by
      positivity
    unitary :=
      by
      simp

end Policy
