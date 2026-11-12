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
    nonneg _ :=
      by
      positivity
    normalized :=
      by
      simp

end Policy
