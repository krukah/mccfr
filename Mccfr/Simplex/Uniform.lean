import Mccfr.Simplex
namespace Simplex

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

/-- Equal weight on every edge. -/
noncomputable def
  uniform
  :
    Simplex E
  :=
    .mk
      (fun _ => (Fintype.card E : ℝ)⁻¹)
      (fun _ => by positivity)
      (by simp)

end Simplex
