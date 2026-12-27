import Mccfr.Simplex.Uniform
namespace Simplex

/-- A fair coin decides between `edge` and a draw by the policy. -/
noncomputable def
  favor
    (policy : Simplex E)
    (edge   : E)
  :
    Simplex E
  :=
    (uniform : Simplex Bool).bind fun follows => cond follows (pure edge) policy

/-- Favoring an edge keeps at least half of every edge's probability. -/
theorem
  half_mul_density_le_favor
    (policy : Simplex E)
    (played : E)
    (edge   : E)
  :
    1 / 2 * policy.density edge ≤ (policy.favor played).density edge
  :=
    by
    have extra := (pure played).density_nonneg edge
    rw [
      favor,
      density_uniform_bind,
      Finset.expect_eq_sum_div_card
    ]
    simp
    linarith

end Simplex
