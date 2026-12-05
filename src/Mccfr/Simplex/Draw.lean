import Mccfr.Simplex.Mean
namespace Simplex

/-- An edge drawn by `odds`. -/
abbrev
  draw
    {E    : Type*}
    [Fintype E]
    (odds : Simplex E)
  :
    Simplex E
  :=
    odds

theorem
  mean_bind_draw
    {E       : Type*}
    {V       : Type*}
    {W       : Type*}
    [Fintype E]
    [AddCommGroup W]
    [Module ℝ W]
    (odds    : Simplex E)
    (next    : E → Simplex V)
    (measure : V → W)
  :
    ((draw odds).bind next).mean measure = ∑ e, odds.density e • (next e).mean measure
  :=
    by
    rw [
      mean_bind,
      mean_eq_sum
    ]
    exact Finsupp.sum_fintype _ _ fun e => zero_smul ℝ ((next e).mean measure)

end Simplex
