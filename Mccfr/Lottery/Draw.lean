import Mccfr.Lottery.Bind
namespace Lottery

/-- An edge drawn by `odds`. -/
abbrev
  draw
    {E    : Type*}
    [Fintype E]
    (odds : Simplex E)
  :
    Lottery E
  :=
    odds

theorem
  expect_bind_draw
    {E    : Type*}
    {V    : Type*}
    [Fintype E]
    [AddCommGroup V]
    [Module ℝ V]
    (odds : Simplex E)
    (next : E → Lottery V)
  :
    ((draw odds).bind next).expect = ∑ e, odds.density e • (next e).expect
  :=
    by
    rw [expect_bind]
    exact Finsupp.sum_fintype _ _ fun e => zero_smul ℝ (next e).expect

end Lottery
