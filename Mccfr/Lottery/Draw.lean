import Mccfr.Lottery.Bind
namespace Lottery

/-- An edge drawn by `odds`. -/
abbrev
  draw
    {Edge : Type*}
    [Fintype Edge]
    (odds : Simplex Edge)
  :
    Lottery Edge
  :=
    odds

theorem
  expect_bind_draw
    {Edge  : Type*}
    {Value : Type*}
    [Fintype Edge]
    [AddCommGroup Value]
    [Module ℝ Value]
    (odds  : Simplex Edge)
    (next  : Edge → Lottery Value)
  :
    ((draw odds).bind next).expect = ∑ e, odds.density e • (next e).expect
  :=
    by
    rw [expect_bind]
    exact Finsupp.sum_fintype _ _ fun e => zero_smul ℝ (next e).expect

end Lottery
