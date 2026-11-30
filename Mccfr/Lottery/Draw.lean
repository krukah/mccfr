import Mccfr.Lottery.Bind
namespace Lottery

/-- An edge drawn by `odds`. -/
def
  draw
    {Edge : Type*}
    [Fintype Edge]
    (odds : Simplex Edge)
  :
    Lottery Edge
  where
    Space := Edge
    odds  := odds
    value := id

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
    rfl

end Lottery
