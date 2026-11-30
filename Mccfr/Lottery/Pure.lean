import Mccfr.Lottery.Expect
namespace Lottery

variable
  {Value : Type*}

instance
  :
    CfrEdge PUnit
  where

/-- No randomness: always `value`. -/
noncomputable def
  pure
    (value : Value)
  :
    Lottery Value
  where
    Space   := PUnit
    odds    := .mk (fun _ => 1) (fun _ => zero_le_one) (by simp)
    value _ := value

theorem
  expect_pure
    [AddCommGroup Value]
    [Module ℝ Value]
    (value : Value)
  :
    (pure value).expect = value
  :=
    by
    change ∑ _ : PUnit, (1 : ℝ) • value = value
    simp

end Lottery
