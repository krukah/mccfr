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
    odds    := {
      density _ := 1
      semipos _ := zero_le_one
      unitary   := by simp
    }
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
