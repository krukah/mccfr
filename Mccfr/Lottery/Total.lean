import Mccfr.Lottery.Bind
import Mccfr.Lottery.Map
import Mccfr.Lottery.Pure
namespace Lottery

variable
  {Value : Type*}
  [AddCommGroup Value]
  [Module ℝ Value]

/-- Independent draws from every lottery in `parts`, their values summed. -/
noncomputable def
  sum
    (parts : List (Lottery Value))
  :
    Lottery Value
  :=
    match parts with
    | []           => pure 0
    | part :: rest => part.bind fun shift => (sum rest).map (shift + ·)

theorem
  expect_sum
    (parts : List (Lottery Value))
  :
    (sum parts).expect = (parts.map expect).sum
  :=
    by
    induction parts with
    | nil =>
      exact expect_pure 0
    | cons part rest previous =>
      simp only [
        sum,
        expect_bind,
        expect_map_add,
        previous,
        smul_add,
        Finset.sum_add_distrib,
      ← Finset.sum_smul,
        part.odds.unitary,
        one_smul,
        List.map_cons,
        List.sum_cons
      ]
      rfl

/-- Independent draws from one lottery per index, their values summed. -/
noncomputable def
  total
    {Index : Type*}
    [Fintype Index]
    (parts : Index → Lottery Value)
  :
    Lottery Value
  :=
    sum (Finset.univ.toList.map parts)

theorem
  expect_total
    {Index : Type*}
    [Fintype Index]
    (parts : Index → Lottery Value)
  :
    (total parts).expect = ∑ i, (parts i).expect
  :=
    by
    rw [
      total,
      expect_sum,
      List.map_map
    ]
    exact Finset.sum_map_toList Finset.univ _

end Lottery
