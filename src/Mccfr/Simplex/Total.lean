import Mccfr.Simplex.Bind
import Mccfr.Simplex.Map
import Mccfr.Simplex.Pure
namespace Simplex

variable
  {V : Type*}
  [AddCommGroup V]
  [Module ℝ V]

/-- Independent draws from every lottery in `parts`, their values summed. -/
noncomputable def
  sum
    (parts : List (Simplex V))
  :
    Simplex V
  :=
    match parts with
    | []           => pure 0
    | part :: rest => part.bind fun shift => (sum rest).map fun v => shift + v

theorem
  expect_sum
    (parts : List (Simplex V))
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
        expect_map_const_add,
        weights_sum_smul_add,
        previous,
        List.map_cons,
        List.sum_cons
      ]

/-- Independent draws from one lottery per index, their values summed. -/
noncomputable def
  total
    {Index : Type*}
    [Fintype Index]
    (parts : Index → Simplex V)
  :
    Simplex V
  :=
    sum (Finset.univ.toList.map parts)

theorem
  expect_total
    {Index : Type*}
    [Fintype Index]
    (parts : Index → Simplex V)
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

end Simplex
