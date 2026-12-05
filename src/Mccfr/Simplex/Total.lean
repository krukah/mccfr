import Mccfr.Simplex.Mean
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
  mean_sum
    (parts : List (Simplex V))
  :
    (sum parts).mean id = (parts.map fun part => part.mean id).sum
  :=
    by
    induction parts with
    | nil =>
      exact mean_pure 0 id
    | cons part rest previous =>
      have shifted : ∀ shift : V, (sum rest).mean (fun v => shift + v) = shift + (sum rest).mean id :=
        fun shift => (sum rest).mean_const_add shift id
      simp only [
        sum,
        mean_bind,
        mean_map,
        id_eq,
        shifted,
        previous,
        ← Pi.add_def,
        map_add,
        mean_const,
        List.map_cons,
        List.sum_cons
      ]
      rfl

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
  mean_total
    {Index : Type*}
    [Fintype Index]
    (parts : Index → Simplex V)
  :
    (total parts).mean id = ∑ i, (parts i).mean id
  :=
    by
    rw [
      total,
      mean_sum,
      List.map_map
    ]
    exact Finset.sum_map_toList Finset.univ _

end Simplex
