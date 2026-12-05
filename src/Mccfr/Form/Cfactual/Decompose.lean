import Mccfr.Form.Induction
import Mccfr.Form.Cfactual
import Mccfr.Form.Recall
import Mccfr.Strategy.Advantage
import Mccfr.Strategy.Splice
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]
  [DecidableEq I]

/-- A weighted sum of children's gains is the weighted difference of their values. -/
theorem
  sum_weighted
    {V       : Type*}
    {Index   : Type*}
    [Fintype Index]
    (measure : V → ℝ)
    (tables  : Index → V)
    (weights : Index → ℝ)
    (former  : Index → ℝ)
    (latter  : Index → ℝ)
    (other   : ℝ)
    (reach   : ℝ)
    (each    : ∀ i, measure (tables i) = other * weights i * reach * (former i - latter i))
  :
    ∑ i, measure (tables i) =
    other * reach * (∑ i, weights i * former i - ∑ i, weights i * latter i)
  :=
    by
    rw [
      ← Finset.sum_sub_distrib,
        Finset.mul_sum
    ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [each i]
    ring

/-- Below a node, the comparator's advantage on counterfactual values is its value gain, scaled by reach. -/
def
  Decomposes
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (seat       : Fin 2)
    (past       : I → List (Choice I))
    (game       : Form I)
  :
    Prop
  :=
    ∀ seen other,
    game.Recalls past seen →
    comparator.advantage strategy past (game.cfactual strategy seat other) =
    other * comparator.reach (seen seat) *
    (game.value (comparator.splice strategy seat) seat -
     game.value                    strategy seat)

theorem
  decomposes_ending
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (seat       : Fin 2)
    (past       : I → List (Choice I))
    (payoff     : ℝ)
  :
    Decomposes comparator strategy seat past (ending payoff)
  :=
    by
    intro seen other _
    simp [
      cfactual,
      value,
      Strategy.advantage_zero
    ]

theorem
  decomposes_chance
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {seat       : Fin 2}
    {past       : I → List (Choice I)}
    (odds       : Simplex E)
    (child      : E → Form I)
    (previous   : ∀ e, Decomposes comparator strategy seat past (child e))
  :
    Decomposes comparator strategy seat past (chance odds child)
  :=
    by
    intro seen other below
    simp only [
      cfactual,
      value,
      Strategy.advantage_sum
    ]
    exact sum_weighted _ _ _ _ _ _ _ fun e => previous e seen _ (below e)

/-- At another seat's infoset, the comparator plays `strategy`, so only the children gain. -/
theorem
  decomposes_urturn
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {seat       : Fin 2}
    {past       : I → List (Choice I)}
    (info       : I)
    (child      : Menu info → Form I)
    (distinct   : Info.seat info ≠ seat)
    (previous   : ∀ a, Decomposes comparator strategy seat past (child a))
  :
    Decomposes comparator strategy seat past (choice info child)
  :=
    by
    intro seen other ⟨_, below⟩
    simp only [
      cfactual,
      value,
      distinct,
      ↓reduceIte,
      Strategy.advantage_sum,
      Strategy.splice
    ]
    refine sum_weighted _ _ _ _ _ _ _ fun a => ?_
    rw [
      previous a _ _ (below a),
      Function.update_of_ne (Ne.symm distinct)
    ]

/-- At its own infoset, the seat gains the comparator's switch here plus the children's gains. -/
theorem
  decomposes_myturn
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {past       : I → List (Choice I)}
    (info       : I)
    (child      : Menu info → Form I)
    (previous   : ∀ a, Decomposes comparator strategy (Info.seat info) past (child a))
  :
    Decomposes comparator strategy (Info.seat info) past (choice info child)
  :=
    by
    intro seen other ⟨recalled, below⟩
    have descend := fun a => (previous a _ other (below a)).trans (by
      rw [
          Function.update_self,
          Strategy.reach_cons,
        ← recalled
      ])
    simp only [
      cfactual,
      value,
      ↓reduceIte,
      Strategy.advantage_add,
      Strategy.advantage_single,
      Strategy.advantage_sum,
      descend,
      Strategy.splice,
      recalled
    ]
    simp only [
        dotProduct,
        Pi.sub_apply,
        mul_sub,
        Finset.mul_sum,
      ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib
    ]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

theorem
  decomposes
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (seat       : Fin 2)
    (past       : I → List (Choice I))
    (game       : Form I)
  :
    Decomposes comparator strategy seat past game
  :=
    seat_induction
      (decomposes_ending comparator strategy _ past)
      decomposes_chance
      decomposes_myturn
      decomposes_urturn
      seat
      game

end Form
