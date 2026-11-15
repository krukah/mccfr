import Mccfr.State.Spec.CfrGame.Cfactual
import Mccfr.State.Spec.CfrGame.Recall
import Mccfr.State.Spec.CfrGame.Weighted
import Mccfr.Strategy.Advantage
import Mccfr.Strategy.Splice
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [Fintype Info]
  [DecidableEq Info]

/-- Below a node, the comparator's advantage on counterfactual values is its value gain, scaled by reach. -/
def
  Decomposes
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (seat       : Fin 2)
    (past       : Info → List (Choice Info))
    (game       : CfrGame Info)
  :
    Prop
  :=
    ∀ seen other,
    game.Recall past seen →
    comparator.advantage strategy past (game.cfactual strategy seat other) =
    other * comparator.reach (seen seat) *
    (game.value (comparator.splice strategy seat) seat -
     game.value                    strategy seat)

theorem
  decomposes_ending
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (seat       : Fin 2)
    (past       : Info → List (Choice Info))
    (payoff     : ℝ)
  :
    Decomposes comparator strategy seat past (ending payoff)
  :=
    by
    intro seen other _
    simp [cfactual, value, Strategy.advantage_zero]

theorem
  decomposes_chance
    {comparator : Strategy Info}
    {strategy   : Strategy Info}
    {seat       : Fin 2}
    {past       : Info → List (Choice Info)}
    (odds       : Simplex Edge)
    (child      : Edge → CfrGame Info)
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
  decomposes_other
    {comparator : Strategy Info}
    {strategy   : Strategy Info}
    {seat       : Fin 2}
    {past       : Info → List (Choice Info)}
    (info       : Info)
    (child      : Menu info → CfrGame Info)
    (distinct   : CfrInfo.seat info ≠ seat)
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
  decomposes_owned
    {comparator : Strategy Info}
    {strategy   : Strategy Info}
    {past       : Info → List (Choice Info)}
    (info       : Info)
    (child      : Menu info → CfrGame Info)
    (previous   : ∀ a, Decomposes comparator strategy (CfrInfo.seat info) past (child a))
  :
    Decomposes comparator strategy (CfrInfo.seat info) past (choice info child)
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
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (seat       : Fin 2)
    (past       : Info → List (Choice Info))
    (game       : CfrGame Info)
  :
    Decomposes comparator strategy seat past game
  :=
    by
    induction game with
    | ending payoff =>
      exact decomposes_ending comparator strategy seat past payoff
    | chance odds child previous =>
      exact decomposes_chance odds child previous
    | choice info child previous =>
      by_cases owned : CfrInfo.seat info = seat
      · subst owned
        exact decomposes_owned info child previous
      · exact decomposes_other info child owned previous

end CfrGame
