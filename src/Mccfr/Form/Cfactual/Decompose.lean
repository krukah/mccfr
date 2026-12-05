import Mccfr.Form.Induction
import Mccfr.Form.Cfactual
import Mccfr.Form.Recall
import Mccfr.Strategy.Advantage
import Mccfr.Strategy.Splice
namespace Form

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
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
    (scale   : ℝ)
    (reach   : ℝ)
    (each    : ∀ i, measure (tables i) = scale * weights i * reach * (former i - latter i))
  :
    ∑ i, measure (tables i) =
    scale * reach * (∑ i, weights i * former i - ∑ i, weights i * latter i)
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
    (player     : P)
    (past       : I → List (Choice I))
    (game       : Form I)
  :
    Prop
  :=
    ∀ seen reach,
    game.Recalls past seen →
    comparator.advantage strategy past Finset.univ (game.cfactual strategy player reach) =
    reach * comparator.reach (seen player) *
    (game.value (comparator.splice strategy player) player -
     game.value                    strategy player)

theorem
  decomposes_ending
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (past       : I → List (Choice I))
    (payoff     : P → ℝ)
  :
    Decomposes comparator strategy player past (ending payoff)
  :=
    by
    intro seen reach _
    simp [
      cfactual,
      value,
      map_zero
    ]

theorem
  decomposes_chance
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {player     : P}
    {past       : I → List (Choice I)}
    (odds       : Simplex E)
    (child      : E → Form I)
    (previous   : ∀ e, Decomposes comparator strategy player past (child e))
  :
    Decomposes comparator strategy player past (chance odds child)
  :=
    by
    intro seen reach below
    simp only [
      cfactual,
      value,
      map_sum
    ]
    exact sum_weighted _ _ _ _ _ _ _ fun e => previous e seen _ (below e)

/-- At another player's infoset, the comparator plays `strategy`, so only the children gain. -/
theorem
  decomposes_urturn
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {player     : P}
    {past       : I → List (Choice I)}
    (info       : I)
    (child      : Menu info → Form I)
    (distinct   : Info.player info ≠ player)
    (previous   : ∀ a, Decomposes comparator strategy player past (child a))
  :
    Decomposes comparator strategy player past (choice info child)
  :=
    by
    intro seen reach ⟨_, below⟩
    simp only [
      cfactual,
      value,
      distinct,
      ↓reduceIte,
      map_sum,
      Strategy.splice
    ]
    refine sum_weighted _ _ _ _ _ _ _ fun a => ?_
    rw [
      previous a _ _ (below a),
      Function.update_of_ne (Ne.symm distinct)
    ]

/-- At its own infoset, the player gains the comparator's switch here plus the children's gains. -/
theorem
  decomposes_myturn
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {past       : I → List (Choice I)}
    (info       : I)
    (child      : Menu info → Form I)
    (previous   : ∀ a, Decomposes comparator strategy (Info.player info) past (child a))
  :
    Decomposes comparator strategy (Info.player info) past (choice info child)
  :=
    by
    intro seen reach ⟨recalled, below⟩
    have descend := fun a => (previous a _ reach (below a)).trans (by
      rw [
          Function.update_self,
          Strategy.reach_cons,
        ← recalled
      ])
    simp only [
      cfactual,
      value,
      ↓reduceIte,
      map_add,
      Strategy.advantage_single _ _ _ (Finset.mem_univ _),
      map_sum,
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
    (player     : P)
    (past       : I → List (Choice I))
    (game       : Form I)
  :
    Decomposes comparator strategy player past game
  :=
    player_induction
      (decomposes_ending comparator strategy _ past)
      decomposes_chance
      decomposes_myturn
      decomposes_urturn
      player
      game

end Form
