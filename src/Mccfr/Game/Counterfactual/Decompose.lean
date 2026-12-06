import Mccfr.Game.Induction
import Mccfr.Game.Counterfactual
import Mccfr.Game.Recall
import Mccfr.Strategy.Advantage
import Mccfr.Strategy.Splice
namespace Game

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
    (past       : Past I)
    (game       : Game I)
  :
    Prop
  :=
    ∀ seen reach,
    game.Recalls past seen →
    comparator.advantage strategy past Finset.univ (game.counterfactual strategy player reach) =
    reach * comparator.reach (seen player) *
    (game.value (comparator.splice strategy player) player -
     game.value                    strategy player)

theorem
  decomposes_leaf
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (past       : Past I)
    (reward     : P → ℝ)
  :
    Decomposes comparator strategy player past (leaf reward)
  :=
    by
    intro seen reach _
    simp [
      counterfactual,
      value,
      map_zero
    ]

theorem
  decomposes_roll
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {player     : P}
    {past       : Past I}
    (odds       : Simplex E)
    (child      : E → Game I)
    (previous   : ∀ e, Decomposes comparator strategy player past (child e))
  :
    Decomposes comparator strategy player past (roll odds child)
  :=
    by
    intro seen reach below
    simp only [
      counterfactual,
      value,
      map_sum
    ]
    exact sum_weighted _ _ _ _ _ _ _ fun e => previous e seen _ (below e)

/-- At another player's infoset, the comparator plays `strategy`, so only the children gain. -/
theorem
  decomposes_them
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {player     : P}
    {past       : Past I}
    (info       : I)
    (child      : Menu info → Game I)
    (distinct   : Info.player info ≠ player)
    (previous   : ∀ a, Decomposes comparator strategy player past (child a))
  :
    Decomposes comparator strategy player past (move info child)
  :=
    by
    intro seen reach ⟨_, below⟩
    simp only [
      counterfactual,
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
  decomposes_mine
    {comparator : Strategy I}
    {strategy   : Strategy I}
    {past       : Past I}
    (info       : I)
    (child      : Menu info → Game I)
    (previous   : ∀ a, Decomposes comparator strategy (Info.player info) past (child a))
  :
    Decomposes comparator strategy (Info.player info) past (move info child)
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
      counterfactual,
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

/-- Regret decomposition [Zinkevich et al. 2007]: under perfect recall, a deviation's gain is the sum of its
advantages on the counterfactual values, infoset by infoset. -/
theorem
  decomposes
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (past       : Past I)
    (game       : Game I)
  :
    Decomposes comparator strategy player past game
  :=
    player_induction
      (decomposes_leaf comparator strategy _ past)
      decomposes_roll
      decomposes_mine
      decomposes_them
      player
      game

end Game
