import Mccfr.Game.Induction
import Mccfr.Game.Sample
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]

/-- On average, external sampling recovers the exact counterfactual values and value. -/
def
  Unbiased
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Prop
  :=
    (game.sample strategy player).mean id =
    (game.counterfactual strategy player 1, game.value strategy player)

/-- Every edge's single entry, summed, is the infoset's whole row. -/
theorem
  sum_single_single
    (info   : I)
    (values : Weights (Menu info))
  :
    ∑ a, Pi.single (M := fun i => Weights (Menu i)) info (Pi.single a (values a)) =
         Pi.single                                  info values
  :=
    by
    have pushed := map_sum (AddMonoidHom.single (fun i => Weights (Menu i)) info) (fun a => Pi.single a (values a))
      Finset.univ
    simp only [
      AddMonoidHom.single_apply,
      Finset.univ_sum_single
    ] at pushed
    exact pushed.symm

theorem
  unbiased_roll
    {strategy : Strategy I}
    {player   : P}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Unbiased strategy player (child e))
  :
    Unbiased strategy player (roll odds child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      Simplex.mean_bind_eq_sum,
      previous,
      sum_smul_counterfactual,
      counterfactual,
      value
    ]

theorem
  unbiased_them
    {strategy : Strategy I}
    {player   : P}
    (info     : I)
    (child    : Menu info → Game I)
    (distinct : Info.player info ≠ player)
    (previous : ∀ a, Unbiased strategy player (child a))
  :
    Unbiased strategy player (move info child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      distinct,
      ↓reduceIte,
      Simplex.mean_bind_eq_sum,
      previous,
      sum_smul_counterfactual,
      counterfactual,
      value
    ]

/-- Every explored child's exact values, lifted and summed, are the node's exact values. -/
theorem
  sum_single_counterfactual
    (strategy : Strategy I)
    (info     : I)
    (child    : Menu info → Game I)
  :
    ∑ a, Draw.single strategy info a
      ((child a).counterfactual strategy (Info.player info) 1, (child a).value strategy (Info.player info)) =
    ((move info child).counterfactual strategy (Info.player info) 1,
     (move info child).value          strategy (Info.player info))
  :=
    by
    refine Prod.ext ?_ ?_
    · simp only [
        Draw.single_apply,
        Prod.fst_sum,
        Finset.sum_add_distrib,
        sum_single_single,
        counterfactual,
        ↓reduceIte,
        one_mul
      ]
      exact add_comm _ _
    · simp only [
        Draw.single_apply,
        Prod.snd_sum,
        value
      ]

theorem
  unbiased_mine
    {strategy : Strategy I}
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, Unbiased strategy (Info.player info) (child a))
  :
    Unbiased strategy (Info.player info) (move info child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      ↓reduceIte,
      Simplex.mean_total,
      Simplex.mean_map,
      id_eq,
      Simplex.mean_of_isLinearMap (Draw.single _ _ _).isLinear,
      previous
    ]
    exact sum_single_counterfactual strategy info child

/-- External sampling is unbiased: its expected values are the exact counterfactual values and value. -/
theorem
  unbiased
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Unbiased strategy player game
  :=
    player_induction
      (fun _ => Simplex.mean_pure _ id)
      unbiased_roll
      unbiased_mine
      unbiased_them
      player
      game

end Game
