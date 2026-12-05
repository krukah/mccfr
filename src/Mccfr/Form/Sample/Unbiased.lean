import Mccfr.Form.Induction
import Mccfr.Form.Sample
namespace Form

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
    (game     : Form I)
  :
    Prop
  :=
    (game.sample strategy player).mean id =
    (game.cfactual strategy player 1, game.value strategy player)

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
  unbiased_chance
    {strategy : Strategy I}
    {player   : P}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, Unbiased strategy player (child e))
  :
    Unbiased strategy player (chance odds child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      Simplex.mean_bind_eq_sum,
      previous,
      sum_smul_cfactual,
      cfactual,
      value
    ]

theorem
  unbiased_urturn
    {strategy : Strategy I}
    {player   : P}
    (info     : I)
    (child    : Menu info → Form I)
    (distinct : Info.player info ≠ player)
    (previous : ∀ a, Unbiased strategy player (child a))
  :
    Unbiased strategy player (choice info child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      distinct,
      ↓reduceIte,
      Simplex.mean_bind_eq_sum,
      previous,
      sum_smul_cfactual,
      cfactual,
      value
    ]

theorem
  unbiased_myturn
    {strategy : Strategy I}
    (info     : I)
    (child    : Menu info → Form I)
    (previous : ∀ a, Unbiased strategy (Info.player info) (child a))
  :
    Unbiased strategy (Info.player info) (choice info child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      ↓reduceIte,
      Simplex.mean_total,
      Simplex.mean_map,
      id_eq,
      Simplex.mean_of_isLinearMap (lift _ _ _).isLinear,
      previous
    ]
    refine Prod.ext ?_ ?_
    · simp only [
        lift_apply,
        Prod.fst_sum,
        Finset.sum_add_distrib,
        sum_single_single,
        cfactual,
        ↓reduceIte,
        one_mul
      ]
      exact add_comm _ _
    · simp only [
        lift_apply,
        Prod.snd_sum,
        value
      ]

/-- External sampling is unbiased: its expected values are the exact counterfactual values and value. -/
theorem
  unbiased
    (strategy : Strategy I)
    (player   : P)
    (game     : Form I)
  :
    Unbiased strategy player game
  :=
    player_induction
      (fun _ => Simplex.mean_pure _ id)
      unbiased_chance
      unbiased_myturn
      unbiased_urturn
      player
      game

end Form
