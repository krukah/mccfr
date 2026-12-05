import Mccfr.State.Spec.CfrGame.Induction
import Mccfr.State.Spec.CfrGame.Sample
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- On average, external sampling recovers the exact counterfactual values and value. -/
def
  Unbiased
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (game     : CfrGame Info)
  :
    Prop
  :=
    (game.sample strategy seat).expect =
    (game.cfactual strategy seat 1, game.value strategy seat)

/-- Every edge's single entry, summed, is the infoset's whole row. -/
theorem
  sum_single_single
    (info   : Info)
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
    {strategy : Strategy Info}
    {seat     : Fin 2}
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
    (previous : ∀ e, Unbiased strategy seat (child e))
  :
    Unbiased strategy seat (chance odds child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      Lottery.expect_bind_draw,
      previous,
      sum_smul_cfactual,
      cfactual,
      value
    ]

theorem
  unbiased_other
    {strategy : Strategy Info}
    {seat     : Fin 2}
    (info     : Info)
    (child    : Menu info → CfrGame Info)
    (distinct : CfrInfo.seat info ≠ seat)
    (previous : ∀ a, Unbiased strategy seat (child a))
  :
    Unbiased strategy seat (choice info child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      distinct,
      ↓reduceIte,
      Lottery.expect_bind_draw,
      previous,
      sum_smul_cfactual,
      cfactual,
      value
    ]

theorem
  unbiased_owned
    {strategy : Strategy Info}
    (info     : Info)
    (child    : Menu info → CfrGame Info)
    (previous : ∀ a, Unbiased strategy (CfrInfo.seat info) (child a))
  :
    Unbiased strategy (CfrInfo.seat info) (choice info child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      sample,
      ↓reduceIte,
      Lottery.expect_total,
      Lottery.expect_map_of_isLinearMap (isLinearMap_lift _ _ _),
      previous
    ]
    refine Prod.ext ?_ ?_
    · simp only [
        lift,
        Prod.fst_sum,
        Finset.sum_add_distrib,
        sum_single_single,
        cfactual,
        ↓reduceIte,
        one_mul
      ]
      exact add_comm _ _
    · simp only [
        lift,
        Prod.snd_sum,
        value
      ]

/-- External sampling is unbiased: its expected values are the exact counterfactual values and value. -/
theorem
  unbiased
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (game     : CfrGame Info)
  :
    Unbiased strategy seat game
  :=
    seat_induction
      (fun _ => Lottery.expect_pure _)
      unbiased_chance
      unbiased_owned
      unbiased_other
      seat
      game

end CfrGame
