import Mccfr.Game.Counterfactual
import Mccfr.Game.ImportanceSampling
namespace Game

variable
  [Info I E P]

/-- An edge's proposed probability cancels the ratio that corrects it, if every edge that may be taken may be
proposed. -/
theorem
  mul_ratio
    {info     : I}
    {proposed : Simplex (Menu info)}
    {policy   : Simplex (Menu info)}
    (covers   : ∀ a, policy.density a ≠ 0 → proposed.density a ≠ 0)
    (a        : Menu info)
  :
    proposed.density a * (policy.density a / proposed.density a) = policy.density a
  :=
    mul_div_cancel_of_imp' (not_imp_not.mp (covers a))

/-- A scaled draw is scaled on average. -/
theorem
  mean_map_smul
    (scale : ℝ)
    (draws : Simplex (Draw I))
  :
    (draws.map fun draw => scale • draw).mean id = scale • draws.mean id
  :=
    (Simplex.mean_map _ _ _).trans (Simplex.mean_const_smul draws scale id)

variable
  [DecidableEq E]

/-- Importance-corrected external sampling is unbiased: if every edge the strategy may take can be drawn, its expected
values are the exact counterfactual values and value, whatever the edges are drawn by. -/
theorem
  importanceSampling_unbiased
    {proposal : Strategy I}
    {strategy : Strategy I}
    (covers   : ∀ info a, (strategy info).density a ≠ 0 → (proposal info).density a ≠ 0)
    (player   : P)
    (game     : Game I)
  :
    (game.importanceSampling proposal strategy player).mean id =
    (game.counterfactual strategy player 1, game.value strategy player)
  :=
    player_induction
      (motive := fun player game => (game.importanceSampling proposal strategy player).mean id =
        (game.counterfactual strategy player 1, game.value strategy player))
      (leaf := fun _ => Simplex.mean_pure _ id)
      (roll := fun _ _ previous => by
        simp only [
          importanceSampling,
          Simplex.mean_bind_eq_sum,
          previous,
          sum_smul_counterfactual,
          gather,
          value
        ])
      (mine := fun _ _ previous => by
        simp only [
          importanceSampling,
          ↓reduceIte,
          Simplex.mean_total,
          Simplex.mean_map,
          id_eq,
          Simplex.mean_of_isLinearMap (Draw.single _ _ _).isLinear,
          previous,
          Draw.sum_single,
          gather,
          one_mul,
          value,
          add_comm
        ]
        rfl)
      (them := fun info _ distinct previous => by
        simp only [
          importanceSampling,
          distinct,
          ↓reduceIte,
          Simplex.mean_bind_eq_sum,
          mean_map_smul,
          smul_smul,
          mul_ratio (covers info),
          previous,
          sum_smul_counterfactual,
          gather,
          value
        ])
      player
      game

end Game
