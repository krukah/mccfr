import Mccfr.Game.Outcome
import Mccfr.Game.Walk.Unbiased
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

/-- Outcome sampling under an exploration that can take every edge is unbiased: its expected values are the
exact counterfactual values and value, as the edge's probability cancels its inverse weight.
[Lanctot et al. 2009], Lemma 1. -/
theorem
  outcome_unbiased
    {explore  : Strategy I}
    (full     : ∀ info a, (explore info).density a ≠ 0)
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    (game.outcome explore strategy player).mean id =
    (game.counterfactual strategy player 1, game.value strategy player)
  :=
    unbiased
      (fun _ _ => by
        simp only [
          Simplex.mean_bind_eq_sum,
          Simplex.mean_map,
          id_eq,
          Simplex.mean_const_smul,
          Simplex.mean_of_isLinearMap (Draw.single _ _ _).isLinear,
          smul_smul,
          mul_inv_cancel₀ (full _ _),
          one_smul
        ])
      player
      game

end Game
