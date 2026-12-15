import Mccfr.Choice.Below
import Mccfr.Game.Gather
import Mccfr.Game.Recall
import Mccfr.Simplex.Density
import Mccfr.Choice.Suffix
import Mccfr.Strategy
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- At `player`'s infosets: how often the others reach it, summed over its nodes. -/
noncomputable abbrev
  mass
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (game     : Game I)
  :
    I → ℝ
  :=
    game.gather (fun _ _ reach => reach) strategy player reach

/-- Below `game`, `info`'s nodes are reached at most as often as `game` is. -/
def
  Capped
    (strategy : Strategy I)
    (player   : P)
    (past     : Past I)
    (info     : I)
    (game     : Game I)
  :
    Prop
  :=
    ∀ seen reach,
    0 ≤ reach →
    game.Recalls past seen →
    game.mass strategy player reach info ≤ reach

/-- Perfect recall: an infoset's nodes below any node are reached at most as often as that node. -/
theorem
  capped
    (strategy : Strategy I)
    (player   : P)
    (past     : Past I)
    (info     : I)
    (game     : Game I)
  :
    game.Capped strategy player past info
  :=
    info_induction
      (info := info)
      (fun _ _ _ semipos _ => semipos)
      (fun odds _ previous seen reach semipos below => (gather_roll (fun _ _ reach => reach) _ _ _ _ _ _).trans_le
        (odds.sum_le_of_forall_le_mul_density _ reach fun e =>
          previous e seen _ (mul_nonneg semipos (odds.density_nonneg e)) (below e)))
      (fun child _ _ reach _ recalled => by
        have empty : ∀ a, (child a).mass strategy (Info.player info) reach info = 0 :=
          fun a => unreached (fun _ _ reach => reach) strategy info _ past (child a) _ reach (recalled.2 a)
            (by simpa using Choice.not_below_self _ _)
        simp [gather_self, empty])
      (fun node child moved previous _ reach semipos ⟨_, below⟩ => by
        have dead := fun a apart => unreached (fun _ _ reach => reach) strategy info (Info.player node) past
          (child a) _ reach (below a) (by simpa using apart)
        rw [mass, gather_mine _ strategy reach info child moved]
        exact Weights.sum_le_of_unique _ _ reach (fun _ _ => Choice.eq_of_suffix)
          (fun a => previous a _ reach semipos (below a)) dead semipos)
      (fun node child distinct previous _ reach semipos recalled => by
        rw [mass, gather_them _ strategy reach info child distinct]
        exact (strategy node).sum_le_of_forall_le_mul_density _ reach fun a =>
          previous a _ _ (mul_nonneg semipos ((strategy node).density_nonneg a)) (recalled.2 a))
      player
      game

end Game
