import Mccfr.Depth.Choose.Value
import Mccfr.Simplex.Swap
import Mccfr.Strategy.Resume
import Mccfr.Trunk.Limited
import Mccfr.Trunk.Nodes
namespace Trunk

variable
  [Info I E P]
  {S : Type*}
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [Fintype H]
  [NeZero D]

/-- A depth-limited game is worth what the whole game is, on average over a continuation drawn in advance for every
player and label: each player plays its strategy above the horizon, and past it the continuation drawn at its label. -/
theorem
  value_limited
    {origin        : I → Option H}
    {rest          : S → Game I}
    {label         : S → P → H}
    (continuations : Fin D → Strategy I)
    (strategy      : Strategy (Depth I H D))
    (player        : P)
    (trunk         : Trunk I S)
    (above         : trunk.Nodes fun info => origin info = none)
    (below         : ∀ state, (rest state).Nodes fun info => origin info = some (label state (Info.player info)))
  :
    (trunk.limited continuations rest label).value strategy player =
    (Simplex.pi (Depth.picked strategy)).mean fun plan =>
      (trunk.whole rest).value ((Depth.played strategy).resume continuations origin plan) player
  :=
    by
    induction trunk with
    | leaf _ =>
      exact (Simplex.mean_const _ _).symm
    | roll _ _ previous =>
      simp only [
        limited,
        whole,
        Game.value_roll,
        Simplex.mean_map,
        Sum.elim_inl,
        fun e => previous e (above e)
      ]
      exact Simplex.mean_comm _ _ _
    | move info _ previous =>
      simp only [
        limited,
        whole,
        Game.value_move,
        Strategy.resume_of_none above.1,
        Depth.played,
        Simplex.mean_map,
        fun a => previous a (above.2 a)
      ]
      exact Simplex.mean_comm _ _ _
    | stop state =>
      simp only [
        limited,
        whole,
        Depth.value_choose _ _ _ _ _ (Finset.nodup_toList _),
        Finset.mem_toList,
        Finset.mem_univ,
        ↓reduceIte
      ]
      exact congrArg _ (funext fun plan => (rest state).value_congr player
        ((below state).mono fun info after => (Strategy.resume_of_some after).symm))

end Trunk
