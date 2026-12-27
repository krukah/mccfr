import Mccfr.Cut.Choose.Value
import Mccfr.Cut.Limited
import Mccfr.Cut.Placed
import Mccfr.Simplex.Swap
import Mccfr.Strategy.Resume
namespace Cut

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [Fintype H]
  [NeZero D]

/-- A depth-limited game is worth what the whole game is, on average over a continuation drawn in advance for every
player and label: each player plays its strategy above the horizon, and past it the continuation drawn at its label. -/
theorem
  value_limited
    (continuations : Fin D → Strategy I)
    {origin        : I → Option H}
    (strategy      : Strategy (Depth I H D))
    (player        : P)
    (cut           : Cut I H)
    (placed        : cut.Placed origin)
  :
    (cut.limited continuations).value strategy player =
    (Simplex.pi (Depth.picked strategy)).mean fun plan =>
      cut.whole.value ((Depth.played strategy).resume continuations origin plan) player
  :=
    by
    induction cut with
    | leaf _ =>
      exact (Simplex.mean_const _ _).symm
    | roll _ _ previous =>
      simp only [
        limited,
        whole,
        Game.value_roll,
        Simplex.mean_map,
        Sum.elim_inl,
        fun e => previous e (placed e)
      ]
      exact Simplex.mean_comm _ _ _
    | move info _ previous =>
      simp only [
        limited,
        whole,
        Game.value_move,
        Strategy.resume_of_none placed.1,
        Depth.played,
        Simplex.mean_map,
        fun a => previous a (placed.2 a)
      ]
      exact Simplex.mean_comm _ _ _
    | stop label rest =>
      simp only [
        limited,
        whole,
        value_choose _ _ _ _ _ (Finset.nodup_toList _),
        Finset.mem_toList,
        Finset.mem_univ,
        ↓reduceIte
      ]
      exact congrArg _ (funext fun plan => rest.value_congr player
        (placed.mono fun info after => (Strategy.resume_of_some after).symm))

end Cut
