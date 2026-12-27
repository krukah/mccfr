import Mccfr.Depth
import Mccfr.Game.Recall
import Mccfr.Game.Leaves
namespace Cut

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]

/-- The horizon's own small game: each of `players` in turn picks a continuation, knowing its own label alone, and
then the picks are paid. -/
noncomputable def
  choose
    (label   : P → H)
    (pays    : (P → Fin D) → P → ℝ)
    (players : List P)
    (picked  : P → Fin D)
  :
    Game (Depth I H D)
  :=
    match players with
    | []             => .leaf (pays picked)
    | player :: rest => .move (Depth.pick player (label player)) fun a =>
      choose label pays rest (Function.update picked player (Depth.picks.symm a))

/-- What every payment satisfies, every leaf of the horizon's game does. -/
theorem
  leaves_choose
    {holds   : (P → ℝ) → Prop}
    (label   : P → H)
    {pays    : (P → Fin D) → P → ℝ}
    (each    : ∀ picked, holds (pays picked))
    (players : List P)
    (picked  : P → Fin D)
  :
    (choose (I := I) label pays players picked).Leaves holds
  :=
    by
    induction players generalizing picked with
    | nil =>
      exact each picked
    | cons _ _ previous =>
      exact fun _ => previous _

/-- Picking recalls perfectly: nobody has picked yet at its own pick. -/
theorem
  recalls_choose
    {past    : InfosetPast (Depth I H D)}
    {seen    : P → History (Depth I H D)}
    (label   : P → H)
    (pays    : (P → Fin D) → P → ℝ)
    (players : List P)
    (unique  : players.Nodup)
    (picked  : P → Fin D)
    (known   : ∀ player ∈ players, seen player = past (Depth.pick player (label player)))
  :
    (choose label pays players picked).Recalls past seen
  :=
    by
    induction players generalizing picked seen with
    | nil =>
      exact trivial
    | cons player rest previous =>
      obtain ⟨apart, others⟩ := List.nodup_cons.mp unique
      refine ⟨known player List.mem_cons_self, fun a => previous others _ fun other inside => ?_⟩
      rw [← known other (List.mem_cons_of_mem player inside)]
      exact Function.update_of_ne (ne_of_mem_of_not_mem inside apart) _ _

end Cut
