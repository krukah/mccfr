import Mccfr.Game
import Mccfr.Nest
import Mccfr.Simplex.Map

/-- A finite game tree whose menus may have gained off-tree actions: at each choice the blueprint's edges lead to
`child`, and every off-tree action on offer to an `extra` game, which may leave the tree again. -/
inductive
  Nested
    {I     : Type*}
    [Info I E P]
    {J     : Type*}
    {O     : Type*}
    (told  : J → I)
    (offer : J → Finset O)
  where
  | leaf (reward : P → ℝ)
  | roll (odds   : Simplex E) (child : E → Nested told offer)
  | move (info   : Nest told offer)
    (child : Menu (told info) → Nested told offer)
    (extra : { o : O // o ∈ offer info } → Nested told offer)

namespace Nested

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}

/-- The game the blueprint was trained on: forget every off-tree action. -/
def
  trim
    (nested : Nested told offer)
  :
    Game I
  :=
    match nested with
    | leaf reward       => .leaf reward
    | roll odds child   => .roll odds        fun e => (child e).trim
    | move info child _ => .move (told info) fun a => (child a).trim

/-- Every infoset met before any off-tree action is one `holds` holds at. -/
def
  Trunk
    (holds  : Nest told offer → Prop)
    (nested : Nested told offer)
  :
    Prop
  :=
    match nested with
    | leaf _            => True
    | roll _ child      => ∀ e, (child e).Trunk holds
    | move info child _ => holds info ∧ ∀ a, (child a).Trunk holds

/-- Where every infoset is one a claim holds at, every infoset is one a weaker claim holds at. -/
theorem
  Trunk.mono
    {former : Nest told offer → Prop}
    {latter : Nest told offer → Prop}
    (weaker : ∀ info, former info → latter info)
    {nested : Nested told offer}
    (trunk  : nested.Trunk former)
  :
    nested.Trunk latter
  :=
    by
    induction nested with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (trunk e)
    | move _ _ _ previous =>
      exact ⟨weaker _ trunk.1, fun a => previous a (trunk.2 a)⟩

variable
  [DecidableEq J]
  [Fintype O]

/-- The game to solve: every off-tree action on offer is an edge of its menu. Chance never deals one. -/
noncomputable def
  game
    (nested : Nested told offer)
  :
    Game (Nest told offer)
  :=
    match nested with
    | leaf reward           => .leaf reward
    | roll odds child       => .roll (Simplex.map Sum.inl odds) (Sum.elim (fun e => (child e).game) fun _ => .leaf 0)
    | move info child extra => .move info fun a =>
      Sum.elim (fun a => (child a).game) (fun o => (extra o).game) (Nest.split.symm a)

end Nested
