import Bridge.Bridge.Pmf
import GameTheory.Protocol.Information
namespace Bridge

variable
  [Info I E P]

/-- Play has stopped: the node is a leaf. -/
def
  Stops
    (game : Game I)
  :
    Prop
  :=
    match game with
    | Game.leaf _   => True
    | Game.roll _ _ => False
    | Game.move _ _ => False

/-- `player` moves at the node. -/
def
  Acts
    (game   : Game I)
    (player : P)
  :
    Prop
  :=
    match game with
    | Game.leaf _      => False
    | Game.roll _ _    => False
    | Game.move info _ => Info.player info = player

/-- The node's mover may take edge `e`. -/
def
  Offers
    (game : Game I)
    (e    : E)
  :
    Prop
  :=
    match game with
    | Game.leaf _      => False
    | Game.roll _ _    => False
    | Game.move info _ => e ∈ Info.menu info

/-- Where one step from the node leads: chance draws its edge, a mover's action is its edge. -/
noncomputable def
  step
    (game  : Game I)
    (path  : List E)
    (joint : P → Option E)
  :
    PMF (List E)
  :=
    match game with
    | Game.leaf _      => PMF.pure path
    | Game.roll odds _ => (pmf odds).map fun e => e :: path
    | Game.move info _ =>
      match joint (Info.player info) with
      | some a => PMF.pure (a :: path)
      | none   => PMF.pure path

/-- What `player` sees at the node: its infoset when it moves there, nothing otherwise. -/
def
  view
    (game   : Game I)
    (player : P)
  :
    Option { info : I // Info.player info = player }
  :=
    match game with
    | Game.leaf _      => none
    | Game.roll _ _    => none
    | Game.move info _ =>
      if mine : Info.player info = player
      then some ⟨info, mine⟩
      else none

/-- The options an information state offers: the infoset's menu, or only standing down. -/
def
  Options
    (player : P)
    (state  : Option { info : I // Info.player info = player })
    (choice : Option E)
  :
    Prop
  :=
    match state, choice with
    | none,      none   => True
    | none,      some _ => False
    | some _,    none   => False
    | some info, some a => a ∈ Info.menu info.1

/-- A joint action is legal at the node: its mover takes an edge on the menu, everyone else stands down. -/
abbrev
  Allows
    (game  : Game I)
    (joint : P → Option E)
  :
    Prop
  :=
    GameTheory.Protocol.IsLegalJoint (Action := fun _ => E) (Acts game) (fun _ => Set.ofPred (Offers game)) joint

end Bridge
