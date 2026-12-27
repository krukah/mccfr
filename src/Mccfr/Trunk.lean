import Mccfr.Game
import Mccfr.Strategy

/-- The part of a finite game tree above a subgame, which it enters at one of the states `S`: what everyone holds
there, say. A leaf of the trunk misses the subgame. -/
inductive
  Trunk
    (I : Type*)
    [Info I E P]
    (S : Type*)
  where
  | leaf (reward : P → ℝ)
  | roll (odds   : Simplex E) (child : E         → Trunk I S)
  | move (info   : I)         (child : Menu info → Trunk I S)
  | stop (state  : S)

namespace Trunk

variable
  [Info I E P]
  {S : Type*}

/-- The whole game: at every state of the subgame, `rest` is what is left to play. -/
def
  whole
    (rest  : S → Game I)
    (trunk : Trunk I S)
  :
    Game I
  :=
    match trunk with
    | leaf reward     => .leaf reward
    | roll odds child => .roll odds fun e => (child e).whole rest
    | move info child => .move info fun a => (child a).whole rest
    | stop state      => rest state

/-- How often play enters the subgame at each state: the product of what chance and every player do on the way. -/
noncomputable def
  arrival
    [DecidableEq S]
    (strategy : Strategy I)
    (trunk    : Trunk I S)
  :
    Weights S
  :=
    match trunk with
    | leaf _          => 0
    | roll odds child => ∑ e, odds.density e • (child e).arrival strategy
    | move info child => ∑ a, (strategy info).density a • (child a).arrival strategy
    | stop state      => Pi.single state 1

/-- Every infoset above the subgame is one `holds` holds at. -/
def
  Nodes
    (holds : I → Prop)
    (trunk : Trunk I S)
  :
    Prop
  :=
    match trunk with
    | leaf _          => True
    | roll _ child    => ∀ e, (child e).Nodes holds
    | move info child => holds info ∧ ∀ a, (child a).Nodes holds
    | stop _          => True

end Trunk
