import Mccfr.Game.Nodes
import Mccfr.Trunk.Whole
namespace Trunk

variable
  [Info I E P]
  {S : Type*}

/-- Every infoset above the cut is one `holds` holds at. -/
abbrev
  Nodes
    (holds : I → Prop)
    (trunk : Trunk I S)
  :
    Prop
  :=
    (trunk.whole fun _ => .leaf 0).Nodes holds

/-- What holds at every infoset above the cut and past it holds throughout the whole game. -/
theorem
  nodes_whole
    {holds : I → Prop}
    {rest  : S → Game I}
    (below : ∀ state, (rest state).Nodes holds)
    (trunk : Trunk I S)
    (above : trunk.Nodes holds)
  :
    (trunk.whole rest).Nodes holds
  :=
    by
    induction trunk with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (above e)
    | move _ _ previous =>
      exact ⟨above.1, fun a => previous a (above.2 a)⟩
    | stop state =>
      exact below state

end Trunk
