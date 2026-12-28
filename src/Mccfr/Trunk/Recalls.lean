import Mccfr.Game.Recall
import Mccfr.Trunk.Whole
namespace Trunk

variable
  [Info I E P]
  {S : Type*}

/-- Perfect recall above a cut: at every infoset its player has `seen` exactly the choices in its `past`, and at a
state of the cut every player has `seen` exactly what it has `known` there. -/
def
  Recalls
    (past  : InfosetPast I)
    (known : S → P → History I)
    (seen  : P → History I)
    (trunk : Trunk I S)
  :
    Prop
  :=
    match trunk with
    | leaf _          => True
    | roll _ child    => ∀ e, (child e).Recalls past known seen
    | move info child => seen (Info.player info) = past info
    ∧                    ∀ a, (child a).Recalls past known
                           (Function.update seen (Info.player info) (⟨info, a⟩ :: past info))
    | stop state      => seen = known state

/-- A trunk that recalls, and games past it that do, make a whole game that does. -/
theorem
  recalls_whole
    {past     : InfosetPast I}
    {known    : S → P → History I}
    {rest     : S → Game I}
    (goes     : ∀ state, (rest state).Recalls past (known state))
    {seen     : P → History I}
    (trunk    : Trunk I S)
    (recalled : trunk.Recalls past known seen)
  :
    (trunk.whole rest).Recalls past seen
  :=
    by
    induction trunk generalizing seen with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (recalled e)
    | move _ _ previous =>
      exact ⟨recalled.1, fun a => previous a (recalled.2 a)⟩
    | stop state =>
      exact recalled ▸ goes state

end Trunk
