import Mccfr.Cut
import Mccfr.Game.Recall
namespace Cut

variable
  [Info I E P]
  {H : Type*}

/-- Perfect recall in a cut tree: at every infoset its player has `seen` exactly the choices in its `past`, and at
the horizon every player has `seen` exactly the choices its label has `known`. -/
def
  Recalls
    (past  : InfosetPast I)
    (known : P → H → History I)
    (seen  : P → History I)
    (cut   : Cut I H)
  :
    Prop
  :=
    match cut with
    | leaf _          => True
    | roll _ child    => ∀ e, (child e).Recalls past known seen
    | move info child => seen (Info.player info) = past info
    ∧                    ∀ a, (child a).Recalls past known
                           (Function.update seen (Info.player info) (⟨info, a⟩ :: past info))
    | stop label rest => (∀ player, seen player = known player (label player)) ∧ rest.Recalls past seen

/-- Perfect recall from the root, where no player has seen anything yet. -/
abbrev
  PerfectRecall
    (past  : InfosetPast I)
    (known : P → H → History I)
    (cut   : Cut I H)
  :
    Prop
  :=
    cut.Recalls past known (fun _ => [])

/-- A cut tree that recalls is a whole game that does. -/
theorem
  recalls_whole
    {past     : InfosetPast I}
    {known    : P → H → History I}
    {seen     : P → History I}
    (cut      : Cut I H)
    (recalled : cut.Recalls past known seen)
  :
    cut.whole.Recalls past seen
  :=
    by
    induction cut generalizing seen with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (recalled e)
    | move _ _ previous =>
      exact ⟨recalled.1, fun a => previous a (recalled.2 a)⟩
    | stop _ _ =>
      exact recalled.2

end Cut
