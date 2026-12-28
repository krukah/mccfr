import Mccfr.Depth.Info
import Mccfr.InfosetPast
namespace Depth

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]

/-- The same choice, above the horizon of the depth-limited game. -/
noncomputable def
  lift
    (choice : Choice I)
  :
    Choice (Depth I H D)
  :=
    ⟨play choice.1, edges choice.2⟩

/-- What each infoset's player did before: above the horizon the whole game's `past`, at the horizon what its label
has `known`. Nobody recalls a pick, since nobody acts after its own. -/
noncomputable def
  past
    (past  : InfosetPast I)
    (known : P → H → History I)
  :
    InfosetPast (Depth I H D)
  :=
    Sum.rec (fun info => (past info).map lift) fun seat => (known seat.1 seat.2).map lift

end Depth
