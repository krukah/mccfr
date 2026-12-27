import Mccfr.Deal.Info
import Mccfr.InfosetPast
namespace Deal

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]

/-- The same choice, after the deal. -/
noncomputable def
  lift
    (choice : Choice I)
  :
    Choice (Deal I S)
  :=
    ⟨play choice.1, edges choice.2⟩

/-- After the deal every infoset's player did before it what it did without the deal. -/
noncomputable def
  past
    (past : InfosetPast I)
  :
    InfosetPast (Deal I S)
  :=
    fun info => (past info).map (lift (I := I))

end Deal
