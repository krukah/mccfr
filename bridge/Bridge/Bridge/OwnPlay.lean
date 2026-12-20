import Bridge.Bridge.Extend
import Bridge.Bridge.CutZeroOdds
import Bridge.Bridge.Run
import GameTheory.Protocol.DecisionRecall
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- One entry of GameTheory's own-play record as our choice: the infoset and the edge taken there. -/
def
  entry
    (player : P)
    (played : Option { info : I // Info.player info = player } × E)
  :
    Option (Choice I)
  :=
    match played.1 with
    | none      => none
    | some info =>
      if legal : played.2 ∈ Info.menu info.1
      then some ⟨info.1, ⟨played.2, legal⟩⟩
      else none

/-- What a player has chosen along a history: GameTheory's own-play record, in our choices. -/
noncomputable def
  record
    (game    : Game I)
    (history : (execution game).History)
    (player  : P)
  :
    List (Choice I)
  :=
    ((information game).ownPlay player history.trace).filterMap (entry player)

/-- Each infoset's past: GameTheory's record at its information state, in our choices. -/
noncomputable def
  past
    (game : Game I)
  :
    InfosetPast I
  :=
    fun info => ((information game).recordAt (Info.player info) (some ⟨info, rfl⟩)).filterMap (entry (Info.player info))

/-- Under GameTheory's decision recalls, the mover's record along any history to its infoset is the infoset's
past. -/
theorem
  record_eq_past
    {game    : Game I}
    (recalls : (information game).DecisionRecall)
    (history : (execution game).History)
    {info    : I}
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
  :
    record game history (Info.player info) = past game info
  :=
    by
    have continues : ¬ Stops (sub game history.state) := by
      rw [here]
      exact not_false
    have moves     : Acts (sub game history.state) (Info.player info) := by
      rw [here]
      exact rfl
    rw [
      past,
      ← infoOf_move game history here,
      recalls.recordAt_eq_ownPlay_of_active (Info.player info) history continues moves
    ]
    exact rfl

/-- After the mover takes an edge, its record grows by that choice and nobody else's changes. -/
theorem
  record_move
    {game    : Game I}
    (recalls : (information game).DecisionRecall)
    (history : (execution game).History)
    {info    : I}
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
    (a       : Menu info)
    (next    : (execution game).History)
    (mine    :
      (information game).ownPlay (Info.player info) next.trace =
      ((information game).infoOf (Info.player info) history.trace, a.1) ::
      (information game).ownPlay (Info.player info) history.trace)
    (others  : ∀ player, Info.player info ≠ player →
      (information game).ownPlay player next.trace = (information game).ownPlay player history.trace)
  :
    record game next = Function.update (record game history) (Info.player info) (⟨info, a⟩ :: past game info)
  :=
    by
    funext player
    by_cases apart : Info.player info = player
    · obtain rfl := apart
      rw [
        Function.update_self,
        ← record_eq_past recalls history here,
        record,
        mine,
        infoOf_move game history here
      ]
      simp [
        entry,
        a.2,
        record
      ]
    · rw [
        Function.update_of_ne (Ne.symm apart),
        record,
        others player apart
      ]
      exact rfl

end Bridge
