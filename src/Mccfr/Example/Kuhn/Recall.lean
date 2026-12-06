import Mccfr.Example.Kuhn.Game
import Mccfr.Extensive
namespace Example.Kuhn

/-- What each infoset's player did before: player 0 checked before it faced a bet; nobody else has acted. -/
def
  past
  :
    Past Spot
  :=
    fun spot =>
      if spot.player = 0 ∧ spot.facing = true
      then [⟨⟨0, spot.card, false⟩, pass ⟨0, spot.card, false⟩⟩]
      else []

/-- Every deal is played with perfect recall. -/
theorem
  recalls_hand
    (mine : Fin 3)
    (hers : Fin 3)
  :
    (hand mine hers).Recalls past (fun _ => [])
  :=
    recalls_branch
      (by simp [past])
      (recalls_branch
        (by simp [past])
        trivial
        (recalls_branch
          (by simp [past])
          trivial
          trivial))
      (recalls_branch
        (by simp [past])
        trivial
        trivial)

/-- Kuhn poker has perfect recall. -/
theorem
  recalls
  :
    game.Recalls past (fun _ => [])
  :=
    Sum.forall.mpr ⟨fun cards => recalls_hand cards.1 cards.2, fun _ => trivial⟩

/-- Kuhn poker, with its perfect recall. -/
noncomputable def
  extensive
  :
    Extensive Spot
  where
    game     := game
    past     := past
    recalled := recalls

end Example.Kuhn
