import Mccfr.Example.Kuhn.Nodes
import Mccfr.Example.Kuhn.Recall
import Mccfr.Subgame
namespace Example.Kuhn

/-- One deal down to player 0's bet: entering the subgame that follows, everyone holds what was dealt. -/
def
  betted
    (cards : Fin 3 × Fin 3)
  :
    Trunk Spot (Fin 3 × Fin 3)
  :=
    .move ⟨0, cards.1, false⟩ fun edge =>
      if (actions _).symm edge
      then .stop cards
      else
        .move ⟨1, cards.2, false⟩ fun edge =>
          if (actions _).symm edge
          then
            .move ⟨0, cards.1, true⟩ fun edge =>
              if (actions _).symm edge
              then .leaf (Game.paid 0 (if cards.2 < cards.1 then 2 else -2))
              else .leaf (Game.paid 0 (-1))
          else .leaf (Game.paid 0 (if cards.2 < cards.1 then 1 else -1))

/-- What each player did before the bet that enters the subgame: player 0 made it. -/
def
  entry
    (cards  : Fin 3 × Fin 3)
    (player : Fin 2)
  :
    History Spot
  :=
    if player = 0
    then [⟨⟨0, cards.1, false⟩, bet ⟨0, cards.1, false⟩⟩]
    else []

/-- Nothing that enters the subgame is a choice made in it, where player 1 answers a bet. -/
theorem
  entered
    (cards  : Fin 3 × Fin 3)
    (player : Fin 2)
  :
    ∀ choice ∈ entry cards player,
    choice.1 ∉ Finset.univ.filter fun spot : Spot => spot.player = 1 ∧ spot.facing = true
  :=
    by
    intro choice made
    rw [entry] at made
    split_ifs at made with first
    · obtain rfl := List.mem_singleton.mp made
      simp
    · exact (List.not_mem_nil made).elim

/-- Kuhn poker's subgame after player 0 bets: chance deals the two hands by how often it bets each, then player 1 folds
or calls. -/
noncomputable def
  subgame
  :
    Subgame Spot (Fin 3 × Fin 3)
  where
    trunk    := .roll deal (Sum.elim betted fun _ => .leaf (Game.paid 0 0))
    rest     := fun cards => branch ⟨1, cards.2, true⟩ (.leaf (Game.paid 0 1)) (showdown 2 cards.1 cards.2)
    inside   := Finset.univ.filter fun spot => spot.player = 1 ∧ spot.facing = true
    past     := past
    known    := entry
    above    := Sum.forall.mpr ⟨fun _ =>
      ⟨by simp, forall_menu ⟨by simp, forall_menu trivial ⟨by simp, forall_menu trivial trivial⟩⟩ trivial⟩,
      fun _ => trivial⟩
    below    := fun _ => nodes_branch (by simp) trivial trivial
    entered  := entered
    perfect  := Sum.forall.mpr ⟨fun cards =>
      ⟨by simp [past], forall_menu
        ⟨by simp [player_spot, past], forall_menu
          trivial
          ⟨by simp [player_spot, past], forall_menu trivial trivial⟩⟩
        (funext (Fin.forall_fin_two.mpr ⟨by simp [player_spot, entry, past], by simp [player_spot, entry]⟩))⟩,
      fun _ => trivial⟩
    recalled := fun cards => recalls_branch (by simp [entry, past]) trivial trivial

/-- Kuhn poker is the whole game that subgame is a part of. -/
theorem
  game_subgame
  :
    subgame.whole.game = game
  :=
    congrArg (Game.roll deal) (funext (Sum.rec
      (fun _ => congrArg (Game.move _) (funext (forall_menu
        (congrArg (Game.move _) (funext (forall_menu rfl (congrArg (Game.move _) (funext (forall_menu rfl rfl))))))
        rfl)))
      fun _ => rfl))

end Example.Kuhn
