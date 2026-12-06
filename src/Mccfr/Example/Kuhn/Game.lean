import Mccfr.Example.Kuhn.Branch
import Mccfr.Game.Zerosum
import Mccfr.Game.Counterfactual.Bounded
namespace Example.Kuhn

/-- Player 0 is paid `amount`, player 1 pays it. -/
def
  paid
    (amount : ℝ)
    (player : Fin 2)
  :
    ℝ
  :=
    if player = 0
    then amount
    else -amount

/-- The higher card wins `stake` from the lower. -/
def
  showdown
    (stake : ℝ)
    (mine  : Fin 3)
    (hers  : Fin 3)
  :
    Game Spot
  :=
    .leaf (paid (if hers < mine then stake else -stake))

/-- One deal, played out: player 0 holds `mine` and player 1 holds `hers`; each has anted one chip. Player 0 checks or
bets; after a check player 1 checks or bets, and player 0 folds to that bet or calls it; after a bet player 1 folds
or calls. A fold loses the ante, a showdown the ante and any called bet. -/
def
  hand
    (mine : Fin 3)
    (hers : Fin 3)
  :
    Game Spot
  :=
    branch ⟨0, mine, false⟩
      (branch ⟨1, hers, false⟩
        (showdown 1 mine hers)
        (branch ⟨0, mine, true⟩
          (.leaf (paid (-1)))
          (showdown 2 mine hers)))
      (branch ⟨1, hers, true⟩
        (.leaf (paid 1))
        (showdown 2 mine hers))

/-- The six deals of two distinct cards, equally likely. -/
noncomputable def
  deal
  :
    Simplex Edge
  :=
    Simplex.mk
      (Sum.elim (fun cards => if cards.1 = cards.2 then 0 else 6⁻¹) (fun _ => 0))
      (Sum.forall.mpr ⟨fun cards => by
        simp only [Sum.elim_inl]
        split_ifs
        · exact le_rfl
        · positivity,
       fun _ => le_rfl⟩)
      (by
        simp [
          Fintype.sum_sum_type,
          Fintype.sum_prod_type,
          Fin.sum_univ_three
        ]
        ring)

/-- Kuhn poker: chance deals the cards, then the hand is played. No play follows an action dealt as a card. -/
noncomputable def
  game
  :
    Game Spot
  :=
    .roll deal (Sum.elim (fun cards => hand cards.1 cards.2) (fun _ => .leaf (paid 0)))

/-- The game is worth the average of its six deals. -/
theorem
  value_game
    (strategy : Strategy Spot)
    (player   : Fin 2)
  :
    game.value strategy player =
    ((hand 0 1).value strategy player +
     (hand 0 2).value strategy player +
     (hand 1 0).value strategy player +
     (hand 1 2).value strategy player +
     (hand 2 0).value strategy player +
     (hand 2 1).value strategy player) / 6
  :=
    by
    simp [
      game,
      deal,
      Game.value,
      Fintype.sum_sum_type,
      Fintype.sum_prod_type,
      Fin.sum_univ_three
    ]
    ring

/-- A showdown pays as every leaf of at most two chips does. -/
theorem
  leaves_showdown
    {pays  : (Fin 2 → ℝ) → Prop}
    (each  : ∀ amount : ℝ, |amount| ≤ 2 → pays (paid amount))
    {stake : ℝ}
    (small : |stake| ≤ 2)
    (mine  : Fin 3)
    (hers  : Fin 3)
  :
    (showdown stake mine hers).Leaves pays
  :=
    by
    refine each _ ?_
    split_ifs
    · exact small
    · rw [abs_neg]
      exact small

/-- Every leaf pays player 0 at most two chips either way, and player 1 the opposite. -/
theorem
  leaves_game
    {pays : (Fin 2 → ℝ) → Prop}
    (each : ∀ amount : ℝ, |amount| ≤ 2 → pays (paid amount))
  :
    game.Leaves pays
  :=
    by
    have one  : |(1 : ℝ)| ≤ 2 := by simp
    have two  : |(2 : ℝ)| ≤ 2 := by simp
    have fold : |(-1 : ℝ)| ≤ 2 := by simp
    have none : |(0 : ℝ)| ≤ 2 := by simp
    exact Sum.forall.mpr ⟨fun cards =>
      leaves_branch
        (leaves_branch
          (leaves_showdown each one _ _)
          (leaves_branch
            (each _ fold)
            (leaves_showdown each two _ _)))
        (leaves_branch
          (each _ one)
          (leaves_showdown each two _ _)),
      fun _ => each _ none⟩

/-- What one player wins the other loses. -/
theorem
  zerosum
  :
    game.Zerosum
  :=
    leaves_game fun amount _ => by simp [paid]

/-- Nobody wins or loses more than two chips: an ante and a bet. -/
theorem
  bounded
  :
    game.Bounded 2
  :=
    leaves_game fun amount small player => by
      rw [paid]
      split_ifs
      · exact small
      · rw [abs_neg]
        exact small

/-- Player 1's value is player 0's, negated. -/
theorem
  value_one
    (strategy : Strategy Spot)
  :
    game.value strategy 1 = -game.value strategy 0
  :=
    by
    have balance := Game.sum_value_eq_zero strategy game zerosum
    rw [Fin.sum_univ_two] at balance
    linarith

end Example.Kuhn
