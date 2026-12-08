import Mccfr.Example.Kuhn.Betting
import Mccfr.Example.Kuhn.Recall
import Mccfr.Extensive.Weighted.Nash
import Mccfr.Simplex.Pure
namespace Example.Kuhn

/-- Bet one time in three. -/
noncomputable def
  third
    (spot : Spot)
  :
    Simplex (Menu spot)
  :=
    Simplex.mk
      (fun edge => if (actions spot).symm edge then 3⁻¹ else 1 - 3⁻¹)
      (fun edge => by
        split_ifs
        · positivity
        · linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 3)])
      (by
        rw [sum_menu]
        simp)

/-- An equilibrium of Kuhn poker [Kuhn 1950], the one of [Hoehn et al. 2005] with `α = 0`. Player 0 always checks,
then folds a jack to a bet, calls with a queen one time in three and always with a king. Player 1 bets or calls
with a king, bluffs a jack one time in three after a check, calls a bet with a queen one time in three, and passes
otherwise. -/
noncomputable def
  nash
  :
    Strategy Spot
  :=
    fun spot =>
      if spot.player = 0 ∧ spot.facing = false
      then Simplex.pure (pass spot)
      else
      if spot.card = 2
      then Simplex.pure (bet spot)
      else
      if spot.card = 1 ↔ spot.facing = true
      then third spot
      else Simplex.pure (pass spot)

/-- The equilibrium's betting probabilities. -/
theorem
  betting_nash
    (spot : Spot)
  :
    betting nash spot =
    if spot.player = 0 ∧ spot.facing = false
    then 0
    else
    if spot.card = 2
    then 1
    else
    if spot.card = 1 ↔ spot.facing = true
    then 3⁻¹
    else 0
  :=
    by
    simp only [
      betting,
      nash
    ]
    split_ifs
    · simp [Simplex.density_pure]
    · simp [Simplex.density_pure]
    · simp [third]
    · simp [Simplex.density_pure]

/-- Player 0 cannot do better against the equilibrium than `-1/18`. -/
theorem
  value_splice_zero_le
    (comparator : Strategy Spot)
  :
    game.value (comparator.splice nash 0) 0 ≤ -1 / 18
  :=
    by
    rw [value_game]
    simp only [value_hand]
    simp [
      betting_splice,
      betting_nash
    ]
    nlinarith [
      mul_nonneg
        (sub_nonneg.mpr (betting_le_one comparator ⟨0, 0, false⟩))
        (betting_nonneg                 comparator ⟨0, 0, true⟩),
      mul_nonneg
        (sub_nonneg.mpr (betting_le_one comparator ⟨0, 2, false⟩))
        (sub_nonneg.mpr (betting_le_one comparator ⟨0, 2, true⟩)),
      betting_nonneg comparator ⟨0, 1, false⟩
    ]

/-- Player 1 cannot hold player 0 below `-1/18` against the equilibrium. -/
theorem
  le_value_splice_one
    (comparator : Strategy Spot)
  :
    -1 / 18 ≤ game.value (comparator.splice nash 1) 0
  :=
    by
    rw [value_game]
    simp only [value_hand]
    simp [
      betting_splice,
      betting_nash
    ]
    linarith [
      betting_nonneg comparator ⟨1, 1, false⟩,
      betting_le_one comparator ⟨1, 2, false⟩
    ]

/-- Kuhn poker is worth `-1/18` to the player who acts first [Hoehn et al. 2005], at an equilibrium (`isNash_nash`). -/
theorem
  value_nash
  :
    extensive.game.value nash 0 = -1 / 18
  :=
    by
    rw [
      extensive,
      value_game
    ]
    simp only [value_hand]
    simp [betting_nash]
    linarith

/-- What two deviations gain in total: player 0's deviation raises its value, player 1's lowers it. -/
theorem
  gains_extensive
    (comparators : Fin 2 → Strategy Spot)
    (strategy    : Strategy Spot)
  :
    extensive.gains comparators strategy =
    game.value ((comparators 0).splice strategy 0) 0 -
    game.value ((comparators 1).splice strategy 1) 0
  :=
    by
    simp only [
      Extensive.gains,
      Fin.sum_univ_two,
      Extensive.gain,
      extensive,
      value_one
    ]
    ring

/-- No deviation gains either player anything: `nash` is an exact equilibrium. -/
theorem
  isNash_nash
  :
    extensive.IsNash 0 nash
  :=
    by
    intro comparators
    have first := value_splice_zero_le (comparators 0)
    have other := le_value_splice_one  (comparators 1)
    rw [gains_extensive]
    linarith

end Example.Kuhn
