import Mccfr.Example.Kuhn.Recall
import Mccfr.Extensive.Weighted.Nash
namespace Example.Kuhn

/-- Every infoset has two actions. -/
theorem
  card_menu
    (spot : Spot)
  :
    Fintype.card (Menu spot) = 2
  :=
    by
    rw [
      ← Fintype.card_congr (actions spot),
        Fintype.card_bool
    ]

/-- Kuhn poker has twelve infosets. -/
theorem
  card_spot
  :
    Fintype.card Spot = 12
  :=
    by
    rw [Fintype.card_congr Spot.equiv]
    simp

/-- The players' regret bounds in Kuhn poker: `2 * 2 * √(2 epochs)` at each of twelve infosets. -/
theorem
  sum_blackwell
    (epochs : ℕ)
  :
    ∑ player, Extensive.blackwell Spot 2 epochs player = 48 * √(2 * epochs)
  :=
    by
    simp only [
      Extensive.blackwell,
      Extensive.myturn,
      Regret.blackwell,
      card_menu,
      Nat.cast_ofNat
    ]
    rw [
      Finset.sum_fiberwise,
      Finset.sum_const,
      Finset.card_univ,
      card_spot,
      nsmul_eq_mul
    ]
    push_cast
    ring

/-- Vanilla CFR's average strategy in Kuhn poker is Nash up to `48 √(2 epochs) / epochs`: `Extensive.isNash_average`
with the game's own numbers. -/
theorem
  isNash_average
    (epochs : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash (48 * √(2 * epochs) / epochs) (extensive.solve epochs).average
  :=
    by
    rw [← sum_blackwell]
    exact extensive.isNash_average (Fintype.card_fin 2) zerosum bounded epochs

end Example.Kuhn
