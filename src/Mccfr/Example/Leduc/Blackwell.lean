import Mccfr.Example.Leduc.Recall
import Mccfr.Extensive.Accumulates.Nash
namespace Example.Leduc

/-- An infoset has as many actions as its round allows: three facing one bet, two otherwise. -/
theorem
  card_menu
    (spot : Spot)
  :
    Fintype.card (Menu spot) = if spot.bets = 1 then 3 else 2
  :=
    by
    calc Fintype.card (Menu spot)
      _ = (Info.menu spot).card          := Fintype.card_coe _
      _ = (legal spot.bets).card         := Finset.card_map _
      _ = if spot.bets = 1 then 3 else 2 :=
        (by decide : ∀ bets, (legal bets).card = if bets = 1 then 3 else 2) spot.bets

/-- Leduc hold'em has 288 infosets: six betting spots for each of three ranks in the first round, and in the second
for each rank, each of five ways the first round closed, and each board rank. -/
theorem
  card_spot
  :
    Fintype.card Spot = 288
  :=
    (Fintype.card_congr Spot.equiv).trans (by simp)

/-- The players' regret bounds in Leduc hold'em: `2 * 13 * √(|menu| epochs)` at each infoset, of which 96 face one
bet and have three actions, and 192 have two. -/
theorem
  sum_blackwell
    (epochs : ℕ)
  :
    ∑ player, Extensive.blackwell Spot 13 epochs player = 4992 * √(2 * epochs) + 2496 * √(3 * epochs)
  :=
    by
    simp only [
      Extensive.blackwell,
      Extensive.infosetsOf,
      Regret.blackwell,
      card_menu,
      Finset.sum_fiberwise
    ]
    rw [← Spot.equiv.symm.sum_comp]
    simp only [
      Fintype.sum_prod_type,
      Spot.equiv,
      Equiv.coe_fn_symm_mk,
      Fin.sum_univ_three,
      Fin.sum_univ_two,
      Fin.reduceEq,
      ↓reduceIte
    ]
    simp only [
      Finset.sum_const,
      Finset.card_univ,
      Fintype.card_option,
      Fintype.card_prod,
      Fintype.card_bool,
      Fintype.card_fin,
      nsmul_eq_mul
    ]
    push_cast
    ring

/-- Vanilla CFR's average strategy in Leduc hold'em is Nash up to `(4992 √(2 epochs) + 2496 √(3 epochs)) / epochs`:
`Extensive.isNash_averageStrategy` with the game's own numbers. -/
theorem
  isNash_averageStrategy
    (epochs : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      ((4992 * √(2 * epochs) + 2496 * √(3 * epochs)) / epochs)
      (extensive.cfrVanilla epochs).averageStrategy
  :=
    by
    rw [← sum_blackwell]
    exact extensive.isNash_averageStrategy (Fintype.card_fin 2) zerosum bounded epochs

end Example.Leduc
