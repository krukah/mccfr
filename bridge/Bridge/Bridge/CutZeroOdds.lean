import Mccfr
namespace Bridge

variable
  [Info I E P]

/-- The game without the chance edges of zero odds: each leads to a leaf that pays nothing. No history of
GameTheory's reaches such an edge, and no value of ours weighs it. -/
noncomputable def
  cutZeroOdds
    (game : Game I)
  :
    Game I
  :=
    match game with
    | Game.leaf reward     => Game.leaf reward
    | Game.roll odds child => Game.roll odds fun e => if odds.density e = 0 then Game.leaf 0 else cutZeroOdds (child e)
    | Game.move info child => Game.move info fun a => cutZeroOdds (child a)

/-- Pruning changes no value: the edges it cuts weigh nothing. -/
theorem
  value_cutZeroOdds
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    (cutZeroOdds game).value strategy player = game.value strategy player
  :=
    by
    induction game with
    | leaf reward =>
      exact rfl
    | roll odds child previous =>
      simp only [
        cutZeroOdds,
        Game.value
      ]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases zero : odds.density e = 0
      · rw [
          zero,
          zero_mul,
          zero_mul
        ]
      · simp only [
          zero,
          ↓reduceIte,
          previous e
        ]
    | move info child previous =>
      simp only [
        cutZeroOdds,
        Game.value,
        previous
      ]

end Bridge
