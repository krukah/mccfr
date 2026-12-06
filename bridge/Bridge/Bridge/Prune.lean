import Mccfr
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- The game without the chance edges of zero odds: each leads to a leaf that pays nothing. No history of
GameTheory's reaches such an edge, and no value of ours weighs it. -/
noncomputable def
  prune
    (game : Game I)
  :
    Game I
  :=
    match game with
    | Game.leaf reward     => Game.leaf reward
    | Game.roll odds child => Game.roll odds fun e => if odds.density e = 0 then Game.leaf 0 else prune (child e)
    | Game.move info child => Game.move info fun a => prune (child a)

/-- Pruning changes no value: the edges it cuts weigh nothing. -/
theorem
  value_prune
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    (prune game).value strategy player = game.value strategy player
  :=
    by
    induction game with
    | leaf reward =>
      exact rfl
    | roll odds child previous =>
      simp only [
        prune,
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
        prune,
        Game.value,
        previous
      ]

end Bridge
