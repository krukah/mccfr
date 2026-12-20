import Mccfr
namespace Bridge

variable
  [Info I E P]

/-- What one deviation per player gains the players in total: `Extensive.totalDeviationGain`, read off the tree
alone. -/
noncomputable abbrev
  totalDeviationGain
    (game        : Game I)
    (comparators : P → Strategy I)
    (strategy    : Strategy I)
  :
    ℝ
  :=
    ∑ player,
    (game.value ((comparators player).splice strategy player) player -
     game.value                              strategy         player)

/-- Splicing a strategy into itself changes nothing. -/
theorem
  splice_self
    (strategy : Strategy I)
    (player   : P)
  :
    strategy.splice strategy player = strategy
  :=
    by
    funext info
    simp only [
      Strategy.splice,
      ite_self
    ]

/-- When only `who` deviates, the players' total gain is `who`'s. -/
theorem
  totalDeviationGain_update
    (game       : Game I)
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (who        : P)
  :
    totalDeviationGain game (Function.update (fun _ => strategy) who comparator) strategy =
    game.value (comparator.splice strategy who) who - game.value strategy who
  :=
    by
    rw [
      totalDeviationGain,
      Finset.sum_eq_single who
        (fun other _ apart => by
          rw [
            Function.update_of_ne apart,
            splice_self,
            sub_self
          ])
        (fun absent => absurd (Finset.mem_univ who) absent),
      Function.update_self
    ]

end Bridge
