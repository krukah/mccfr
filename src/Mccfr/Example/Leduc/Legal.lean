import Style

namespace Example.Leduc

/-- Which actions a round allows after `bets` bets: a fold only facing a bet, and a raise only while the round holds
fewer than two bets. -/
abbrev
  Legal
    (bets   : Fin 3)
    (action : Fin 3)
  :
    Prop
  :=
    (action = 0 → bets ≠ 0) ∧ (action = 2 → bets ≠ 2)

end Example.Leduc
