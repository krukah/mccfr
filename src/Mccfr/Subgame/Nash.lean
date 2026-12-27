import Mccfr.Extensive.Exploit
import Mccfr.Subgame.Value
namespace Subgame

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]
  [DecidableEq S]
  {strategy : Strategy I}
  (subgame : Subgame I S)

/-- Play enters a subgame some of the time, if it enters at some state some of the time. -/
theorem
  reach_pos
    (positive : 0 < subgame.trunk.arrival strategy)
  :
    0 < subgame.reach strategy
  :=
    Fintype.sum_pos positive

/-- What a deviation gains in a subgame, as often as play enters it, it gains in the whole game when played there
alone. -/
theorem
  reach_mul_deviationGain
    (positive   : 0 < subgame.trunk.arrival strategy)
    (comparator : Strategy (Deal I S))
    (player     : P)
  :
    subgame.reach strategy *
    (subgame.dealt strategy positive).deviationGain comparator player (Deal.replay strategy) =
    subgame.whole.deviationGain ((Deal.played comparator).resolve strategy subgame.inside) player strategy
  :=
    by
    have deviates := subgame.value_resolve positive (comparator.splice (Deal.replay strategy) player) player
    have stays    := subgame.value_resolve positive (Deal.replay strategy) player
    rw [Deal.played_splice, Deal.played_replay, Strategy.resolve_splice] at deviates
    rw [Deal.played_replay, Strategy.resolve_self] at stays
    rw [Extensive.deviationGain, Extensive.deviationGain, deviates, stays]
    ring

/-- An equilibrium of the whole game is one of every subgame it enters, under its own ranges: Nash up to `epsilon` in
the whole game is Nash up to `epsilon` over the subgame's reach in the subgame. The converse fails
[Brown & Sandholm 2017b]: solving a subgame by itself is unsafe. -/
theorem
  isNash_dealt
    (positive : 0 < subgame.trunk.arrival strategy)
    {epsilon  : ℝ}
    (nash     : subgame.whole.IsNash epsilon strategy)
  :
    (subgame.dealt strategy positive).IsNash (epsilon / subgame.reach strategy) (Deal.replay strategy)
  :=
    by
    intro comparators
    rw [
      le_div_iff₀' (subgame.reach_pos positive),
      Finset.mul_sum
    ]
    exact (Finset.sum_le_sum fun player _ =>
      (subgame.reach_mul_deviationGain positive (comparators player) player).le).trans
      (nash fun player => (Deal.played (comparators player)).resolve strategy subgame.inside)

/-- What a strategy is exploitable by in a subgame, as often as play enters it, it is in the whole game. -/
theorem
  reach_mul_exploit_dealt_le
    (positive : 0 < subgame.trunk.arrival strategy)
    {bound    : ℝ}
    (bounded  : subgame.whole.game.Bounded bound)
  :
    subgame.reach strategy * (subgame.dealt strategy positive).exploit (Deal.replay strategy) ≤
    subgame.whole.exploit strategy
  :=
    (le_div_iff₀' (subgame.reach_pos positive)).mp
      (Extensive.exploit_le_of_isNash (subgame.isNash_dealt positive (subgame.whole.isNash_exploit bounded strategy)))

end Subgame
