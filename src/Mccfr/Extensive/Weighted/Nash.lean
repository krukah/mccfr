import Mccfr.Extensive.Weighted.Average
import Mccfr.Extensive.Solve.Regret
import Mccfr.Game.Zerosum
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- No deviation per player gains the players more than `epsilon` in total. -/
def
  IsNash
    (extensive : Extensive I)
    (epsilon   : ℝ)
    (strategy  : Strategy I)
  :
    Prop
  :=
    ∀ comparators, extensive.gains comparators strategy ≤ epsilon

/-- Against one comparator, a player's weighted gain over the epochs is its limit plus the value it lost to the
average. -/
theorem
  mul_gain_average_le
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {weights    : ℕ → ℝ}
    {epochs     : ℕ}
    (heads      : HeadsUp P)
    (scaled     : extensive.Scaled memory strategies weights epochs)
    (semipos    : 0 ≤ weights)
    (limit      : P → ℝ)
    (limited    : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, weights t * extensive.gain comparator player (strategies t) ≤ limit player)
    (comparator : Strategy I)
    (player     : P)
  :
    (∑ t ∈ Finset.range epochs, weights t) * extensive.gain comparator player memory.average ≤
    limit player +
    ∑ t ∈ Finset.range epochs, weights t * extensive.game.value (strategies t) player -
    (∑ t ∈ Finset.range epochs, weights t) * extensive.game.value memory.average player
  :=
    by
    obtain ⟨other, distinct⟩ := heads.exists_ne player
    have deviated := scaled.mul_value_average heads semipos comparator player other distinct
    have bounded  := limited comparator player
    simp only [
      gain,
      mul_sub,
      Finset.sum_sub_distrib
    ] at bounded
    rw [
      gain,
      mul_sub,
      deviated
    ]
    linarith

/-- If no deviation's weighted gain over the epochs exceeds its player's `limit`, the weighted average is Nash up
to the limits over the total weight: the folk theorem under the weighted averaging of [Brown & Sandholm 2019a]. -/
theorem
  isNash_average_of_scaled
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {weights    : ℕ → ℝ}
    {epochs     : ℕ}
    (heads      : HeadsUp P)
    (zerosum    : extensive.game.Zerosum)
    (scaled     : extensive.Scaled memory strategies weights epochs)
    (semipos    : 0 ≤ weights)
    (positive   : 0 < ∑ t ∈ Finset.range epochs, weights t)
    (limit      : P → ℝ)
    (limited    : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, weights t * extensive.gain comparator player (strategies t) ≤ limit player)
  :
    extensive.IsNash ((∑ player, limit player) / ∑ t ∈ Finset.range epochs, weights t) memory.average
  :=
    by
    intro comparators
    have each    := fun player =>
      mul_gain_average_le heads scaled semipos limit limited (comparators player) player
    have cancel  : ∑ player, ∑ t ∈ Finset.range epochs, weights t * extensive.game.value (strategies t) player = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [
        ← Finset.mul_sum,
          Game.sum_value_eq_zero (strategies t) extensive.game zerosum,
          mul_zero
      ]
    have balance := Game.sum_value_eq_zero memory.average extensive.game zerosum
    have total   := Finset.sum_le_sum fun player (_ : player ∈ Finset.univ) => each player
    rw [
      ← Finset.mul_sum,
        Finset.sum_sub_distrib,
        Finset.sum_add_distrib,
      ← Finset.mul_sum,
        cancel,
        balance
    ] at total
    rw [le_div_iff₀ positive]
    linarith

/-- If no deviation gains a player more than its `limit` over the epochs, the weighted average is Nash up to
the limits over `epochs`. -/
theorem
  isNash_average_of_weighted
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {epochs     : ℕ}
    [NeZero epochs]
    (heads      : HeadsUp P)
    (zerosum    : extensive.game.Zerosum)
    (weighted   : extensive.Weighted memory strategies epochs)
    (limit      : P → ℝ)
    (limited    : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, extensive.gain comparator player (strategies t) ≤ limit player)
  :
    extensive.IsNash ((∑ player, limit player) / epochs) memory.average
  :=
    by
    have positive : (0 : ℝ) < ∑ t ∈ Finset.range epochs, (fun _ => 1) t := by
      simpa using NeZero.pos epochs
    have nashed   := isNash_average_of_scaled heads zerosum weighted.scaled (fun _ => zero_le_one) positive limit
      (by simpa using limited)
    simpa using nashed

/-- Vanilla CFR converges [Zinkevich et al. 2007]: the average strategy is Nash up to the players' regret bounds
over `epochs`. -/
theorem
  isNash_average
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      ((∑ player, blackwell I bound epochs player) / epochs)
      (extensive.solve epochs).average
  :=
    isNash_average_of_weighted heads zerosum (extensive.weighted_solve epochs)
      (blackwell I bound epochs)
      (fun comparator player => extensive.sum_gain_played_le comparator player bounded epochs)

end Extensive
