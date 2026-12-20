import Mccfr.Extensive.Accumulates
import Mccfr.Extensive.CfrVanilla.Regret
import Mccfr.Extensive.Blackwell.Summed
import Mccfr.Game.Zerosum
namespace Extensive

variable
  [Info I E P]
  {extensive : Extensive I}
  {memory : Memory I}
  {strategies : ℕ → Strategy I}
  {epochs : ℕ}

/-- Vanilla CFR's weight is every epoch's policy, weighted by its own reach. -/
theorem
  accumulates_cfrVanilla
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    extensive.Accumulates (extensive.cfrVanilla epochs) extensive.played epochs
  :=
    fun info => by
      simp only [one_mul]
      have running := Finset.sum_range_induction _ (fun t => (extensive.cfrVanilla t).weight info) rfl epochs
        fun _ _ => rfl
      exact running.symm

/-- If no deviation's weighted gain over the epochs exceeds its player's `limit`, the weighted average is Nash up
to the limits over the total weight: the folk theorem under the weighted averaging of [Brown & Sandholm 2019a]. -/
theorem
  isNash_averageStrategy_of_accumulatesWeighted
    {weights     : ℕ → ℝ}
    (heads       : HeadsUp P)
    (zerosum     : extensive.game.Zerosum)
    (accumulated : extensive.AccumulatesWeighted memory strategies weights epochs)
    (semipos     : 0 ≤ weights)
    (positive    : 0 < ∑ t ∈ Finset.range epochs, weights t)
    (limit       : P → ℝ)
    (limited     : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, weights t * extensive.deviationGain comparator player (strategies t) ≤ limit player)
  :
    extensive.IsNash ((∑ player, limit player) / ∑ t ∈ Finset.range epochs, weights t) memory.averageStrategy
  :=
    by
    intro comparators
    have spliced  :
        ∀ strategy, extensive.totalDeviationGain comparators strategy =
          ∑ player, extensive.game.value ((comparators player).splice strategy player) player := fun strategy => by
      simp [
        totalDeviationGain,
        deviationGain,
        Game.sum_value_eq_zero strategy extensive.game zerosum
      ]
    have averaged := Finset.sum_congr rfl fun player (_ : player ∈ Finset.univ) =>
      accumulated.mul_value_averageStrategy heads semipos (comparators player) player
    rw [
      ← Finset.mul_sum,
      ← spliced
    ] at averaged
    rw [
      le_div_iff₀ positive,
      mul_comm,
      averaged,
      Finset.sum_comm
    ]
    simp only [
      ← Finset.mul_sum,
      ← spliced
    ]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm.trans_le (Finset.sum_le_sum fun player _ => limited (comparators player) player)

/-- If no deviation gains a player more than its `limit` over the epochs, the weighted average is Nash up to
the limits over `epochs`. -/
theorem
  isNash_averageStrategy_of_accumulates
    [NeZero epochs]
    (heads       : HeadsUp P)
    (zerosum     : extensive.game.Zerosum)
    (accumulated : extensive.Accumulates memory strategies epochs)
    (limit       : P → ℝ)
    (limited     : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, extensive.deviationGain comparator player (strategies t) ≤ limit player)
  :
    extensive.IsNash ((∑ player, limit player) / epochs) memory.averageStrategy
  :=
    by
    simpa using isNash_averageStrategy_of_accumulatesWeighted heads zerosum accumulated (fun _ => zero_le_one)
      (by simpa using NeZero.pos epochs) limit (by simpa using limited)

/-- Vanilla CFR converges [Zinkevich et al. 2007]: the average strategy is Nash up to the players' regret bounds
over `epochs`. -/
theorem
  isNash_averageStrategy
    [Fintype I]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash (summedBlackwell I bound epochs / epochs) (extensive.cfrVanilla epochs).averageStrategy
  :=
    isNash_averageStrategy_of_accumulates heads zerosum (extensive.accumulates_cfrVanilla epochs)
      (blackwell I bound epochs)
      (fun comparator player => extensive.sum_deviationGain_played_le comparator player bounded epochs)

/-- Between two players at zero sum, a coarse correlated equilibrium of the epochs is worth a Nash equilibrium:
the weighted average of the strategies played is Nash up to twice its `epsilon`. -/
theorem
  isNash_averageStrategy_of_isCoarse
    [NeZero epochs]
    {epsilon     : ℝ}
    (heads       : HeadsUp P)
    (zerosum     : extensive.game.Zerosum)
    (accumulated : extensive.Accumulates memory strategies epochs)
    (coarse      : extensive.IsCoarse epsilon (Simplex.empirical strategies epochs))
  :
    extensive.IsNash (2 * epsilon) memory.averageStrategy
  :=
    by
    have positive : (0 : ℝ) < epochs := Nat.cast_pos.mpr (NeZero.pos epochs)
    have nash     := isNash_averageStrategy_of_accumulates heads zerosum accumulated (fun _ => epsilon * epochs)
      fun comparator player =>
        (div_le_iff₀ positive).mp ((Simplex.mean_empirical _ _ _).symm.trans_le (coarse comparator player))
    simpa [
      heads.trans rfl,
      mul_div_assoc
    ] using nash

end Extensive
