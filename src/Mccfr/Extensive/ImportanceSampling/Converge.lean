import Mccfr.Extensive.ImportanceSampling
import Mccfr.Extensive.OutcomeSampling.Converge
import Mccfr.Strategy.Favor
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  [DecidableEq E]
  {bound     : ℝ}
  {floor     : ℝ}
  (extensive : Extensive I)
  {propose   : Strategy I → Strategy I}

/-- MCCFR with importance-corrected sampling converges to Nash in expectation, at external sampling's rate over
`floor`: the least share the proposal keeps of the strategy's chance of any history of a player. As in
[Lanctot et al. 2009], what is sampled is divided by its probability; here it is the other player's edges. -/
theorem
  mean_exploit_importanceSampling_le
    (heads    : HeadsUp P)
    (zerosum  : extensive.game.Zerosum)
    (bounded  : extensive.game.Bounded bound)
    (positive : 0 < floor)
    (unit     : floor ≤ 1)
    (covers   : ∀ strategy info a, (strategy info).density a ≠ 0 → (propose strategy info).density a ≠ 0)
    (explores : ∀ strategy info a,
      floor * strategy.reach (⟨info, a⟩ :: extensive.past info) ≤
      (propose strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs   : ℕ)
    [NeZero epochs]
  :
    (extensive.mccfr (extensive.importanceSampling propose) epochs).mean
      (fun memory => extensive.exploit memory.averageStrategy) ≤
    summedRate I bound epochs / epochs / floor
  :=
    (extensive.mean_exploit_le_of_estimates heads zerosum
      (extensive.bounded_div heads bounded positive unit)
      (extensive.estimates_importanceSampling heads bounded positive unit covers explores)
      epochs).trans_eq (by rw [summedRate_div, div_right_comm _ (epochs : ℝ) floor])

/-- Drawing the other player's edges with at least half the draws on a line really played, `favor`, costs MCCFR
[Lanctot et al. 2009] at most a factor `2 ^ (depth + 1)`, in a game whose players choose at most `depth` times before
any infoset. -/
theorem
  mean_exploit_favor_le
    (heads   : HeadsUp P)
    (zerosum : extensive.game.Zerosum)
    (bounded : extensive.game.Bounded bound)
    {depth   : ℕ}
    (shallow : ∀ info, (extensive.past info).length ≤ depth)
    (line    : ∀ info : I, Option (Menu info))
    (epochs  : ℕ)
    [NeZero epochs]
  :
    (extensive.mccfr (extensive.importanceSampling (Strategy.favor line)) epochs).mean
      (fun memory => extensive.exploit memory.averageStrategy) ≤
    summedRate I bound epochs / epochs * 2 ^ (depth + 1)
  :=
    by
    simpa [div_eq_mul_inv] using extensive.mean_exploit_importanceSampling_le heads zerosum bounded
      (pow_pos one_half_pos (depth + 1))
      (pow_le_one₀ one_half_pos.le one_half_lt_one.le)
      (Strategy.density_favor_ne_zero line)
      (fun strategy info a => strategy.half_pow_mul_reach_le_favor line (history := ⟨info, a⟩ :: extensive.past info)
        (Nat.succ_le_succ (shallow info)))
      epochs

end Extensive
