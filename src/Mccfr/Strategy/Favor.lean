import Mccfr.Simplex.Favor
import Mccfr.Strategy.Reach
namespace Strategy

variable
  [Info I E P]

/-- Where `line` names the edge really played, a fair coin decides between that edge and a draw by the strategy. -/
noncomputable def
  favor
    (line     : ∀ info : I, Option (Menu info))
    (strategy : Strategy I)
  :
    Strategy I
  :=
    fun info => (line info).elim (strategy info) (strategy info).favor

/-- Favoring a line keeps at least half of every edge's probability. -/
theorem
  half_mul_density_le_favor
    (strategy : Strategy I)
    (line     : ∀ info : I, Option (Menu info))
    (info     : I)
    (edge     : Menu info)
  :
    1 / 2 * (strategy info).density edge ≤ (strategy.favor line info).density edge
  :=
    Option.rec
      (motive := fun mark =>
        1 / 2 * (strategy info).density edge ≤
        (mark.elim (strategy info) (strategy info).favor).density edge)
      (mul_le_of_le_one_left ((strategy info).density_nonneg edge) one_half_lt_one.le)
      (fun played => (strategy info).half_mul_density_le_favor played edge)
      (line info)

/-- A strategy that keeps `share` of another at every edge keeps `share ^ length` of its chance of a history. -/
theorem
  pow_length_mul_reach_le
    {share    : ℝ}
    {strategy : Strategy I}
    {proposal : Strategy I}
    (semipos  : 0 ≤ share)
    (keeps    : ∀ info a, share * (strategy info).density a ≤ (proposal info).density a)
    (history  : History I)
  :
    share ^ history.length * strategy.reach history ≤ proposal.reach history
  :=
    by
    induction history with
    | nil =>
      simp [reach_nil]
    | cons choice history previous =>
      rw [
        reach_cons,
        reach_cons,
        List.length_cons,
        pow_succ',
        mul_mul_mul_comm
      ]
      exact mul_le_mul (keeps _ _) previous
        (mul_nonneg (pow_nonneg semipos _) (strategy.reach_nonneg _)) ((proposal _).density_nonneg _)

/-- Favoring a line keeps at least one in `2 ^ depth` of the chance of at most `depth` choices. -/
theorem
  half_pow_mul_reach_le_favor
    (line     : ∀ info : I, Option (Menu info))
    (strategy : Strategy I)
    {history  : History I}
    {depth    : ℕ}
    (short    : history.length ≤ depth)
  :
    (1 / 2) ^ depth * strategy.reach history ≤ (strategy.favor line).reach history
  :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one one_half_pos.le one_half_lt_one.le short)
      (strategy.reach_nonneg history)).trans
      (pow_length_mul_reach_le one_half_pos.le (strategy.half_mul_density_le_favor line) history)

/-- Favoring a line can still take every edge the strategy can. -/
theorem
  density_favor_ne_zero
    (line     : ∀ info : I, Option (Menu info))
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
    (taken    : (strategy info).density edge ≠ 0)
  :
    (strategy.favor line info).density edge ≠ 0
  :=
    ((mul_pos one_half_pos (((strategy info).density_nonneg edge).lt_of_ne' taken)).trans_le
      (strategy.half_mul_density_le_favor line info edge)).ne'

end Strategy
