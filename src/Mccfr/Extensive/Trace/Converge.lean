import Mccfr.Extensive.Trace.Budget
import Mccfr.Extensive.Weighted.Exploit
import Mccfr.Extensive.Trace.Variance
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]
  [DecidableEq I]
  [DecidableEq E]

/-- What a run's budget averages to at `player`: each infoset's Blackwell bound plus its noise's root-epochs growth. -/
noncomputable def
  rate
    (bound  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    ℝ
  :=
    ∑ info ∈ (myturn player : Finset I),
    (2 * bound * √(Fintype.card (Menu info) * epochs) +
     Fintype.card (Menu info) * (4 * bound * √epochs))

/-- On average, a run's budget is at most its rate. -/
theorem
  mean_budget_le
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    (player    : P)
  :
    (extensive.trace epochs).mean (fun run => extensive.budget bound epochs run player) ≤
    rate (I := I) bound epochs player
  :=
    by
    simp only [
      rate,
      budget,
      Simplex.mean_finset_sum,
      Simplex.mean_const_add
    ]
    refine Finset.sum_le_sum fun info _ => add_le_add le_rfl ?_
    calc ∑ e, (extensive.trace epochs).mean (fun run => |extensive.noise epochs run info e|)
      _ ≤ ∑ _ : Menu info, 4 * bound * √epochs :=
        Finset.sum_le_sum fun e _ => extensive.mean_abs_noise_le bounded info e epochs
      _ = Fintype.card (Menu info) * (4 * bound * √epochs) := by simp

/-- MCCFR with external sampling converges to Nash in expectation: the average strategy's expected
exploitability shrinks like the root of the epochs over the epochs. -/
theorem
  mean_exploit_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.train epochs).mean (fun memory => extensive.exploit memory.average) ≤
    (∑ player, rate (I := I) bound epochs player) / epochs
  :=
    by
    rw [← mean_trace]
    calc (extensive.trace epochs).mean (fun run => extensive.exploit run.memory.average)
      _ ≤ (extensive.trace epochs).mean (fun run => (∑ player, extensive.budget bound epochs run player) / epochs) :=
        Simplex.mean_mono _ fun run drawn =>
          exploit_le_of_isNash (extensive.isNash_trace heads zerosum bounded epochs drawn)
      _ = (∑ player, (extensive.trace epochs).mean (fun run => extensive.budget bound epochs run player)) / epochs := by
        rw [
          Simplex.mean_div,
          Simplex.mean_finset_sum
        ]
      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun player _ => extensive.mean_budget_le bounded epochs player)
          (Nat.cast_nonneg epochs)

end Extensive
