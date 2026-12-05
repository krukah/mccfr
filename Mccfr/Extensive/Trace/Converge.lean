import Mccfr.Extensive.Trace.Budget
import Mccfr.Extensive.Weighted.Exploit
import Mccfr.Extensive.Trace.Variance
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]
  [DecidableEq I]
  [DecidableEq E]

/-- What a run's budget averages to at `seat`: each infoset's Blackwell bound plus its noise's root-epochs growth. -/
noncomputable def
  rate
    (bound  : ℝ)
    (epochs : ℕ)
    (seat   : Fin 2)
  :
    ℝ
  :=
    ∑ info ∈ (myturn seat : Finset I),
    (2 * bound * √(Fintype.card (Menu info) * epochs) +
     Fintype.card (Menu info) * (4 * bound * √epochs))

/-- On average, a run's budget is at most its rate. -/
theorem
  mean_budget_le
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    (seat      : Fin 2)
  :
    (extensive.trace epochs).mean (fun run => extensive.budget bound epochs run seat) ≤
    rate (I := I) bound epochs seat
  :=
    by
    simp only [
      rate,
      budget,
      Lottery.mean_finset_sum,
      Lottery.mean_const_add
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
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.train epochs).mean (fun memory => extensive.exploit memory.average) ≤
    (rate (I := I) bound epochs 0 +
     rate (I := I) bound epochs 1) / epochs
  :=
    by
    rw [← mean_trace]
    calc (extensive.trace epochs).mean (fun run => extensive.exploit run.memory.average)
      _ ≤ (extensive.trace epochs).mean (fun run =>
            (extensive.budget bound epochs run 0 +
             extensive.budget bound epochs run 1) / epochs) :=
        Lottery.mean_mono _ fun run drawn => exploit_le_of_isNash (extensive.isNash_trace bounded epochs drawn)
      _ = ((extensive.trace epochs).mean (fun run => extensive.budget bound epochs run 0) +
           (extensive.trace epochs).mean (fun run => extensive.budget bound epochs run 1)) / epochs := by
        rw [
          Lottery.mean_div,
          Lottery.mean_add
        ]
      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (add_le_add
            (extensive.mean_budget_le bounded epochs 0)
            (extensive.mean_budget_le bounded epochs 1))
          (Nat.cast_nonneg epochs)

end Extensive
