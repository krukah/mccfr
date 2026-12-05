import Mccfr.Extensive.Budget
import Mccfr.Extensive.Exploit
import Mccfr.Extensive.Variance
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [Fintype Info]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- On average, a run's budget is each infoset's Blackwell bound plus its noise's root-epochs growth. -/
theorem
  mean_budget_le
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    (seat      : Fin 2)
  :
    (extensive.trace epochs).mean (fun run => extensive.budget bound epochs run seat) ≤
    ∑ info ∈ (owned seat : Finset Info),
    (2 * bound * √(Fintype.card (Menu info) * epochs) +
     Fintype.card (Menu info) * (4 * bound * √epochs))
  :=
    by
    simp only [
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
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.train epochs).mean (fun memory => extensive.exploit memory.average) ≤
    (∑ info ∈ (owned 0 : Finset Info),
      (2 * bound * √(Fintype.card (Menu info) * epochs) +
       Fintype.card (Menu info) * (4 * bound * √epochs)) +
     ∑ info ∈ (owned 1 : Finset Info),
      (2 * bound * √(Fintype.card (Menu info) * epochs) +
       Fintype.card (Menu info) * (4 * bound * √epochs))) /
    epochs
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
      _ ≤ _ := by
        gcongr
        · exact extensive.mean_budget_le bounded epochs 0
        · exact extensive.mean_budget_le bounded epochs 1

end Extensive
