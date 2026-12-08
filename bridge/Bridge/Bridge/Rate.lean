import Mccfr
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- The players' Blackwell bounds, summed over the infosets. -/
theorem
  sum_blackwell
    [Fintype I]
    (bound  : ℝ)
    (epochs : ℕ)
  :
    ∑ player : P, Extensive.blackwell I bound epochs player =
    ∑ info : I, 2 * bound * √((Info.menu info).card * epochs)
  :=
    by
    simp only [
      Extensive.blackwell,
      Extensive.myturn,
      Regret.blackwell,
      Fintype.card_coe
    ]
    exact Finset.sum_fiberwise Finset.univ Info.player _

/-- The players' MCCFR rates, summed over the infosets. -/
theorem
  sum_rate
    [Fintype I]
    (bound  : ℝ)
    (epochs : ℕ)
  :
    ∑ player : P, Extensive.rate I bound epochs player =
    ∑ info : I, (2 * bound * √((Info.menu info).card * epochs) + (Info.menu info).card * (4 * bound * √epochs))
  :=
    by
    simp only [
      Extensive.rate,
      Extensive.allowance,
      Finset.sum_add_distrib,
      sum_blackwell,
      Extensive.myturn,
      Fintype.card_coe
    ]
    exact congrArg _ (Finset.sum_fiberwise Finset.univ Info.player _)

end Bridge
