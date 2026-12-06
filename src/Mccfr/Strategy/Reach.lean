import Mccfr.Simplex.Density
import Mccfr.Choice
import Mccfr.Strategy
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Probability that `strategy` makes every choice in `choices`. -/
noncomputable def
  reach
    (strategy : Strategy I)
    (choices  : List (Choice I))
  :
    ℝ
  :=
    (choices.map fun c => (strategy c.1).density c.2).prod

theorem
  reach_nil
    (strategy : Strategy I)
  :
    strategy.reach [] = 1
  :=
    by
    simp [reach]

theorem
  reach_cons
    (strategy : Strategy I)
    (choice   : Choice I)
    (choices  : List (Choice I))
  :
    strategy.reach (choice :: choices) =
    (strategy choice.1).density choice.2 * strategy.reach choices
  :=
    by
    simp [reach]

theorem
  reach_nonneg
    (strategy : Strategy I)
    (choices  : List (Choice I))
  :
    0 ≤ strategy.reach choices
  :=
    List.prod_nonneg (List.forall_mem_map.mpr fun c _ => (strategy c.1).density_nonneg c.2)

theorem
  reach_le_one
    (strategy : Strategy I)
    (choices  : List (Choice I))
  :
    strategy.reach choices ≤ 1
  :=
    by
    have below := List.prod_map_le_prod_map₀
      (s := choices)
      (fun c => (strategy c.1).density c.2)
      (fun _ => 1)
      (fun c _ => (strategy c.1).density_nonneg c.2)
      (fun c _ => (strategy c.1).density_le_one c.2)
    simpa [reach] using below

/-- A strategy that gives every edge at least `chance` reaches a history with at least `chance` per choice. -/
theorem
  pow_length_le_reach
    (strategy : Strategy I)
    {chance   : ℝ}
    (semipos  : 0 ≤ chance)
    (dense    : ∀ info a, chance ≤ (strategy info).density a)
    (choices  : List (Choice I))
  :
    chance ^ choices.length ≤ strategy.reach choices
  :=
    by
    induction choices with
    | nil =>
      simp [reach_nil]
    | cons choice rest previous =>
      rw [
        reach_cons,
        List.length_cons,
        pow_succ'
      ]
      exact mul_le_mul (dense choice.1 choice.2) previous (pow_nonneg semipos _) ((strategy choice.1).density_nonneg _)

end Strategy
