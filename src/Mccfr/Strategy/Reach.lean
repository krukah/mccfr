import Mccfr.Simplex.Density
import Mccfr.History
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

/-- Probability that `strategy` makes every choice in `history`. -/
noncomputable def
  reach
    (strategy : Strategy I)
    (history  : History I)
  :
    ℝ
  :=
    (history.map fun c => (strategy c.1).density c.2).prod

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
    (history  : History I)
  :
    strategy.reach (choice :: history) =
    (strategy choice.1).density choice.2 * strategy.reach history
  :=
    by
    simp [reach]

theorem
  reach_nonneg
    (strategy : Strategy I)
    (history  : History I)
  :
    0 ≤ strategy.reach history
  :=
    List.prod_nonneg (List.forall_mem_map.mpr fun c _ => (strategy c.1).density_nonneg c.2)

theorem
  reach_le_one
    (strategy : Strategy I)
    (history  : History I)
  :
    strategy.reach history ≤ 1
  :=
    by
    have below := List.prod_map_le_prod_map₀
      (s := history)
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
    have below := List.prod_map_le_prod_map₀
      (s := choices)
      (fun _ => chance)
      (fun c => (strategy c.1).density c.2)
      (fun _ _ => semipos)
      (fun c _ => dense c.1 c.2)
    simpa [reach] using below

end Strategy
