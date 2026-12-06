import Bridge.Bridge.Execution
import Bridge.Bridge.Reward
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq E]

/-- GameTheory's utility for a compiled game: what the node a history reached pays. -/
noncomputable def
  utility
    (game    : Game I)
    (history : (execution game).History)
  :
    P → ℝ
  :=
    reward (sub game history.state)

/-- A step never raises the ceiling. -/
theorem
  ceiling_next_le
    (game : Game I)
    (e    : E)
  :
    ceiling (next game e) ≤ ceiling game
  :=
    match game with
    | Game.leaf _          => le_rfl
    | Game.roll _ child    =>
      Finset.single_le_sum
        (f := fun e => ceiling (child e))
        (fun other _ => ceiling_nonneg (child other))
        (Finset.mem_univ e)
    | Game.move info child => by
      by_cases legal : e ∈ Info.menu info
      · simp only [next, legal, ↓reduceDIte]
        exact Finset.single_le_sum
          (f := fun a => ceiling (child a))
          (fun other _ => ceiling_nonneg (child other))
          (Finset.mem_univ (⟨e, legal⟩ : Menu info))
      · simpa [next, legal, ceiling] using ceiling_nonneg (Game.move info child)

theorem
  ceiling_sub_le
    (game : Game I)
    (path : List E)
  :
    ceiling (sub game path) ≤ ceiling game
  :=
    by
    induction path with
    | nil =>
      exact le_rfl
    | cons e path previous =>
      exact (ceiling_next_le (sub game path) e).trans previous

/-- No history pays any player more than the game's ceiling. -/
theorem
  abs_utility_le
    (game    : Game I)
    (history : (execution game).History)
    (player  : P)
  :
    |utility game history player| ≤ ceiling game
  :=
    (abs_reward_le (sub game history.state) player).trans (ceiling_sub_le game history.state)

end Bridge
