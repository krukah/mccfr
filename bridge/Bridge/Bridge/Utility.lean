import Bridge.Bridge.Execution
import Bridge.Bridge.NodeReward
namespace Bridge

variable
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
    nodeReward (sub game history.state)

/-- A step never raises the ceiling. -/
theorem
  rewardCeiling_next_le
    (game : Game I)
    (e    : E)
  :
    rewardCeiling (next game e) ≤ rewardCeiling game
  :=
    match game with
    | Game.leaf _          => le_rfl
    | Game.roll _ child    =>
      Finset.single_le_sum
        (f := fun e => rewardCeiling (child e))
        (fun other _ => rewardCeiling_nonneg (child other))
        (Finset.mem_univ e)
    | Game.move info child => by
      by_cases legal : e ∈ Info.menu info
      · simp only [next, legal, ↓reduceDIte]
        exact Finset.single_le_sum
          (f := fun a => rewardCeiling (child a))
          (fun other _ => rewardCeiling_nonneg (child other))
          (Finset.mem_univ (⟨e, legal⟩ : Menu info))
      · simpa [next, legal, rewardCeiling] using rewardCeiling_nonneg (Game.move info child)

theorem
  rewardCeiling_sub_le
    (game : Game I)
    (path : List E)
  :
    rewardCeiling (sub game path) ≤ rewardCeiling game
  :=
    by
    induction path with
    | nil =>
      exact le_rfl
    | cons e path previous =>
      exact (rewardCeiling_next_le (sub game path) e).trans previous

/-- No history pays any player more than the game's ceiling. -/
theorem
  abs_utility_le
    (game    : Game I)
    (history : (execution game).History)
    (player  : P)
  :
    |utility game history player| ≤ rewardCeiling game
  :=
    (abs_nodeReward_le (sub game history.state) player).trans (rewardCeiling_sub_le game history.state)

end Bridge
