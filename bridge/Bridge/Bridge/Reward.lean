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

/-- What a node pays: a leaf its reward, any other node nothing. -/
def
  reward
    (game : Game I)
  :
    P → ℝ
  :=
    match game with
    | Game.leaf reward => reward
    | Game.roll _ _    => 0
    | Game.move _ _    => 0

/-- A bound on every payment below a node: the sum of its leaves' absolute rewards. -/
noncomputable def
  ceiling
    (game : Game I)
  :
    ℝ
  :=
    match game with
    | Game.leaf reward  => ∑ player, |reward player|
    | Game.roll _ child => ∑ e, ceiling (child e)
    | Game.move _ child => ∑ a, ceiling (child a)

theorem
  ceiling_nonneg
    (game : Game I)
  :
    0 ≤ ceiling game
  :=
    by
    induction game with
    | leaf reward =>
      exact Finset.sum_nonneg fun player _ => abs_nonneg (reward player)
    | roll odds child previous =>
      exact Finset.sum_nonneg fun e _ => previous e
    | move info child previous =>
      exact Finset.sum_nonneg fun a _ => previous a

theorem
  abs_reward_le
    (game   : Game I)
    (player : P)
  :
    |reward game player| ≤ ceiling game
  :=
    match game with
    | Game.leaf reward =>
      Finset.single_le_sum
        (f := fun player => |reward player|)
        (fun other _ => abs_nonneg (reward other))
        (Finset.mem_univ player)
    | Game.roll _ _    => by simpa [reward] using ceiling_nonneg (Game.roll _ _)
    | Game.move _ _    => by simpa [reward] using ceiling_nonneg (Game.move _ _)

end Bridge
