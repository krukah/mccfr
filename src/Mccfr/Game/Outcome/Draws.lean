import Mccfr.Game.Outcome
import Mccfr.Game.Outcome.Sampled
import Mccfr.Game.Walk.Draws
import Mccfr.Strategy.Reach
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]

/-- Under perfect recall, every outcome walk's values stay within the reward bound over `floor`, times the
chance `explore` had of the player's choices so far. -/
theorem
  outcome_draws
    {explore  : Strategy I}
    (strategy : Strategy I)
    (player   : P)
    {past     : Past I}
    (bound    : ℝ)
    {floor    : ℝ}
    (positive : 0 < floor)
    (explores : ∀ info a, floor ≤ explore.reach (⟨info, a⟩ :: past info))
    (game     : Game I)
  :
    Draws (fun info draws => (explore info).bind fun a => (draws a).map fun draw =>
      ((explore info).density a)⁻¹ • Draw.single strategy info a draw)
      strategy player past bound (fun history => explore.reach history / floor) game
  :=
    draws
      (fun info a => (one_le_div positive).mpr (explores info a))
      (fun info _ deeper _ drawn => by
        obtain ⟨a, _, mapped⟩       := Simplex.exists_of_mem_support_bind drawn
        obtain ⟨inner, deep, scaled⟩ := Simplex.exists_of_mem_support_map mapped
        have reached := explores info a
        rw [Strategy.reach_cons] at reached
        have taken   := left_ne_zero_of_mul (positive.trans_le reached).ne'
        have lifted  := sampled_smul (inv_nonneg.mpr ((explore info).density_nonneg a))
          (sampled_single (strategy := strategy) (deeper a inner deep))
        rw [Strategy.reach_cons, mul_div_assoc, mul_left_comm bound, inv_mul_cancel_left₀ taken] at lifted
        exact scaled ▸ lifted)
      player
      game

end Game
