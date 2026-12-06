import Mccfr.Game.Outcome
import Mccfr.Game.Outcome.Sampled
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

/-- Every draw of the outcome walk below `game` is `Sampled`, within the reward bound times the chance `explore`
had of the player's choices so far, over `floor`: the least chance it has of any of the player's histories. -/
def
  Outcomes
    (explore  : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (past     : Past I)
    (bound    : ℝ)
    (floor    : ℝ)
    (game     : Game I)
  :
    Prop
  :=
    ∀ seen,
    game.Bounded bound →
    game.Recalls past seen →
    floor ≤ explore.reach (seen player) →
    ∀ draw ∈ (game.outcome explore strategy player).support,
    Sampled player past (seen player) (bound * (explore.reach (seen player) / floor)) draw

theorem
  outcomes_leaf
    (explore  : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (past     : Past I)
    (bound    : ℝ)
    {floor    : ℝ}
    (positive : 0 < floor)
    (reward   : P → ℝ)
  :
    Outcomes explore strategy player past bound floor (leaf reward)
  :=
    by
    intro seen bounded _ reached draw drawn
    rw [Simplex.eq_of_mem_support_pure drawn]
    have semipos := (abs_nonneg (reward player)).trans (bounded player)
    have grown   := le_mul_of_one_le_right semipos ((one_le_div positive).mpr reached)
    exact ⟨(bounded player).trans grown, fun _ _ => by simpa using semipos.trans grown, fun _ _ => rfl, fun _ _ => rfl⟩

theorem
  outcomes_roll
    {explore  : Strategy I}
    {strategy : Strategy I}
    {player   : P}
    {past     : Past I}
    {bound    : ℝ}
    {floor    : ℝ}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Outcomes explore strategy player past bound floor (child e))
  :
    Outcomes explore strategy player past bound floor (roll odds child)
  :=
    by
    intro seen bounded below reached draw drawn
    obtain ⟨e, _, drawn⟩ := Simplex.exists_of_mem_support_bind drawn
    exact previous e seen (bounded e) (below e) reached draw drawn

theorem
  outcomes_them
    {explore  : Strategy I}
    {strategy : Strategy I}
    {player   : P}
    {past     : Past I}
    {bound    : ℝ}
    {floor    : ℝ}
    (info     : I)
    (child    : Menu info → Game I)
    (distinct : Info.player info ≠ player)
    (previous : ∀ a, Outcomes explore strategy player past bound floor (child a))
  :
    Outcomes explore strategy player past bound floor (move info child)
  :=
    by
    intro seen bounded ⟨_, below⟩ reached draw drawn
    simp only [
      outcome,
      distinct,
      ↓reduceIte
    ] at drawn
    obtain ⟨a, _, drawn⟩ := Simplex.exists_of_mem_support_bind drawn
    have deeper := previous a _ (bounded a) (below a)
    rw [Function.update_of_ne (Ne.symm distinct)] at deeper
    exact deeper reached draw drawn

/-- At the player's own node the inverse weight cancels the edge's chance, so the bound keeps the chance of the
choices before it. -/
theorem
  outcomes_mine
    {explore  : Strategy I}
    {strategy : Strategy I}
    {past     : Past I}
    {bound    : ℝ}
    {floor    : ℝ}
    (positive : 0 < floor)
    (explores : ∀ info a, floor ≤ explore.reach (⟨info, a⟩ :: past info))
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, Outcomes explore strategy (Info.player info) past bound floor (child a))
  :
    Outcomes explore strategy (Info.player info) past bound floor (move info child)
  :=
    by
    intro seen bounded ⟨recalled, below⟩ _ draw drawn
    simp only [
      outcome,
      ↓reduceIte
    ] at drawn
    obtain ⟨a, _, mapped⟩       := Simplex.exists_of_mem_support_bind drawn
    obtain ⟨inner, deep, scaled⟩ := Simplex.exists_of_mem_support_map mapped
    have reached := explores info a
    have deeper  := previous a _ (bounded a) (below a) (by simpa using reached) inner deep
    simp only [
      Function.update_self,
      Strategy.reach_cons
    ] at deeper reached
    have taken   := left_ne_zero_of_mul (positive.trans_le reached).ne'
    have lifted  := sampled_smul (inv_nonneg.mpr ((explore info).density_nonneg a))
      (sampled_single_apply (strategy := strategy) deeper)
    rw [
      mul_div_assoc,
      mul_left_comm bound,
      inv_mul_cancel_left₀ taken
    ] at lifted
    rw [
      ← scaled,
        recalled
    ]
    exact lifted

/-- Under perfect recall, every outcome walk's values stay within the reward bound over `floor`, times the
chance `explore` had of the player's choices so far. -/
theorem
  outcomes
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
    Outcomes explore strategy player past bound floor game
  :=
    player_induction
      (outcomes_leaf explore strategy _ past bound positive)
      outcomes_roll
      (outcomes_mine positive explores)
      outcomes_them
      player
      game

end Game
