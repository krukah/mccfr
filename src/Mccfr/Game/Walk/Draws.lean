import Mccfr.Game.Induction
import Mccfr.Simplex.Support
import Mccfr.Game.Counterfactual.Bounded
import Mccfr.Game.Recall
import Mccfr.Game.Sample.Sampled
import Mccfr.Game.Walk
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Every draw of the walk below `game` is `Sampled`, within the reward bound times the `scale` of the player's
choices so far. -/
def
  Draws
    (branch   : ∀ info : I, (Menu info → Simplex (Draw I)) → Simplex (Draw I))
    (strategy : Strategy I)
    (player   : P)
    (past     : Past I)
    (bound    : ℝ)
    (scale    : History I → ℝ)
    (game     : Game I)
  :
    Prop
  :=
    ∀ seen,
    game.Bounded bound →
    game.Recalls past seen →
    1 ≤ scale (seen player) →
    ∀ draw ∈ (game.walk branch strategy player).support,
    Sampled player past (seen player) (bound * scale (seen player)) draw

variable
  {branch   : ∀ info : I, (Menu info → Simplex (Draw I)) → Simplex (Draw I)}
  {strategy : Strategy I}
  {player   : P}
  {past     : Past I}
  {bound    : ℝ}
  {scale    : History I → ℝ}

theorem
  draws_leaf
    (reward : P → ℝ)
  :
    Draws branch strategy player past bound scale (leaf reward)
  :=
    by
    intro seen bounded _ grown draw drawn
    rw [Simplex.eq_of_mem_support_pure drawn]
    have semipos := (abs_nonneg (reward player)).trans (bounded player)
    exact sampled_leaf ((bounded player).trans (le_mul_of_one_le_right semipos grown))

theorem
  draws_roll
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Draws branch strategy player past bound scale (child e))
  :
    Draws branch strategy player past bound scale (roll odds child)
  :=
    by
    intro seen bounded below grown draw drawn
    obtain ⟨e, _, drawn⟩ := Simplex.exists_of_mem_support_bind drawn
    exact previous e seen (bounded e) (below e) grown draw drawn

theorem
  draws_them
    (info     : I)
    (child    : Menu info → Game I)
    (distinct : Info.player info ≠ player)
    (previous : ∀ a, Draws branch strategy player past bound scale (child a))
  :
    Draws branch strategy player past bound scale (move info child)
  :=
    by
    intro seen bounded ⟨_, below⟩ grown draw drawn
    simp only [
      walk,
      distinct,
      ↓reduceIte
    ] at drawn
    obtain ⟨a, _, drawn⟩ := Simplex.exists_of_mem_support_bind drawn
    have deeper := previous a _ (bounded a) (below a)
    rw [Function.update_of_ne (Ne.symm distinct)] at deeper
    exact deeper grown draw drawn

/-- At the player's own node, a branch that keeps its children's draws `Sampled` keeps its own. -/
theorem
  draws_mine
    (grows    : ∀ info a, 1 ≤ scale (⟨info, a⟩ :: past info))
    (keeps    : ∀ info draws,
      (∀ a, ∀ draw ∈ (draws a).support,
        Sampled (Info.player info) past (⟨info, a⟩ :: past info) (bound * scale (⟨info, a⟩ :: past info)) draw) →
      ∀ draw ∈ (branch info draws).support,
        Sampled (Info.player info) past (past info) (bound * scale (past info)) draw)
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, Draws branch strategy (Info.player info) past bound scale (child a))
  :
    Draws branch strategy (Info.player info) past bound scale (move info child)
  :=
    by
    intro seen bounded ⟨recalled, below⟩ _ draw drawn
    simp only [
      walk,
      ↓reduceIte
    ] at drawn
    rw [recalled]
    refine keeps info _ (fun a => ?_) draw drawn
    have deeper := previous a _ (bounded a) (below a)
    simp only [Function.update_self] at deeper
    exact deeper (grows info a)

/-- Under perfect recall, a walk whose branch keeps draws `Sampled` stays within the reward bound times the scale
of the player's choices so far. -/
theorem
  draws
    (grows  : ∀ info a, 1 ≤ scale (⟨info, a⟩ :: past info))
    (keeps  : ∀ info draws,
      (∀ a, ∀ draw ∈ (draws a).support,
        Sampled (Info.player info) past (⟨info, a⟩ :: past info) (bound * scale (⟨info, a⟩ :: past info)) draw) →
      ∀ draw ∈ (branch info draws).support,
        Sampled (Info.player info) past (past info) (bound * scale (past info)) draw)
    (player : P)
    (game   : Game I)
  :
    Draws branch strategy player past bound scale game
  :=
    player_induction
      draws_leaf
      draws_roll
      (draws_mine grows keeps)
      draws_them
      player
      game

end Game
