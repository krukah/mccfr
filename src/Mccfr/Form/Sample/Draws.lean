import Mccfr.Form.Induction
import Mccfr.Simplex.Support
import Mccfr.Form.Cfactual.Bounded
import Mccfr.Form.Recall
import Mccfr.Form.Sample.Sampled
import Mccfr.Form.Sample.Unbiased
namespace Form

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

/-- Every draw of the sampled walk below `game` is `Sampled`. -/
def
  Draws
    (strategy : Strategy I)
    (player   : P)
    (past     : I → List (Choice I))
    (bound    : ℝ)
    (game     : Form I)
  :
    Prop
  :=
    ∀ seen,
    game.Bounded bound →
    game.Recalls past seen →
    ∀ draw,
    draw ∈ (game.sample strategy player).support →
    Sampled player past (seen player) bound draw

/-- Explored children's draws, lifted and summed. -/
theorem
  sum_lift
    (strategy : Strategy I)
    (info     : I)
    (draws    : Menu info → Table I × ℝ)
  :
    ∑ a, lift strategy info a (draws a) =
    (∑ a, (draws a).1 + Pi.single info (fun a => (draws a).2),
     (strategy info).density ⬝ᵥ fun a => (draws a).2)
  :=
    by
    refine Prod.ext ?_ ?_
    · simp only [
        lift_apply,
        Prod.fst_sum,
        Finset.sum_add_distrib,
        sum_single_single
      ]
    · simp only [
        lift_apply,
        Prod.snd_sum,
        dotProduct
      ]

theorem
  draws_ending
    (strategy : Strategy I)
    (player   : P)
    (past     : I → List (Choice I))
    (bound    : ℝ)
    (payoff   : P → ℝ)
  :
    Draws strategy player past bound (ending payoff)
  :=
    by
    intro seen bounded _ draw drawn
    rw [Simplex.eq_of_mem_support_pure drawn]
    have semipos := (abs_nonneg (payoff player)).trans (bounded player)
    exact ⟨bounded player, fun _ _ => by simpa using semipos, fun _ _ => rfl, fun _ _ => rfl⟩

theorem
  draws_chance
    {strategy : Strategy I}
    {player   : P}
    {past     : I → List (Choice I)}
    {bound    : ℝ}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, Draws strategy player past bound (child e))
  :
    Draws strategy player past bound (chance odds child)
  :=
    by
    intro seen bounded below draw drawn
    obtain ⟨e, _, drawn⟩ := Simplex.exists_of_mem_support_bind drawn
    exact previous e seen (bounded e) (below e) draw drawn

theorem
  draws_urturn
    {strategy : Strategy I}
    {player   : P}
    {past     : I → List (Choice I)}
    {bound    : ℝ}
    (info     : I)
    (child    : Menu info → Form I)
    (distinct : Info.player info ≠ player)
    (previous : ∀ a, Draws strategy player past bound (child a))
  :
    Draws strategy player past bound (choice info child)
  :=
    by
    intro seen bounded ⟨_, below⟩ draw drawn
    simp only [
      sample,
      distinct,
      ↓reduceIte
    ] at drawn
    obtain ⟨a, _, drawn⟩ := Simplex.exists_of_mem_support_bind drawn
    have deeper := previous a _ (bounded a) (below a) draw drawn
    rw [Function.update_of_ne (Ne.symm distinct)] at deeper
    exact deeper

theorem
  draws_myturn
    {strategy : Strategy I}
    {past     : I → List (Choice I)}
    {bound    : ℝ}
    (info     : I)
    (child    : Menu info → Form I)
    (previous : ∀ a, Draws strategy (Info.player info) past bound (child a))
  :
    Draws strategy (Info.player info) past bound (choice info child)
  :=
    by
    intro seen bounded ⟨recalled, below⟩ draw drawn
    simp only [
      sample,
      ↓reduceIte
    ] at drawn
    obtain ⟨lifted, each, summed⟩ := Simplex.exists_of_mem_support_total _ drawn
    choose draws inner unlifted using fun a => Simplex.exists_of_mem_support_map (each a)
    have deeper := fun a => previous a _ (bounded a) (below a) (draws a) (inner a)
    simp only [Function.update_self] at deeper
    rw [
      ← summed,
      ← Finset.sum_congr rfl fun a _ => unlifted a,
        sum_lift,
        recalled
    ]
    exact sampled_sum info draws deeper

/-- Under perfect recall, every sampled walk's values stay within the payoff bound. -/
theorem
  draws
    (strategy : Strategy I)
    (player   : P)
    (past     : I → List (Choice I))
    (bound    : ℝ)
    (game     : Form I)
  :
    Draws strategy player past bound game
  :=
    player_induction
      (draws_ending strategy _ past bound)
      draws_chance
      draws_myturn
      draws_urturn
      player
      game

end Form
