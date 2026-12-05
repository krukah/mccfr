import Mccfr.State.Spec.CfrGame.Induction
import Mccfr.Lottery.Support
import Mccfr.State.Spec.CfrGame.Bounded
import Mccfr.State.Spec.CfrGame.Recall
import Mccfr.State.Spec.CfrGame.Sampled
import Mccfr.State.Spec.CfrGame.Unbiased
namespace CfrGame

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- Every draw of the sampled walk below `game` is `Sampled`. -/
def
  Draws
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (bound    : ℝ)
    (game     : CfrGame Info)
  :
    Prop
  :=
    ∀ seen,
    game.Bounded bound →
    game.Recalls past seen →
    ∀ draw,
    draw ∈ (game.sample strategy seat).support →
    Sampled seat past (seen seat) bound draw

/-- Explored children's draws, lifted and summed. -/
theorem
  sum_lift
    (strategy : Strategy Info)
    (info     : Info)
    (draws    : Menu info → Table Info × ℝ)
  :
    ∑ a, lift strategy info a (draws a) =
    (∑ a, (draws a).1 + Pi.single info (fun a => (draws a).2),
     (strategy info).density ⬝ᵥ fun a => (draws a).2)
  :=
    by
    refine Prod.ext ?_ ?_
    · simp only [
        lift,
        Prod.fst_sum,
        Finset.sum_add_distrib,
        sum_single_single
      ]
    · simp only [
        lift,
        Prod.snd_sum,
        dotProduct
      ]

theorem
  draws_ending
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (bound    : ℝ)
    (payoff   : ℝ)
  :
    Draws strategy seat past bound (ending payoff)
  :=
    by
    intro seen bounded _ draw drawn
    rw [Lottery.eq_of_mem_support_pure drawn]
    have semipos := (abs_nonneg payoff).trans bounded
    refine ⟨?_, fun _ _ => by simpa using semipos, fun _ _ => rfl, fun _ _ => rfl⟩
    split_ifs
    · exact bounded
    · rwa [abs_neg]

theorem
  draws_chance
    {strategy : Strategy Info}
    {seat     : Fin 2}
    {past     : Info → List (Choice Info)}
    {bound    : ℝ}
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
    (previous : ∀ e, Draws strategy seat past bound (child e))
  :
    Draws strategy seat past bound (chance odds child)
  :=
    by
    intro seen bounded below draw drawn
    obtain ⟨e, drawn⟩ := Lottery.exists_of_mem_support_bind_draw drawn
    exact previous e seen (bounded e) (below e) draw drawn

theorem
  draws_other
    {strategy : Strategy Info}
    {seat     : Fin 2}
    {past     : Info → List (Choice Info)}
    {bound    : ℝ}
    (info     : Info)
    (child    : Menu info → CfrGame Info)
    (distinct : CfrInfo.seat info ≠ seat)
    (previous : ∀ a, Draws strategy seat past bound (child a))
  :
    Draws strategy seat past bound (choice info child)
  :=
    by
    intro seen bounded ⟨_, below⟩ draw drawn
    simp only [
      sample,
      distinct,
      ↓reduceIte
    ] at drawn
    obtain ⟨a, drawn⟩ := Lottery.exists_of_mem_support_bind_draw drawn
    have deeper := previous a _ (bounded a) (below a) draw drawn
    rw [Function.update_of_ne (Ne.symm distinct)] at deeper
    exact deeper

theorem
  draws_owned
    {strategy : Strategy Info}
    {past     : Info → List (Choice Info)}
    {bound    : ℝ}
    (info     : Info)
    (child    : Menu info → CfrGame Info)
    (previous : ∀ a, Draws strategy (CfrInfo.seat info) past bound (child a))
  :
    Draws strategy (CfrInfo.seat info) past bound (choice info child)
  :=
    by
    intro seen bounded ⟨recalled, below⟩ draw drawn
    simp only [
      sample,
      ↓reduceIte
    ] at drawn
    obtain ⟨lifted, each, summed⟩ := Lottery.exists_of_mem_support_total _ drawn
    choose draws inner unlifted using fun a => Lottery.exists_of_mem_support_map (each a)
    have deeper := fun a => previous a _ (bounded a) (below a) (draws a) (inner a)
    simp only [Function.update_self] at deeper
    rw [
      summed,
      Finset.sum_congr rfl fun a _ => unlifted a,
      sum_lift,
      recalled
    ]
    exact sampled_sum info draws deeper

/-- Under perfect recall, every sampled walk's values stay within the payoff bound. -/
theorem
  draws
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (bound    : ℝ)
    (game     : CfrGame Info)
  :
    Draws strategy seat past bound game
  :=
    seat_induction
      (draws_ending strategy _ past bound)
      draws_chance
      draws_owned
      draws_other
      seat
      game

end CfrGame
