import Mccfr.Form.Induction
import Mccfr.HeadsUp
import Mccfr.Form.Recall
import Mccfr.Form.Value
import Mccfr.Choice.Valid
import Mccfr.Strategy.Reach
import Mccfr.Strategy.Splice
namespace Form

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Children weighted alike on both sides keep the averaging. -/
theorem
  sum_weighted_comm
    {Index   : Type*}
    [Fintype Index]
    (scale   : ℝ)
    (weights : Index → ℝ)
    (former  : Index → ℝ)
    (latter  : ℕ → Index → ℝ)
    (reach   : ℕ → ℝ)
    (epochs  : ℕ)
    (each    : ∀ i,
      scale *                              former i =
      ∑ t ∈ Finset.range epochs, reach t * latter t i)
  :
    scale *                              ∑ i, weights i * former i =
    ∑ t ∈ Finset.range epochs, reach t * ∑ i, weights i * latter t i
  :=
    by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc scale * (weights i * former i)
      _ = weights i * (scale * former i) := by ring
      _ = weights i * ∑ t ∈ Finset.range epochs, reach t * latter t i := by rw [each i]
      _ = ∑ t ∈ Finset.range epochs, reach t * (weights i * latter t i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

variable
  {comparator : Strategy I}
  {average    : Strategy I}
  {strategies : ℕ → Strategy I}
  {player     : P}
  {other      : P}
  {past       : I → List (Choice I)}
  {epochs     : ℕ}

/-- Along the averaged player's histories, the average's reach averages the epochs' reaches. -/
def
  ReachAverages
    (average    : Strategy I)
    (strategies : ℕ → Strategy I)
    (past       : I → List (Choice I))
    (epochs     : ℕ)
    (other      : P)
  :
    Prop
  :=
    ∀ s,
    Choice.Valid past other s →
    epochs *                   average.reach s =
    ∑ t ∈ Finset.range epochs, (strategies t).reach s

/-- Below a node, if `other` is averaged and is not the deviating player, playing `average` against a deviation is
the reach-weighted average of playing each epoch's. -/
def
  Averages
    (comparator : Strategy I)
    (average    : Strategy I)
    (strategies : ℕ → Strategy I)
    (player     : P)
    (past       : I → List (Choice I))
    (epochs     : ℕ)
    (other      : P)
    (game       : Form I)
  :
    Prop
  :=
    ReachAverages average strategies past epochs other →
    other ≠ player →
    ∀ seen,
    game.Recalls past seen →
    Choice.Valid past other (seen other) →
    epochs *
    average.reach (seen other) *
    game.value (comparator.splice average player) player =
    ∑ t ∈ Finset.range epochs,
    (strategies t).reach (seen other) *
    game.value (comparator.splice (strategies t) player) player

theorem
  averages_ending
    (payoff : P → ℝ)
  :
    (ending payoff).Averages comparator average strategies player past epochs other
  :=
    by
    intro averaged _ seen _ valid
    simp only [value]
    rw [
      averaged _ valid,
      Finset.sum_mul
    ]

theorem
  averages_chance
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Averages comparator average strategies player past epochs other)
  :
    (chance odds child).Averages comparator average strategies player past epochs other
  :=
    by
    intro averaged distinct seen below valid
    simp only [value]
    exact sum_weighted_comm _ odds.density _ _ _ _ fun e => previous e averaged distinct seen (below e) valid

/-- At the averaged player's infoset, the average's policy splits reach exactly as the epochs' policies do. -/
theorem
  averages_myturn
    (info     : I)
    (child    : Menu info → Form I)
    (previous : ∀ a, (child a).Averages comparator average strategies player past epochs (Info.player info))
  :
    (choice info child).Averages comparator average strategies player past epochs (Info.player info)
  :=
    by
    intro averaged distinct seen ⟨recalled, below⟩ valid
    have deeper := fun a => previous a averaged distinct _ (below a) (by simpa [Choice.Valid, ← recalled] using valid)
    simp only [
      Function.update_self,
      Strategy.reach_cons
    ] at deeper
    simp only [
      value,
      Strategy.splice,
      distinct,
      ↓reduceIte,
      Finset.mul_sum,
      recalled
    ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Eq.trans (by ring) ((deeper a).trans (Finset.sum_congr rfl fun _ _ => by ring))

/-- At the deviating player's infoset, both sides play the comparator. -/
theorem
  averages_urturn
    (heads    : HeadsUp P)
    (info     : I)
    (child    : Menu info → Form I)
    (distinct : Info.player info ≠ other)
    (previous : ∀ a, (child a).Averages comparator average strategies player past epochs other)
  :
    (choice info child).Averages comparator average strategies player past epochs other
  :=
    by
    intro averaged apart seen ⟨_, below⟩ valid
    have myturn := heads.eq_of_ne_of_ne distinct apart
    simp only [
      value,
      Strategy.splice,
      myturn,
      ↓reduceIte
    ]
    refine sum_weighted_comm _ (comparator info).density _ _ _ _ fun a => ?_
    have deeper := previous a averaged apart _ (below a)
    rw [Function.update_of_ne (myturn ▸ apart)] at deeper
    exact deeper valid

/-- Under perfect recall, any deviation's value against the average is the average of its values. -/
theorem
  averages
    (heads : HeadsUp P)
    (other : P)
    (game  : Form I)
  :
    game.Averages comparator average strategies player past epochs other
  :=
    player_induction
      (motive := fun other game => game.Averages comparator average strategies player past epochs other)
      averages_ending
      averages_chance
      averages_myturn
      (averages_urturn heads)
      other
      game

end Form
