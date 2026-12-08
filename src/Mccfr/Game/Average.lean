import Mccfr.Game.Induction
import Mccfr.HeadsUp
import Mccfr.Game.Recall
import Mccfr.Game.Value
import Mccfr.History.Valid
import Mccfr.Strategy.Reach
import Mccfr.Strategy.Splice
namespace Game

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
  {weights    : ℕ → ℝ}
  {player     : P}
  {other      : P}
  {past       : Past I}
  {epochs     : ℕ}

/-- Along the averaged player's histories, the average's reach is the weighted average of the epochs' reaches. -/
def
  ReachAverages
    (average    : Strategy I)
    (strategies : ℕ → Strategy I)
    (weights    : ℕ → ℝ)
    (past       : Past I)
    (epochs     : ℕ)
    (other      : P)
  :
    Prop
  :=
    ∀ history,
    History.Valid past other history →
    (∑ t ∈ Finset.range epochs, weights t) * average.reach history =
    ∑ t ∈ Finset.range epochs, weights t * (strategies t).reach history

/-- Below a node, if `other` is averaged and is not the deviating player, playing `average` against a deviation is
the average of playing each epoch's, weighted by its weight and its reach. -/
def
  Averages
    (comparator : Strategy I)
    (average    : Strategy I)
    (strategies : ℕ → Strategy I)
    (weights    : ℕ → ℝ)
    (player     : P)
    (past       : Past I)
    (epochs     : ℕ)
    (other      : P)
    (game       : Game I)
  :
    Prop
  :=
    ReachAverages average strategies weights past epochs other →
    other ≠ player →
    ∀ seen,
    game.Recalls past seen →
    History.Valid past other (seen other) →
    (∑ t ∈ Finset.range epochs, weights t) *
    average.reach (seen other) *
    game.value (comparator.splice average player) player =
    ∑ t ∈ Finset.range epochs,
    weights t *
    (strategies t).reach (seen other) *
    game.value (comparator.splice (strategies t) player) player

theorem
  averages_leaf
    (reward : P → ℝ)
  :
    (leaf reward).Averages comparator average strategies weights player past epochs other
  :=
    by
    intro averaged _ seen _ valid
    simp only [value]
    rw [
      averaged _ valid,
      Finset.sum_mul
    ]

theorem
  averages_roll
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, (child e).Averages comparator average strategies weights player past epochs other)
  :
    (roll odds child).Averages comparator average strategies weights player past epochs other
  :=
    by
    intro averaged rival seen below valid
    simp only [value]
    exact sum_weighted_comm _ odds.density _ _ _ _ fun e => previous e averaged rival seen (below e) valid

/-- At the averaged player's infoset, the average's policy splits reach exactly as the epochs' policies do. -/
theorem
  averages_mine
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, (child a).Averages comparator average strategies weights player past epochs (Info.player info))
  :
    (move info child).Averages comparator average strategies weights player past epochs (Info.player info)
  :=
    by
    intro averaged rival seen ⟨recalled, below⟩ valid
    have deeper := fun a => previous a averaged rival _ (below a) (by simpa [History.Valid, ← recalled] using valid)
    simp only [
      Function.update_self,
      Strategy.reach_cons
    ] at deeper
    simp only [
      value,
      Strategy.splice,
      rival,
      ↓reduceIte,
      Finset.mul_sum,
      recalled
    ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Eq.trans (by ring) ((deeper a).trans (Finset.sum_congr rfl fun _ _ => by ring))

/-- At the deviating player's infoset, both sides play the comparator. -/
theorem
  averages_them
    (heads    : HeadsUp P)
    (info     : I)
    (child    : Menu info → Game I)
    (distinct : Info.player info ≠ other)
    (previous : ∀ a, (child a).Averages comparator average strategies weights player past epochs other)
  :
    (move info child).Averages comparator average strategies weights player past epochs other
  :=
    by
    intro averaged rival seen ⟨_, below⟩ valid
    have myturn := heads.eq_of_ne_of_ne distinct rival
    simp only [
      value,
      Strategy.splice,
      myturn,
      ↓reduceIte
    ]
    refine sum_weighted_comm _ (comparator info).density _ _ _ _ fun a => ?_
    have deeper := previous a averaged rival _ (below a)
    rw [Function.update_of_ne (myturn ▸ rival)] at deeper
    exact deeper valid

/-- Under perfect recall, any deviation's value against the average is the weighted average of its values. -/
theorem
  averages
    (heads : HeadsUp P)
    (other : P)
    (game  : Game I)
  :
    game.Averages comparator average strategies weights player past epochs other
  :=
    player_induction
      (motive := fun other game => game.Averages comparator average strategies weights player past epochs other)
      averages_leaf
      averages_roll
      averages_mine
      (averages_them heads)
      other
      game

end Game
