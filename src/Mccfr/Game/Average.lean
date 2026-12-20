import Mccfr.Game.Induction
import Mccfr.HeadsUp
import Mccfr.Game.Recall
import Mccfr.Game.Value
import Mccfr.History.Valid
import Mccfr.Strategy.Reach
import Mccfr.Strategy.Splice
namespace Game

variable
  [Info I E P]

/-- Children weighted alike on both sides keep the averaging. -/
theorem
  sum_weighted_comm
    {Index   : Type*}
    [Fintype Index]
    {scale   : ℝ}
    {weights : Index → ℝ}
    {former  : Index → ℝ}
    {latter  : ℕ → Index → ℝ}
    {reach   : ℕ → ℝ}
    {epochs  : ℕ}
    (each    : ∀ i,
      scale *                              former i =
      ∑ t ∈ Finset.range epochs, reach t * latter t i)
  :
    scale *                              ∑ i, weights i * former i =
    ∑ t ∈ Finset.range epochs, reach t * ∑ i, weights i * latter t i
  :=
    by
    simp only [
      Finset.mul_sum,
      mul_left_comm scale,
      each
    ]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]

variable
  {comparator : Strategy I}
  {average    : Strategy I}
  {strategies : ℕ → Strategy I}
  {weights    : ℕ → ℝ}
  {player     : P}
  {past       : InfosetPast I}
  {epochs     : ℕ}

/-- Along the averaged player's histories, the average's reach is the weighted average of the epochs' reaches. -/
def
  ReachAverages
    (average    : Strategy I)
    (strategies : ℕ → Strategy I)
    (weights    : ℕ → ℝ)
    (past       : InfosetPast I)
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
    (past       : InfosetPast I)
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
      (leaf := fun _ averaged _ _ _ valid => by simp only [value, averaged _ valid, Finset.sum_mul])
      (roll := fun odds _ previous averaged rival seen below valid =>
        sum_weighted_comm (weights := odds.density) fun e => previous e averaged rival seen (below e) valid)
      (mine := fun _ _ previous averaged rival seen ⟨recalled, below⟩ valid => by
        have deeper := fun a => previous a averaged rival _ (below a) (by simpa [History.Valid, ← recalled] using valid)
        simp only [Function.update_self, Strategy.reach_cons] at deeper
        simp only [
          value,
          Strategy.splice,
          rival,
          ↓reduceIte,
          Finset.mul_sum,
          recalled
        ]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ =>
          Eq.trans (by ring) ((deeper a).trans (Finset.sum_congr rfl fun _ _ => by ring)))
      (them := fun _ _ distinct previous averaged rival _ recalled valid => by
        simp only [value, Strategy.splice, heads.eq_of_ne_of_ne distinct rival, ↓reduceIte]
        refine sum_weighted_comm fun a => ?_
        have deeper := previous a averaged rival _ (recalled.2 a)
        rw [Function.update_of_ne (Ne.symm distinct)] at deeper
        exact deeper valid)
      other
      game

end Game
