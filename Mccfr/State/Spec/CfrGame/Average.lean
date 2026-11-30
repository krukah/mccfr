import Mccfr.State.Spec.CfrGame.Recall
import Mccfr.State.Spec.CfrGame.Value
import Mccfr.State.Steps.Choice.Valid
import Mccfr.Strategy.Reach
import Mccfr.Strategy.Splice
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Below a node, playing `average` against a deviation is the reach-weighted average of playing each epoch's. -/
def
  Averages
    (comparator : Strategy Info)
    (average    : Strategy Info)
    (strategies : ℕ → Strategy Info)
    (seat       : Fin 2)
    (other      : Fin 2)
    (past       : Info → List (Choice Info))
    (epochs     : ℕ)
    (game       : CfrGame Info)
  :
    Prop
  :=
    ∀ seen,
    game.Recall past seen →
    Choice.Valid past other (seen other) →
    epochs *
    average.reach (seen other) *
    game.value (comparator.splice average seat) seat =
    ∑ t ∈ Finset.range epochs,
    (strategies t).reach (seen other) *
    game.value (comparator.splice (strategies t) seat) seat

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
  {comparator : Strategy Info}
  {average    : Strategy Info}
  {strategies : ℕ → Strategy Info}
  {seat       : Fin 2}
  {other      : Fin 2}
  {past       : Info → List (Choice Info)}
  {epochs     : ℕ}

theorem
  averages_ending
    (averaged : ∀ s, Choice.Valid past other s →
      epochs *                   average.reach s =
      ∑ t ∈ Finset.range epochs, (strategies t).reach s)
    (payoff   : ℝ)
  :
    Averages comparator average strategies seat other past epochs (ending payoff)
  :=
    by
    intro seen _ valid
    simp only [value]
    rw [averaged _ valid, Finset.sum_mul]

theorem
  averages_chance
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
    (previous : ∀ e, Averages comparator average strategies seat other past epochs (child e))
  :
    Averages comparator average strategies seat other past epochs (chance odds child)
  :=
    by
    intro seen below valid
    simp only [value]
    exact sum_weighted_comm _ odds.density _ _ _ _ fun e => previous e seen (below e) valid

/-- At the deviating seat's infoset, both sides play the comparator. -/
theorem
  averages_deviate
    (distinct : other ≠ seat)
    (info     : Info)
    (child    : Menu info → CfrGame Info)
    (owned    : CfrInfo.seat info = seat)
    (previous : ∀ a, Averages comparator average strategies seat other past epochs (child a))
  :
    Averages comparator average strategies seat other past epochs (choice info child)
  :=
    by
    intro seen ⟨_, below⟩ valid
    simp only [value, Strategy.splice, owned, ↓reduceIte]
    refine sum_weighted_comm _ (comparator info).density _ _ _ _ fun a => ?_
    have deeper := previous a _ (below a)
    rw [Function.update_of_ne (owned ▸ distinct)] at deeper
    exact deeper valid

/-- At the averaged seat's infoset, the average's policy splits reach exactly as the epochs' policies do. -/
theorem
  averages_average
    (distinct : other ≠ seat)
    (info     : Info)
    (child    : Menu info → CfrGame Info)
    (mine     : CfrInfo.seat info = other)
    (previous : ∀ a, Averages comparator average strategies seat other past epochs (child a))
  :
    Averages comparator average strategies seat other past epochs (choice info child)
  :=
    by
    subst mine
    intro seen ⟨recalled, below⟩ valid
    have extended : ∀ a, Choice.Valid past (CfrInfo.seat info) (⟨info, a⟩ :: past info) := by
      intro a
      simp only [Choice.Valid, true_and]
      rw [← recalled]
      exact valid
    have deeper := fun a => previous a _ (below a) (by rw [Function.update_self]; exact extended a)
    simp only [Function.update_self, Strategy.reach_cons] at deeper
    simp only [value, Strategy.splice, distinct, ↓reduceIte, Finset.mul_sum, recalled]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc _
      _ = _ := by ring
      _ = _ := deeper a
      _ = _ := Finset.sum_congr rfl fun _ _ => by ring

/-- Under perfect recall, any deviation's value against the average is the average of its values. -/
theorem
  averages
    (averaged : ∀ s, Choice.Valid past other s →
      epochs *                   average.reach s =
      ∑ t ∈ Finset.range epochs, (strategies t).reach s)
    (distinct : other ≠ seat)
    (game     : CfrGame Info)
  :
    Averages comparator average strategies seat other past epochs game
  :=
    by
    induction game with
    | ending payoff =>
      exact averages_ending averaged payoff
    | chance odds child previous =>
      exact averages_chance odds child previous
    | choice info child previous =>
      by_cases owned : CfrInfo.seat info = seat
      · exact averages_deviate distinct info child owned previous
      · exact averages_average distinct info child (by omega) previous

end CfrGame
