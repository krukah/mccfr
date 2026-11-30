import Mccfr.State.Spec.CfrGame.Induction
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
    game.Recalls past seen →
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

/-- Along the averaged seat's histories, the average's reach averages the epochs' reaches. -/
def
  Averaging
    (average    : Strategy Info)
    (strategies : ℕ → Strategy Info)
    (past       : Info → List (Choice Info))
    (epochs     : ℕ)
    (other      : Fin 2)
  :
    Prop
  :=
    ∀ s,
    Choice.Valid past other s →
    epochs *                   average.reach s =
    ∑ t ∈ Finset.range epochs, (strategies t).reach s

/-- `Averages`, given that `other` is averaged and is not the deviating seat. -/
def
  Averaged
    (comparator : Strategy Info)
    (average    : Strategy Info)
    (strategies : ℕ → Strategy Info)
    (seat       : Fin 2)
    (past       : Info → List (Choice Info))
    (epochs     : ℕ)
    (other      : Fin 2)
    (game       : CfrGame Info)
  :
    Prop
  :=
    Averaging average strategies past epochs other →
    other ≠ seat →
    Averages comparator average strategies seat other past epochs game

theorem
  averages_ending
    (payoff : ℝ)
  :
    (ending payoff).Averaged comparator average strategies seat past epochs other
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
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
    (previous : ∀ e, (child e).Averaged comparator average strategies seat past epochs other)
  :
    (chance odds child).Averaged comparator average strategies seat past epochs other
  :=
    by
    intro averaged distinct seen below valid
    simp only [value]
    exact sum_weighted_comm _ odds.density _ _ _ _ fun e => previous e averaged distinct seen (below e) valid

/-- At the averaged seat's infoset, the average's policy splits reach exactly as the epochs' policies do. -/
theorem
  averages_average
    (info     : Info)
    (child    : Menu info → CfrGame Info)
    (previous : ∀ a, (child a).Averaged comparator average strategies seat past epochs (CfrInfo.seat info))
  :
    (choice info child).Averaged comparator average strategies seat past epochs (CfrInfo.seat info)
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
    calc _
      _ = _ := by ring
      _ = _ := deeper a
      _ = _ := Finset.sum_congr rfl fun _ _ => by ring

/-- At the deviating seat's infoset, both sides play the comparator. -/
theorem
  averages_deviate
    (info     : Info)
    (child    : Menu info → CfrGame Info)
    (theirs   : CfrInfo.seat info ≠ other)
    (previous : ∀ a, (child a).Averaged comparator average strategies seat past epochs other)
  :
    (choice info child).Averaged comparator average strategies seat past epochs other
  :=
    by
    intro averaged distinct seen ⟨_, below⟩ valid
    have owned : CfrInfo.seat info = seat := by omega
    simp only [
      value,
      Strategy.splice,
      owned,
      ↓reduceIte
    ]
    refine sum_weighted_comm _ (comparator info).density _ _ _ _ fun a => ?_
    have deeper := previous a averaged distinct _ (below a)
    rw [Function.update_of_ne (owned ▸ distinct)] at deeper
    exact deeper valid

/-- Under perfect recall, any deviation's value against the average is the average of its values. -/
theorem
  averages
    (averaged : Averaging average strategies past epochs other)
    (distinct : other ≠ seat)
    (game     : CfrGame Info)
  :
    Averages comparator average strategies seat other past epochs game
  :=
    seat_induction
      (motive := fun other game => game.Averaged comparator average strategies seat past epochs other)
      averages_ending
      averages_chance
      averages_average
      averages_deviate
      other
      game
      averaged
      distinct

end CfrGame
