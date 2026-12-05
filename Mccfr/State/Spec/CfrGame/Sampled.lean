import Mccfr.Simplex.DotProduct
import Mccfr.State.Spec.CfrGame.Weighted
import Mccfr.State.Steps.Choice.Suffix
import Mccfr.Strategy
import Mccfr.Table
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- What one draw of a sampled walk satisfies below a node where the seat has made the choices `mine`. -/
structure
  Sampled
    (seat  : Fin 2)
    (past  : Info → List (Choice Info))
    (mine  : List (Choice Info))
    (bound : ℝ)
    (draw  : Table Info × ℝ)
  :
    Prop
  where
    abs_value_le   : |draw.2| ≤ bound
    abs_entry_le   : ∀ info a, |draw.1 info a| ≤ bound
    other_eq_zero  : ∀ info, CfrInfo.seat info ≠ seat → draw.1 info = 0
    unseen_eq_zero : ∀ info, ¬ mine <:+ past info     → draw.1 info = 0

/-- Summed at the seat's infoset, explored children's entries stay bounded: the infoset itself gets the
children's values, and any other infoset is seen below at most one child. -/
theorem
  sampled_sum_entry
    {past     : Info → List (Choice Info)}
    {bound    : ℝ}
    (info     : Info)
    (draws    : Menu info → Table Info × ℝ)
    (deeper   : ∀ a, Sampled (CfrInfo.seat info) past (⟨info, a⟩ :: past info) bound (draws a))
    (node     : Info)
    (b        : Menu node)
  :
    |(∑ a, (draws a).1 + Pi.single info (fun a => (draws a).2) : Table Info) node b| ≤ bound
  :=
    by
    have semipos := (abs_nonneg _).trans (deeper (Classical.arbitrary (Menu info))).abs_value_le
    by_cases same : node = info
    · subst same
      have silent := fun a => (deeper a).unseen_eq_zero node fun longer => by simpa using longer.length_le
      simpa [silent] using (deeper b).abs_value_le
    · simp only [
        Pi.add_apply,
        Finset.sum_apply,
        Pi.single_eq_of_ne same,
        Pi.zero_apply,
        add_zero
      ]
      refine abs_sum_le_of_unique _ (fun a => (⟨info, a⟩ :: past info) <:+ past node) bound
        (fun _ _ => Choice.eq_of_suffix) (fun a => (deeper a).abs_entry_le node b) (fun a dead => ?_) semipos
      rw [
        (deeper a).unseen_eq_zero node dead,
        Pi.zero_apply
      ]

/-- Explored children's draws, summed at their seat's infoset, stay `Sampled`. -/
theorem
  sampled_sum
    {strategy : Strategy Info}
    {past     : Info → List (Choice Info)}
    {bound    : ℝ}
    (info     : Info)
    (draws    : Menu info → Table Info × ℝ)
    (deeper   : ∀ a, Sampled (CfrInfo.seat info) past (⟨info, a⟩ :: past info) bound (draws a))
  :
    Sampled (CfrInfo.seat info) past (past info) bound
      (∑ a, (draws a).1 + Pi.single info (fun a => (draws a).2),
       (strategy info).density ⬝ᵥ fun a => (draws a).2)
  :=
    by
    refine ⟨
      (strategy info).abs_dotProduct_le_of_forall_abs_le fun a => (deeper a).abs_value_le,
      sampled_sum_entry info draws deeper,
      ?_,
      ?_
    ⟩
    · intro node distinct
      have moved : node ≠ info := fun same => distinct (same ▸ rfl)
      simp [
        Finset.sum_apply,
        Pi.single_eq_of_ne moved,
        fun a => (deeper a).other_eq_zero node distinct
      ]
    · intro node apart
      have moved := fun same : node = info => apart (same ▸ List.suffix_refl _)
      have quiet := fun a => (deeper a).unseen_eq_zero node fun longer => apart ((List.suffix_cons _ _).trans longer)
      simp [
        Finset.sum_apply,
        Pi.single_eq_of_ne moved,
        quiet
      ]

end CfrGame
