import Mccfr.Choice.Below
import Mccfr.Past
import Mccfr.Simplex.DotProduct
import Mccfr.Choice.Suffix
import Mccfr.Strategy
import Mccfr.Draw
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- What one draw of a sampled walk satisfies below a node where the player has made the history `history`. -/
structure
  Sampled
    (player  : P)
    (past    : Past I)
    (history : History I)
    (bound   : ℝ)
    (draw    : Draw I)
  :
    Prop
  where
    abs_value_le   : |draw.2| ≤ bound
    abs_entry_le   : ∀ info a, |draw.1 info a| ≤ bound
    other_eq_zero  : ∀ info, Info.player info ≠ player → draw.1 info = 0
    unseen_eq_zero : ∀ info, ¬ history <:+ past info  → draw.1 info = 0

/-- A leaf's draw, no entries and a bounded value, is `Sampled`. -/
theorem
  sampled_leaf
    {player  : P}
    {past    : Past I}
    {history : History I}
    {bound   : ℝ}
    {value   : ℝ}
    (bounded : |value| ≤ bound)
  :
    Sampled player past history bound (0, value)
  :=
    ⟨bounded, fun _ _ => by simpa using (abs_nonneg value).trans bounded, fun _ _ => rfl, fun _ _ => rfl⟩

variable
  [DecidableEq I]

/-- Summed at the player's infoset, explored children's entries stay bounded: the infoset itself gets the
children's values, and any other infoset is seen below at most one child. -/
theorem
  abs_sum_add_single_le
    {past   : Past I}
    {bound  : ℝ}
    (info   : I)
    (draws  : Menu info → Draw I)
    (deeper : ∀ a, Sampled (Info.player info) past (⟨info, a⟩ :: past info) bound (draws a))
    (node   : I)
    (b      : Menu node)
  :
    |(∑ a, (draws a).1 + Pi.single info (fun a => (draws a).2) : Table I) node b| ≤ bound
  :=
    by
    have semipos := (abs_nonneg _).trans (deeper (Classical.arbitrary (Menu info))).abs_value_le
    by_cases same : node = info
    · obtain rfl := same
      have silent := fun a => (deeper a).unseen_eq_zero node (Choice.not_below_self ⟨node, a⟩ _)
      simpa [silent] using (deeper b).abs_value_le
    · simp only [
        Pi.add_apply,
        Finset.sum_apply,
        Pi.single_eq_of_ne same,
        Pi.zero_apply,
        add_zero
      ]
      refine Weights.abs_sum_le_of_unique _ (fun a => (⟨info, a⟩ :: past info) <:+ past node) bound
        (fun _ _ => Choice.eq_of_suffix) (fun a => (deeper a).abs_entry_le node b) (fun a dead => ?_) semipos
      rw [
        (deeper a).unseen_eq_zero node dead,
        Pi.zero_apply
      ]

/-- Explored children's draws, summed at their player's infoset, stay `Sampled`. -/
theorem
  sampled_sum
    {strategy : Strategy I}
    {past     : Past I}
    {bound    : ℝ}
    (info     : I)
    (draws    : Menu info → Draw I)
    (deeper   : ∀ a, Sampled (Info.player info) past (⟨info, a⟩ :: past info) bound (draws a))
  :
    Sampled (Info.player info) past (past info) bound
      (∑ a, (draws a).1 + Pi.single info (fun a => (draws a).2),
       (strategy info).density ⬝ᵥ fun a => (draws a).2)
  :=
    by
    refine ⟨
      (strategy info).abs_dotProduct_le_of_forall_abs_le fun a => (deeper a).abs_value_le,
      abs_sum_add_single_le info draws deeper,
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

end Game
