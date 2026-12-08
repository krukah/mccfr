import Mccfr.Game.Sample.Draws
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Scaling a draw scales its bound. -/
theorem
  sampled_smul
    {player  : P}
    {past    : Past I}
    {history : History I}
    {bound   : ℝ}
    {draw    : Draw I}
    {scale   : ℝ}
    (semipos : 0 ≤ scale)
    (sampled : Sampled player past history bound draw)
  :
    Sampled player past history (scale * bound) (scale • draw)
  :=
    by
    have scaled : ∀ value : ℝ, |value| ≤ bound → |scale * value| ≤ scale * bound := fun value limited => by
      rw [
        abs_mul,
        abs_of_nonneg semipos
      ]
      exact mul_le_mul_of_nonneg_left limited semipos
    refine ⟨scaled _ sampled.abs_value_le, fun info a => scaled _ (sampled.abs_entry_le info a), ?_, ?_⟩
    · intro info distinct
      simp [sampled.other_eq_zero info distinct]
    · intro info apart
      simp [sampled.unseen_eq_zero info apart]

variable
  [DecidableEq E]

/-- One explored child's draw, alone among its siblings', is `Sampled` below every edge. -/
theorem
  sampled_pi_single
    {past   : Past I}
    {bound  : ℝ}
    {info   : I}
    {edge   : Menu info}
    {draw   : Draw I}
    (deeper : Sampled (Info.player info) past (⟨info, edge⟩ :: past info) bound draw)
    (a      : Menu info)
  :
    Sampled (Info.player info) past (⟨info, a⟩ :: past info) bound (Pi.single (M := fun _ => Draw I) edge draw a)
  :=
    by
    by_cases same : a = edge
    · obtain rfl := same
      rw [Pi.single_eq_same]
      exact deeper
    · rw [Pi.single_eq_of_ne same]
      exact sampled_leaf (abs_zero.trans_le ((abs_nonneg _).trans deeper.abs_value_le))

variable
  [DecidableEq I]

/-- One explored child's draw, lifted to its player's infoset, stays `Sampled`: the other children drew nothing. -/
theorem
  sampled_single
    {strategy : Strategy I}
    {past     : Past I}
    {bound    : ℝ}
    {info     : I}
    {edge     : Menu info}
    {draw     : Draw I}
    (deeper   : Sampled (Info.player info) past (⟨info, edge⟩ :: past info) bound draw)
  :
    Sampled (Info.player info) past (past info) bound (Draw.single strategy info edge draw)
  :=
    by
    have summed := sampled_sum (strategy := strategy) info (Pi.single edge draw) (sampled_pi_single deeper)
    rw [
      ← Draw.sum_single,
        Fintype.sum_eq_single edge fun a moved => by rw [Pi.single_eq_of_ne moved, map_zero],
        Pi.single_eq_same
    ] at summed
    exact summed

end Game
