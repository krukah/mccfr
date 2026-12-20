import Mccfr.Game.ExternalSampling.DrawsConfined
namespace Game

variable
  [Info I E P]
  {past  : InfosetPast I}
  {bound : ℝ}
  {draw  : Draw I}

/-- Scaling a draw scales its bound. -/
theorem
  confined_smul
    {player  : P}
    {history : History I}
    {scale   : ℝ}
    (semipos : 0 ≤ scale)
    (sampled : Confined player past history bound draw)
  :
    Confined player past history (scale * bound) (scale • draw)
  :=
    by
    have scaled : ∀ value : ℝ, |value| ≤ bound → |scale * value| ≤ scale * bound := fun value limited => by
      rw [
        abs_mul,
        abs_of_nonneg semipos
      ]
      gcongr
    refine ⟨scaled _ sampled.abs_value_le, fun info a => scaled _ (sampled.abs_entry_le info a), ?_, ?_⟩
    · intro info distinct
      simp [sampled.other_eq_zero info distinct]
    · intro info apart
      simp [sampled.unseen_eq_zero info apart]

variable
  [DecidableEq E]
  {info : I}
  {edge : Menu info}

/-- One explored child's draw, alone among its siblings', is `Confined` below every edge. -/
theorem
  confined_pi_single
    (deeper : Confined (Info.player info) past (⟨info, edge⟩ :: past info) bound draw)
    (a      : Menu info)
  :
    Confined (Info.player info) past (⟨info, a⟩ :: past info) bound (Pi.single (M := fun _ => Draw I) edge draw a)
  :=
    by
    by_cases same : a = edge
    · obtain rfl := same
      rw [Pi.single_eq_same]
      exact deeper
    · have semipos : 0 ≤ bound := (abs_nonneg _).trans deeper.abs_value_le
      rw [Pi.single_eq_of_ne same]
      exact confined_leaf (abs_zero.trans_le semipos)

/-- One explored child's draw, lifted to its player's infoset, stays `Confined`: the other children drew nothing. -/
theorem
  confined_single
    {strategy : Strategy I}
    (deeper   : Confined (Info.player info) past (⟨info, edge⟩ :: past info) bound draw)
  :
    Confined (Info.player info) past (past info) bound (Draw.single strategy info edge draw)
  :=
    by
    have summed := confined_sum (strategy := strategy) info (Pi.single edge draw) (confined_pi_single deeper)
    rw [
      ← Draw.sum_single,
        Fintype.sum_eq_single edge fun a moved => by rw [Pi.single_eq_of_ne moved, map_zero],
        Pi.single_eq_same
    ] at summed
    exact summed

end Game
