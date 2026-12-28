import Mccfr.Extensive.Estimates
import Mccfr.Game.ImportanceSampling.DrawsConfined
import Mccfr.Game.ImportanceSampling.Unbiased
import Mccfr.HeadsUp
namespace Extensive

variable
  [Info I E P]
  [DecidableEq E]
  (extensive : Extensive I)

/-- One importance-corrected walk per player, drawing the other's edges by what `propose` makes of the strategy played,
their counterfactual values combined. -/
noncomputable def
  importanceSampling
    (propose : Strategy I → Strategy I)
  :
    Sampler I
  :=
    fun strategy => Simplex.total fun player =>
      (extensive.game.importanceSampling (propose strategy) strategy player).map Prod.fst

/-- Importance-corrected sampling estimates the counterfactual table: unbiased if the proposal can take every edge the
strategy can, and within the reward bound over `floor` if it makes any choices of a player's at least `floor` times as
often as the strategy does. -/
theorem
  estimates_importanceSampling
    {bound    : ℝ}
    {propose  : Strategy I → Strategy I}
    {floor    : ℝ}
    (heads    : HeadsUp P)
    (bounded  : extensive.game.Bounded bound)
    (positive : 0 < floor)
    (unit     : floor ≤ 1)
    (covers   : ∀ strategy info a, (strategy info).density a ≠ 0 → (propose strategy info).density a ≠ 0)
    (explores : ∀ strategy info a,
      floor * strategy.reach (⟨info, a⟩ :: extensive.past info) ≤
      (propose strategy).reach (⟨info, a⟩ :: extensive.past info))
  :
    extensive.Estimates (bound / floor) (extensive.importanceSampling propose)
  :=
    extensive.estimates_total _
      (fun strategy player => Game.importanceSampling_unbiased (covers strategy) player extensive.game)
      (fun strategy player draw drawn => by
        obtain ⟨rival, apart⟩ := Fintype.exists_ne_of_one_lt_card (heads ▸ Nat.one_lt_two) player
        have capped :
            ∀ info a, strategy.ratio (propose strategy) (⟨info, a⟩ :: extensive.past info) ≤ floor⁻¹ :=
          fun info a => div_le_of_le_mul₀ ((propose strategy).reach_nonneg _) (inv_nonneg.mpr positive.le)
            ((le_inv_mul_iff₀ positive).mpr (explores strategy info a))
        simpa [Strategy.ratio_nil, div_eq_inv_mul] using Game.ratioConfined capped heads.eq_of_ne_of_ne player
          (Ne.symm apart) extensive.game (fun _ => []) bounded extensive.perfect
          (by simpa [Strategy.ratio_nil] using (one_le_inv₀ positive).mpr unit) draw drawn)

end Extensive
