import Mccfr.Depth.Choose
import Mccfr.Depth.Strategy
import Mccfr.Game.Value.Mean
import Mccfr.Simplex.Pi
namespace Depth

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [Fintype H]
  [NeZero D]

/-- The horizon's game is worth what the picks are paid, on average over a continuation drawn for every player and
label in advance: at any one horizon a player has a single label, so it uses a single draw. -/
theorem
  value_choose
    (strategy : Strategy (Depth I H D))
    (label    : P → H)
    (pays     : (P → Fin D) → P → ℝ)
    (player   : P)
    (players  : List P)
    (unique   : players.Nodup)
    (picked   : P → Fin D)
  :
    (choose label pays players picked).value strategy player =
    (Simplex.pi (Depth.picked strategy)).mean fun plan =>
      pays (fun other => if other ∈ players then plan (other, label other) else picked other) player
  :=
    by
    induction players generalizing picked with
    | nil =>
      simp [choose, Game.value]
    | cons mover rest previous =>
      obtain ⟨apart, others⟩ := List.nodup_cons.mp unique
      rw [
        choose,
        Game.value_move,
        ← Simplex.mean_mean_pi_update _ (mover, label mover),
        Depth.picked,
        Simplex.mean_map
      ]
      simp only [previous others]
      refine congrArg _ (funext fun a => congrArg _ (funext fun plan => congrFun (congrArg pays ?_) player))
      funext other
      by_cases same : other = mover
      · obtain rfl := same
        simp [apart]
      · simp [same]

end Depth
