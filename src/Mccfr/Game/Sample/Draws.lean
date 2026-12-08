import Mccfr.Game.Sample
import Mccfr.Game.Walk.Draws
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]

/-- Under perfect recall, every sampled walk's values stay within the reward bound. -/
theorem
  sample_draws
    (strategy : Strategy I)
    (player   : P)
    (past     : Past I)
    (bound    : ℝ)
    (game     : Game I)
    (seen     : P → History I)
    (bounded  : game.Bounded bound)
    (recalled : game.Recalls past seen)
    (draw     : Draw I)
    (drawn    : draw ∈ (game.sample strategy player).support)
  :
    Sampled player past (seen player) bound draw
  :=
    by
    simpa using draws (strategy := strategy) (scale := 1) (fun _ _ => le_rfl) (fun info draws deeper draw drawn => by
        obtain ⟨lifted, each, summed⟩ := Simplex.exists_of_mem_support_total _ drawn
        choose inner drawn unlifted using fun a => Simplex.exists_of_mem_support_map (each a)
        rw [← summed, ← Finset.sum_congr rfl fun a _ => unlifted a, Draw.sum_single]
        exact sampled_sum info inner fun a => by simpa using deeper a _ (drawn a))
      player game seen bounded recalled le_rfl draw drawn

end Game
