import Mccfr.Game.ExternalSampling
import Mccfr.Game.Walk.DrawsConfined
namespace Game

variable
  [Info I E P]
  [DecidableEq E]

/-- Under perfect recall, every sampled walk's values stay within the reward bound. -/
theorem
  externalSampling_drawsConfined
    (strategy : Strategy I)
    (player   : P)
    (past     : InfosetPast I)
    (bound    : ℝ)
    (game     : Game I)
    (seen     : P → History I)
    (bounded  : game.Bounded bound)
    (recalled : game.Recalls past seen)
    (draw     : Draw I)
    (drawn    : draw ∈ (game.externalSampling strategy player).support)
  :
    Confined player past (seen player) bound draw
  :=
    by
    simpa using drawsConfined (strategy := strategy) (scale := 1) (fun _ _ => le_rfl)
      (fun info draws deeper draw drawn => by
        obtain ⟨lifted, each, summed⟩ := Simplex.exists_of_mem_support_total _ drawn
        choose inner drawn unlifted using fun a => Simplex.mem_support_map.mp (each a)
        rw [← summed, ← Finset.sum_congr rfl fun a _ => unlifted a, Draw.sum_single]
        exact confined_sum info inner fun a => by simpa using deeper a _ (drawn a))
      player game seen bounded recalled le_rfl draw drawn

end Game
