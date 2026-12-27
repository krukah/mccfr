import Mccfr.Game.Confined
import Mccfr.Game.Counterfactual.Bounded
import Mccfr.Game.ImportanceSampling
import Mccfr.Strategy.Ratio
namespace Game

variable
  [DecidableEq E]
  [Info I E P]

/-- Below a node, a corrected draw times how much likelier the strategy was than the proposal to make the `rival`'s
choices so far stays within the reward bound times `cap`. -/
def
  RatioConfined
    (proposal : Strategy I)
    (strategy : Strategy I)
    (past     : InfosetPast I)
    (bound    : ℝ)
    (cap      : ℝ)
    (rival    : P)
    (player   : P)
    (game     : Game I)
  :
    Prop
  :=
    ∀ seen,
    game.Bounded bound →
    game.Recalls past seen →
    strategy.ratio proposal (seen rival) ≤ cap →
    ∀ draw ∈ (game.importanceSampling proposal strategy player).support,
    Confined player past (seen player) (cap * bound) (strategy.ratio proposal (seen rival) • draw)

variable
  {proposal : Strategy I}
  {strategy : Strategy I}
  {past     : InfosetPast I}
  {bound    : ℝ}
  {cap      : ℝ}
  {rival    : P}

/-- The player's own node sums its children's draws, whatever they are scaled by. -/
theorem
  ratioConfined_mine
    {info     : I}
    (apart    : Info.player info ≠ rival)
    {child    : Menu info → Game I}
    (previous : ∀ a, (child a).RatioConfined proposal strategy past bound cap rival (Info.player info))
  :
    (move info child).RatioConfined proposal strategy past bound cap rival (Info.player info)
  :=
    by
    intro seen bounded recalled capped draw drawn
    simp only [
      importanceSampling,
      ↓reduceIte
    ] at drawn
    obtain ⟨lifted, each, summed⟩ := Simplex.exists_of_mem_support_total _ drawn
    choose inner deep unlifted using fun a => Simplex.mem_support_map.mp (each a)
    have scaled := confined_sum (strategy := strategy) info
      (fun a => strategy.ratio proposal (seen rival) • inner a) fun a => by
        simpa [Function.update_of_ne (Ne.symm apart)] using
          previous a _ (bounded a) (recalled.2 a) (by simpa [Function.update_of_ne (Ne.symm apart)] using capped)
            (inner a) (deep a)
    rw [← Draw.sum_single] at scaled
    simpa [recalled.1, ← summed, ← unlifted, Finset.smul_sum] using scaled

/-- The rival's node passes on one child's draw, its correction the next factor of the ratio. -/
theorem
  ratioConfined_them
    (capped   : ∀ info a, strategy.ratio proposal (⟨info, a⟩ :: past info) ≤ cap)
    {player   : P}
    {info     : I}
    (apart    : player ≠ Info.player info)
    {child    : Menu info → Game I}
    (previous : ∀ a, (child a).RatioConfined proposal strategy past bound cap (Info.player info) player)
  :
    (move info child).RatioConfined proposal strategy past bound cap (Info.player info) player
  :=
    by
    intro seen bounded recalled _ draw drawn
    simp only [
      importanceSampling,
      Ne.symm apart,
      ↓reduceIte
    ] at drawn
    obtain ⟨a, _, mapped⟩        := Simplex.mem_support_bind.mp drawn
    obtain ⟨inner, deep, scaled⟩ := Simplex.mem_support_map.mp mapped
    have deeper := previous a _ (bounded a) (recalled.2 a) (by simpa using capped info a) inner deep
    rw [
      Function.update_self,
      Function.update_of_ne apart,
      Strategy.ratio_cons,
      mul_smul,
      scaled
    ] at deeper
    exact recalled.1 ▸ deeper

/-- Under perfect recall, a corrected walk's draws stay within the reward bound times `cap`, the most the strategy can
be likelier than the proposal to make any choices of the other player's. -/
theorem
  ratioConfined
    (capped : ∀ info a, strategy.ratio proposal (⟨info, a⟩ :: past info) ≤ cap)
    (others : ∀ {first second third : P}, first ≠ third → third ≠ second → first = second)
    (player : P)
    (apart  : player ≠ rival)
    (game   : Game I)
  :
    game.RatioConfined proposal strategy past bound cap rival player
  :=
    player_induction
      (motive := fun player game =>
        player ≠ rival → game.RatioConfined proposal strategy past bound cap rival player)
      (leaf := fun {player} reward _ seen bounded _ limited _ drawn => by
        rw [Simplex.mem_support_pure.mp drawn, Prod.smul_mk, smul_zero]
        refine confined_leaf ?_
        rw [smul_eq_mul, abs_mul, abs_of_nonneg (strategy.ratio_nonneg proposal _)]
        exact mul_le_mul limited (bounded player) (abs_nonneg _) ((strategy.ratio_nonneg proposal _).trans limited))
      (roll := fun _ _ previous apart seen bounded below limited draw drawn => by
        obtain ⟨e, _, drawn⟩ := Simplex.mem_support_bind.mp drawn
        exact previous e apart seen (bounded e) (below e) limited draw drawn)
      (mine := fun _ _ previous apart => ratioConfined_mine apart fun a => previous a apart)
      (them := fun info _ distinct previous apart => by
        obtain rfl := others distinct apart
        exact ratioConfined_them capped apart fun a => previous a apart)
      player
      game
      apart

end Game
