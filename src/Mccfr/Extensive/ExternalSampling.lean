import Mccfr.Extensive.Estimates
import Mccfr.Game.ExternalSampling.DrawsConfined
import Mccfr.Game.ExternalSampling.Unbiased
namespace Extensive

variable
  [Info I E P]
  [DecidableEq E]
  (extensive : Extensive I)

/-- One externally sampled walk per player, their counterfactual values combined. -/
noncomputable def
  externalSampling
    (strategy : Strategy I)
  :
    Simplex (Table I)
  :=
    Simplex.total fun player => (extensive.game.externalSampling strategy player).map Prod.fst

/-- External sampling estimates the counterfactual table: MCCFR's sampled table is the exact counterfactual table on
average, and under perfect recall every sampled table stays within the reward bound. -/
theorem
  estimates_externalSampling
    {bound   : ℝ}
    (bounded : extensive.game.Bounded bound)
  :
    extensive.Estimates bound extensive.externalSampling
  :=
    extensive.estimates_total _
      (fun strategy player => Game.externalSampling_unbiased strategy player extensive.game)
      (fun strategy player =>
        Game.externalSampling_drawsConfined strategy player extensive.past bound extensive.game (fun _ => []) bounded
          extensive.recalled)

end Extensive
