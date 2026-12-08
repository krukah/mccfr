import Mccfr.Extensive.Samples
import Mccfr.Game.Sample.Draws
import Mccfr.Game.Sample.Unbiased
namespace Extensive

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

/-- One externally sampled walk per player, their counterfactual values combined. -/
noncomputable def
  sample
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    Simplex (Table I)
  :=
    Simplex.total fun player => (extensive.game.sample strategy player).map Prod.fst

/-- External sampling estimates the flow: MCCFR's sampled flow is the vanilla flow on average, and under perfect
recall every sampled flow stays within the reward bound. -/
theorem
  samples_sample
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
  :
    extensive.Samples bound extensive.sample
  where
    mean_eq_flow strategy :=
      extensive.mean_total_fst strategy _ fun player => Game.sample_unbiased strategy player extensive.game
    abs_le strategy _ drawn :=
      extensive.abs_total_fst_le _
        (fun player => Game.sample_draws strategy player extensive.past bound extensive.game (fun _ => [])
          bounded extensive.recalled)
        drawn

end Extensive
