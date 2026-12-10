import Mccfr.Chart.Coherent
import Mccfr.Chart.Section.Relabel
import Mccfr.Game.Recall
namespace Chart.Section

variable
  {I : Type*}
  {J : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Info J E P]
  {chart : Chart I J}

/-- A coherent chart carries perfect recall from the fine tree to its relabelling. -/
theorem
  recalls_relabel
    (lifting  : chart.Section)
    {fine     : Past I}
    {coarse   : Past J}
    (coherent : chart.Coherent fine coarse)
    (seen     : P → History I)
    (game     : Game I)
    (recalled : game.Recalls fine seen)
  :
    (lifting.relabel game).Recalls coarse fun player => chart.history (seen player)
  :=
    by
    induction game generalizing seen with
    | leaf reward =>
      exact True.intro
    | roll odds child previous =>
      exact fun e => previous e seen (recalled e)
    | move info child previous =>
      obtain ⟨now, below⟩ := recalled
      refine ⟨by simp [chart.player_map, now, coherent info], fun a => ?_⟩
      have lifted := previous (lifting.lift info a) _ (below (lifting.lift info a))
      rw [← Function.comp_def, Function.comp_update, Function.comp_def] at lifted
      simpa [chart.history_cons, lifting.edge_lift info a, chart.player_map, coherent info] using lifted

end Chart.Section
