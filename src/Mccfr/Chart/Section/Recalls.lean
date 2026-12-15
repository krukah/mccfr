import Mccfr.Chart.Coherent
import Mccfr.Chart.Section.Relabel
import Mccfr.Game.Recall
namespace Chart.Section

variable
  {I : Type*}
  {J : Type*}
  {E : Type*}
  {P : Type*}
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
    (lifting.relabel game).Recalls coarse (chart.history ∘ seen)
  :=
    by
    induction game generalizing seen with
    | leaf reward =>
      exact True.intro
    | roll odds child previous =>
      exact fun e => previous e seen (recalled e)
    | move info child previous =>
      obtain ⟨now, below⟩ := recalled
      refine ⟨by simp [chart.player_map, now, coherent.apply info], fun a => ?_⟩
      have lifted := previous (lifting.lift info a) _ (below (lifting.lift info a))
      rw [(Subsingleton.elim _ _ : Info.decideP I = Info.decideP J)] at lifted
      rw [Function.comp_update] at lifted
      simpa [chart.history_cons, lifting.edge_lift info a, chart.player_map, coherent.apply info] using lifted

end Chart.Section
