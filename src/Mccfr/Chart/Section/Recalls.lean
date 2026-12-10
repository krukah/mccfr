import Mccfr.Chart.Coherent
import Mccfr.Chart.Section.Map
import Mccfr.Game.Induction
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

/-- Read through the chart, recording a choice is recording its image. -/
theorem
  map_update
    (seen   : P → History I)
    (info   : I)
    (edge   : Menu info)
  :
    (fun player => (Function.update seen (Info.player info) (⟨info, edge⟩ :: seen (Info.player info)) player).map
      chart.choice) =
    Function.update (fun player => (seen player).map chart.choice) (Info.player (chart.map info))
      (⟨chart.map info, chart.edge info edge⟩ :: (seen (Info.player info)).map chart.choice)
  :=
    by
    rw [chart.player_map]
    exact (Function.comp_update seen (Info.player info) _ (f := List.map chart.choice)).trans
      (by simp [choice, Function.comp_def])

/-- At a choice, the relabelled node recalls through the chart what the fine node recalls. -/
theorem
  recalls_map_move
    (lifting  : chart.Section)
    {fine     : Past I}
    {coarse   : Past J}
    (coherent : chart.Coherent fine coarse)
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a seen, (child a).Recalls fine seen →
      (lifting.map (child a)).Recalls coarse fun player => (seen player).map chart.choice)
    (seen     : P → History I)
    (recalled : (Game.move info child).Recalls fine seen)
  :
    (lifting.map (.move info child)).Recalls coarse fun player => (seen player).map chart.choice
  :=
    by
    obtain ⟨now, below⟩ := recalled
    refine ⟨by simp [chart.player_map, now, (coherent info).symm], fun a => ?_⟩
    have lifted := previous (lifting.lift info a) _ (below (lifting.lift info a))
    rw [← now, map_update, lifting.leftInverse info a, now, ← coherent] at lifted
    exact lifted

/-- A coherent chart carries perfect recall from the fine tree to its relabelling. -/
theorem
  recalls_map
    (lifting  : chart.Section)
    {fine     : Past I}
    {coarse   : Past J}
    (coherent : chart.Coherent fine coarse)
    (seen     : P → History I)
    (game     : Game I)
    (recalled : game.Recalls fine seen)
  :
    (lifting.map game).Recalls coarse fun player => (seen player).map chart.choice
  :=
    by
    induction game generalizing seen with
    | leaf reward =>
      exact True.intro
    | roll odds child previous =>
      exact fun e => previous e seen (recalled e)
    | move info child previous =>
      exact recalls_map_move lifting coherent info child (fun a => previous a) seen recalled

end Chart.Section
