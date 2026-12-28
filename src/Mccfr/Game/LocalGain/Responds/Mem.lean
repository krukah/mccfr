import Mccfr.Game.LocalGain.Responds
import Mccfr.Game.Nodes.Recalls
import Mccfr.Game.Value.Mean
namespace Game

variable
  [Info I E P]
  [DecidableEq E]
  {edge     : ∀ info : I, Menu info}
  {onward   : I → Strategy I}
  {strategy : Strategy I}
  {past     : InfosetPast I}
  {front    : Finset I}

/-- Below an answer, the player goes on with what it chose there. -/
theorem
  value_respond_below
    (unordered : past.Unordered front)
    {info      : I}
    (inside    : info ∈ front)
    {seen      : P → History I}
    (game      : Game I)
    (recalled  : game.Recalls past seen)
    (answered  : seen (Info.player info) = ⟨info, edge info⟩ :: past info)
  :
    game.value ((strategy.respond edge onward past front).splice strategy (Info.player info)) (Info.player info) =
    game.value ((onward info).splice strategy (Info.player info)) (Info.player info)
  :=
    game.value_congr _ ((game.nodes_of_recalls _ recalled).mono fun node below => by
      by_cases own : Info.player node = Info.player info
      · have deeper := below own
        rw [answered] at deeper
        simp [
          Strategy.splice,
          own,
          Strategy.respond_of_below unordered inside deeper
        ]
      · simp [Strategy.splice, own])

/-- At an answer, the gain is the answer's own: no other infoset of the front is reached above or below it. -/
theorem
  responds_mem
    (unordered : past.Unordered front)
    {info      : I}
    (inside    : info ∈ front)
    (child     : Menu info → Game I)
  :
    (move info child).Responds edge onward strategy past front (Info.player info)
  :=
    by
    intro seen reach recalled _
    have silent :
        ∀ other ∈ front,
        ∑ a, (child a).localGain (onward other) strategy (Info.player info) reach other = 0 :=
      fun other member => Finset.sum_eq_zero fun a _ => unreached _ strategy other _ past (child a) _ reach
        (recalled.2 a) (by simpa using unordered info inside other member a)
    have answer := value_respond_below (edge := edge) (onward := onward) (strategy := strategy) unordered
      inside (child (edge info)) (recalled.2 (edge info)) (by simp)
    have others :
        ∀ other ∈ front, other ≠ info →
        strategy.reach (past other) *
        (move info child).localGain (onward other) strategy (Info.player info) reach other (edge other) = 0 :=
      fun other member apart => by
        rw [localGain, gather_mine apart, silent other member]
        exact mul_zero _
    rw [
      Finset.sum_eq_single_of_mem info inside others,
      localGain,
      gather_self,
      silent info inside,
      add_zero,
      recalled.1,
      value_move
    ]
    simp only [
      Strategy.splice,
      ↓reduceIte,
      Strategy.respond_of_mem inside,
      Simplex.mean_pure
    ] at answer ⊢
    rw [answer]
    ring

end Game
