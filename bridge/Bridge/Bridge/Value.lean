import Bridge.Bridge.Run
import Bridge.Bridge.Depth
import GameTheory.Core.ExpectedUtility
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq E]

/-- From any history that reached `node`, a long enough run is worth to `player` the node's value. -/
def
  Evaluates
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (player  : P)
    (node    : Game I)
  :
    Prop
  :=
    ∀ fuel history,
    sub game history.state = node →
    depth node ≤ fuel →
    GameTheory.Math.Probability.expect
      ((information game).runBehavioralFrom profile fuel history)
      (fun final => utility game final player) =
    node.value (strategy game profile) player

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {player  : P}

theorem
  evaluates_leaf
    (reward : P → ℝ)
  :
    Evaluates game profile player (Game.leaf reward)
  :=
    by
    intro fuel history here _
    have stopped : Stops (sub game history.state) := by
      rw [here]
      exact trivial
    rw [
      (information game).runBehavioralFrom_of_terminal profile fuel stopped,
      GameTheory.Math.Probability.expect_pure,
      utility,
      here
    ]
    exact rfl

theorem
  evaluates_roll
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Evaluates game profile player (child e))
  :
    Evaluates game profile player (Game.roll odds child)
  :=
    by
    intro fuel history here deep
    obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) deep))
    simp only [Game.value]
    refine (expect_runBehavioralFrom_roll game profile (fun final => abs_utility_le game final player)
      (fun target => (sub game target).value (strategy game profile) player) rest history here
      fun draw target realized => ?_).trans (Finset.sum_congr rfl fun e _ => ?_)
    · obtain ⟨e, rfl⟩ := exists_cons_of_mem_support_step_roll game here draw realized
      rw [sub_cons_roll here e]
      exact previous e rest _ (sub_cons_roll here e)
        ((Finset.le_sup (Finset.mem_univ e)).trans (Nat.le_of_succ_le_succ deep))
    · rw [sub_cons_roll here e]

theorem
  evaluates_move
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, Evaluates game profile player (child a))
  :
    Evaluates game profile player (Game.move info child)
  :=
    by
    intro fuel history here deep
    obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) deep))
    simp only [Game.value]
    refine (expect_runBehavioralFrom_move game profile (fun final => abs_utility_le game final player)
      (fun target => (sub game target).value (strategy game profile) player) rest history here
      fun draw target realized => ?_).trans (Finset.sum_congr rfl fun a _ => ?_)
    · obtain ⟨a, rfl⟩ := exists_cons_of_mem_support_step_move game here draw realized
      rw [sub_cons_move here a]
      exact previous a rest _ (sub_cons_move here a)
        ((Finset.le_sup (Finset.mem_univ a)).trans (Nat.le_of_succ_le_succ deep))
    · rw [sub_cons_move here a]

/-- A long enough run from a node is worth the node's value, whatever history led there. -/
theorem
  evaluates
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (player  : P)
    (node    : Game I)
  :
    Evaluates game profile player node
  :=
    by
    induction node with
    | leaf reward =>
      exact evaluates_leaf reward
    | roll odds child previous =>
      exact evaluates_roll odds child previous
    | move info child previous =>
      exact evaluates_move info child previous

/-- GameTheory's expected utility of a behavioral profile is our value of the profile read as a strategy. -/
theorem
  expectedUtility_runBehavioral
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (player  : P)
    {horizon : ℕ}
    (enough  : depth game ≤ horizon)
  :
    GameTheory.expectedUtility (utility game) player ((compile game).information.runBehavioral profile horizon) =
    game.value (strategy game profile) player
  :=
    evaluates game profile player game horizon (execution game).initHistory rfl enough

/-- Our value of a strategy is GameTheory's expected utility of it on the compiled game. -/
theorem
  eu_compile
    (game     : Game I)
    (strategy : Strategy I)
    (player   : P)
    {horizon  : ℕ}
    (enough   : depth game ≤ horizon)
  :
    GameTheory.expectedUtility (utility game) player
      ((compile game).information.runBehavioral (behavioral game strategy) horizon) =
    game.value strategy player
  :=
    by
    rw [
      expectedUtility_runBehavioral game (behavioral game strategy) player enough,
      strategy_behavioral
    ]

end Bridge
