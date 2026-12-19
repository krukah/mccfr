import Bridge.Bridge.Fiber
import Bridge.Bridge.Fiber.Below
import Bridge.Bridge.Fiber.Weight
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- From any history that reached `node`, the histories below contribute our counterfactual value of the node,
scaled by the history's counterfactual reach. -/
def
  Sums
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
    (who     : P)
    (node    : Game I)
  :
    Prop
  :=
    Info.player info = who →
    ∀ history : (execution game).History,
    sub game history.state = node →
    below game profile who info a history =
    counterfactualReach game profile who history *
    node.counterfactual (strategy game profile) who 1 info a

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {info    : I}
  {a       : Menu info}

theorem
  sums_leaf
    {who    : P}
    (reward : P → ℝ)
  :
    Sums game profile info a who (Game.leaf reward)
  :=
    by
    intro _ history here
    have stopped : Stops (sub game history.state) := by
      rw [here]
      exact trivial
    have away    : ¬ At info (sub game history.state) := by
      rw [here]
      exact not_false
    rw [
      below_leaf stopped,
      weight_of_not_at away
    ]
    simp [Game.gather]

/-- A chance edge of zero odds contributes nothing. -/
theorem
  mul_ne_zero_right_of_cut
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
    (who     : P)
    (history : (execution game).History)
    (odds    : Simplex E)
    (child   : E → Game I)
    (e       : E)
    (nonzero :
      counterfactualReach game profile who history *
      (child e).counterfactual (strategy game profile) who (1 * odds.density e) info a ≠ 0)
  :
    odds.density e ≠ 0
  :=
    by
    intro cut
    rw [
      (child e).scales (strategy game profile) (odds.density e) who 1,
      cut
    ] at nonzero
    simp at nonzero

theorem
  sums_roll
    {who      : P}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Sums game profile info a who (child e))
  :
    Sums game profile info a who (Game.roll odds child)
  :=
    by
    intro mine history here
    have away : ¬ At info (sub game history.state) := by
      rw [here]
      exact not_false
    have each :
        ∀ e : { e : E // odds.density e ≠ 0 },
          below game profile who info a (rolled game history here e) =
          counterfactualReach game profile who history *
          (child e.1).counterfactual (strategy game profile) who (1 * odds.density e.1) info a := by
      intro e
      rw [
        previous e.1 mine (rolled game history here e) (sub_cons_roll here e.1),
        counterfactualReach_rolled,
        (child e.1).scales (strategy game profile) (odds.density e.1) who 1,
        mul_assoc
      ]
      exact rfl
    rw [
      below_roll here,
      weight_of_not_at away,
      zero_add,
      Game.counterfactual,
      Game.gather_roll,
      Finset.sum_apply,
      Finset.mul_sum,
      Finset.sum_congr rfl fun e _ => each e
    ]
    exact sum_subtype_of_ne_zero (fun e => odds.density e ≠ 0) _ fun e =>
      mul_ne_zero_right_of_cut game profile info a who history odds child e

theorem
  sums_self
    (child    : Menu info → Game I)
    (previous : ∀ chosen, Sums game profile info a (Info.player info) (child chosen))
  :
    Sums game profile info a (Info.player info) (Game.move info child)
  :=
    by
    intro _ history here
    rw [
      below_move here,
      weight_of_at here,
      Game.counterfactual,
      Game.gather_self,
      Pi.add_apply,
      Finset.sum_apply,
      one_mul,
      mul_add,
      Finset.mul_sum
    ]
    exact congrArg _ (Finset.sum_congr rfl fun chosen _ => by
      rw [
        previous chosen rfl (moved game history here chosen) (sub_cons_move here chosen),
        counterfactualReach_moved_mine
      ])

theorem
  sums_mine
    (node     : I)
    (child    : Menu node → Game I)
    (apart    : info ≠ node)
    (previous : ∀ chosen, Sums game profile info a (Info.player node) (child chosen))
  :
    Sums game profile info a (Info.player node) (Game.move node child)
  :=
    by
    intro mine history here
    have away : ¬ At info (sub game history.state) := by
      rw [here]
      exact fun same => apart same.symm
    rw [
      below_move here,
      weight_of_not_at away,
      zero_add,
      Game.counterfactual,
      Game.gather_mine apart,
      Finset.sum_apply,
      Finset.mul_sum
    ]
    exact Finset.sum_congr rfl fun chosen _ => by
      rw [
        previous chosen mine (moved game history here chosen) (sub_cons_move here chosen),
        counterfactualReach_moved_mine
      ]

theorem
  sums_them
    {who      : P}
    (node     : I)
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ who)
    (previous : ∀ chosen, Sums game profile info a who (child chosen))
  :
    Sums game profile info a who (Game.move node child)
  :=
    by
    intro mine history here
    have away : ¬ At info (sub game history.state) := by
      rw [here]
      exact fun same => distinct (same ▸ mine)
    rw [
      below_move here,
      weight_of_not_at away,
      zero_add,
      Game.counterfactual,
      Game.gather_them distinct,
      Finset.sum_apply,
      Finset.mul_sum
    ]
    exact Finset.sum_congr rfl fun chosen _ => by
      rw [
        previous chosen mine (moved game history here chosen) (sub_cons_move here chosen),
        counterfactualReach_moved_them game profile history here distinct,
      ← Game.counterfactual,
        (child chosen).scales (strategy game profile) ((strategy game profile node).density chosen) who 1,
        mul_assoc
      ]
      exact rfl

/-- The histories below a node contribute our counterfactual value of the node. -/
theorem
  sums
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
    (who     : P)
    (node    : Game I)
  :
    Sums game profile info a who node
  :=
    Game.info_induction
      (motive := fun who node => Sums game profile info a who node)
      (leaf := sums_leaf)
      (roll := sums_roll)
      (self := sums_self)
      (mine := sums_mine)
      (them := sums_them)
      who
      node

/-- Our counterfactual value of an edge is the sum, over GameTheory's histories at the infoset, of counterfactual
reach times the value the edge leads to. -/
theorem
  sum_weight
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
  :
    ∑ history, weight game profile (Info.player info) info a history =
    game.counterfactual (strategy game profile) (Info.player info) 1 info a
  :=
    by
    have root := sums game profile info a (Info.player info) game rfl (execution game).initHistory rfl
    have unit :
        counterfactualReach game profile (Info.player info) (execution game).initHistory
          = 1 := rfl
    rw [
      unit,
      one_mul
    ] at root
    refine (Finset.sum_congr rfl fun history _ => ?_).trans root
    exact (Set.indicator_of_mem (s := Set.ofPred ((execution game).HistoryReaches (execution game).initHistory))
      ⟨_, GameTheory.Protocol.ExecutionProtocol.reachesWithin_from_init history⟩ _).symm

end Bridge
