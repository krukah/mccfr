import Bridge.Bridge.EvaluatesAtNode

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {player  : P}

theorem
  evaluatesAtNode_move
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, EvaluatesAtNode game profile player (child a))
  :
    EvaluatesAtNode game profile player (Game.move info child)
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

end Bridge
