import Bridge.Bridge.Behavioral
import Bridge.Bridge.Utility
import GameTheory.Math.Probability.ExpectationBind
import GameTheory.Math.Probability.ExpectationMap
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

/-- At a chance node, a step draws the edge by the odds. -/
theorem
  step_roll
    (game  : Game I)
    {path  : List E}
    {odds  : Simplex E}
    {child : E → Game I}
    (here  : sub game path = Game.roll odds child)
    (joint : { joint : P → Option E // (execution game).Legal path joint })
  :
    (execution game).step path joint = (pmf odds).map fun e => e :: path
  :=
    by
    simp only [
      here,
      step
    ]

/-- At a decision node, a step follows the mover's edge. -/
theorem
  step_move
    (game   : Game I)
    {path   : List E}
    {info   : I}
    {child  : Menu info → Game I}
    (here   : sub game path = Game.move info child)
    (joint  : { joint : P → Option E // (execution game).Legal path joint })
    {a      : E}
    (chosen : joint.1 (Info.player info) = some a)
  :
    (execution game).step path joint = PMF.pure (a :: path)
  :=
    by
    simp only [
      here,
      step,
      chosen
    ]

/-- A realized step from a chance node takes one of its edges. -/
theorem
  exists_cons_of_mem_support_step_roll
    (game     : Game I)
    {path     : List E}
    {odds     : Simplex E}
    {child    : E → Game I}
    (here     : sub game path = Game.roll odds child)
    (joint    : { joint : P → Option E // (execution game).Legal path joint })
    {target   : List E}
    (realized : target ∈ ((execution game).step path joint).support)
  :
    ∃ e, target = e :: path
  :=
    by
    rw [
      step_roll game here,
      PMF.support_map
    ] at realized
    obtain ⟨e, _, extended⟩ := realized
    exact ⟨e, extended.symm⟩

/-- A realized step from a chance node takes an edge of positive odds. -/
theorem
  exists_drawn_of_mem_support_step_roll
    (game     : Game I)
    {path     : List E}
    {odds     : Simplex E}
    {child    : E → Game I}
    (here     : sub game path = Game.roll odds child)
    (joint    : { joint : P → Option E // (execution game).Legal path joint })
    {target   : List E}
    (realized : target ∈ ((execution game).step path joint).support)
  :
    ∃ e : { e : E // odds.density e ≠ 0 }, target = e.1 :: path
  :=
    by
    rw [
      step_roll game here,
      PMF.support_map
    ] at realized
    obtain ⟨e, drawn, extended⟩ := realized
    exact ⟨⟨e, (mem_support_pmf odds e).mp drawn⟩, extended.symm⟩

/-- A realized step from a decision node takes an edge on its menu. -/
theorem
  exists_cons_of_mem_support_step_move
    (game     : Game I)
    {path     : List E}
    {info     : I}
    {child    : Menu info → Game I}
    (here     : sub game path = Game.move info child)
    (joint    : { joint : P → Option E // (execution game).Legal path joint })
    {target   : List E}
    (realized : target ∈ ((execution game).step path joint).support)
  :
    ∃ a : Menu info, target = a.1 :: path
  :=
    by
    have moves   : Acts (sub game path) (Info.player info) := by
      rw [here]
      exact rfl
    have allowed : Allows (sub game path) joint.1 := joint.2.2
    obtain ⟨a, chosen⟩ := exists_some_of_isLegalJoint allowed moves
    have offered := allowed (Info.player info)
    rw [chosen] at offered
    have legal   : Offers (sub game path) a := offered.2
    rw [here] at legal
    rw [
      step_move game here joint chosen,
      PMF.support_pure
    ] at realized
    exact ⟨⟨a, legal⟩, realized⟩

/-- A realized step from a decision node lifts an edge on its menu. -/
theorem
  exists_lift_of_mem_support_step_move
    (game     : Game I)
    {path     : List E}
    {info     : I}
    {child    : Menu info → Game I}
    (here     : sub game path = Game.move info child)
    (joint    : { joint : P → Option E // (execution game).Legal path joint })
    {target   : List E}
    (realized : target ∈ ((execution game).step path joint).support)
  :
    ∃ a : Menu info, target = a.1 :: path ∧ joint.1 = lift (Game.move info child) a.1
  :=
    by
    obtain ⟨a, extended⟩ := exists_cons_of_mem_support_step_move game here joint realized
    obtain ⟨e, same, lifted⟩ := exists_cons_of_mem_support_step (sub game path) path joint.2.1 joint.2.2 realized
    obtain ⟨rfl, _⟩ := List.cons.inj (same.symm.trans extended)
    rw [here] at lifted
    exact ⟨a, extended, lifted⟩

/-- One step of behavioral play: draw the joint action, step, and take what the rest of the run is worth. -/
theorem
  expect_runBehavioralFrom_succ
    (game      : Game I)
    (profile   : GameTheory.Profile (information game).behavioralSignature)
    {measure   : (execution game).History → ℝ}
    {bound     : ℝ}
    (bounded   : ∀ history, |measure history| ≤ bound)
    (value     : List E → ℝ)
    (fuel      : ℕ)
    (history   : (execution game).History)
    (continues : ¬ Stops (sub game history.state))
    (below     :
      ∀ (draw     : { joint : P → Option E // (execution game).Legal history.state joint })
        (target   : List E)
        (realized : target ∈ ((execution game).step history.state draw).support),
      GameTheory.Math.Probability.expect
        ((information game).runBehavioralFrom profile fuel (history.extend draw.2 realized))
        measure =
      value target)
  :
    GameTheory.Math.Probability.expect ((information game).runBehavioralFrom profile (fuel + 1) history) measure =
    GameTheory.Math.Probability.expect ((information game).behavioralJoint profile history.trace continues)
      fun draw => GameTheory.Math.Probability.expect ((execution game).step history.state draw) value
  :=
    by
    rw [
      (information game).runBehavioralFrom_succ_of_not_terminal profile fuel continues,
      GameTheory.Math.Probability.expect_bind_tower _ _ _
        (GameTheory.Math.Probability.payoffIntegrable_of_bounded _ _ bounded)
    ]
    exact congrArg _ (funext fun draw =>
      GameTheory.Math.Probability.expect_bindOnSupport_tower_on_support _ _ _
        (GameTheory.Math.Probability.payoffIntegrable_of_bounded _ _ bounded)
        value
        fun target realized => (below draw target realized).symm)

end Bridge
