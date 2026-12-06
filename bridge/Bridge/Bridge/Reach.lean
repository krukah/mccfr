import Bridge.Bridge.Children
import Bridge.Bridge.Run
import GameTheory.Analysis.Protocol.CounterfactualReach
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

/-- GameTheory's counterfactual reach of a history: chance's and the other players' probability of it. -/
noncomputable abbrev
  counterfactualReach
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (who     : P)
    (history : (execution game).History)
  :
    ℝ
  :=
    (information game).counterfactualReachProbability profile who history.trace

/-- One step multiplies GameTheory's counterfactual reach by the other players' choices and the transition. -/
theorem
  counterfactualReach_extend
    (game     : Game I)
    (profile  : GameTheory.Profile (information game).behavioralSignature)
    (who      : P)
    (history  : (execution game).History)
    {joint    : P → Option E}
    (legal    : (execution game).Legal history.state joint)
    {target   : List E}
    (realized : target ∈ ((execution game).step history.state ⟨joint, legal⟩).support)
  :
    counterfactualReach game profile who (history.extend legal realized) =
    counterfactualReach game profile who history *
    ((Finset.prod (Finset.univ.erase who) fun other =>
      ((profile other ((information game).infoOf other history.trace))
        ((information game).choicesOfLegal history.trace ⟨joint, legal⟩ other)).toReal) *
     (((execution game).step history.state ⟨joint, legal⟩) target).toReal)
  :=
    by
    rw [← (information game).opponentsStepProb_eq_prod_univ profile who history.trace ⟨joint, legal⟩]
    exact rfl

/-- A local law weighs a choice at a mover's information state as it weighs the edge on its infoset's menu. -/
theorem
  toReal_policy
    (game   : Game I)
    {player : P}
    (policy : (information game).BehavioralPolicy player)
    {state  : (information game).InfoState player}
    {info   : { info : I // Info.player info = player }}
    (seen   : state = some info)
    (chosen : (information game).Choice player state)
    (a      : Menu info.1)
    (picked : chosen.1 = some a.1)
  :
    (policy state chosen).toReal = (policy (some info) (choice game player info a)).toReal
  :=
    by
    obtain rfl := seen
    exact congrArg (fun other => (policy (some info) other).toReal) (Subtype.ext picked)

variable
  (game    : Game I)
  (profile : GameTheory.Profile (information game).behavioralSignature)
  (history : (execution game).History)

/-- Chance multiplies counterfactual reach by its odds. -/
theorem
  counterfactualReach_rolled
    (who   : P)
    {odds  : Simplex E}
    {child : E → Game I}
    (here  : sub game history.state = Game.roll odds child)
    (e     : { e : E // odds.density e ≠ 0 })
  :
    counterfactualReach game profile who (rolled game history here e) =
    counterfactualReach game profile who history * odds.density e.1
  :=
    by
    have idle : ∀ player, ¬ Acts (sub game history.state) player := by
      rw [here]
      exact fun _ => not_false
    rw [
      rolled,
      counterfactualReach_extend,
      Finset.prod_eq_one fun other _ =>
        (information game).choiceProb_eq_one_of_not_active profile history.trace _ (idle other),
      step_roll game here,
      GameTheory.Math.Probability.pmf_map_apply_of_injective _ fun _ _ same => (List.cons.inj same).1,
      toReal_pmf,
      one_mul
    ]
    exact rfl

/-- The focal player's own move leaves its counterfactual reach unchanged. -/
theorem
  counterfactualReach_moved_mine
    {info  : I}
    {child : Menu info → Game I}
    (here  : sub game history.state = Game.move info child)
    (a     : Menu info)
  :
    counterfactualReach game profile (Info.player info) (moved game history here a) =
    counterfactualReach game profile (Info.player info) history
  :=
    by
    have idle : ∀ player, player ≠ Info.player info → ¬ Acts (sub game history.state) player := by
      rw [here]
      exact fun _ apart acts => apart acts.symm
    rw [
      moved,
      counterfactualReach_extend,
      Finset.prod_eq_one fun other member =>
        (information game).choiceProb_eq_one_of_not_active profile history.trace _
          (idle other (Finset.ne_of_mem_erase member)),
      step_move game here _ (a := a.1) (by simp only [here, lift, ↓reduceIte]),
      PMF.pure_apply
    ]
    simp

/-- Another player's move multiplies counterfactual reach by its policy's weight on the edge. -/
theorem
  counterfactualReach_moved_them
    {who      : P}
    {info     : I}
    {child    : Menu info → Game I}
    (here     : sub game history.state = Game.move info child)
    (distinct : Info.player info ≠ who)
    (a        : Menu info)
  :
    counterfactualReach game profile who (moved game history here a) =
    counterfactualReach game profile who history *
    (strategy game profile info).density a
  :=
    by
    have idle : ∀ player, player ≠ Info.player info → ¬ Acts (sub game history.state) player := by
      rw [here]
      exact fun _ apart acts => apart acts.symm
    rw [
      moved,
      counterfactualReach_extend,
      Finset.prod_eq_single (Info.player info)
        (fun other _ apart =>
          (information game).choiceProb_eq_one_of_not_active profile history.trace _ (idle other apart))
        (fun absent => absurd (Finset.mem_erase.mpr ⟨distinct, Finset.mem_univ _⟩) absent),
      step_move game here _ (a := a.1) (by simp only [here, lift, ↓reduceIte]),
      PMF.pure_apply,
      toReal_policy game (profile (Info.player info)) (infoOf_move game history here) _ a
        (by simp only [GameTheory.Protocol.InformationModel.choicesOfLegal, here, lift, ↓reduceIte]),
      strategy,
      Simplex.density_mk
    ]
    simp

end Bridge
