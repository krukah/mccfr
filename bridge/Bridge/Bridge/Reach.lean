import Bridge.Bridge.Children
import Bridge.Bridge.Node.Legal
import Bridge.Bridge.Run
import GameTheory.Analysis.Protocol.CounterfactualReach
namespace Bridge

variable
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

end Bridge
