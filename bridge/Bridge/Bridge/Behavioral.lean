import Bridge.Bridge.Information
import GameTheory.Math.Probability.Support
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

/-- At a mover's information state, its choices are its infoset's menu. -/
def
  choice
    (game   : Game I)
    (player : P)
    (info   : { info : I // Info.player info = player })
  :
    Menu info.1 ≃ (information game).Choice player (some info)
  where
    toFun     := fun a => ⟨some a.1, a.2⟩
    invFun    := fun chosen =>
      match chosen with
      | ⟨some a, legal⟩ => ⟨a, legal⟩
      | ⟨none,   legal⟩ => False.elim legal
    left_inv  := fun _ => rfl
    right_inv := fun chosen =>
      match chosen with
      | ⟨some _, _⟩     => rfl
      | ⟨none,   legal⟩ => False.elim legal

/-- A sum over a mover's choices is a sum over its infoset's menu. -/
theorem
  tsum_choice
    (game    : Game I)
    (player  : P)
    (info    : { info : I // Info.player info = player })
    (measure : (information game).Choice player (some info) → ℝ)
  :
    tsum measure = ∑ a, measure (choice game player info a)
  :=
    ((choice game player info).tsum_eq measure).symm.trans (tsum_fintype _)

/-- Our strategy as GameTheory's behavioral profile: at each information state, the infoset's policy. -/
noncomputable def
  behavioral
    (game     : Game I)
    (strategy : Strategy I)
  :
    GameTheory.Profile (information game).behavioralSignature
  :=
    fun player state =>
      match state with
      | none      => PMF.pure ⟨none, trivial⟩
      | some info => (pmf (strategy info.1)).map (choice game player info)

/-- GameTheory's behavioral profile as our strategy: at each infoset, its mover's local law. -/
noncomputable def
  strategy
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
  :
    Strategy I
  :=
    fun info =>
      Simplex.mk
        (fun a => (profile (Info.player info) (some ⟨info, rfl⟩) (choice game (Info.player info) ⟨info, rfl⟩ a)).toReal)
        (fun _ => ENNReal.toReal_nonneg)
        ((tsum_choice game (Info.player info) ⟨info, rfl⟩ _).symm.trans
          (GameTheory.Math.Probability.pmf_weight_tsum_one _))

/-- Translating our strategy to theirs and back returns it. -/
theorem
  strategy_behavioral
    (game  : Game I)
    (ours  : Strategy I)
  :
    strategy game (behavioral game ours) = ours
  :=
    by
    funext info
    refine Convexity.StdSimplex.ext (Finsupp.ext fun a => ?_)
    simp only [
      strategy,
      behavioral,
      Simplex.mk,
      Finsupp.equivFunOnFinite_symm_apply_apply
    ]
    rw [
      GameTheory.Math.Probability.pmf_map_apply_of_injective _ (choice game (Info.player info) ⟨info, rfl⟩).injective,
      toReal_pmf
    ]

end Bridge
