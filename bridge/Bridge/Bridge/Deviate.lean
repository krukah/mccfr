import Bridge.Bridge.Behavioral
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

/-- Our strategy at an infoset reads only its mover's policy. -/
theorem
  strategy_congr
    (game   : Game I)
    {former : GameTheory.Profile (information game).behavioralSignature}
    {latter : GameTheory.Profile (information game).behavioralSignature}
    (info   : I)
    (agree  : former (Info.player info) = latter (Info.player info))
  :
    strategy game former info = strategy game latter info
  :=
    by
    simp only [
      strategy,
      agree
    ]

/-- GameTheory's unilateral replacement is our splice: the deviator's infosets change, the rest stay. -/
theorem
  strategy_update
    (game        : Game I)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    (who         : P)
    (replacement : (information game).BehavioralPolicy who)
  :
    strategy game (GameTheory.Profile.update profile who replacement) =
    (strategy game (GameTheory.Profile.update profile who replacement)).splice (strategy game profile) who
  :=
    by
    funext info
    by_cases mine : Info.player info = who
    · simp only [
        Strategy.splice,
        mine,
        ↓reduceIte
      ]
    · simp only [
        Strategy.splice,
        mine,
        ↓reduceIte
      ]
      exact strategy_congr game info (GameTheory.Profile.update_of_ne profile replacement mine)

/-- Our splice is GameTheory's unilateral replacement by the comparator's policy. -/
theorem
  splice_strategy
    (game       : Game I)
    (comparator : Strategy I)
    (profile    : GameTheory.Profile (information game).behavioralSignature)
    (who        : P)
  :
    comparator.splice (strategy game profile) who =
    strategy game (GameTheory.Profile.update profile who (behavioral game comparator who))
  :=
    by
    funext info
    by_cases mine : Info.player info = who
    · obtain rfl := mine
      simp only [
        Strategy.splice,
        ↓reduceIte
      ]
      exact (congrFun (strategy_behavioral game comparator) info).symm.trans
        (strategy_congr game info (GameTheory.Profile.update_same profile _ _).symm)
    · simp only [
        Strategy.splice,
        mine,
        ↓reduceIte
      ]
      exact (strategy_congr game info (GameTheory.Profile.update_of_ne profile _ mine)).symm

/-- At its infoset, our strategy of a profile weighs an edge as the mover's policy does. -/
theorem
  density_strategy
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    {who     : P}
    {info    : I}
    (mine    : Info.player info = who)
    (a       : Menu info)
  :
    (strategy game profile info).density a =
    (profile who (some ⟨info, mine⟩) (choice game who ⟨info, mine⟩ a)).toReal
  :=
    by
    obtain rfl := mine
    rw [
      strategy,
      Simplex.density_mk
    ]

end Bridge
