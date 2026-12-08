import Bridge.Bridge.Children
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

/-- From any history that reached `node`, two strategies that agree at every infoset a history below decides at
give the node the same value. -/
def
  Agrees
    (game   : Game I)
    (former : Strategy I)
    (latter : Strategy I)
    (player : P)
    (node   : Game I)
  :
    Prop
  :=
    ∀ history : (execution game).History,
    sub game history.state = node →
    (∀ later, (execution game).HistoryReaches history later →
      ∀ info child, sub game later.state = Game.move info child → former info = latter info) →
    node.value former player = node.value latter player

variable
  {game   : Game I}
  {former : Strategy I}
  {latter : Strategy I}
  {player : P}

/-- What a one-step extension reaches, the history reaches. -/
theorem
  historyReaches_of_extend
    {history  : (execution game).History}
    {joint    : P → Option E}
    (legal    : (execution game).Legal history.state joint)
    {target   : List E}
    (realized : target ∈ ((execution game).step history.state ⟨joint, legal⟩).support)
    {later    : (execution game).History}
    (reached  : (execution game).HistoryReaches (history.extend legal realized) later)
  :
    (execution game).HistoryReaches history later
  :=
    ⟨reached.choose + 1, .step joint legal realized reached.choose_spec⟩

theorem
  agrees_leaf
    (reward : P → ℝ)
  :
    Agrees game former latter player (Game.leaf reward)
  :=
    fun _ _ _ => rfl

theorem
  agrees_roll
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Agrees game former latter player (child e))
  :
    Agrees game former latter player (Game.roll odds child)
  :=
    by
    intro history here same
    simp only [Game.value]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases cut : odds.density e = 0
    · rw [
        cut,
        zero_mul,
        zero_mul
      ]
    · exact congrArg _ (previous e (rolled game history here ⟨e, cut⟩) (sub_cons_roll here e) fun later reached =>
        same later (historyReaches_of_extend _ _ reached))

theorem
  agrees_move
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, Agrees game former latter player (child a))
  :
    Agrees game former latter player (Game.move info child)
  :=
    by
    intro history here same
    simp only [Game.value]
    rw [same history ⟨0, .refl 0 history⟩ info child here]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg _ (previous a (moved game history here a) (sub_cons_move here a) fun later reached =>
      same later (historyReaches_of_extend _ _ reached))

/-- Strategies that agree wherever the histories below a node decide give the node the same value. -/
theorem
  agrees
    (game   : Game I)
    (former : Strategy I)
    (latter : Strategy I)
    (player : P)
    (node   : Game I)
  :
    Agrees game former latter player node
  :=
    by
    induction node with
    | leaf reward =>
      exact agrees_leaf reward
    | roll odds child previous =>
      exact agrees_roll odds child previous
    | move info child previous =>
      exact agrees_move info child previous

end Bridge
