import Bridge.Bridge.Step
import Bridge.Bridge.Depth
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

/-- In the compiled game a history is its state: the tree has one path to each node. -/
theorem
  history_ext
    (game   : Game I)
    {former : (execution game).History}
    {latter : (execution game).History}
    (same   : former.state = latter.state)
  :
    former = latter
  :=
    by
    obtain ⟨state, first⟩ := former
    obtain ⟨_, second⟩ := latter
    obtain rfl : state = _ := same
    exact congrArg _ ((isTreeShaped_execution game state).elim first second)

/-- A trace is no longer than the depth left above its node. -/
def
  Deep
    (game  : Game I)
    {path  : List E}
    (_     : (execution game).Trace path)
  :
    Prop
  :=
    path.length + depth (sub game path) ≤ depth game

variable
  {game     : Game I}
  {source   : List E}
  {target   : List E}
  {prior    : (execution game).Trace source}
  {joint    : P → Option E}
  {legal    : (execution game).Legal source joint}
  {realized : target ∈ ((execution game).step source ⟨joint, legal⟩).support}

theorem
  deep_roll
    {odds     : Simplex E}
    {child    : E → Game I}
    (here     : sub game source = Game.roll odds child)
    (previous : Deep game prior)
  :
    Deep game (prior.extend joint legal realized)
  :=
    by
    obtain ⟨e, rfl⟩ := exists_cons_of_mem_support_step_roll game here ⟨joint, legal⟩ realized
    have deeper : depth (child e) + 1 ≤ depth (Game.roll odds child) :=
      Nat.succ_le_succ (Finset.le_sup (f := fun e => depth (child e)) (Finset.mem_univ e))
    rw [
      Deep,
      here
    ] at previous
    rw [
      Deep,
      sub_cons_roll here e,
      List.length_cons
    ]
    linarith

theorem
  deep_move
    {info     : I}
    {child    : Menu info → Game I}
    (here     : sub game source = Game.move info child)
    (previous : Deep game prior)
  :
    Deep game (prior.extend joint legal realized)
  :=
    by
    obtain ⟨a, rfl⟩ := exists_cons_of_mem_support_step_move game here ⟨joint, legal⟩ realized
    have deeper : depth (child a) + 1 ≤ depth (Game.move info child) :=
      Nat.succ_le_succ (Finset.le_sup (f := fun a => depth (child a)) (Finset.mem_univ a))
    rw [
      Deep,
      here
    ] at previous
    rw [
      Deep,
      sub_cons_move here a,
      List.length_cons
    ]
    linarith

theorem
  deep_extend
    (previous : Deep game prior)
  :
    Deep game (prior.extend joint legal realized)
  :=
    match here : sub game source with
    | Game.leaf _   => absurd (here ▸ trivial : Stops (sub game source)) legal.1
    | Game.roll _ _ => deep_roll here previous
    | Game.move _ _ => deep_move here previous

/-- No history is longer than the game is deep. -/
theorem
  deep
    (game : Game I)
  :
    ∀ (path  : (execution game).State)
      (trace : (execution game).Trace path),
    Deep game trace
  :=
    by
    intro path trace
    induction trace with
    | start =>
      exact Nat.le_of_eq (Nat.zero_add _)
    | extend prior joint legal realized previous =>
      exact deep_extend previous

/-- The compiled game has finitely many histories. -/
theorem
  finite_history
    (game : Game I)
  :
    Finite (execution game).History
  :=
    by
    have bounded : Finite { path : List E // path.length ≤ depth game } :=
      (List.finite_length_le E (depth game)).to_subtype
    exact Finite.of_injective
      (fun history => (⟨history.state, (Nat.le_add_right _ _).trans (deep game history.state history.trace)⟩ :
        { path : List E // path.length ≤ depth game }))
      (fun _ _ same => history_ext game (congrArg Subtype.val same))

instance
  (game : Game I)
  :
    Finite (execution game).History
  :=
    finite_history game

end Bridge
