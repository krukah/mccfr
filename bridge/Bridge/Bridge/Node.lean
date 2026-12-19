import Bridge.Bridge.Pmf
import GameTheory.Protocol.Information
namespace Bridge

variable
  [Info I E P]

/-- Play has stopped: the node is a leaf. -/
def
  Stops
    (game : Game I)
  :
    Prop
  :=
    match game with
    | Game.leaf _   => True
    | Game.roll _ _ => False
    | Game.move _ _ => False

/-- `player` moves at the node. -/
def
  Acts
    (game   : Game I)
    (player : P)
  :
    Prop
  :=
    match game with
    | Game.leaf _      => False
    | Game.roll _ _    => False
    | Game.move info _ => Info.player info = player

/-- The node's mover may take edge `e`. -/
def
  Offers
    (game : Game I)
    (e    : E)
  :
    Prop
  :=
    match game with
    | Game.leaf _      => False
    | Game.roll _ _    => False
    | Game.move info _ => e ∈ Info.menu info

/-- Where one step from the node leads: chance draws its edge, a mover's action is its edge. -/
noncomputable def
  step
    (game  : Game I)
    (path  : List E)
    (joint : P → Option E)
  :
    PMF (List E)
  :=
    match game with
    | Game.leaf _      => PMF.pure path
    | Game.roll odds _ => (pmf odds).map fun e => e :: path
    | Game.move info _ =>
      match joint (Info.player info) with
      | some a => PMF.pure (a :: path)
      | none   => PMF.pure path

/-- What `player` sees at the node: its infoset when it moves there, nothing otherwise. -/
def
  view
    (game   : Game I)
    (player : P)
  :
    Option { info : I // Info.player info = player }
  :=
    match game with
    | Game.leaf _      => none
    | Game.roll _ _    => none
    | Game.move info _ =>
      if mine : Info.player info = player
      then some ⟨info, mine⟩
      else none

/-- The options an information state offers: the infoset's menu, or only standing down. -/
def
  Options
    (player : P)
    (state  : Option { info : I // Info.player info = player })
    (choice : Option E)
  :
    Prop
  :=
    match state, choice with
    | none,      none   => True
    | none,      some _ => False
    | some _,    none   => False
    | some info, some a => a ∈ Info.menu info.1

/-- A joint action is legal at the node: its mover takes an edge on the menu, everyone else stands down. -/
abbrev
  Allows
    (game  : Game I)
    (joint : P → Option E)
  :
    Prop
  :=
    GameTheory.Protocol.IsLegalJoint (Action := fun _ => E) (Acts game) (fun _ => Set.ofPred (Offers game)) joint

/-- Wherever play continues, some joint action is legal. -/
theorem
  exists_isLegalJoint
    (game      : Game I)
    (continues : ¬ Stops game)
  :
    ∃ joint : P → Option E, Allows game joint
  :=
    match game with
    | Game.leaf _      => absurd trivial continues
    | Game.roll _ _    => ⟨fun _ => none, fun _ => not_false⟩
    | Game.move info _ => by
      obtain ⟨a, legal⟩ := Info.nonempty info
      refine ⟨fun player => if Info.player info = player then some a else none, fun player => ?_⟩
      by_cases mine : Info.player info = player
      · simp only [mine, ↓reduceIte]
        exact ⟨mine, legal⟩
      · simp only [mine, ↓reduceIte]
        exact mine

/-- The joint action that takes edge `e`: the node's mover plays it, everyone else stands down. -/
def
  lift
    (game   : Game I)
    (e      : E)
    (player : P)
  :
    Option E
  :=
    match game with
    | Game.leaf _      => none
    | Game.roll _ _    => none
    | Game.move info _ =>
      if Info.player info = player
      then some e
      else none

/-- At most one player moves at a node. -/
theorem
  eq_of_acts
    (game   : Game I)
    {first  : P}
    {second : P}
    (former : Acts game first)
    (latter : Acts game second)
  :
    first = second
  :=
    match game with
    | Game.leaf _   => absurd former not_false
    | Game.roll _ _ => absurd former not_false
    | Game.move _ _ => former.symm.trans latter

/-- An idle player contributes nothing to a legal joint action. -/
theorem
  eq_none_of_isLegalJoint
    {game   : Game I}
    {joint  : P → Option E}
    (legal  : Allows game joint)
    {player : P}
    (idle   : ¬ Acts game player)
  :
    joint player = none
  :=
    by
    refine Option.eq_none_iff_forall_ne_some.mpr fun a chosen => ?_
    have allowed := legal player
    rw [chosen] at allowed
    exact idle allowed.1

/-- The mover contributes an edge to a legal joint action. -/
theorem
  exists_some_of_isLegalJoint
    {game   : Game I}
    {joint  : P → Option E}
    (legal  : Allows game joint)
    {player : P}
    (moves  : Acts game player)
  :
    ∃ a, joint player = some a
  :=
    by
    refine Option.ne_none_iff_exists'.mp fun idle => ?_
    have allowed := legal player
    rw [idle] at allowed
    exact allowed moves

/-- A realized step extends the path by one edge, and the joint action is that edge's lift. -/
theorem
  exists_cons_of_mem_support_step
    (game      : Game I)
    (path      : List E)
    {joint     : P → Option E}
    (continues : ¬ Stops game)
    (legal     : Allows game joint)
    {target    : List E}
    (realized  : target ∈ (step game path joint).support)
  :
    ∃ e, target = e :: path ∧ joint = lift game e
  :=
    match game with
    | Game.leaf _      => absurd trivial continues
    | Game.roll _ _    => by
      rw [
        step,
        PMF.support_map
      ] at realized
      obtain ⟨e, _, extended⟩ := realized
      exact ⟨e, extended.symm, funext fun player => eq_none_of_isLegalJoint legal not_false⟩
    | Game.move info _ => by
      obtain ⟨a, chosen⟩ := exists_some_of_isLegalJoint legal (rfl : Acts (Game.move info _) (Info.player info))
      simp only [step, chosen, PMF.support_pure, Set.mem_singleton_iff] at realized
      refine ⟨a, realized, funext fun player => ?_⟩
      by_cases mine : Info.player info = player
      · obtain rfl := mine
        simp only [lift, ↓reduceIte, chosen]
      · simp only [lift, mine, ↓reduceIte]
        exact eq_none_of_isLegalJoint legal mine

/-- At a decision node, lifting an edge on the menu is legal. -/
theorem
  allows_lift
    (info  : I)
    (child : Menu info → Game I)
    (a     : Menu info)
  :
    Allows (Game.move info child) (lift (Game.move info child) a.1)
  :=
    by
    intro player
    by_cases mine : Info.player info = player
    · simp only [lift, mine, ↓reduceIte]
      exact ⟨mine, a.2⟩
    · simp only [lift, mine, ↓reduceIte]
      exact mine

/-- The menu an information state offers is what the node's legality allows. -/
theorem
  options_view
    (game   : Game I)
    (player : P)
  :
    (Options player (view game player) none ↔ ¬ Acts game player)
    ∧
    ∀ a, Options player (view game player) (some a) ↔ Acts game player ∧ Offers game a
  :=
    match game with
    | Game.leaf _      => by simp [Options, view, Acts]
    | Game.roll _ _    => by simp [Options, view, Acts]
    | Game.move info _ => by
      by_cases mine : Info.player info = player
      · simp [
          Options,
          view,
          Acts,
          Offers,
          mine
        ]
      · simp [
          Options,
          view,
          Acts,
          Offers,
          mine
        ]

/-- A mover sees its infoset. -/
theorem
  exists_view_of_acts
    (game   : Game I)
    {player : P}
    (moves  : Acts game player)
  :
    ∃ info, view game player = some info
  :=
    match game with
    | Game.leaf _      => absurd moves not_false
    | Game.roll _ _    => absurd moves not_false
    | Game.move info _ => by
      have mine : Info.player info = player := moves
      exact ⟨⟨info, mine⟩, by simp only [view, mine, ↓reduceDIte]⟩

/-- A player who sees an infoset at a node is at that infoset's decision node. -/
theorem
  exists_move_of_view
    (game   : Game I)
    {player : P}
    {info   : { info : I // Info.player info = player }}
    (seen   : view game player = some info)
  :
    ∃ child, game = Game.move info.1 child
  :=
    match game with
    | Game.leaf _          => absurd seen (Option.some_ne_none info).symm
    | Game.roll _ _        => absurd seen (Option.some_ne_none info).symm
    | Game.move node child => by
      by_cases mine : Info.player node = player
      · simp only [view, mine, ↓reduceDIte, Option.some.injEq] at seen
        obtain rfl := seen
        exact ⟨child, rfl⟩
      · simp only [view, mine, ↓reduceDIte] at seen
        exact absurd seen (Option.some_ne_none info).symm

/-- The node is a decision at `info`. -/
def
  At
    (info : I)
    (game : Game I)
  :
    Prop
  :=
    match game with
    | Game.leaf _      => False
    | Game.roll _ _    => False
    | Game.move node _ => node = info

/-- A decision at `info` is a decision node there. -/
theorem
  exists_move_of_at
    {info  : I}
    (game  : Game I)
    (found : At info game)
  :
    ∃ child, game = Game.move info child
  :=
    match game with
    | Game.leaf _          => absurd found not_false
    | Game.roll _ _        => absurd found not_false
    | Game.move node child => by
      obtain rfl : node = info := found
      exact ⟨child, rfl⟩

end Bridge
