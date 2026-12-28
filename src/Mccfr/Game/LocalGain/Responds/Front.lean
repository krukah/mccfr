import Mccfr.Game.LocalGain.Responds.Mem
namespace Game

variable
  [Info I E P]
  [DecidableEq E]
  {edge     : ∀ info : I, Menu info}
  {onward   : I → Strategy I}
  {strategy : Strategy I}
  {past     : InfosetPast I}
  {front    : Finset I}

/-- Children whose gains average to a node's, and whose folds sum to its fold, pass their gains up to it. -/
theorem
  sum_children
    {Index   : Type*}
    [Fintype Index]
    {factor  : ℝ}
    {weights : Index → ℝ}
    {former  : Index → ℝ}
    {latter  : Index → ℝ}
    {scale   : I → ℝ}
    {gain    : I → ℝ}
    {part    : Index → I → ℝ}
    (each    : ∀ i, factor * weights i * (former i - latter i) = ∑ info ∈ front, scale info * part i info)
    (split   : ∀ info ∈ front, gain info = ∑ i, part i info)
  :
    factor * (∑ i, weights i * former i - ∑ i, weights i * latter i) = ∑ info ∈ front, scale info * gain info
  :=
    by
    calc factor * (∑ i, weights i * former i - ∑ i, weights i * latter i)
      _ = ∑ i, factor * weights i * (former i - latter i)          := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ info ∈ front, scale info * part i info            := Finset.sum_congr rfl fun i _ => each i
      _ = ∑ info ∈ front, ∑ i, scale info * part i info            := Finset.sum_comm
      _ = ∑ info ∈ front, scale info * gain info                   :=
        Finset.sum_congr rfl fun info inside => by rw [split info inside, Finset.mul_sum]

/-- Away from the front the player plays on, and has answered nothing yet. -/
theorem
  responds_not_mem
    {node     : I}
    (outside  : node ∉ front)
    {child    : Menu node → Game I}
    (previous : ∀ a, (child a).Responds edge onward strategy past front (Info.player node))
  :
    (move node child).Responds edge onward strategy past front (Info.player node)
  :=
    by
    intro seen reach recalled fresh
    rw [recalled.1] at fresh ⊢
    have later :
        ∀ a, ∀ info ∈ front, ¬ (⟨info, edge info⟩ :: past info) <:+ (⟨node, a⟩ :: past node) :=
      fun a info inside longer => (List.suffix_cons_iff.mp longer).elim
        (fun same => ne_of_mem_of_not_mem inside outside (congrArg Sigma.fst (List.cons.inj same).1))
        (fresh info inside)
    have same :
        (strategy.respond edge onward past front).splice strategy (Info.player node) node
          = strategy node :=
      (ite_eq_left rfl).trans (Strategy.respond_of_not_below outside fresh)
    have deeper := fun a => previous a _ reach (recalled.2 a) (by simpa using later a)
    simp only [
      Function.update_self,
      Strategy.reach_cons
    ] at deeper
    simp only [
      value,
      same
    ]
    exact sum_children
      (fun a => Eq.trans (by ring) (deeper a))
      fun info inside => by
        rw [localGain, gather_mine (ne_of_mem_of_not_mem inside outside), Finset.sum_apply]

/-- At another player's node the player answers nothing, and its gains are its children's. -/
theorem
  responds_them
    {player   : P}
    {node     : I}
    (distinct : Info.player node ≠ player)
    {child    : Menu node → Game I}
    (previous : ∀ a, (child a).Responds edge onward strategy past front player)
  :
    (move node child).Responds edge onward strategy past front player
  :=
    by
    intro seen reach recalled fresh
    have deeper := fun a => previous a _ (reach * (strategy node).density a) (recalled.2 a)
    simp only [Function.update_of_ne (Ne.symm distinct)] at deeper
    simp only [
      value,
      Strategy.splice,
      distinct,
      ↓reduceIte
    ]
    exact sum_children
      (fun a => Eq.trans (by ring) (deeper a fresh))
      fun _ _ => by rw [localGain, gather_them distinct, Finset.sum_apply]

/-- What `player` gains by answering once at `front` is its local gains there, each scaled by how often it plays to
it. -/
theorem
  responds
    (unordered : past.Unordered front)
    (player    : P)
    (game      : Game I)
  :
    game.Responds edge onward strategy past front player
  :=
    player_induction
      (motive := fun player game => game.Responds edge onward strategy past front player)
      (leaf := fun _ _ _ _ _ => by simp [value, gather])
      (roll := fun odds _ previous seen reach below fresh => by
        simp only [value]
        exact sum_children
          (fun e => Eq.trans (by ring) (previous e seen (reach * odds.density e) (below e) fresh))
          fun _ _ => by rw [localGain, gather_roll, Finset.sum_apply])
      (mine := fun node child previous => by
        by_cases inside : node ∈ front
        · exact responds_mem unordered inside child
        · exact responds_not_mem inside previous)
      (them := fun _ _ distinct previous => responds_them distinct previous)
      player
      game

end Game
