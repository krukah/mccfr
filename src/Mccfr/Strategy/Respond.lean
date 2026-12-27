import Mccfr.InfosetPast.Unordered
import Mccfr.Simplex.Pure
import Mccfr.Strategy
namespace Strategy

variable
  [Info I E P]

variable
  [DecidableEq E]

/-- Answer `strategy` once: at an infoset of `front` take its `edge`, below that edge go on with its `onward`, and
play `strategy` everywhere else. -/
noncomputable def
  respond
    (strategy : Strategy I)
    (edge     : ∀ info : I, Menu info)
    (onward   : I → Strategy I)
    (past     : InfosetPast I)
    (front    : Finset I)
  :
    Strategy I
  :=
    fun node =>
      if node ∈ front
      then Simplex.pure (edge node)
      else
      if below : ∃ info, info ∈ front ∧ Choice.Below ⟨info, edge info⟩ past node
      then onward below.choose node
      else strategy node

variable
  {strategy : Strategy I}
  {edge     : ∀ info : I, Menu info}
  {onward   : I → Strategy I}
  {past     : InfosetPast I}
  {front    : Finset I}
  {info     : I}
  {node     : I}

theorem
  respond_of_mem
    (inside : info ∈ front)
  :
    strategy.respond edge onward past front info = Simplex.pure (edge info)
  :=
    ite_eq_left inside

theorem
  respond_of_not_below
    (outside : node ∉ front)
    (apart   : ∀ info ∈ front, ¬ Choice.Below ⟨info, edge info⟩ past node)
  :
    strategy.respond edge onward past front node = strategy node
  :=
    (ite_eq_right outside).trans (dite_eq_right fun ⟨info, inside, below⟩ => apart info inside below)

theorem
  respond_of_below
    (unordered : past.Unordered front)
    (inside    : info ∈ front)
    (below     : Choice.Below ⟨info, edge info⟩ past node)
  :
    strategy.respond edge onward past front node = onward info node
  :=
    by
    have outside : node ∉ front := fun again => unordered info inside node again _ below
    have some    : ∃ info, info ∈ front ∧ Choice.Below ⟨info, edge info⟩ past node := ⟨info, inside, below⟩
    have same    := unordered.eq_of_below some.choose_spec.1 inside some.choose_spec.2 below
    rw [
      respond,
      ite_eq_right outside,
      dite_eq_left some,
      same
    ]

end Strategy
