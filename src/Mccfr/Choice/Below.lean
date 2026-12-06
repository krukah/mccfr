import Mccfr.Past
namespace Choice

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- `info` lies below `choice`: its player took that edge on the way there. -/
abbrev
  Below
    (choice : Choice I)
    (past   : Past I)
    (info   : I)
  :
    Prop
  :=
    (choice :: past choice.1) <:+ past info

/-- An edge's own infoset is not below it. -/
theorem
  not_below_self
    (choice : Choice I)
    (past   : Past I)
  :
    ¬ choice.Below past choice.1
  :=
    fun longer => by simpa using longer.length_le

/-- Histories that stop short of `stem` still do after any step but `stem`'s own. -/
theorem
  not_suffix_update
    {stem   : List (Choice I)}
    {seen   : P → List (Choice I)}
    {mover  : P}
    {rest   : List (Choice I)}
    {head   : Choice I}
    (fresh  : ∀ player, ¬ stem <:+ seen player)
    (here   : seen mover = rest)
    (miss   : stem ≠ head :: rest)
    (player : P)
  :
    ¬ stem <:+ Function.update seen mover (head :: rest) player
  :=
    by
    by_cases same : player = mover
    · rw [
        same,
        Function.update_self
      ]
      exact fun longer => (List.suffix_cons_iff.mp longer).elim miss (here ▸ fresh mover)
    · rw [Function.update_of_ne same]
      exact fresh player

end Choice
