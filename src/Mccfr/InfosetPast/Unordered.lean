import Mccfr.Choice.Below
namespace InfosetPast

variable
  [Info I E P]

/-- No infoset of `front` lies below another: a player who answers at one has answered at none before. -/
def
  Unordered
    (past  : InfosetPast I)
    (front : Finset I)
  :
    Prop
  :=
    ∀ former ∈ front, ∀ latter ∈ front, ∀ edge, ¬ Choice.Below ⟨former, edge⟩ past latter

variable
  {past  : InfosetPast I}
  {front : Finset I}

/-- An infoset lies below at most one of an unordered front's answers. -/
theorem
  Unordered.eq_of_below
    {edge      : ∀ info : I, Menu info}
    {node      : I}
    {former    : I}
    {latter    : I}
    (unordered : past.Unordered front)
    (first     : former ∈ front)
    (second    : latter ∈ front)
    (left      : Choice.Below ⟨former, edge former⟩ past node)
    (right     : Choice.Below ⟨latter, edge latter⟩ past node)
  :
    former = latter
  :=
    by
    have nested :
        ∀ former ∈ front, ∀ latter ∈ front,
        (⟨former, edge former⟩ :: past former) <:+ (⟨latter, edge latter⟩ :: past latter) →
        former = latter := fun former first latter second longer =>
      (List.suffix_cons_iff.mp longer).elim (fun same => congrArg Sigma.fst (List.cons.inj same).1)
        fun below => (unordered former first latter second _ below).elim
    exact (List.suffix_or_suffix_of_suffix left right).elim (nested former first latter second)
      fun longer => (nested latter second former first longer).symm

end InfosetPast
