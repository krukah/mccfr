import Mccfr.Strategy
namespace Strategy

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}

/-- `above` until the horizon and a continuation past it: `origin` is the label an infoset's player had at the
horizon, if the infoset lies past it, and `plan` the continuation picked there. -/
def
  resume
    (above         : Strategy I)
    (continuations : Fin D → Strategy I)
    (origin        : I → Option H)
    (plan          : P × H → Fin D)
  :
    Strategy I
  :=
    fun info =>
      match origin info with
      | none       => above info
      | some label => continuations (plan (Info.player info, label)) info

variable
  {above         : Strategy I}
  {continuations : Fin D → Strategy I}
  {origin        : I → Option H}
  {plan          : P × H → Fin D}
  {info          : I}

theorem
  resume_of_none
    (before : origin info = none)
  :
    above.resume continuations origin plan info = above info
  :=
    by
    simp [resume, before]

theorem
  resume_of_some
    {label : H}
    (after : origin info = some label)
  :
    above.resume continuations origin plan info = continuations (plan (Info.player info, label)) info
  :=
    by
    simp [resume, after]

/-- A strategy that goes on with itself past the horizon is itself throughout. -/
theorem
  resume_const
    (index : Fin D)
  :
    (continuations index).resume continuations origin (fun _ => index) = continuations index
  :=
    by
    funext info
    induction place : origin info with
    | none =>
      exact resume_of_none place
    | some _ =>
      exact resume_of_some place

end Strategy
