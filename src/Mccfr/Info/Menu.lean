import Mccfr.Info

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- The edges legal at `info`, as a type, so a policy there cannot leave them. Rust: `CfrInfo::menu`. -/
abbrev
  Menu
    (info : I)
  :
    Type _
  :=
    { e : E // e ∈ Info.menu info }

instance
  (info : I)
  :
    Nonempty (Menu info)
  :=
    (Info.nonempty info).coe_sort
