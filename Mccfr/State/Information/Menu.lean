import Mccfr.State.Information.Info

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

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
