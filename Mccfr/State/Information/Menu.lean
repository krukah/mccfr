import Mccfr.State.Information.CfrInfo

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- The edges legal at `info`, as a type, so a policy there cannot leave them. Rust: `CfrInfo::menu`. -/
abbrev
  Menu
    (info : Info)
  :
    Type _
  :=
    { e : Edge // e ∈ CfrInfo.menu info }

instance
  (info : Info)
  :
    Nonempty (Menu info)
  :=
    (CfrInfo.nonempty info).coe_sort
