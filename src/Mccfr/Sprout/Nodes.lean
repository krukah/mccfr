import Mccfr.Sprout
namespace Sprout

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}

/-- Every infoset met before any off-tree action is one `holds` holds at. -/
def
  Nodes
    (holds  : Nest told offer → Prop)
    (sprout : Sprout told offer)
  :
    Prop
  :=
    match sprout with
    | leaf _            => True
    | roll _ child      => ∀ e, (child e).Nodes holds
    | move info child _ => holds info ∧ ∀ a, (child a).Nodes holds

/-- Where every infoset is one a claim holds at, every infoset is one a weaker claim holds at. -/
theorem
  Nodes.mono
    {former : Nest told offer → Prop}
    {latter : Nest told offer → Prop}
    (weaker : ∀ info, former info → latter info)
    {sprout : Sprout told offer}
    (nodes  : sprout.Nodes former)
  :
    sprout.Nodes latter
  :=
    by
    induction sprout with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (nodes e)
    | move _ _ _ previous =>
      exact ⟨weaker _ nodes.1, fun a => previous a (nodes.2 a)⟩

end Sprout
