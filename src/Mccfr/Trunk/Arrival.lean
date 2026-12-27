import Mccfr.Game.Nodes
import Mccfr.Trunk
namespace Trunk

variable
  [Info I E P]
  {S : Type*}

/-- What holds at every infoset above the subgame and in it holds throughout the whole game. -/
theorem
  nodes_whole
    {holds : I → Prop}
    {rest  : S → Game I}
    (below : ∀ state, (rest state).Nodes holds)
    (trunk : Trunk I S)
    (above : trunk.Nodes holds)
  :
    (trunk.whole rest).Nodes holds
  :=
    by
    induction trunk with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (above e)
    | move _ _ previous =>
      exact ⟨above.1, fun a => previous a (above.2 a)⟩
    | stop state =>
      exact below state

/-- A claim about infosets that another implies holds above the subgame wherever the other does. -/
theorem
  Nodes.mono
    {former : I → Prop}
    {latter : I → Prop}
    (weaker : ∀ info, former info → latter info)
    {trunk  : Trunk I S}
    (nodes  : trunk.Nodes former)
  :
    trunk.Nodes latter
  :=
    by
    induction trunk with
    | leaf _ | stop _ =>
      exact trivial
    | roll _ _ previous =>
      exact fun e => previous e (nodes e)
    | move _ _ previous =>
      exact ⟨weaker _ nodes.1, fun a => previous a (nodes.2 a)⟩

variable
  [DecidableEq S]

/-- Play enters no state less than never. -/
theorem
  arrival_nonneg
    (strategy : Strategy I)
    (trunk    : Trunk I S)
  :
    0 ≤ trunk.arrival strategy
  :=
    by
    induction trunk with
    | leaf _ =>
      exact le_rfl
    | roll odds _ previous =>
      exact Finset.sum_nonneg fun e _ => smul_nonneg (odds.density_nonneg e) (previous e)
    | move info _ previous =>
      exact Finset.sum_nonneg fun a _ => smul_nonneg ((strategy info).density_nonneg a) (previous a)
    | stop _ =>
      exact Pi.single_nonneg.mpr zero_le_one

/-- Two strategies alike everywhere above the subgame enter it alike. -/
theorem
  arrival_congr
    {former : Strategy I}
    {latter : Strategy I}
    (trunk  : Trunk I S)
    (same   : trunk.Nodes fun info => former info = latter info)
  :
    trunk.arrival former = trunk.arrival latter
  :=
    by
    induction trunk with
    | leaf _ | stop _ =>
      rfl
    | roll _ _ previous =>
      exact Finset.sum_congr rfl fun e _ => congrArg _ (previous e (same e))
    | move _ _ previous =>
      simp only [arrival, same.1]
      exact Finset.sum_congr rfl fun a _ => congrArg _ (previous a (same.2 a))

end Trunk
