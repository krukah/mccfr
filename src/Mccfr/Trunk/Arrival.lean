import Mccfr.Strategy
import Mccfr.Trunk.Nodes
namespace Trunk

variable
  [Info I E P]
  {S : Type*}
  [DecidableEq S]

/-- How often play comes to each state of the cut: the product of what chance and every player do on the way. -/
noncomputable def
  arrival
    (strategy : Strategy I)
    (trunk    : Trunk I S)
  :
    Weights S
  :=
    match trunk with
    | leaf _          => 0
    | roll odds child => ∑ e, odds.density e • (child e).arrival strategy
    | move info child => ∑ a, (strategy info).density a • (child a).arrival strategy
    | stop state      => Pi.single state 1

/-- Two strategies alike everywhere above the cut come to it alike. -/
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
