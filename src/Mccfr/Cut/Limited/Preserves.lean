import Mccfr.Cut.Limited
import Mccfr.Game.Counterfactual.Bounded
import Mccfr.Game.Zerosum
namespace Cut

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]
  (continuations : Fin D → Strategy I)

/-- What a payment of nothing, every leaf above the horizon and every value past it satisfy, every leaf of the
depth-limited game does. -/
theorem
  leaves_limited
    {holds : (P → ℝ) → Prop}
    (zero  : holds 0)
    (value : ∀ (strategy : Strategy I) (rest : Game I), rest.Leaves holds → holds (rest.value strategy))
    (cut   : Cut I H)
    (whole : cut.whole.Leaves holds)
  :
    (cut.limited continuations).Leaves holds
  :=
    by
    induction cut with
    | leaf _ =>
      exact whole
    | roll _ _ previous =>
      exact Sum.rec (fun e => previous e (whole e)) fun _ => zero
    | move _ _ previous =>
      exact fun a => previous _ (whole _)
    | stop label rest =>
      exact leaves_choose label (fun _ => value _ rest whole) _ _

/-- Cutting a zero-sum game at a horizon keeps it zero-sum, whatever the continuations. -/
theorem
  zerosum_limited
    (cut     : Cut I H)
    (zerosum : cut.whole.Zerosum)
  :
    (cut.limited continuations).Zerosum
  :=
    cut.leaves_limited continuations (by simp) (fun strategy rest => rest.sum_value_eq_zero strategy) zerosum

/-- Cutting a game at a horizon keeps its rewards within `bound`, whatever the continuations. -/
theorem
  bounded_limited
    {bound   : ℝ}
    (cut     : Cut I H)
    (bounded : cut.whole.Bounded bound)
  :
    (cut.limited continuations).Bounded bound
  :=
    cut.leaves_limited continuations
      (fun player => abs_zero.trans_le (cut.whole.bound_nonneg player bounded))
      (fun strategy rest within player => rest.abs_value_le strategy player within)
      bounded

end Cut
