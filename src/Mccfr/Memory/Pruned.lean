import Mccfr.Choice.Below
import Mccfr.Memory.Current
namespace Memory

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  {former : Memory I}
  {latter : Memory I}
  {past   : Past I}
  {choice : Choice I}
  {limit  : ℝ}

/-- Two memories whose regrets differ only below `choice` and at `choice` itself, where both stay under `limit`. -/
def
  Pruned
    (former : Memory I)
    (past   : Past I)
    (choice : Choice I)
    (limit  : ℝ)
    (latter : Memory I)
  :
    Prop
  :=
    former.regret choice.1 choice.2 ≤ limit
    ∧
    latter.regret choice.1 choice.2 ≤ limit
    ∧
    ∀ info, ¬ choice.Below past info →
    ∀ e, (⟨info, e⟩ : Choice I) ≠ choice →
    former.regret info e = latter.regret info e

/-- Outside `choice`'s subtree, pruned memories have the same positive regrets. -/
theorem
  posPart_regret_eq_of_pruned
    (pruned  : former.Pruned past choice limit latter)
    (nonpos  : limit ≤ 0)
    (info    : I)
    (outside : ¬ choice.Below past info)
  :
    (former.regret info)⁺ = (latter.regret info)⁺
  :=
    by
    obtain ⟨left, right, same⟩ := pruned
    funext e
    rw [
      Pi.posPart_apply,
      Pi.posPart_apply
    ]
    by_cases hit : (⟨info, e⟩ : Choice I) = choice
    · obtain rfl := hit
      have lower : former.regret info e ≤ 0 := left.trans  nonpos
      have upper : latter.regret info e ≤ 0 := right.trans nonpos
      rw [
        posPart_eq_zero.mpr lower,
        posPart_eq_zero.mpr upper
      ]
    · rw [same info outside e hit]

/-- Outside `choice`'s subtree, pruned memories play the same strategy. -/
theorem
  current_eq_of_pruned
    (pruned  : former.Pruned past choice limit latter)
    (nonpos  : limit ≤ 0)
    (info    : I)
    (outside : ¬ choice.Below past info)
  :
    former.current info = latter.current info
  :=
    Regret.current_congr (posPart_regret_eq_of_pruned pruned nonpos info outside)

end Memory
