import Mathlib

/-- `measure` of a sequence reads only its first `k + 1` terms: sequences agreeing up to `k` measure the same. -/
def
  Reads
    {X       : Type*}
    {β       : Sort*}
    (k       : ℕ)
    (measure : (ℕ → X) → β)
  :
    Prop
  :=
    ∀ ω ω', (∀ j ≤ k, ω j = ω' j) → measure ω = measure ω'
