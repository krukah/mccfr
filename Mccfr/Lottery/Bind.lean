import Mccfr.Lottery.Expect
namespace Lottery

variable
  {Value : Type*}
  {Other : Type*}

instance
  {Index : Type*}
  {Fiber : Index → Type*}
  [CfrEdge Index]
  [∀ i, CfrEdge (Fiber i)]
  :
    CfrEdge (Σ i, Fiber i)
  where

/-- Draw from `lottery`, then from what its value leads to. -/
def
  bind
    (lottery : Lottery Value)
    (next    : Value → Lottery Other)
  :
    Lottery Other
  where
    Space   := Σ s, (next (lottery.value s)).Space
    odds    := {
      density p := lottery.odds.density p.1 * (next (lottery.value p.1)).odds.density p.2
      semipos p := mul_nonneg (lottery.odds.semipos p.1) ((next (lottery.value p.1)).odds.semipos p.2)
      unitary   := by
        have inner := fun v => (next v).odds.unitary
        rw [Fintype.sum_sigma]
        simp [← Finset.mul_sum, inner, lottery.odds.unitary]
    }
    value p := (next (lottery.value p.1)).value p.2

theorem
  expect_bind
    [AddCommGroup Other]
    [Module ℝ Other]
    (lottery : Lottery Value)
    (next    : Value → Lottery Other)
  :
    (lottery.bind next).expect =
    ∑ s, lottery.odds.density s • (next (lottery.value s)).expect
  :=
    by
    rw [
      expect,
      bind,
      Fintype.sum_sigma
    ]
    simp only [
      expect,
      Finset.smul_sum,
      mul_smul
    ]

end Lottery
