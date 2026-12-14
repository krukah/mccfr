import Mccfr.Simplex.Support
namespace Simplex

variable
  {V : Type*}

/-- A lottery's draws as a sample space: finitely many, each its own open set and event, so a standard Borel
space on which Mathlib's conditional expectations have kernels. -/
def
  Outcome
    (lottery : Simplex V)
  :
    Type _
  :=
    lottery.support

variable
  (lottery : Simplex V)

instance
  :
    Finite lottery.Outcome
  :=
    Set.Finite.to_subtype (by simp [support, Finsupp.fun_support_eq])

noncomputable instance
  :
    Fintype lottery.Outcome
  :=
    Fintype.ofFinite _

instance
  :
    TopologicalSpace lottery.Outcome
  :=
    Bot.bot

instance
  :
    DiscreteTopology lottery.Outcome
  :=
    ⟨rfl⟩

instance
  measurableSpace
  :
    MeasurableSpace lottery.Outcome
  :=
    Top.top

instance
  :
    BorelSpace lottery.Outcome
  :=
    ⟨MeasurableSpace.ext fun s => ⟨fun _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s),
      fun _ => trivial⟩⟩

variable
  {lottery}

/-- The value drawn. -/
def
  Outcome.value
    (draw : lottery.Outcome)
  :
    V
  :=
    Subtype.val draw

theorem
  Outcome.mem_support
    (draw : lottery.Outcome)
  :
    draw.value ∈ lottery.support
  :=
    Subtype.property draw

/-- Summing over the draws is summing over the weights' support. -/
theorem
  sum_outcome
    {W        : Type*}
    [AddCommMonoid W]
    (lottery  : Simplex V)
    (measure  : V → W)
  :
    ∑ draw : lottery.Outcome, measure draw.value = ∑ v ∈ lottery.weights.support, measure v
  :=
    by
    classical
    exact (Finset.sum_subtype _ (fun v => by simp [Finsupp.mem_support_iff]) measure).symm

end Simplex
