import Mccfr.Simplex.Outcome
import Mccfr.Reads
namespace Simplex

variable
  {X : Type*}
  (lottery : Simplex (ℕ → X))

/-- A drawn sequence's first `i + 2` terms. -/
def
  head
    (i    : ℕ)
    (draw : lottery.Outcome)
  :
    Fin (i + 2) → X
  :=
    fun j => draw.value j

/-- Knowing more terms of the draw tells more. -/
theorem
  comap_head_le
    {i  : ℕ}
    {j  : ℕ}
    (le : i ≤ j)
  :
    MeasurableSpace.comap (lottery.head i) Top.top ≤ MeasurableSpace.comap (lottery.head j) Top.top
  :=
    (MeasurableSpace.comap_comp
      (f := fun terms (l : Fin (i + 2)) => terms (Fin.castLE (Nat.add_le_add_right le 2) l))
      (g := lottery.head j)).symm.le.trans (MeasurableSpace.comap_mono le_top)

/-- What is known once the first `i + 2` terms are drawn: the natural filtration, shifted by two so that epoch `i`'s
step, which reads terms `i` and `i + 1`, is known at `i`. -/
def
  heads
  :
    MeasureTheory.Filtration ℕ (measurableSpace lottery)
  where
    seq i      := MeasurableSpace.comap (lottery.head i) Top.top
    mono' _ _  := lottery.comap_head_le
    le' _      := le_top

variable
  {lottery}

/-- A process whose `i`-th measure reads only the first `i + 2` terms is adapted to the heads. -/
theorem
  stronglyAdapted_heads
    {Y     : ℕ → (ℕ → X) → ℝ}
    (reads : ∀ i, Reads (i + 1) (Y i))
  :
    MeasureTheory.StronglyAdapted lottery.heads fun i draw => Y i draw.value
  :=
    fun i => Measurable.stronglyMeasurable fun B _ =>
      ⟨Set.image (lottery.head i) (Set.preimage (fun draw => Y i draw.value) B), trivial, Set.ext fun draw =>
        ⟨fun ⟨_, drawn, same⟩ =>
          (congrArg (fun value => value ∈ B)
            (reads i _ _ fun j le => (congrFun same ⟨j, Nat.lt_succ_of_le le⟩).symm)).mpr drawn,
         fun drawn => ⟨draw, drawn, rfl⟩⟩⟩

/-- An event known at `i` is one that reads only the first `i + 2` terms. -/
theorem
  exists_reads_of_measurableSet_heads
    {i      : ℕ}
    {event  : Set lottery.Outcome}
    (known  : (lottery.heads i).MeasurableSet' event)
  :
    ∃ holds : (ℕ → X) → Prop, Reads (i + 1) holds ∧ ∀ draw, draw ∈ event ↔ holds draw.value
  :=
    by
    obtain ⟨terms, _, rfl⟩ := known
    exact ⟨fun ω => (fun j : Fin (i + 2) => ω j) ∈ terms,
      fun ω ω' same => congrArg (fun terms' => terms' ∈ terms) (funext fun j => same j (Nat.lt_succ_iff.mp j.isLt)),
      fun _ => Iff.rfl⟩

end Simplex
