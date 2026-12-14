import Mccfr.Extensive.Trace
import Mccfr.Reads
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  (extensive : Extensive I)
  (sampler : Sampler I)

/-- MCCFR's runs epoch by epoch: a sequence whose `t`-th term is the trace after `t` epochs, so that every epoch's
step can be conditioned on the ones before it. -/
noncomputable def
  path
    (epochs : ℕ)
  :
    Simplex (ℕ → Trace I)
  :=
    match epochs with
    | 0     => Simplex.pure fun _ => { memory := 0, played := fun _ => Strategy.uniform }
    | t + 1 => (path t).bind fun ω => (extensive.record sampler t (ω t)).map (Function.update ω (t + 1))

theorem
  mean_path_succ
    (epoch   : ℕ)
    (measure : (ℕ → Trace I) → ℝ)
  :
    (extensive.path sampler (epoch + 1)).mean measure =
    (extensive.path sampler epoch).mean fun ω =>
      (extensive.record sampler epoch (ω epoch)).mean fun run => measure (Function.update ω (epoch + 1) run)
  :=
    by
    rw [
      path,
      Simplex.mean_bind
    ]
    simp only [Simplex.mean_map]

/-- A measure reading only the first `k + 1` terms has the same mean on every later path: later epochs write later
terms. -/
theorem
  mean_path_of_reads
    {k       : ℕ}
    {epochs  : ℕ}
    (le      : k ≤ epochs)
    {measure : (ℕ → Trace I) → ℝ}
    (reads   : Reads k measure)
  :
    (extensive.path sampler epochs).mean measure = (extensive.path sampler k).mean measure
  :=
    by
    induction epochs, le using Nat.le_induction with
    | base =>
      rfl
    | succ epoch le previous =>
      rw [
        mean_path_succ,
        ← previous
      ]
      refine congrArg _ (funext fun ω => (congrArg _ (funext fun run =>
        reads _ _ fun j below => Function.update_of_ne (Nat.lt_succ_of_le (below.trans le)).ne _ _)).trans ?_)
      exact Simplex.mean_const _ _

/-- A measure of the last trace has the same mean on the path as on the traces. -/
theorem
  mean_path_apply
    (epochs  : ℕ)
    (measure : Trace I → ℝ)
  :
    (extensive.path sampler epochs).mean (fun ω => measure (ω epochs)) = (extensive.trace sampler epochs).mean measure
  :=
    by
    induction epochs generalizing measure with
    | zero =>
      simp [
        path,
        trace,
        Simplex.mean_pure
      ]
    | succ epoch previous =>
      rw [
          mean_path_succ,
          trace,
          Simplex.mean_bind,
        ← previous
      ]
      simp only [Function.update_self]

/-- An event of the last trace is as probable on the path as on the traces. -/
theorem
  prob_path_apply
    (epochs : ℕ)
    (event  : Trace I → Prop)
  :
    (extensive.path sampler epochs).prob (fun ω => event (ω epochs)) = (extensive.trace sampler epochs).prob event
  :=
    extensive.mean_path_apply sampler epochs ((Set.ofPred event).indicator 1)

/-- Every drawn path starts from the empty trace. -/
theorem
  apply_zero_of_mem_support_path
    {epochs : ℕ}
    {ω      : ℕ → Trace I}
    (drawn  : ω ∈ (extensive.path sampler epochs).support)
  :
    ω 0 = { memory := 0, played := fun _ => Strategy.uniform }
  :=
    by
    induction epochs generalizing ω with
    | zero =>
      exact congrFun (Simplex.eq_of_mem_support_pure drawn) 0
    | succ epoch previous =>
      obtain ⟨prior, before, stepped⟩ := Simplex.exists_of_mem_support_bind drawn
      obtain ⟨run, _, rfl⟩            := Simplex.exists_of_mem_support_map stepped
      exact (Function.update_of_ne (Nat.succ_ne_zero epoch).symm _ _).trans (previous before)

/-- Every drawn path takes each epoch's step from the trace before it. -/
theorem
  mem_support_record_of_mem_support_path
    {epochs : ℕ}
    {ω      : ℕ → Trace I}
    (drawn  : ω ∈ (extensive.path sampler epochs).support)
    {epoch  : ℕ}
    (lt     : epoch < epochs)
  :
    ω (epoch + 1) ∈ (extensive.record sampler epoch (ω epoch)).support
  :=
    by
    induction epochs generalizing ω with
    | zero =>
      exact absurd lt (Nat.not_lt_zero epoch)
    | succ last previous =>
      obtain ⟨prior, before, stepped⟩ := Simplex.exists_of_mem_support_bind drawn
      obtain ⟨run, recorded, rfl⟩     := Simplex.exists_of_mem_support_map stepped
      obtain below | rfl              := Nat.lt_succ_iff_lt_or_eq.mp lt
      · rw [
          Function.update_of_ne (Nat.succ_lt_succ below).ne,
          Function.update_of_ne (below.trans (Nat.lt_succ_self last)).ne
        ]
        exact previous before below
      · rw [
          Function.update_self,
          Function.update_of_ne (Nat.lt_succ_self epoch).ne
        ]
        exact recorded

end Extensive
