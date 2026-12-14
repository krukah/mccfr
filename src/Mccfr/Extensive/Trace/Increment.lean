import Mccfr.Extensive.Path
import Mccfr.Extensive.Trace.Noise
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  (extensive : Extensive I)

/-- How far epoch `epoch` moves an edge's noise along a path, for the first `epochs` epochs: the martingale
difference of Azuma and Hoeffding. -/
noncomputable def
  increment
    (epochs : ℕ)
    (info   : I)
    (edge   : Menu info)
    (epoch  : ℕ)
    (ω      : ℕ → Trace I)
  :
    ℝ
  :=
    if epoch < epochs then
      extensive.noise (epoch + 1) (ω (epoch + 1)) info edge - extensive.noise epoch (ω epoch) info edge
    else 0

theorem
  increment_of_lt
    {epochs : ℕ}
    (info   : I)
    (edge   : Menu info)
    {epoch  : ℕ}
    (lt     : epoch < epochs)
    (ω      : ℕ → Trace I)
  :
    extensive.increment epochs info edge epoch ω =
    extensive.noise (epoch + 1) (ω (epoch + 1)) info edge - extensive.noise epoch (ω epoch) info edge
  :=
    by
    simp [
      increment,
      lt
    ]

theorem
  reads_increment
    (epochs : ℕ)
    (info   : I)
    (edge   : Menu info)
    (epoch  : ℕ)
  :
    Reads (epoch + 1) (extensive.increment epochs info edge epoch)
  :=
    fun ω ω' same => by
    simp only [
      increment,
      same epoch (Nat.le_succ epoch),
      same (epoch + 1) le_rfl
    ]

variable
  {extensive}
  {sampler : Sampler I}
  {bound : ℝ}

/-- One recorded epoch moves an edge's noise by at most four times the reward bound. -/
theorem
  abs_noise_sub_le
    (bounded : extensive.game.Bounded bound)
    (samples : extensive.Samples bound sampler)
    {epoch   : ℕ}
    {run     : Trace I}
    {after   : Trace I}
    (drawn   : after ∈ (extensive.record sampler epoch run).support)
    (info    : I)
    (edge    : Menu info)
  :
    |extensive.noise (epoch + 1) after info edge - extensive.noise epoch run info edge| ≤ 4 * bound
  :=
    by
    obtain ⟨memory, walked, rfl⟩ := Simplex.exists_of_mem_support_map drawn
    obtain ⟨flow, sampled, rfl⟩  := Simplex.exists_of_mem_support_map walked
    rw [
      noise_record,
      Pi.add_apply,
      Pi.add_apply,
      add_sub_cancel_left
    ]
    exact abs_error_le extensive _ bounded samples sampled info edge

/-- Along every drawn path, every epoch moves an edge's noise by at most four times the reward bound. -/
theorem
  abs_increment_le
    (bounded  : extensive.game.Bounded bound)
    (samples  : extensive.Samples bound sampler)
    (positive : 0 < bound)
    {epochs   : ℕ}
    {ω        : ℕ → Trace I}
    (drawn    : ω ∈ (extensive.path sampler epochs).support)
    (info     : I)
    (edge     : Menu info)
    (epoch    : ℕ)
  :
    |extensive.increment epochs info edge epoch ω| ≤ 4 * bound
  :=
    by
    by_cases lt : epoch < epochs
    · rw [extensive.increment_of_lt info edge lt]
      exact abs_noise_sub_le bounded samples (extensive.mem_support_record_of_mem_support_path sampler drawn lt)
        info edge
    · simp [
        increment,
        lt,
        positive.le
      ]

/-- One epoch's move is centered on any event the epochs before it decide: the recorded step's mean of the move is
zero, by unbiased sampling. -/
theorem
  mean_record_ite_increment
    (samples : extensive.Samples bound sampler)
    {epochs  : ℕ}
    {epoch   : ℕ}
    {holds   : (ℕ → Trace I) → Prop}
    [DecidablePred holds]
    (reads   : Reads epoch holds)
    (lt      : epoch < epochs)
    (ω       : ℕ → Trace I)
    (info    : I)
    (edge    : Menu info)
  :
    (extensive.record sampler epoch (ω epoch)).mean (fun run =>
      if holds (Function.update ω (epoch + 1) run) then
        extensive.increment epochs info edge epoch (Function.update ω (epoch + 1) run)
      else 0) =
    0
  :=
    by
    have kept  : ∀ run, holds (Function.update ω (epoch + 1) run) = holds ω :=
      fun run => reads _ _ fun j le => Function.update_of_ne (Nat.lt_succ_of_le le).ne _ _
    have moved := extensive.mean_record_noise sampler epoch (ω epoch) info edge id
    simp only [
      increment,
      lt,
      ite_true,
      Function.update_self,
      Function.update_of_ne (Nat.lt_succ_self epoch).ne,
      kept,
      id
    ] at moved ⊢
    by_cases holding : holds ω
    · simp only [
        holding,
        ite_true
      ]
      rw [
        ← Pi.sub_def,
        map_sub,
        Simplex.mean_const,
        moved,
        Simplex.mean_const_add,
        extensive.mean_error_eq_zero samples,
        add_zero,
        sub_self
      ]
    · simp only [
        holding,
        ite_false
      ]
      exact map_zero _

/-- Unbiased sampling centers every epoch's move given the epochs before it: on any event the epochs before it
decide, the move's mean is zero. -/
theorem
  mean_path_ite_increment
    (samples : extensive.Samples bound sampler)
    (epochs  : ℕ)
    {epoch   : ℕ}
    {holds   : (ℕ → Trace I) → Prop}
    [DecidablePred holds]
    (reads   : Reads epoch holds)
    (info    : I)
    (edge    : Menu info)
  :
    (extensive.path sampler epochs).mean
      (fun ω => if holds ω then extensive.increment epochs info edge epoch ω else 0) =
    0
  :=
    by
    by_cases lt : epoch < epochs
    · rw [
        mean_path_of_reads extensive sampler (k := epoch + 1) lt fun ω ω' same => by
          simp only [
            reads ω ω' fun j le => same j (Nat.le_succ_of_le le),
            reads_increment _ _ _ _ _ ω ω' same
          ],
        mean_path_succ
      ]
      exact (congrArg _ (funext fun ω => mean_record_ite_increment samples reads lt ω info edge)).trans (map_zero _)
    · simp [
        increment,
        lt,
        Simplex.mean_const
      ]

/-- Along every drawn path, an edge's moves add up to its noise at the end. -/
theorem
  sum_increment
    {epochs : ℕ}
    {ω      : ℕ → Trace I}
    (drawn  : ω ∈ (extensive.path sampler epochs).support)
    (info   : I)
    (edge   : Menu info)
  :
    ∑ epoch ∈ Finset.range epochs, extensive.increment epochs info edge epoch ω =
    extensive.noise epochs (ω epochs) info edge
  :=
    by
    rw [
      Finset.sum_congr rfl fun epoch inside => extensive.increment_of_lt info edge (Finset.mem_range.mp inside) ω,
      Finset.sum_range_sub (fun epoch => extensive.noise epoch (ω epoch) info edge),
      extensive.apply_zero_of_mem_support_path sampler drawn
    ]
    simp [
      noise,
      Regret.cumRegret_zero
    ]

end Extensive
