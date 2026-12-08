import Mccfr
namespace Bridge

variable
  {H       : Type*}
  {Index   : Type*}
  [Fintype Index]
  {reaches : H → H → Prop}
  {start   : H}
  {next    : Index → H}

/-- Where `start` reaches is `start` itself or where exactly one of its successors reaches: pointwise. -/
theorem
  indicator_reaches
    (measure : H → ℝ)
    (refl    : reaches start start)
    (away    : ∀ i, ¬ reaches (next i) start)
    (trans   : ∀ i later, reaches (next i) later → reaches start later)
    (cover   : ∀ later, reaches start later → later ≠ start → ∃ i, reaches (next i) later)
    (unique  : ∀ i j later, reaches (next i) later → reaches (next j) later → i = j)
    (later   : H)
  :
    (Set.ofPred (reaches start)).indicator measure later =
    (Set.ofPred fun other => other = start).indicator measure later +
    ∑ i, (Set.ofPred (reaches (next i))).indicator measure later
  :=
    by
    by_cases same : later = start
    · obtain rfl := same
      rw [
        Set.indicator_of_mem (s := Set.ofPred (reaches later)) refl,
        Set.indicator_of_mem (s := Set.ofPred fun other => other = later) rfl,
        Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (s := Set.ofPred (reaches (next i))) (away i) measure,
        add_zero
      ]
    · by_cases reached : reaches start later
      · obtain ⟨i, below⟩ := cover later reached same
        rw [
          Set.indicator_of_mem (s := Set.ofPred (reaches start)) reached,
          Set.indicator_of_notMem (s := Set.ofPred fun other => other = start) same,
          zero_add,
          Finset.sum_eq_single i
            (fun j _ apart => Set.indicator_of_notMem (s := Set.ofPred (reaches (next j)))
              (fun other => apart (unique j i later other below)) measure)
            (fun absent => absurd (Finset.mem_univ i) absent),
          Set.indicator_of_mem (s := Set.ofPred (reaches (next i))) below
        ]
      · rw [
          Set.indicator_of_notMem (s := Set.ofPred (reaches start)) reached,
          Set.indicator_of_notMem (s := Set.ofPred fun other => other = start) same,
          zero_add,
          Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (s := Set.ofPred (reaches (next i)))
            (fun below => reached (trans i later below)) measure
        ]

/-- A sum over where `start` reaches is its own term plus the sums over where its successors reach. -/
theorem
  sum_indicator_reaches
    [Fintype H]
    (measure : H → ℝ)
    (refl    : reaches start start)
    (away    : ∀ i, ¬ reaches (next i) start)
    (trans   : ∀ i later, reaches (next i) later → reaches start later)
    (cover   : ∀ later, reaches start later → later ≠ start → ∃ i, reaches (next i) later)
    (unique  : ∀ i j later, reaches (next i) later → reaches (next j) later → i = j)
  :
    ∑ later, (Set.ofPred (reaches start)).indicator measure later =
    measure start +
    ∑ i, ∑ later, (Set.ofPred (reaches (next i))).indicator measure later
  :=
    by
    rw [
      Finset.sum_congr rfl fun later _ => indicator_reaches measure refl away trans cover unique later,
      Finset.sum_add_distrib,
      Finset.sum_comm,
      Finset.sum_eq_single start
        (fun later _ apart => Set.indicator_of_notMem (s := Set.ofPred fun other => other = start) apart measure)
        (fun absent => absurd (Finset.mem_univ start) absent),
      Set.indicator_of_mem (s := Set.ofPred fun other => other = start) rfl
    ]

/-- Summing over the values that are kept loses nothing when every other term vanishes. -/
theorem
  sum_subtype_of_ne_zero
    {V      : Type*}
    [Fintype V]
    (keep   : V → Prop)
    [DecidablePred keep]
    (term   : V → ℝ)
    (vanish : ∀ v, term v ≠ 0 → keep v)
  :
    ∑ i : { v : V // keep v }, term i.1 = ∑ v, term v
  :=
    by
    rw [← Finset.sum_subtype (Finset.univ.filter keep) (fun v => Finset.mem_filter_univ v) term]
    exact Finset.sum_filter_of_ne fun v _ nonzero => vanish v nonzero

end Bridge
