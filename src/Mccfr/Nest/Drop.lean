import Mccfr.Nest.Strategy
import Mccfr.Simplex.Onto
namespace Nest

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}
  [DecidableEq J]
  [Fintype O]

/-- A policy that never takes an off-tree action is a policy of the blueprint's menu. -/
theorem
  exists_map_keep_eq
    {info   : Nest told offer}
    (policy : Simplex (Menu info))
    (never  : ∀ extra, policy.density (split (Sum.inr extra)) = 0)
  :
    ∃ base : Simplex (Menu (told info)), base.map keep = policy
  :=
    Simplex.exists_map_eq keep policy fun edge drawn => by
      obtain ⟨side, rfl⟩ := split.surjective edge
      exact Sum.rec (motive := fun side => split side ∈ policy.support → split side ∈ Set.range keep)
        (fun base _ => ⟨base, rfl⟩) (fun extra taken => (taken (never extra)).elim) side drawn

/-- A strategy that takes no off-tree action at any infoset `near` the tree, where no two infosets are told the same,
is some blueprint there. -/
theorem
  exists_pull
    {near     : Set (Nest told offer)}
    (faithful : Set.InjOn told near)
    (strategy : Strategy (Nest told offer))
    (never    : ∀ info ∈ near, ∀ extra, (strategy info).density (split (Sum.inr extra)) = 0)
  :
    ∃ blueprint : Strategy I, ∀ info ∈ near, strategy info = pull blueprint info
  :=
    by
    have each :
        ∀ base : I,
        ∃ policy : Simplex (Menu base),
        ∀ info ∈ near,
        ∀ place : told info = base,
        strategy info = (place ▸ policy : Simplex (Menu (told info))).map keep :=
      fun base => by
        by_cases found : ∃ info, info ∈ near ∧ told info = base
        · obtain ⟨info, inside, rfl⟩ := found
          obtain ⟨policy, same⟩      := exists_map_keep_eq _ (never info inside)
          refine ⟨policy, fun other member place => ?_⟩
          obtain rfl := faithful member inside place
          exact same.symm
        · exact ⟨Simplex.pure (Classical.arbitrary _), fun info inside place => (found ⟨info, inside, place⟩).elim⟩
    choose blueprint plays using each
    exact ⟨blueprint, fun info inside => plays _ info inside rfl⟩

end Nest
