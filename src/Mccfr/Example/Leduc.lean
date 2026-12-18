import Mccfr.Info.Menu
import Mccfr.Example.Leduc.Spot
import Mccfr.Example.Leduc.Legal
import Mccfr.Example.Leduc.Edge
namespace Example.Leduc

/-- An infoset is its four parts. -/
def
  Spot.equiv
  :
    Spot ≃ Fin 2 × Fin 3 × Fin 3 × Option (Option (Bool × Bool) × Fin 3)
  where
    toFun     := fun spot => (spot.player, spot.bets, spot.rank, spot.board)
    invFun    := fun parts => ⟨parts.1, parts.2.1, parts.2.2.1, parts.2.2.2⟩
    left_inv  := fun _ => rfl
    right_inv := fun _ => rfl

instance
  :
    Fintype Spot
  :=
    Fintype.ofEquiv _ Spot.equiv.symm

/-- The actions a round allows after `bets` bets. -/
def
  legal
    (bets : Fin 3)
  :
    Finset (Fin 3)
  :=
    Finset.univ.filter (Legal bets)

instance
  :
    Info Spot Edge (Fin 2)
  where
    menu     := fun spot => (legal spot.bets).map Function.Embedding.inr
    player   := Spot.player
    nonempty := fun spot => ⟨.inr 1, Finset.mem_map_of_mem _ (by simp [legal, Legal])⟩

/-- The action `action` at `spot`, where the round allows it; a call, which every round allows, where it does not. -/
def
  act
    (spot   : Spot)
    (action : Fin 3)
  :
    Menu spot
  :=
    if allowed : Legal spot.bets action
    then ⟨.inr action, Finset.mem_map_of_mem _ (by simpa [legal] using allowed)⟩
    else ⟨.inr 1,      Finset.mem_map_of_mem _ (by simp [legal, Legal])⟩

/-- An action the round allows is its own edge. -/
theorem
  act_eq
    {spot    : Spot}
    {action  : Fin 3}
    (allowed : action ∈ legal spot.bets)
  :
    act spot action = ⟨.inr action, Finset.mem_map_of_mem _ allowed⟩
  :=
    dite_eq_left (Finset.mem_filter.mp allowed).2

/-- The edge `act` picks: the action where the round allows it, else a call. -/
theorem
  act_val
    (spot   : Spot)
    (action : Fin 3)
  :
    (act spot action).1 = if Legal spot.bets action then .inr action else .inr 1
  :=
    by
    rw [act]
    split_ifs
    · rfl
    · rfl

/-- A claim holds at every legal edge when it holds at every action the round allows. -/
theorem
  forall_menu
    {spot  : Spot}
    {claim : Fin 3 → Menu spot → Prop}
  :
    (∀ edge : Menu spot, claim (Sum.elim (fun _ => 1) id edge.1) edge) ↔
    ∀ action ∈ legal spot.bets, claim action (act spot action)
  :=
    by
    refine ⟨fun every action allowed => ?_, fun every edge => ?_⟩
    · rw [act_eq allowed]
      exact every ⟨.inr action, _⟩
    · obtain ⟨_, inside⟩ := edge
      obtain ⟨action, allowed, rfl⟩ := Finset.mem_map.mp inside
      have own := every action allowed
      rw [act_eq allowed] at own
      exact own

/-- A claim holds at every action a round allows when it holds at a fold facing a bet, at a call, and at a raise
below the cap. -/
theorem
  forall_legal
    {bets  : Fin 3}
    {claim : Fin 3 → Prop}
  :
    (∀ action ∈ legal bets, claim action) ↔ (bets ≠ 0 → claim 0) ∧ claim 1 ∧ (bets ≠ 2 → claim 2)
  :=
    by
    simp [legal, Fin.forall_fin_succ]

/-- A sum over a menu is a sum over the actions the round allows. -/
theorem
  sum_menu
    {M    : Type*}
    [AddCommMonoid M]
    (spot : Spot)
    (term : Edge → M)
  :
    ∑ edge : Menu spot, term edge.1 = ∑ action ∈ legal spot.bets, term (.inr action)
  :=
    by
    rw [Finset.sum_coe_sort (Info.menu spot) term]
    exact Finset.sum_map _ _ _

end Example.Leduc
