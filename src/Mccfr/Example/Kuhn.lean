import Mccfr.Info.Menu
import Mccfr.Example.Kuhn.Spot
namespace Example.Kuhn

/-- An infoset is its three parts. -/
def
  Spot.equiv
  :
    Spot ≃ Fin 2 × Fin 3 × Bool
  where
    toFun     := fun spot => (spot.player, spot.card, spot.facing)
    invFun    := fun parts => ⟨parts.1, parts.2.1, parts.2.2⟩
    left_inv  := fun _ => rfl
    right_inv := fun _ => rfl

instance
  :
    Fintype Spot
  :=
    Fintype.ofEquiv _ Spot.equiv.symm

instance
  :
    Info Spot Edge (Fin 2)
  where
    menu     := fun _ => Finset.univ.map Function.Embedding.inr
    player   := Spot.player
    nonempty := fun _ => Finset.univ_nonempty.map

theorem
  player_spot
    (spot : Spot)
  :
    Info.player spot = spot.player
  :=
    rfl

/-- Every infoset's menu is the two actions. -/
def
  actions
    (spot : Spot)
  :
    Bool ≃ Menu spot
  where
    toFun     := fun bets => ⟨Sum.inr bets, Finset.mem_map_of_mem _ (Finset.mem_univ bets)⟩
    invFun    := fun edge => Sum.elim (fun _ => false) id edge.1
    left_inv  := fun _ => rfl
    right_inv := fun edge => by
      obtain ⟨_, inside⟩ := edge
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp inside
      rfl

/-- To check, or to fold. -/
abbrev
  pass
    (spot : Spot)
  :
    Menu spot
  :=
    actions spot false

/-- To bet, or to call. -/
abbrev
  bet
    (spot : Spot)
  :
    Menu spot
  :=
    actions spot true

/-- A sum over a menu is the pass's term plus the bet's. -/
theorem
  sum_menu
    {M    : Type*}
    [AddCommMonoid M]
    (spot : Spot)
    (term : Menu spot → M)
  :
    ∑ edge, term edge = term (pass spot) + term (bet spot)
  :=
    by
    rw [
      ← Equiv.sum_comp (actions spot),
        Fintype.sum_bool,
        add_comm
    ]

end Example.Kuhn
