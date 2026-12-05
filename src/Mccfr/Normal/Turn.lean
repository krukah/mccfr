import Mccfr.Strategy
import Mccfr.Simplex.Map
namespace Normal

/-- A matrix game's two infosets, one per player: the row player's and the column player's. -/
def
  Turn
    (_ : Type*)
    (_ : Type*)
  :
    Type
  :=
    Fin 2

namespace Turn

variable
  {Row : Type*}
  {Col : Type*}

instance
  :
    Fintype (Turn Row Col)
  :=
    inferInstanceAs (Fintype (Fin 2))

instance
  :
    DecidableEq (Turn Row Col)
  :=
    inferInstanceAs (DecidableEq (Fin 2))

/-- The row player's infoset. -/
def
  row
  :
    Turn Row Col
  :=
    (0 : Fin 2)

/-- The column player's infoset. -/
def
  col
  :
    Turn Row Col
  :=
    (1 : Fin 2)

/-- A sum over the two turns is the row player's term plus the column player's. -/
theorem
  sum_turn
    {M    : Type*}
    [AddCommMonoid M]
    (term : Turn Row Col → M)
  :
    ∑ turn, term turn = term row + term col
  :=
    Fin.sum_univ_two term

variable
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Each turn's edges: the rows at the row player's, the columns at the column player's. -/
def
  menu
    (turn : Turn Row Col)
  :
    Finset (Row ⊕ Col)
  :=
    if turn = row
    then Finset.univ.map Function.Embedding.inl
    else Finset.univ.map Function.Embedding.inr

instance
  :
    Info (Turn Row Col) (Row ⊕ Col) (Fin 2)
  where
    menu     := menu
    player   := fun turn => turn
    nonempty := fun turn => by
      rw [menu]
      split_ifs
      · exact Finset.univ_nonempty.map
      · exact Finset.univ_nonempty.map

theorem
  menu_row
  :
    Info.menu (row : Turn Row Col) = Finset.univ.map Function.Embedding.inl
  :=
    (ite_eq_left_of_eq_true _ _ (eq_true rfl) : menu row = _)

theorem
  menu_col
  :
    Info.menu (col : Turn Row Col) = Finset.univ.map Function.Embedding.inr
  :=
    (ite_eq_right_of_eq_false _ _ (eq_false Fin.zero_ne_one.symm) : menu col = _)

theorem
  player_row
  :
    Info.player (row : Turn Row Col) = 0
  :=
    rfl

theorem
  player_col
  :
    Info.player (col : Turn Row Col) = 1
  :=
    rfl

/-- The row player's edges are the rows. -/
noncomputable def
  rows
  :
    Row ≃ Menu (row : Turn Row Col)
  :=
    Equiv.ofBijective
      (fun r => (⟨.inl r, by simp [menu_row]⟩ : Menu (row : Turn Row Col)))
      ⟨fun _ _ same => Sum.inl_injective (congrArg Subtype.val same),
       fun edge => by
         have inside : edge.1 ∈ Finset.univ.map Function.Embedding.inl := by simpa [menu_row] using edge.2
         obtain ⟨r, _, same⟩ := Finset.mem_map.mp inside
         exact ⟨r, Subtype.ext same⟩⟩

/-- The column player's edges are the columns. -/
noncomputable def
  cols
  :
    Col ≃ Menu (col : Turn Row Col)
  :=
    Equiv.ofBijective
      (fun c => (⟨.inr c, by simp [menu_col]⟩ : Menu (col : Turn Row Col)))
      ⟨fun _ _ same => Sum.inr_injective (congrArg Subtype.val same),
       fun edge => by
         have inside : edge.1 ∈ Finset.univ.map Function.Embedding.inr := by simpa [menu_col] using edge.2
         obtain ⟨c, _, same⟩ := Finset.mem_map.mp inside
         exact ⟨c, Subtype.ext same⟩⟩

theorem
  card_menu_row
  :
    (Info.menu (row : Turn Row Col)).card = Fintype.card Row
  :=
    by
    rw [
      menu_row,
      Finset.card_map,
      Finset.card_univ
    ]

theorem
  card_menu_col
  :
    (Info.menu (col : Turn Row Col)).card = Fintype.card Col
  :=
    by
    rw [
      menu_col,
      Finset.card_map,
      Finset.card_univ
    ]

/-- The row player's mixed strategy inside a strategy for the matrix game's tree. -/
noncomputable def
  rowPolicy
    (strategy : Strategy (Turn Row Col))
  :
    Simplex Row
  :=
    (strategy row).map rows.symm

/-- The column player's mixed strategy inside a strategy for the matrix game's tree. -/
noncomputable def
  colPolicy
    (strategy : Strategy (Turn Row Col))
  :
    Simplex Col
  :=
    (strategy col).map cols.symm

end Turn

end Normal
