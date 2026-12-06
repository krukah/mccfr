import Mccfr.Strategy
import Mccfr.Simplex.Map
import Mccfr.HeadsUp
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

end Normal

namespace Normal.Turn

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
  col_ne_row
  :
    (col : Turn Row Col) ≠ row
  :=
    Fin.zero_ne_one.symm

theorem
  heads
  :
    HeadsUp (Turn Row Col)
  :=
    Fintype.card_fin 2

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
    Info (Turn Row Col) (Row ⊕ Col) (Turn Row Col)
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
    (ite_eq_right_of_eq_false _ _ (eq_false col_ne_row) : menu col = _)

theorem
  player_row
  :
    Info.player (row : Turn Row Col) = row
  :=
    rfl

theorem
  player_col
  :
    Info.player (col : Turn Row Col) = col
  :=
    rfl

variable
  {X    : Type*}
  [Fintype X]
  {turn : Turn Row Col}

/-- A turn whose menu embeds `X` has `X` for its edges. -/
noncomputable def
  edges
    (embed : X ↪ Row ⊕ Col)
    (menu  : Info.menu turn = Finset.univ.map embed)
  :
    X ≃ Menu turn
  :=
    Equiv.ofBijective
      (fun x => (⟨embed x, by simp [menu]⟩ : Menu turn))
      ⟨fun _ _ same => embed.injective (congrArg Subtype.val same),
       fun edge => by
         have inside : edge.1 ∈ Finset.univ.map embed := by simpa [menu] using edge.2
         obtain ⟨x, _, same⟩ := Finset.mem_map.mp inside
         exact ⟨x, Subtype.ext same⟩⟩

/-- A menu that embeds `X` has `X`'s size. -/
theorem
  card_menu
    (embed : X ↪ Row ⊕ Col)
    (menu  : Info.menu turn = Finset.univ.map embed)
  :
    (Info.menu turn).card = Fintype.card X
  :=
    by
    rw [
      menu,
      Finset.card_map,
      Finset.card_univ
    ]

/-- The mixed strategy over `X` that `strategy` plays at the turn whose edges are `X`. -/
noncomputable def
  policy
    (equiv    : X ≃ Menu turn)
    (strategy : Strategy (Turn Row Col))
  :
    Simplex X
  :=
    (strategy turn).map equiv.symm

/-- The row player's edges are the rows. -/
noncomputable def
  rows
  :
    Row ≃ Menu (row : Turn Row Col)
  :=
    edges Function.Embedding.inl menu_row

/-- The column player's edges are the columns. -/
noncomputable def
  cols
  :
    Col ≃ Menu (col : Turn Row Col)
  :=
    edges Function.Embedding.inr menu_col

end Normal.Turn
