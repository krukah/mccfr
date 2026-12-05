import Mccfr.Normal.Turn
import Mccfr.Normal.Game.Bounded
import Mccfr.Normal.Game.Expected
import Mccfr.Normal.Game.Flip
import Mccfr.Extensive
import Mccfr.Form.Zerosum
import Mccfr.Form.Cfactual.Bounded
import Mccfr.Strategy.Splice
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Player 0 is paid `amount`, player 1 pays it. -/
def
  paid
    (amount : ℝ)
    (player : Fin 2)
  :
    ℝ
  :=
    if player = 0
    then amount
    else -amount

/-- The matrix game as a tree: the row player picks a row, then the column player picks a column without seeing it. -/
noncomputable def
  form
    (game : Game Row Col)
  :
    Form (Turn Row Col)
  :=
    .choice Turn.row fun a =>
    .choice Turn.col fun b =>
    .ending (paid (game (Turn.rows.symm a) (Turn.cols.symm b)))

/-- The tree with perfect recall: neither player has moved before its one infoset. -/
noncomputable def
  extensive
    (game : Game Row Col)
  :
    Extensive (Turn Row Col)
  where
    game     := game.form
    past     := fun _ => []
    recalled := ⟨rfl, fun _ => ⟨Function.update_of_ne Fin.zero_ne_one.symm _ _, fun _ => trivial⟩⟩

theorem
  game_extensive
    (game : Game Row Col)
  :
    game.extensive.game = game.form
  :=
    rfl

theorem
  zerosum_form
    (game : Game Row Col)
  :
    game.form.Zerosum
  :=
    fun _ _ => by
      simp [
        Form.Endings,
        paid
      ]

theorem
  bounded_form
    {game    : Game Row Col}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
  :
    game.form.Bounded bound
  :=
    fun _ _ player => by
      rw [paid]
      split_ifs
      · exact bounded _ _
      · rw [abs_neg]
        exact bounded _ _

/-- The tree pays the row player what the matrix does, against each player's mixed strategy. -/
theorem
  value_form
    (game     : Game Row Col)
    (strategy : Strategy (Turn Row Col))
  :
    game.form.value strategy 0 = game.expected (Turn.rowPolicy strategy) (Turn.colPolicy strategy)
  :=
    by
    simp only [
      form,
      Form.value,
      paid,
      ↓reduceIte,
      expected,
      Turn.rowPolicy,
      Turn.colPolicy,
      Simplex.density_map_equiv,
      Equiv.symm_symm,
      dotProduct,
      Matrix.mulVec,
      ← Equiv.sum_comp Turn.rows,
      ← Equiv.sum_comp Turn.cols,
      Equiv.symm_apply_apply,
      mul_comm
    ]

end Normal.Game
