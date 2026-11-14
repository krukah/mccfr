import Mccfr.Normal.Play.Matched
import Mccfr.Regret.Blackwell
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]
  [Nonempty Hero]

/-- A regret-matching hero's regret grows like `√epochs`. -/
theorem
  cumRegret_le
    (play    : Play Hero Vill)
    (matched : play.Matched)
    {bound   : ℝ}
    (bounded : play.Bounded bound)
    (epochs  : ℕ)
    (edge    : Hero)
  :
    play.cumRegret epochs edge ≤ 2 * bound * √(Fintype.card Hero * epochs)
  :=
    by
    have spread := fun t => Game.cfactual_sub_abs_le bounded (play.vills t)
    exact Regret.cumRegret_le play.heros _ matched spread epochs edge

end Normal.Play
