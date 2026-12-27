import Mccfr.Extensive.Exploit
import Mccfr.Horizon.Value
import Mccfr.Simplex.Exists
import Mccfr.Strategy.Splice
namespace Horizon

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]
  {origin        : I → Option H}
  {continuations : Fin D → Strategy I}
  {index         : Fin D}

/-- If everyone but `player` goes on with the strategy it plays, a deviation of `player`'s from it in the
depth-limited game, its picks settled by `plan`, is a deviation in the whole game. -/
theorem
  resume_splice
    (deviation : Strategy (Depth I H D))
    (player    : P)
    {plan      : P × H → Fin D}
    (steady    : ∀ seat : P × H, seat.1 ≠ player → plan seat = index)
  :
    (Depth.played (deviation.splice (Depth.follow (continuations index) index) player)).resume
      continuations origin plan =
    ((Depth.played deviation).resume continuations origin plan).splice (continuations index) player
  :=
    by
    funext info
    induction place : origin info with
    | none =>
      rw [Strategy.resume_of_none place, Depth.played_splice, Depth.played_follow]
      exact congrArg (fun own => ite _ own _) (Strategy.resume_of_none place).symm
    | some label =>
      rw [Strategy.resume_of_some place]
      by_cases own : Info.player info = player
      · simp [Strategy.splice, own, Strategy.resume_of_some place]
      · simp [Strategy.splice, own, steady (Info.player info, label) own]

variable
  [Finite H]

/-- Whatever a player gains by deviating in the depth-limited game from a strategy that is one of the continuations,
some deviation gains it as much in the whole game. -/
theorem
  exists_deviationGain_limited_le
    (horizon   : Horizon I H)
    (placed    : horizon.cut.Placed origin)
    (deviation : Strategy (Depth I H D))
    (player    : P)
  :
    ∃ comparator,
    (horizon.limited continuations).deviationGain deviation player (Depth.follow (continuations index) index) ≤
    horizon.whole.deviationGain comparator player (continuations index)
  :=
    by
    have := Fintype.ofFinite H
    obtain ⟨plan, drawn, above⟩ := Simplex.exists_mean_le
      (Simplex.pi (Depth.picked (deviation.splice (Depth.follow (continuations index) index) player)))
      (fun plan => horizon.whole.game.value
        ((Depth.played (deviation.splice (Depth.follow (continuations index) index) player)).resume
          continuations origin plan) player)
    have steady : ∀ seat : P × H, seat.1 ≠ player → plan seat = index := fun seat apart => by
      have able := Simplex.mem_support_of_mem_support_pi _ drawn seat
      rw [Depth.picked_splice_of_ne _ _ apart, Depth.picked_follow] at able
      exact Simplex.mem_support_pure.mp able
    refine ⟨(Depth.played deviation).resume continuations origin plan, ?_⟩
    rw [
      Extensive.deviationGain,
      Extensive.deviationGain,
      horizon.value_limited_follow placed,
      ← resume_splice deviation player steady
    ]
    exact sub_le_sub_right ((Cut.value_limited continuations _ player horizon.cut placed).trans_le above) _

/-- An equilibrium survives the cut [Brown et al. 2018]: a strategy that is Nash up to `epsilon` in the whole game and
one of the continuations is Nash up to `epsilon` in the depth-limited game, played above the horizon and picked at
it, whatever the other continuations are. -/
theorem
  isNash_limited
    (horizon : Horizon I H)
    (placed  : horizon.cut.Placed origin)
    {epsilon : ℝ}
    (nash    : horizon.whole.IsNash epsilon (continuations index))
  :
    (horizon.limited continuations).IsNash epsilon (Depth.follow (continuations index) index)
  :=
    by
    intro deviations
    choose comparators gains using fun player =>
      horizon.exists_deviationGain_limited_le (continuations := continuations) (index := index) placed
        (deviations player) player
    exact (Finset.sum_le_sum fun player _ => gains player).trans (nash comparators)

/-- Cutting a bounded game at a horizon makes no strategy more exploitable, if it is one of the continuations. -/
theorem
  exploit_limited_le
    (horizon : Horizon I H)
    (placed  : horizon.cut.Placed origin)
    {bound   : ℝ}
    (bounded : horizon.whole.game.Bounded bound)
  :
    (horizon.limited continuations).exploit (Depth.follow (continuations index) index) ≤
    horizon.whole.exploit (continuations index)
  :=
    Extensive.exploit_le_of_isNash
      (horizon.isNash_limited placed (horizon.whole.isNash_exploit bounded (continuations index)))

end Horizon
