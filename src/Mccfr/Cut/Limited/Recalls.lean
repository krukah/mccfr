import Mccfr.Cut.Limited
import Mccfr.Cut.Recalls
import Mccfr.Depth.Past
namespace Cut

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]

/-- Cutting a game at a horizon whose labels recall keeps perfect recall, whatever the continuations. -/
theorem
  recalls_limited
    (continuations : Fin D → Strategy I)
    {past          : InfosetPast I}
    {known         : P → H → History I}
    {seen          : P → History I}
    (cut           : Cut I H)
    (recalled      : cut.Recalls past known seen)
  :
    (cut.limited continuations).Recalls (Depth.past past known) fun player => (seen player).map Depth.lift
  :=
    by
    induction cut generalizing seen with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact Sum.rec (fun e => previous e (recalled e)) fun _ => trivial
    | move info _ previous =>
      refine ⟨congrArg (List.map Depth.lift) recalled.1, fun a => ?_⟩
      have moved := Function.comp_update (List.map (Depth.lift (H := H) (D := D))) seen (Info.player info)
        (⟨info, Depth.edges.symm a⟩ :: past info)
      rw [
        List.map_cons,
        Depth.lift,
        Equiv.apply_symm_apply
      ] at moved
      exact moved ▸ previous _ (recalled.2 _)
    | stop label rest =>
      exact recalls_choose label _ _ (Finset.nodup_toList _) _ fun player _ =>
        congrArg (List.map Depth.lift) (recalled.1 player)

end Cut
