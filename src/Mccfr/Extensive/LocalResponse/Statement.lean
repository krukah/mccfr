import Mccfr.Extensive.LocalResponse.Exploit

namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  {D : ℕ}
  [Info I E P]
  [NeZero D]

/-- **Headline.** A local best response never claims more than there is: its gains bound exploitability from below.

[Lisý & Bowling 2017]. At an infoset it takes the edge that wins most against the others' range, each priced as if the
player then goes on with the best of `D` fixed continuations. Summed over a `front` of infosets none of which lies below
another, each as often as the strategy itself plays to it, what it wins is at most what the strategy is exploitable by,
whatever the continuations. -/
theorem
  local_best_response_le_exploit
    {bound         : ℝ}
    {front         : Finset I}
    (extensive     : Extensive I)
    (bounded       : extensive.game.Bounded bound)
    (continuations : Fin D → Strategy I)
    (strategy      : Strategy I)
    (unordered     : extensive.past.Unordered front)
  :
    let reach := fun info => strategy.reach (extensive.past info)
    let wins  := fun info => extensive.localResponse continuations strategy info
    ∑ info ∈ front, reach info * wins info ≤ extensive.exploit strategy
  :=
    extensive.sum_localResponse_le_exploit bounded continuations strategy unordered

end Extensive
