import Mccfr.Strategy
namespace Strategy

variable
  [Info I E P]

/-- Every player follows its own strategy among `plans`. -/
def
  combine
    (plans : P → Strategy I)
  :
    Strategy I
  :=
    fun info => plans (Info.player info) info

end Strategy
