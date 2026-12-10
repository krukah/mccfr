import Mccfr.Chart.History
import Mccfr.Past
namespace Chart

variable
  {I : Type*}
  {J : Type*}
  {E : Type*}
  {F : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype F]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Info J F P]

/-- The coarse past of each infoset's image is its fine past, read through the chart: every fine infoset the chart
merges into one coarse infoset arrives there by the same coarse choices. -/
def
  Coherent
    (chart  : Chart I J)
    (fine   : Past I)
    (coarse : Past J)
  :
    Prop
  :=
    coarse ∘ chart.map = chart.history ∘ fine

/-- A coherent chart, at one infoset. -/
theorem
  Coherent.apply
    {chart    : Chart I J}
    {fine     : Past I}
    {coarse   : Past J}
    (coherent : chart.Coherent fine coarse)
    (info     : I)
  :
    coarse (chart.map info) = chart.history (fine info)
  :=
    congrFun coherent info

end Chart
