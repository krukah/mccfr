# mccfr

A Lean 4 + Mathlib proof that CFR and Monte Carlo CFR converge to Nash equilibrium.

In a finite two-player zero-sum game with perfect recall and payoffs in $[-B, B]$, after $T$ epochs of MCCFR with
external sampling, the average strategy $\bar\sigma_T$ satisfies

$$
\mathbb{E}\left[\varepsilon(\bar\sigma_T)\right] \le \frac{1}{T} \sum_{p} \sum_{I \in \mathcal{I}_p}
\left( 2B\sqrt{|A(I)|\,T} + 4B\,|A(I)|\sqrt{T} \right) = O\left(\tfrac{1}{\sqrt{T}}\right)
$$

where $\varepsilon$ is exploitability: zero exactly at Nash.

## Theorems

The two main headlines, restated in [src/Mccfr/Statement.lean](src/Mccfr/Statement.lean):

| Result | Theorem | Source |
|---|---|---|
| CFR is $\frac{1}{T}\sum_I 2B\sqrt{\lvert A(I)\rvert T}$-Nash | `Extensive.isNash_averageStrategy` | [Zinkevich et al. 2007], Thms 2–4 |
| MCCFR meets the bound above in expectation | `Extensive.mean_exploit_le` | [Lanctot et al. 2009] |

The other headlines, each restated in the `Statement.lean` of its domain, beside the definitions it names:

| Domain | Result | Theorem | Source |
|---|---|---|---|
| [Regret](src/Mccfr/Regret/Statement.lean) | $R_T \le \text{range} \cdot \sqrt{\lvert A\rvert T}$ under regret matching | `Regret.cumulativeRegret_le` | [Hart & Mas-Colell 2000], [Blackwell 1956] |
| [Normal](src/Mccfr/Normal/Statement.lean) | Regret-matching self-play in a matrix game is $O(1/\sqrt{T})$-Nash | `Normal.Reward.isNash_selfPlay` | [Freund & Schapire 1999] |
| [Game](src/Mccfr/Game/Statement.lean) | A deviation's gain is the sum of its counterfactual advantages | `Game.decomposes` | [Zinkevich et al. 2007], Thm 3 |
| [Trace](src/Mccfr/Extensive/Trace/Statement.lean) | With probability $1-\delta$, MCCFR is $O\big(\sqrt{\log(1/\delta)/T}\big)$-Nash | `Extensive.prob_lt_exploit_le` | [Farina et al. 2020], Props 1–2 |
| [OutcomeSampling](src/Mccfr/Extensive/OutcomeSampling/Statement.lean) | Outcome sampling, over its exploration floor | `Extensive.mean_exploit_outcomeSampling_le` | [Lanctot et al. 2009], Thm 5 |
| [CfrPlus](src/Mccfr/Extensive/CfrPlus/Statement.lean) | CFR+ under non-decreasing averaging weights | `Extensive.isNash_averageStrategy_cfrPlus` | [Tammelin et al. 2015], [Brown & Sandholm 2019a] |
| [CfrLinear](src/Mccfr/Extensive/CfrLinear/Statement.lean) | Linear CFR under any non-negative weights | `Extensive.isNash_averageStrategy_cfrLinear` | [Brown & Sandholm 2019a] |
| [CfrVanilla](src/Mccfr/Extensive/CfrVanilla/Statement.lean) | $n$ players: an $O(1/\sqrt{T})$ coarse correlated equilibrium | `Extensive.isCoarse_empirical` | [Hart & Mas-Colell 2001], [Hart & Mas-Colell 2003] |
| [CfrPruning](src/Mccfr/Extensive/CfrPruning/Statement.lean) | Regret-based pruning changes no regret elsewhere | `Extensive.posPart_regret_cfrPruning` | [Brown & Sandholm 2015], Thm 1 |
| [Horizon](src/Mccfr/Horizon/Statement.lean) | MCCFR solves a depth-limited game, whatever its continuations | `Horizon.mean_exploit_limited_le` | [Brown et al. 2018] |
| | Under sure picks it is worth what the whole game is | `Horizon.value_limited_of_pure` | [Brown et al. 2018] |
| | An equilibrium that is one of the continuations solves it | `Horizon.isNash_limited` | [Brown et al. 2018] |
| [LocalResponse](src/Mccfr/Extensive/LocalResponse/Statement.lean) | A local best response wins at most the exploitability | `Extensive.sum_localResponse_le_exploit` | [Lisý & Bowling 2017] |
| [ImportanceSampling](src/Mccfr/Extensive/ImportanceSampling/Statement.lean) | The other player's edges drawn by any proposal, corrected | `Extensive.mean_exploit_importanceSampling_le` | [Lanctot et al. 2009] |
| | At least half the draws on the line really played | `Extensive.mean_exploit_favor_le` | [Lanctot et al. 2009] |
| [Nesting](src/Mccfr/Nesting/Statement.lean) | MCCFR solves a game whose menus gained off-tree actions | `Nesting.mean_exploit_augmented_le` | [Brown & Sandholm 2017b] |
| | A strategy that never takes one is one of the blueprint's game | `Nesting.exists_original` | [Brown & Sandholm 2017b] |
| | Action translation never makes a blueprint safer | `Nesting.exploit_original_le` | [Brown & Sandholm 2017b] |
| [Subgame](src/Mccfr/Subgame/Statement.lean) | The value splits at a subgame dealt by reach | `Subgame.value_resolve` | [Brown & Sandholm 2017b] |
| | An equilibrium is one in every subgame it enters | `Subgame.isNash_dealt` | [Brown & Sandholm 2017b] |
| | MCCFR solves such a subgame | `Subgame.mean_exploit_dealt_le` | [Brown & Sandholm 2017b] |

Sources: [docs/references.md](docs/references.md).
Explore: [krukah.com/no-regrets](https://krukah.com/no-regrets/). API docs: [krukah.com/mccfr/docs](https://krukah.com/mccfr/docs/).

Assumptions: two players (`HeadsUp`), zero-sum (`Game.Zerosum`), perfect recall (`Game.Recalls`), finite tree,
payoffs bounded by $B$ (`Game.Bounded`).

## Build

```bash
lake exe cache get   # Mathlib's compiled files
lake build --wfail   # library, linters, axiom check
```

## Layout

```mermaid
flowchart LR
  Types["Info · Strategy · Memory · Trace"] --> Game
  Simplex --> Regret --> Normal
  Simplex --> Game --> Extensive
  Regret --> Extensive --> Example
  Extensive --> Solving["Horizon · Nesting · Subgame"] --> Example
```

File-by-file guide: [docs/review.md](docs/review.md).

What runs lives in [krukah/nlhe](https://github.com/krukah/nlhe), which depends on this library: exact CFR over $\mathbb{Q}$ on Kuhn,
Leduc and rock-paper-scissors (`lake exe kuhn`, `leduc`, `rps`), the proof that it computes this CFR on any game
(`casts_cfrVanilla`), and No-Limit Hold'em.

## Acknowledgement

I developed the definitions alongside [robopoker](https://github.com/krukah/robopoker), my Rust MCCFR
implementation; neither depends on the other.
