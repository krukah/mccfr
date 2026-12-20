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

| Result | Theorem | Source |
|---|---|---|
| $R_T \le \text{range} \cdot \sqrt{\lvert A\rvert T}$ under regret matching | `Regret.cumulativeRegret_le` | [Hart & Mas-Colell 2000], [Blackwell 1956] |
| Regret-matching self-play in a matrix game is $O(1/\sqrt{T})$-Nash | `Normal.Reward.isNash_selfPlay` | [Freund & Schapire 1999] |
| A deviation's gain is the sum of its counterfactual advantages | `Game.decomposes` | [Zinkevich et al. 2007], Thm 3 |
| CFR is $\frac{1}{T}\sum_I 2B\sqrt{\lvert A(I)\rvert T}$-Nash | `Extensive.isNash_averageStrategy` | [Zinkevich et al. 2007], Thms 2–4 |
| MCCFR meets the bound above in expectation | `Extensive.mean_exploit_le` | [Lanctot et al. 2009] |
| With probability $1-\delta$, MCCFR is $O\big(\sqrt{\log(1/\delta)/T}\big)$-Nash | `Extensive.prob_lt_exploit_le` | [Farina et al. 2020], Props 1–2 |
| Outcome sampling, over its exploration floor | `Extensive.mean_exploit_outcomeSampling_le` | [Lanctot et al. 2009], Thm 5 |
| CFR+ under non-decreasing averaging weights | `Extensive.isNash_averageStrategy_cfrPlus` | [Tammelin et al. 2015], [Brown & Sandholm 2019a] |
| Linear CFR under any non-negative weights | `Extensive.isNash_averageStrategy_cfrLinear` | [Brown & Sandholm 2019a] |
| $n$ players: an $O(1/\sqrt{T})$ coarse correlated equilibrium | `Extensive.isCoarse_empirical` | [Hart & Mas-Colell 2001], [Hart & Mas-Colell 2003] |
| Regret-based pruning changes no regret elsewhere | `Extensive.posPart_regret_cfrPruning` | [Brown & Sandholm 2015], Thm 1 |
| Exact CFR over $\mathbb{Q}$ computes this CFR, on any game | `Compute.casts_cfrVanilla` | [Zinkevich et al. 2007] |

Sources: [docs/references.md](docs/references.md). Statements: [src/Mccfr/Statement.lean](src/Mccfr/Statement.lean).
Explore: [krukah.com/no-regrets](https://krukah.com/no-regrets/). API docs: [krukah.com/mccfr/docs](https://krukah.com/mccfr/docs/).

Assumptions: two players (`HeadsUp`), zero-sum (`Game.Zerosum`), perfect recall (`Game.Recalls`), finite tree,
payoffs bounded by $B$ (`Game.Bounded`).

## Build

```bash
lake exe cache get   # Mathlib's compiled files
lake build --wfail   # library, linters, axiom check
lake exe kuhn        # exact CFR on Kuhn poker vs. the proved bound
lake exe leduc       # Leduc hold'em
lake exe rps         # weighted rock-paper-scissors (`symmetric` for the plain game)
```

## Layout

```mermaid
flowchart LR
  Types["Info · Strategy · Memory · Trace"] --> Game
  Simplex --> Regret --> Normal
  Simplex --> Game --> Extensive
  Regret --> Extensive --> Example
  Extensive --> Cast["Compute · casts_cfrVanilla"]
  Exe["src/Compute · lake exe"] --> Cast
```

File-by-file guide: [docs/review.md](docs/review.md).

## Acknowledgement

I developed the definitions alongside [robopoker](https://github.com/krukah/robopoker), my Rust MCCFR
implementation; neither depends on the other.
