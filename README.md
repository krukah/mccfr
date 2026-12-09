# mccfr

A machine-checked proof, in Lean 4 with Mathlib, that counterfactual regret minimization (CFR) and Monte Carlo CFR
converge to Nash equilibrium.

> In a finite two-player zero-sum game with perfect recall and payoffs bounded by `B`, after `T` epochs of MCCFR
> with external sampling, the expected exploitability of the average strategy is at most
> `Σ_players Σ_infosets (2B√(|A|T) + 4B|A|√T) / T`, which is `O(1/√T)`.

Here `|A|` is the number of actions at the infoset, and the exploitability of a strategy profile is the most the
two players can gain in total by each deviating to a best response; it is zero exactly at a Nash equilibrium.

## The theorems

| Result | Theorem | Source |
|---|---|---|
| Regret matching keeps cumulative regret below `range · √(\|A\| T)` | `Regret.cumRegret_le` | [Hart & Mas-Colell 2000], [Blackwell 1956] |
| Regret-matching self-play in a matrix game is Nash up to `O(1/√T)` | `Normal.Reward.isNash_solve` | [Freund & Schapire 1999] |
| A deviation's gain is the sum of its counterfactual advantages, infoset by infoset | `Game.decomposes` | [Zinkevich et al. 2007], Theorem 3 |
| Vanilla CFR's average strategy is Nash up to `Σ 2B√(\|A\|T) / T` | `Extensive.isNash_average` | [Zinkevich et al. 2007], Theorems 2–4 |
| MCCFR's average strategy has expected exploitability at most the bound above | `Extensive.mean_exploit_le` | [Lanctot et al. 2009] |
| With probability `1 − risk`, MCCFR's exploitability is `O(√(log(1/risk)/T))` | `Extensive.prob_lt_exploit_le` | [Farina et al. 2020], Propositions 1–2 |
| MCCFR with outcome sampling, at external sampling's bound over the exploration floor | `Extensive.mean_exploit_outcome_le` | [Lanctot et al. 2009], Theorem 5 |
| `lake exe kuhn` and `lake exe leduc` run the library's CFR, exactly, over the rationals, on Kuhn poker and Leduc hold'em | `Compute.Kuhn.cast_solve`, `Compute.Leduc.cast_solve` | [Zinkevich et al. 2007], [Kuhn 1950], [Southey et al. 2005] |
| CFR+ under non-decreasing weights on the average, the linear average among them | `Extensive.isNash_average_plus` | [Tammelin et al. 2015], [Brown & Sandholm 2019a] |
| Linear CFR under any non-negative weights | `Extensive.isNash_average_linear` | [Brown & Sandholm 2019a] |
| Among any number of players, CFR's play is a coarse correlated equilibrium up to `O(1/√T)` | `Extensive.isCoarse_empirical` | [Hart & Mas-Colell 2001], [Hart & Mas-Colell 2003] |
| Below an edge regret matching will not take, what is played changes no regret elsewhere | `Extensive.posPart_regret_prune` | [Brown & Sandholm 2015], Theorem 1 |

The keys are entries of [docs/references.md](docs/references.md), each checked against its source.

**To audit the statements,** read [src/Mccfr/Statement.lean](src/Mccfr/Statement.lean): each theorem above restated
with its full type and proved by itself, then the definitions those types name, one per file. The
[atlas](https://krukah.com/mccfr/) lists each theorem's definitions and opens their source. A proof assistant
checks proofs; only a reader can check that the definitions say what they should.

**Assumptions, stated plainly.** For the Nash results: two players (`HeadsUp P`); zero-sum (`Game.Zerosum`); perfect recall
(`Game.Recalls`, carried by `Extensive`); a finite tree with finitely many infosets and actions; rewards within
`B` of zero (`Game.Bounded`); external sampling. The first MCCFR bound holds in expectation over the
sampling; `Extensive.prob_lt_exploit_le` is its high-probability form.

## The bridge to GameTheory

[bridge/](bridge) is a separate package that depends on this library and on
[elazarg/GameTheory](https://github.com/elazarg/GameTheory), pinned to one commit. It compiles every game here to a
GameTheory extensive-form game, proves that value, exact Nash, exploitability and counterfactual regret agree
there, and restates CFR's and MCCFR's convergence over GameTheory's objects (`Bridge.isNash_cfr`,
`Bridge.mean_exploit_mccfr`). [bridge/FINDINGS.md](bridge/FINDINGS.md) records where the two libraries'
definitions differ: the ε in ε-Nash, and perfect recall on chance edges of probability zero.

## Build

```bash
lake exe cache get   # Mathlib's compiled files
lake build --wfail   # the library, the style linters, the axiom check
lake exe kuhn        # exact CFR on Kuhn poker, checked against the proved bound
lake exe leduc       # the same on Leduc hold'em, one raise a round (about seven seconds)
lake exe rps         # the same on weighted rock-paper-scissors (`symmetric` for the plain game)
scripts/roadmap.sh   # the roadmap's checks for every finished phase
```

Lean and Mathlib are pinned to the same stable release in `lean-toolchain` and `lakefile.toml`.

## What is guaranteed

No `sorry`, and no axioms beyond Lean's three standard ones: `propext`, `Classical.choice` and `Quot.sound`.
[src/Check/Axioms.lean](src/Check/Axioms.lean) runs `#print axioms` on each theorem above under `#guard_msgs`, so
the build fails if a proof ever depends on anything else. The style linters in [src/Style/](src/Style) run on every
file and their warnings fail the build too; [src/Check/Lint.lean](src/Check/Lint.lean) tests the linters themselves.

## Where things are

[docs/review.md](docs/review.md) is the reading guide: every file in dependency order, one line each, with a map.
In brief:

| Folder | Holds |
|---|---|
| [src/Mccfr/Simplex/](src/Mccfr/Simplex) | Mathlib's standard simplex as a policy and as a finite probability monad: `mean`, `bind`, `support` |
| [src/Mccfr/Regret/](src/Mccfr/Regret) | Regret matching and Blackwell's bound |
| [src/Mccfr/Game/](src/Mccfr/Game) | The game tree: value, perfect recall, counterfactual values, the regret decomposition, external and outcome sampling as one walk |
| [src/Mccfr/Extensive/](src/Mccfr/Extensive) | CFR and MCCFR on a game with perfect recall, and their convergence to Nash |
| [src/Mccfr/Normal/](src/Mccfr/Normal) | Matrix games as two-level trees |
| [src/Style/](src/Style), [src/Check/](src/Check) | The linters, and the checks that pin the axioms |

[docs/roadmap.md](docs/roadmap.md) says where the project is going; [CONTRIBUTING.md](CONTRIBUTING.md) says how to
add to it.

## Acknowledgement

The definitions were developed alongside [robopoker](https://github.com/krukah/robopoker), a Rust MCCFR
implementation by the same author; the two are independent and neither depends on the other.
