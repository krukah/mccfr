# Draft: announcement for the Lean Zulip

*A draft for the owner to post, edit or discard. Not posted. Placeholders in ⟨angle brackets⟩ wait on the repository
being public.*

**Suggested channel and topic:** #Project announcements > Monte Carlo CFR converges to Nash

---

**A machine-checked proof that CFR and Monte Carlo CFR converge to Nash equilibrium**

Counterfactual regret minimization is the algorithm behind the poker programs of the last decade. We have
formalized its convergence in Lean 4 with Mathlib ⟨link⟩:

> In a finite two-player zero-sum game with perfect recall and payoffs bounded by `B`, after `T` epochs of MCCFR
> with external sampling, the expected exploitability of the average strategy is at most
> `Σ_players Σ_infosets (2B√(|A|T) + 4B|A|√T) / T`, which is `O(1/√T)`.

**What is proved.** Twelve theorems, with no `sorry` and no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`; the build fails if that ever changes.

- Regret matching and Blackwell's bound: `Regret.cumRegret_le`.
- Regret-matching self-play in a matrix game: `Normal.Reward.isNash_solve`.
- The regret decomposition of Zinkevich et al., as an equality: `Game.decomposes`.
- Vanilla CFR: `Extensive.isNash_average`.
- MCCFR with external sampling, in expectation: `Extensive.mean_exploit_le`; with probability `1 − risk`, by
  Azuma–Hoeffding: `Extensive.prob_lt_exploit_le`; with outcome sampling: `Extensive.mean_exploit_outcome_le`.
- CFR+ under non-decreasing weights and Linear CFR: `Extensive.isNash_average_plus`,
  `Extensive.isNash_average_linear`.
- Any number of players, no zero-sum hypothesis, a coarse correlated equilibrium:
  `Extensive.isCoarse_empirical`.
- Regret-based pruning, for one edge: `Extensive.posPart_regret_prune`.
- An executable: exact CFR over the rationals, which `Compute.casts_solve` proves is the library's CFR on any
  game; `lake exe kuhn` runs it on Kuhn poker.

**What to read.** `src/Mccfr/Statement.lean`: every theorem above with its full type, each proved by the theorem
itself, so the page cannot drift from the library. The definitions those types name sit one per file, and the
[atlas](https://krukah.com/mccfr/) lists each theorem's definitions and opens their source. The definitions are also tested on concrete games: Kuhn poker has perfect recall and is worth
`−1/18` at an exact equilibrium (`Example.Kuhn.value_nash`, `Example.Kuhn.isNash_nash`), and rock-paper-scissors'
only equilibrium is uniform (`Example.RockPaperScissors.isNash_iff`).

**The axiom output**, checked under `#guard_msgs` for each of the twelve:

```
'Extensive.mean_exploit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**How it relates to existing work.** Regret matching, its self-play corollary, minimax and counterfactual
decomposition lemmas already exist in Lean, notably in
[elazarg/GameTheory](https://github.com/elazarg/GameTheory) and
[verified-regret-matching-lean](https://github.com/Arthur742Ramos/verified-regret-matching-lean); Tau Ceti's
roadmap lists CFR as a target. As far as our search of Zulip, the AFP, Mathlib's PRs and GitHub reached (the
record is in `docs/prior-work.md`), this is the first machine-checked convergence proof for Monte Carlo CFR in any
proof assistant, and the first for CFR on every finite two-player zero-sum game with perfect recall, with an
explicit rate. We would be glad to be corrected.

**It plugs into GameTheory.** A separate package, `bridge/`, compiles each of our games to a GameTheory
extensive-form game, proves that value, exact Nash, exploitability and counterfactual regret agree there
(`Bridge.eu_compile`, `Bridge.isNash_compile_iff`, `Bridge.exploit_compile`,
`Bridge.counterfactualRegret_compile`, `Bridge.decomposes_compile`), and restates the convergence theorems over
GameTheory's objects (`Bridge.isNash_cfr`, `Bridge.mean_exploit_mccfr`). The bridge also found two places where
the libraries' definitions differ, each with a counterexample: the ε of ε-Nash (we bound the players' gains
summed, GameTheory each player's), and perfect recall on chance edges of probability zero.

**Design.** Games are finite trees with one fold equation per shape; every theorem about the tree is one lemma
per shape, combined by `Game.player_induction`. Probability is Mathlib's `Convexity.StdSimplex` used as a
finite-support monad; Hoeffding's lemma and the Chernoff tail are Mathlib's, read on a lottery's law as a `PMF`. The library has its own style, enforced by linters rather
than review; code meant for Mathlib is rewritten in Mathlib's style.

**For Mathlib.** Five small PRs are prepared: three of `StdSimplex` lemmas (supports, linearity and bounds of
`iConvexComb`), von Neumann's minimax for matrix games from Sion's theorem, and regret matching with Blackwell's
bound. The minimax one overlaps the open PR #39393, and the last needs a discussion of where online learning
should live; we would rather coordinate than duplicate.

**What we would like.** Someone who knows CFR to read `Statement.lean` and the definitions it names, and tell us whether they say
what they should.

---

Before posting: make the repository public and fill the links; decide the license; check Mathlib's policy on
AI-assisted contributions and say how this was written; consider writing to GameTheory's author first.
