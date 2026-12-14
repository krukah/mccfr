# Roadmap: from private proof to public canon

**Goal.** A machine-checked proof that Monte Carlo CFR converges to Nash equilibrium, owned by the public: the
general mathematics merged into Mathlib, and the game-specific library released as a standalone package that anyone
can build on, cite and extend.

**Where we are.** Twelve headlines proved with no `sorry` and no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`, pinned by `#guard_msgs` in `src/Check/Axioms.lean` and restated in
`src/Mccfr/Statement.lean`. About 14.9k lines in 176 files, plus a 4.5k-line bridge to GameTheory in `bridge/`,
built on Lean and Mathlib `v4.36.0` with `lake build --wfail` in CI, enforced by our own style linters. Games are
generic over a finite type of players `P`; the Nash results take `HeadsUp P` (exactly two players) and `Zerosum`
as hypotheses. The repository is private and has no license. Phases 1 to 5 and 7 are done, and Phase 6's branches
are prepared; what remains is in [Deferred to the owner](#deferred-to-the-owner).

The first five headlines are the milestones below; the other seven are Phase 7's.

| Milestone | Headline | Destination |
|---|---|---|
| Regret matching (Blackwell) | `Regret.cumRegret_le` | Mathlib |
| Folk theorem + self-play, matrix games | `Normal.Reward.isNash_solve` | Mathlib |
| Regret decomposition | `Game.decomposes` | this library |
| Vanilla CFR → Nash | `Extensive.isNash_average` | this library |
| MCCFR → Nash | `Extensive.mean_exploit_le` | this library |

The phases run in order; each ends in something shippable.

**How a phase is done.** Each phase ends with a **Done when** list of checks a machine can run. They are collected
in `scripts/check.sh`, one section per phase (`scripts/check.sh 3` runs one, `all` runs every one), and CI
runs the sections of finished phases, listed in its `FINISHED`, so they stay done. Items that need the owner (legal, publishing, pushing, outreach, decisions)
are not in any phase; they wait in [Deferred to the owner](#deferred-to-the-owner), and no phase's checks depend
on them.

## Prior work (searched 2026-12-05; Zulip, AFP, Mathlib PRs and GitHub the same day)

The full record, with every URL opened and what each search could not reach, is [prior-work.md](prior-work.md).

| Work | Covers | Overlap |
|---|---|---|
| [elazarg/GameTheory](https://github.com/elazarg/GameTheory) (Lean 4, Apache-2.0, active) | Regret matching with a finite-time approachability bound; von Neumann minimax; EFGs, perfect recall, Kuhn's theorem; counterfactual reach and regret, local regret matching at one information site, aggregation to root deviations under a decomposition premise (`Analysis/Protocol/Counterfactual*.lean`, decisions D44–D53, D65); no-regret ⇒ ε-Nash in matrix games | The closest prior work: milestones 1–3 have Lean precedent. Its CFR→Nash is end-to-end only on a matrix game encoded as a protocol; its own header says "not global CFR exploitability". No sampling, no MCCFR |
| [Arthur742Ramos/verified-regret-matching-lean](https://github.com/Arthur742Ramos/verified-regret-matching-lean) (Lean 4, 2026-09) | Regret matching and RM+ `≤ √(nT)`; self-play in a matrix game is ε-Nash with `ε = (√(nT) + √(mT))/T`; executable over `ℚ` | Milestones 1–2, and RM+. States it does not cover extensive-form CFR or sampling |
| Tau Ceti roadmap `RegretMinimizationAndEquilibria` (Lean Zulip, Tau Ceti > Progress logs, 2026-12-05) | Hedge, regret matching `Δ√(nT)`, Kuhn's theorem in sequence form proved; CFR and Kuhn poker are targets | "Counterfactual values and CFR have not begun"; sampled actions are out of its scope |
| [JD-Jones-ASES/kuhn-poker-lean](https://github.com/JD-Jones-ASES/kuhn-poker-lean) (Lean 4, 2026-10) | Kuhn poker's value `−1/18` and all optimal strategies | Our Phase 3 example; no regret or CFR |
| Lean Zulip archive and live web-public channels | Threads on game-theory libraries, Sion, expert advice, an abandoned 2019 CFR attempt in Lean 3 (definitions only) | None beyond the rows above; "no-regret" has no hits |
| Isabelle AFP, topic "Games and economics" (23 entries) | Nash existence in strategic form, utility theory, determinacy, social choice | None found for regret, matrix-game minimax, extensive form with information sets, or CFR |
| Mathlib `Topology/Sion.lean` (PR #31560); open PR #39393 | Sion's minimax; the open PR specializes it to matrix games (`Mathlib/GameTheory/MatrixGame.lean`, merge conflicts) | Tier B target; coordinate with #39393 rather than duplicate it |
| Merten, Bagnall & Stewart, ESOP 2018 (Coq) | Verified multiplicative weights, no-regret → CCE | Normal-form no-regret, not CFR |
| Lyu & Li, arXiv:2607.05987 (Lean) | Nash existence via Scarf and Brouwer | None |
| Li et al., arXiv:2610.14790 (Lean) | "Counterfactual regret" for reflective LLM agents, a different concept | None |

**Claim we can defend:** the first machine-checked proof that Monte Carlo CFR converges, in any proof assistant;
and, as far as this search reached, the first complete proof that CFR converges to Nash for *every* finite
two-player zero-sum game with perfect recall, with an explicit `O(1/√T)` rate. Regret matching, its self-play
corollary, minimax and counterfactual decomposition lemmas are not new in Lean. Before the claim is made in
public, GameTheory's CFR modules deserve a direct read by its author or ours (the bridge of Phase 4 is that
read); five GitHub code-search hits were left uninspected by a rate limit and are listed in the record.

---

## Phase 1 — Stand on its own: decouple from Rust

The Rust implementation is [robopoker](https://github.com/krukah/robopoker) (MIT), written by the same author.
It stays an acknowledged companion, not a specification: the Lean library must read as mathematics to someone
who has never seen Rust.

- [x] Replace each ``Rust: `Name` `` docstring suffix with a literature reference where one exists
      (see Phase 3), and delete it where none does. The five headlines cite `docs/references.md`; the 28 suffixes
      are gone.
- [x] Rewrite the Rust-parity rules in `AGENTS.md` (naming from `fn cum_regret`, traits dropping `Cfr`): names
      come from the mathematics and Mathlib's vocabulary instead.
- [x] Rename anything whose only justification was Rust parity, where a mathematical name reads better:
      `cfactual` is `counterfactual` (`Game.counterfactual`, `Game/Counterfactual/`). Reviewed and kept, as the
      literature's own words: `current`, `average`, `cumRegret`, `reach`, `solve`, `train`, `Memory`.
- [x] README acknowledgement, one paragraph: *"The definitions were developed alongside
      [robopoker](https://github.com/krukah/robopoker), a Rust MCCFR implementation by the same author; the two are
      independent and neither depends on the other."*

**Done when**
- `grep -rn 'Rust' src AGENTS.md CLAUDE.md` is empty; `README.md` mentions Rust only in the acknowledgement.
- `grep -rniE 'n[o]ether' --exclude-dir=.lake --exclude-dir=.git .` is empty (the bracket keeps this line from
  matching itself).
- Every headline's docstring carries a citation key `[Author Year]` that appears in `docs/references.md`.
- `lake build` passes (the renames broke nothing).

## Phase 2 — Ready to publish

Everything a public release needs except the act of publishing, which is deferred.

- [x] **README:** the main result in plain math, then build instructions, the axiom guarantee, the file map from
      `docs/review.md`, the bibliography and the acknowledgement.
      > In a finite two-player zero-sum game with perfect recall and payoffs bounded by `B`, after `T` epochs of
      > MCCFR with external sampling, the expected exploitability of the average strategy is at most
      > `Σ_players Σ_infosets (2B√(|A|T) + 4B|A|√T) / T`, which is `O(1/√T)`.
- [x] **CI gates**, all failing the build, each a section of `scripts/check.sh` that CI calls:
  - [x] `lake build --wfail` (the style linters warn, so this fails on any style break).
  - [x] Axioms pinned: `src/Check/Axioms.lean` runs `#print axioms` on each headline under `#guard_msgs`.
  - [x] No `sorry` outside an exercise: `Style/Allowed.lean` admits it only under a `-- Exercise:` hint.
  - [x] The atlas lives in krukah.com's repository, which builds it from this one and serves it at krukah.com/mccfr.
        No API docs: this repo's Pages would take over that path.
- [x] **Toolchain:** Lean and Mathlib `v4.36.0`, the stable release; the scheduled Mathlib-update workflow runs
      daily.
- [x] `CONTRIBUTING.md`: the house style in human terms, with the point that the linters, not reviewers, enforce it.

**Done when**
- `lake build --wfail` passes, which includes `src/Check/Axioms.lean` and the linters' own tests in
  `src/Check/Lint.lean`.
- The headlines pinned in `src/Check/Axioms.lean` equal the table above plus Phase 7's finished items.
- `lean-toolchain` does not contain `-rc`, and its Lean version equals the Mathlib tag in `lakefile.toml`.
- `README.md` names every headline, and every relative link in `README.md`, `CONTRIBUTING.md` and `docs/` resolves.
- `.github/workflows/lean_action_ci.yml` runs `scripts/check.sh` for every finished phase.

## Phase 3 — Earn trust

A reader trusts a formal proof by auditing its *definitions*, not its proofs. Make that audit short.

- [x] **`Statement.lean`** (`src/Mccfr/Statement.lean`): every headline theorem, restated with its full type and
      proved by the headline itself. This is what a reviewer reads, beside the definitions it names.
- [x] **Non-vacuity**, so a mis-stated definition cannot hide; each is pinned in `src/Check/Examples.lean`:
  - [x] `Bounded` is satisfiable, and `Recalls` holds for a real game: `Example.Kuhn.bounded`,
        `Example.Kuhn.recalls`.
  - [x] A non-equilibrium strategy has positive exploitability: `Example.Kuhn.exploit_pos`, for uniform play.
  - [x] Nash in the extensive form agrees with Nash in the induced normal form on a small game:
        `Normal.Reward.isNash_extensive_iff`, for every matrix game's two-level tree.
- [x] **Concrete games:** rock-paper-scissors as a matrix game, its unique Nash uniform
      (`Example.RockPaperScissors.isNash_iff`); Kuhn poker as an extensive game, with its known equilibrium value
      `-1/18` checked (`Example.Kuhn.value_nash`, at the exact equilibrium `Example.Kuhn.isNash_nash`), after
      [Hoehn et al. 2005].
- [x] **Assumptions stated plainly** (README, and the docstrings of `Statement.lean`): two players (`HeadsUp P`), zero-sum (`Zerosum`), perfect recall (`Recalls`),
      finite, external sampling; the bound holds in expectation, not with high probability.
- [x] **References:** `docs/references.md`, each entry checked against the paper itself, and each headline's
      docstring citing the theorem it formalizes. Where only a metadata record could be opened ([Kuhn 1950],
      [Kuhn 1953], [Hannan 1957], [von Neumann 1928], the three *Science* papers) the entry says so and no theorem
      is cited from it.

**Done when**
- `Statement.lean` builds, and restates each headline as `theorem … := <headline>` with the identical type, so
  the statement a reviewer reads cannot drift from the one proved.
- `Statement.lean` imports only the headline files and Mathlib.
- These theorems exist and pass the axiom check: Kuhn poker's equilibrium value is `-1/18`; Kuhn poker satisfies
  `Recalls` and `Bounded 2`; rock-paper-scissors' unique Nash is uniform; some explicit strategy has exploitability
  `> 0`; on one small game, extensive-form and normal-form Nash coincide.
- Every entry in `docs/references.md` has a DOI, arXiv id or stable URL and a `checked:` line naming the theorem
  or page read; no entry is still marked as compiled from memory.

### Citation paths

What each milestone rests on. Every entry is in `docs/references.md` with what was read in the source; where the
source's statement differs from ours, the entry says how.

```
Regret.cumRegret_le           [Hart & Mas-Colell 2000], procedure (4.2), Theorem B (proof omitted there)
                                └─ [Hart & Mas-Colell 2001], Theorem 3.3                  the proved version
                                └─ [Blackwell 1956], Theorem 1                            approachability
                                └─ [Cesa-Bianchi & Lugosi 2006], §7.7–7.8 (contents only) potential argument
Normal.Reward.isNash_solve    [Freund & Schapire 1999], §6.1 with Corollaries 4 and 5     no-regret ⇒ Nash
                                └─ [Hannan 1957]; [von Neumann 1928]                      (metadata only)
Game.decomposes               [Zinkevich et al. 2007], Theorem 3                          regret decomposition
                                └─ [Kuhn 1953]                                            perfect recall (name only)
Extensive.isNash_average      [Zinkevich et al. 2007], Theorems 2–4
Extensive.mean_exploit_le     [Lanctot et al. 2009], Lemma 1 and Theorem 4                external sampling
                                └─ [Lanctot 2013], §4.5                                   full proofs
                                └─ [Gibson et al. 2012], Theorem 2                        sampling variance
```

[Lanctot et al. 2009] state Theorem 4 with probability `1 − p`; ours is the bound in expectation.

Robopoker's abstraction, translation, subgame-solving and deep-learning references stay out; Pluribus, Libratus
and *Heads-up limit hold'em poker is solved* may appear as motivation.

## Phase 4 — Bridge to GameTheory

[elazarg/GameTheory](https://github.com/elazarg/GameTheory) formalizes games over a general `Protocol` (histories,
`PMF` laws, continuation runners, integrability certificates); we formalize them over finite trees (`StdSimplex`,
one equation per fold shape, `Game.player_induction`). Neither should depend on the other: their generality is
what leaves general CFR open (unequal-depth infosets, schedule synthesis, D48–D53), and our tree induction is what
closes it. Instead, connect them: two foundations, one shared meaning.

- [x] **Package.** `bridge/`, a separate Lake package requiring this library by path and GameTheory pinned to
      commit `8aab006e`, so neither core takes on the other's dependency tree. `cd bridge && lake build --wfail`.
- [x] **Compile.** `Bridge.compile : Game I → GameTheory.Languages.EFG.Game P`: a state is the path from the root;
      leaf, roll and move map onto terminal, chance and decision states; a mover sees its infoset. Recall:
      `Bridge.decisionRecall_compile` (ours gives their `DecisionRecall`) and `Bridge.remembers` (theirs gives
      ours on the pruned tree; finding 2).
- [x] **Agree.** On the compiled game:
  - [x] value of a profile and their expected utility: `Bridge.eu_compile`;
  - [x] our `IsNash` and theirs: `Bridge.isNash_compile_iff` at `ε = 0`, and two implications at `ε > 0`
        (finding 1); our exploitability and the supremum of summed unilateral gains in their terms:
        `Bridge.exploit_compile` (GameTheory has no extensive-form saddle gap; finding 3);
  - [x] counterfactual regret and their `counterfactualRegret`: `Bridge.counterfactualRegret_compile`, for a
        replacement at one infoset; `Game.decomposes` and their D48 decomposition: `Bridge.decomposes_compile`,
        without their assumption that an infoset's histories share one depth.
- [x] **Transfer.** `Bridge.isNash_cfr` and `Bridge.mean_exploit_mccfr`: general CFR and MCCFR convergence over
      GameTheory's objects, concluding their `IsεNash` at our `ε`, under their `DecisionRecall`.
- [x] **Audit.** Cited in `Statement.lean`, at Headline 4. Kuhn poker compiles and the Nash predicates agree on it:
      `Bridge.Kuhn.isNash_iff`.

**Findings** (`bridge/FINDINGS.md`, each with a counterexample worked by hand; neither library was changed):

1. **ε-Nash.** Ours bounds the players' gains summed; their `IsεNash` bounds each player's. Two players each paid
   `1` for playing `b`, both playing `a`: theirs is 1-Nash, ours only 2-Nash. They coincide at `ε = 0`; ours at
   `ε` implies theirs at `ε` (`Bridge.isεNash_of_isNash`); theirs at `ε` implies ours at `|P| ε`
   (`Bridge.isNash_of_isεNash`), and the factor cannot be dropped.
2. **Perfect recall.** Our `Recalls` constrains every chance edge, theirs only histories of positive probability.
   A roll with odds `(1, 0)` whose zero-odds child visits one infoset twice recalls for them and not for us. Ours
   implies theirs; theirs implies ours for `Bridge.prune game`, which changes no value (`Bridge.value_prune`). So
   the transferred theorems cover games our own headlines do not.
3. **No extensive-form saddle gap** in GameTheory; `exploit_compile` states the supremum in their expected
   utilities. Their runs are fuelled, so every agreement theorem carries `depth game ≤ horizon`. The own-reach
   factor in `decomposes_compile` is our reach; its equality with their `playerReachProbability` is not proved.

Expect a few hundred lines: their `Protocol` carries more machinery than a tree. It lands before the announcement,
so the announcement can say this plugs into the existing Lean game-theory library.

**Done when**
- The bridge builds with GameTheory pinned to one commit in its `lake-manifest.json`, with no warnings.
- The agreement theorems (value, Nash, exploitability, counterfactual regret, decomposition) and the two transferred
  convergence theorems exist, contain no `sorry`, and pass the axiom check.
- The transferred theorems' statements mention only GameTheory's types and our `Game`, so a GameTheory user can
  apply them without reading our definitions.
- Kuhn poker from Phase 3 compiles to a GameTheory game, and both libraries' Nash predicates agree on it.

## Phase 5 — Announce and get reviewed

The announcement itself is deferred; the groundwork is not.

- [x] Finish the prior-work search: the Lean Zulip archive and the Isabelle AFP, recorded in
      [prior-work.md](prior-work.md). It narrowed the claim: see Prior work above.
- [x] Draft the Zulip post: [announce.md](announce.md), with `Statement.lean`, the axiom output, the prior-work
      table and the bridge. The CI link waits on the repository being public.
- [x] Draft the write-up: [paper.md](paper.md), a short paper for CPP or ITP, or an arXiv note. The pitch is that
      a decade of superhuman poker systems rests on a theorem that is now machine-checked.

**Done when**
- The prior-work table carries a new search date and rows (or an explicit "none found") for the Zulip archive and
  the AFP.
- `docs/announce.md` and the write-up draft exist; every Lean name they mention resolves (`#check` in a script).

## Phase 6 — Upstream to Mathlib

Mathlib takes general mathematics, not algorithms over game trees. Upstream in tiers, smallest and most general
first; each tier is a series of PRs of a few hundred lines. Preparing each PR is here; submitting is deferred.

| Tier | Content | Likely home | Notes |
|---|---|---|---|
| A | `StdSimplex` lemmas: `mean`, support of `bind`/`join`, `mean_mono`, `mean` as a linear map, square bounds | `Mathlib/Geometry/Convex/ConvexSpace/`, `Mathlib/Analysis/Convex/StdSimplex.lean` | Smallest, least controversial; builds reviewer trust |
| B | von Neumann minimax for matrix games | beside `Mathlib/Topology/Sion.lean` | Sion's file lists "spell out the particular case of von Neumann theorem" as open work. Specialize Sion first; the regret route then adds a *quantitative* minimax |
| C | Regret matching and Blackwell's bound; no-regret self-play ⇒ approximate Nash | new folder, agreed on Zulip first | First online-learning content in Mathlib; needs a design discussion |
| D | Extensive games, CFR, MCCFR | stays here, reaching GameTheory through the Phase 4 bridge | Too specialized for Mathlib |

Tiers B and C overlap elazarg/GameTheory: their approachability lemma (`Math/Approachability.lean`) against our
potential bound, their minimax by existence against ours by regret, with a rate. Those PRs should be written with
GameTheory's author, so Mathlib gets one version and both libraries delete their copies.

**Translation cost.** Our house style deliberately departs from Mathlib's (vertical layout, no `gcongr`, no `↦`,
no `lemma`, the allowlist). Upstream PRs must be rewritten in Mathlib style, with Mathlib's copyright header,
`module` and `public import`, module docstrings and naming. House style stays here; it is not a fight worth having
upstream.

- [x] Tier A: one prepared branch per lemma family, each a patch on `v4.36.0` under `upstream/` with its `PR.md`
      and `VERIFIED.md`: `A-support` (exact supports of `map`, `join`, `iConvexComb`), `A-mean` (`iConvexComb` is
      linear in a module), `A-bounds` (monotonicity, absolute value and square bounds). Mathlib already has the
      mean as `iConvexComb`, so `mean_pure`, `mean_map`, `mean_bind` and `mean_const` do not go upstream; the
      lemmas are generalised from `ℝ` to Mathlib's ordered semiring.
- [x] Tier B: `upstream/B-minimax`, von Neumann's minimax for matrix games from `Sion.exists_isSaddlePointOn`,
      over `Convexity.StdSimplex` (the set `stdSimplex` is deprecated at this tag). It overlaps the open Mathlib
      PR #39393; its `PR.md` says so.
- [x] Tier C: `upstream/C-regret-matching`, regret matching, Blackwell's bound and matrix self-play proved
      directly on the matrix, held until the design thread settles where it lives.
- [ ] As each tier merges, delete our copy and use Mathlib's. Waits on submission, which is deferred.

**Done when**
- Each prepared branch, in a Mathlib checkout at the pinned tag, passes `lake build`, `lake exe lint-style` and
  `#lint` on its files with no new warnings.
- Each branch's PR description exists beside it, with no reference to this repository's house style.
- After a tier merges: `grep` for our old names in `src` is empty and `lake build` passes on Mathlib's versions.

## Phase 7 — Drive toward perfection

Each item is a theorem, ranked by difficulty.

| Item | Headline | Source | Gap it closes |
|---|---|---|---|
| High-probability MCCFR bound | `Extensive.prob_lt_exploit_le` | [Lanctot et al. 2009], Theorem 4; [Farina et al. 2020], Proposition 1 (Azuma–Hoeffding) | The bound holds only in expectation |
| Outcome sampling | `Extensive.mean_exploit_outcome_le` | [Lanctot et al. 2009], Theorem 5 | Only external sampling is covered |
| CFR+ (floored regrets) | `Extensive.isNash_average_plus` | [Tammelin et al. 2015], Theorems 1 and 3 ([Tammelin 2014] has no theorem) | The variant that solved limit hold'em |
| Linear and discounted CFR | `Extensive.isNash_average_linear` | [Brown & Sandholm 2019a], Theorems 1 and 2 | The variant Pluribus used |
| Regret-based pruning | `Extensive.posPart_regret_prune` | [Brown & Sandholm 2015], Theorem 1; [Brown & Sandholm 2017] | Pruned regrets still converge |
| n-player: coarse correlated equilibrium | `Extensive.isCoarse_empirical` | [Hart & Mas-Colell 2001], Theorem 3.3; [Hart & Mas-Colell 2003], Corollary 3.2 ([Hart & Mas-Colell 2000] has no such statement) | Games already range over any finite `P`; the theorems still assume `HeadsUp P` and `Zerosum` |
| Computable instance over `ℚ`, run on Kuhn poker | `Compute.casts_solve` | [Zinkevich et al. 2007] | Evaluates the definitions, not just proves them |

An item is finished when its Headline cell names its theorem; `scripts/check.sh` reads this table.

What each finished item proves, against its source:

- **High-probability bound.** `prob_lt_exploit_le` is the Azuma–Hoeffding form: with probability at least
  `1 - risk`, exploitability is at most the confidence bound, `O(√(log(1/risk)/T))`. The tail is Mathlib's
  Azuma–Hoeffding (`ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF`): the run is read as a sequence
  (`Extensive.path`) whose `Simplex` law becomes a `PMF` on its finitely many draws (`Simplex.law`), filtered by the
  epochs drawn so far, and each epoch's move of the noise is a bounded martingale difference. Mathlib has Hoeffding's
  lemma only unconditionally; its conditional form is `ProbabilityTheory.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`. The bound is uniform over comparators, so its log term is `log(2 |choices| / risk)` where
  [Farina et al. 2020] have `log(1/p)` for one comparator. `prob_le_exploit_le` is the polynomial tail by Markov,
  the shape of [Lanctot et al. 2009], Theorem 4, with `1/p` where they have `1 + √2/√p`.
- **Outcome sampling.** `Game.outcome` draws one edge at every node; `Game.outcome_unbiased` is its unbiasedness
  (Lemma 1), `mean_exploit_outcome_le` the bound in expectation with the `1/floor` factor, and
  `prob_lt_exploit_outcome_le` its Azuma tail. `floor` bounds the exploration's reach of each of a player's own
  histories, where the paper's `δ` bounds `q(z)` over terminal histories; chance and opponents are sampled
  on-policy. The MCCFR argument is now stated once for any `Sampler` that estimates the flow
  (`Extensive.Samples`); `mean_exploit_le` keeps its statement.
- **Computable instance.** `lake exe kuhn` runs exact vanilla CFR over `ℚ` on Kuhn poker, with no Mathlib in the
  program, and exits 0 when the average strategy's exploitability is within the proved bound.
  `Compute.casts_solve` proves the rational iterate, cast to `ℝ`, is `Extensive.solve` for any lawful rational
  tree (`Compute.Kuhn.cast_solve`: `Example.Kuhn.extensive.solve`), and `Example.Kuhn.isNash_average` that the bound checked,
  `48 √(2T)/T`, is `Extensive.isNash_average`'s for Kuhn. **The check is not a tight test:** exact arithmetic
  doubles the digits of the regrets every few epochs, so the run stops at `T = 32` (exploitability `0.101`, value
  `-0.0467` against `-1/18`), where the bound is `12`; the bound drops below the trivial ceiling `4` only at
  `T ≥ 288`. Not proved: that the program's exploitability, a maximum over each player's 64 pure strategies, is
  `Extensive.exploit` (it needs "a best response is pure").
- **CFR+.** Regret matching+ keeps regret below `range √(|E| epochs)` (`Regret.cumRegret_le_of_matchedPlus`,
  Theorem 1 of [Tammelin et al. 2015]). On the tree, the average under any non-decreasing positive weights is Nash
  up to `w_T Σ blackwell / Σ w_t` (Theorem 1 of [Brown & Sandholm 2019a]); `isNash_average_plus_uniform` and
  `isNash_average_plus_linear` (Theorem 3 of [Tammelin et al. 2015]) are its corollaries. Updates are simultaneous
  where the paper alternates; the bound sums `√|A(I)|` over infosets where the paper has `|I| √|A|`.
- **Linear CFR.** Regret and average both weighted, any non-negative weights of positive total
  (`isNash_average_linear`; `isNash_average_linear_succ` for weights `t + 1`). The paper has no numbered theorem
  for it, only the remark that its bound is `2/√3` times vanilla's; that comparison is not stated in Lean.
  **Not done:** discounted CFR proper (Theorem 2 of [Brown & Sandholm 2019a], sign-dependent discounting of stored
  regret). It needs the general BC-plausible Lemma 1 and bounds on products of discount factors; the weighted
  average half (`Extensive.Scaled`, `isNash_average_of_scaled`) is ready for it.
- **Regret-based pruning.** Theorem 1 of [Brown & Sandholm 2015] for one pruned edge, for any finite `P` and no
  zero-sum hypothesis. Two hypotheses are added: `live` (some edge at the infoset has positive regret, since our
  regret matching plays uniformly when none has, where the paper assumes probability zero) and `spread`
  (`lower ≤ upper`). The value bounds quantify over all strategies. Not formalized: several edges pruned at once,
  an algorithm that keeps pruning, and the best-response refinement of [Brown & Sandholm 2017].
- **Coarse correlated equilibrium.** `Extensive.IsCoarse` is the Hannan condition for behavioural profiles;
  `isCoarse_empirical` holds for any finite `P` with no zero-sum hypothesis, and `isCoarse_trace` is its MCCFR
  analogue in expectation. It is a finite-time statement in the extensive form, where the literature's is
  asymptotic and in the strategic form. `isNash_average_of_isCoarse` recovers Nash for two players and zero sum.

Exercises (a `sorry` under a one-line `-- Exercise:` hint) give newcomers a way in.

**Done when** (per item)
- Its headline theorem is pinned in `src/Check/Axioms.lean` and restated in `Statement.lean`.
- Its source is in `docs/references.md` with a `checked:` line.
- For the computable instance: `lake exe` runs it on Kuhn poker and its exploitability after a fixed number of
  epochs is at most the proved bound, checked in CI.

---

## Deferred to the owner

Nothing here blocks a phase's checks; each waits for a decision or an outward act.

- **Legal:** the license (recommended Apache-2.0, Mathlib's own), the copyright holder in `LICENSE` and headers.
  Per-file copyright headers would need `Style/Header.lean` to admit them: today it allows no comments but
  docstrings and exercise hints. A root `LICENSE` alone needs no linter change.
- **Repository:** making it public, removing `TASKS.md` and other private-agent references at that moment,
  pushing, tagging `v1.0.0`, enabling GitHub Pages, confirming the Reservoir listing.
- **Naming:** the package name (`mccfr`, or one describing the mathematics, such as `RegretMinimization`).
- **Outreach:** telling GameTheory's author of the two findings in `bridge/FINDINGS.md`; an issue on GameTheory
  now that the bridge targets its API; whether the bridge lives there or
  separately; contacting its author; the Zulip post; asking a CFR researcher to audit `Statement.lean`.
- **Mathlib:** checking Mathlib's policy on AI-assisted contributions; submitting each prepared PR; the Tier C
  design thread; co-authoring Tiers B and C with GameTheory's author.
  The three new files under `upstream/` carry a placeholder copyright header and the patches a placeholder
  author; both are the owner's to fill. Tier B should be coordinated with the open Mathlib PR #39393.
- **Publication:** whether and where to submit the write-up, and whether before or after Tier B lands.

## Left open, with what blocks it

Mathematics a later pass can take up; none blocks a phase's checks.

- **Discounted CFR proper** ([Brown & Sandholm 2019a], Theorem 2): sign-dependent discounting of stored regret.
  Needs the BC-plausible Lemma 1 in general form and bounds on products of discount factors.
- **Pruning beyond one edge**: several edges at once, an algorithm that keeps pruning, and the best-response
  refinement of [Brown & Sandholm 2017].
- **A tight executable check**: exact rational CFR cannot reach the `T ≥ 288` at which Kuhn's bound becomes
  informative; and the program's exploitability is not proved equal to `Extensive.exploit` (needs "a best response
  is pure").
- **Alternating updates** for CFR+ and Linear CFR, as the papers run them.
- **In the bridge**: the counterexamples of `FINDINGS.md` are worked by hand, not formalized; the own-reach factor
  of `Bridge.decomposes_compile` is not proved equal to GameTheory's `playerReachProbability`.
