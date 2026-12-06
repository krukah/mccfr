# Prior-work search: formalized CFR / MCCFR / regret matching / minimax

Searched 2026-12-05 (GitHub timestamps roll into 2026-12-06 UTC). Every URL below was opened or queried
through an API on that date unless marked **not opened**.

## Bottom line

- **No machine-checked proof of MCCFR (sampled CFR) convergence was found in any proof assistant.**
- **No complete, general "CFR self-play converges to Nash in a two-player zero-sum extensive-form game
  with perfect recall" theorem was found**, but two Lean 4 efforts are close and must be cited:
  1. `elazarg/GameTheory` now contains counterfactual-regret modules (Aug–Oct 2026): local regret
     matching at an information site, aggregation to root deviations under a decomposition premise,
     and a CFR-to-Nash consumer in a test file.
  2. Tau Ceti's roadmap `RegretMinimizationAndEquilibria` has CFR (regret bound `Σ_j w_j √(|A_j| T)`,
     self-play duality gap, Kuhn poker value −1/18) as a stated target. As of 2026-12-04 Hedge, regret
     matching and Kuhn's theorem in sequence form are proved; **CFR "has not begun"**.
- The matrix-game layer (regret matching bound, no-regret self-play ⇒ ε-Nash, von Neumann minimax) has
  been formalized in Lean 4 several times in 2026.

## How the search was done, and what failed

| Source | Method | Outcome |
|---|---|---|
| Lean Zulip static archive | WebFetch of `leanprover-community.github.io/archive` topic pages | Works, but the archive stops at **2026-02-28** |
| Lean Zulip live | Anonymous `GET https://leanprover.zulipchat.com/json/messages` with narrow `channels:web-public` + `search:` | Works for full-text search and for reading a topic. Covers web-public channels only. Each query returns at most the newest 100 hits: "regret", "online learning", "game theory", "poker", "perfect recall" were truncated at 100 |
| Search engine `site:` filters | WebSearch | `site:leanprover-community.github.io/archive` was not honoured reliably; one query returned zero archive pages |
| AFP | WebFetch of topic index and entry pages | Works. The AFP's own full-text search was not used (JavaScript) |
| Mathlib PRs/issues | `gh search prs/issues --repo leanprover-community/mathlib4` | Works |
| GitHub repos/code | `gh search repos`, `gh search code` | Repo search works. **Code search hit the rate limit** before four hits could be inspected (listed in D.4) |

---

## A. Lean Zulip

### A.1 Threads that bear directly on the target

1. **Tau Ceti > Progress logs** — Tau Ceti Status Bot, 2026-12-05 (message 646953622).
   Roadmap *RegretMinimizationAndEquilibria*, 6 merged PRs. Proved: Hedge external regret
   `Δ √(T log n / 2)` (`regret_hedge_le_sqrt`), regret matching `Δ √(n T)` and `√(n Σ Δ_t²)`
   (`regret_regretMatchingStrategy_regretMatchingRegret_le`), external ≤ swap regret, **Kuhn's theorem
   in sequence form** (`mem_sequenceFormPolytope_iff`), sequence-form best response. Quoted verbatim:
   "Regret matching+, Blackwell approachability and the description of the polytope as the convex hull
   of its pure strategies have not landed. Matrix games, finite-game equilibria, counterfactual values
   and CFR have not begun."
   - Message found via https://leanprover.zulipchat.com/json/messages (search "counterfactual regret");
     web link: https://leanprover.zulipchat.com/#narrow/channel/610393-Tau-Ceti/topic/Progress.20logs/near/646953622
   - Roadmap README and STATUS (opened via GitHub API):
     https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/RegretMinimizationAndEquilibria/README.md ,
     https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/RegretMinimizationAndEquilibria/STATUS.md
   - Roadmap scope: Layer 1 regret (Hedge, RM, RM+, Blackwell with `D/√T` rate and converse); Layer 2
     matrix games (minimax from Sion, duality gap `(R₁+R₂)/T`, following Mathlib PR #39393's names);
     Layer 3 CCE/CE from regret, Nash existence, Blum–Mansour; Layer 4 sequence form, laminar regret
     decomposition, CFR, Kuhn poker.
   - The README states regret "is that of the mixed strategies, not of sampled actions": **MCCFR is
     not in the roadmap.**
   - Doc links in the bot message (taucetiproject.org/docs/...) were **not opened**.
   - The same bot's logs are the only Zulip hits for "Blackwell approachability" and "approachability".

2. **mathlib4 > Game theory formalization library** — 2026-03-01..03, Elazar Gershuni, Violeta
   Hernández, Patrick Massot, Ruben Van de Velde, Ben Eltschig, Niels Voss.
   Gershuni announces https://github.com/elazarg/GameTheory (normal form, EFG trees with chance nodes,
   behavioral strategies, Kuhn's theorem, Zermelo, one-shot deviation, von Neumann minimax, MAIDs) and
   asks about upstreaming. Hernández points to PR #13248 and the lack of a maintainer in the area;
   Massot: "much better as a downstream library"; Voss: only game-free lemmas (Kakutani, minimax) are
   easy to upstream. No Mathlib PR resulted. No mention of regret or CFR in the thread.
   https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/Game.20theory.20formalization.20library/near/576558092

3. **new members > How to make `to_the_right_of` function?** — Marko Grdinić, 2019-10-24.
   States the goal of translating CFR and the Dudo game from F# to Lean (Lean 3) and then "the
   theorems from the CFR papers". Resulting repo: https://github.com/mrakgr/CFR-in-Lean (last commit
   2019-11-01). Opened: it holds definitions only (`GameTree`, `Policy`, utility `u`, `regret_match`
   over `ℚ`); the two main files contain no `theorem` or `lemma`. Abandoned.
   https://leanprover.zulipchat.com/#narrow/channel/113489-new-members/topic/How.20to.20make.20.60to_the_right_of.60.20function.3F/near/178946720

4. **Is there code for X? > Extensive form games, how to formalize information sets?** — Ilmārs
   Cīrulis, Floris van Doorn, 2023-10-13..19. Asks for EFG with information sets in Lean; van Doorn:
   "I think that this doesn't exist yet in Lean." Cīrulis posts a first `Tree` inductive type and
   cites the Coq repo https://github.com/palmskog/DependentTypesForExtensiveGames (**not opened**; no
   information sets according to the post). No repo or PR.
   https://leanprover.zulipchat.com/#narrow/channel/217875-Is-there-code-for-X.3F/topic/Extensive.20form.20games.2C.20how.20to.20formalize.20information.20sets.3F/near/396562017

5. **maths > Regret bound for online gradient descent** — Geoffrey Irving, 2025-05-09. OGD regret
   bound for adversarial online convex losses, in https://github.com/girving/debate/blob/main/Learn/OGD.lean
   (**file not opened**). No PR.
   https://leanprover-community.github.io/archive/stream/116395-maths/topic/Regret.20bound.20for.20online.20gradient.20descent.html

6. **Lean Machine Learning > Formalizing Learning with Expert Advice** — Isidoor, Rémy Degenne,
   2026-09-06..12. A PhD student proposes contributing regret proofs for expert advice and
   adversarial bandits to the LML library; Degenne welcomes online-learning basics and Bregman
   divergences. Proposal only; no game-theoretic content.
   https://leanprover.zulipchat.com/#narrow/channel/600045-Lean-Machine-Learning/topic/Formalizing.20Learning.20with.20Expert.20Advice/near/622097668

### A.2 Minimax / Nash / general game theory threads

7. **general > Sion's Minimax** (moved from #announce) — 2025-09-25..26, Alex Meiburg, Antoine
   Chambert-Loir, Anatole Dedecker, Yijun Yuan, Aaron Liu. Two independent Sion formalizations;
   Chambert-Loir/Dedecker's is https://github.com/AntoineChambert-Loir/Sion4 (**not opened**). The von
   Neumann special case was "stalled". PR #29976 (semicontinuity prerequisites) is named in the
   thread; the Sion theorem itself later merged as Mathlib PR #31560 (see C).
   https://leanprover-community.github.io/archive/stream/113488-general/topic/Sion's.20Minimax.html

8. **Is there code for X? > Basics of game theory?** — 2024-09-03..2025-04-02, Cīrulis, Shreyas
   Srinivas, Yaël Dillies, Daniel Weber, Alessandra Simmons, Chambert-Loir, Jia-Jun Ma and others.
   Design discussion (normal form as maps, EFG as inductive types); Simmons's
   `MixedMatched/formalizing-game-theory`; Chambert-Loir cites Sion4 for von Neumann minimax; Ma's
   group announces the Scarf/Brouwer project `math-xmum/gametheory`. No regret or learning content.
   https://leanprover-community.github.io/archive/stream/217875-Is-there-code-for-X%3F/topic/Basics.20of.20game.20theory.3F.html

9. **announce + general > Nash equilibrium in finite games (Using Brouwer fixed point)** —
   2025-09-24..28, LI Kai, Lyu Yuwei, Haocheng Wang, Kim Morrison and others. The math-xmum
   Nash-existence result.
   https://leanprover-community.github.io/archive/stream/113488-general/topic/Nash.20equilibrium.20in.20finite.20games.20(Using.20Brouwer.20fixed.20point).html

10. **Project announcements > EconCSLib** (Xiaohui Bei, 2026-06-03) and **general > Discussion
    EconCSLib** (2026-07-01..04, Gershuni, Bei, Srinivas). New library
    https://github.com/gametheoryinlean/EconCSLib ; Gershuni notes overlap with his library on
    zero-sum and extensive-form games. Opened the repo tree: it has `GameTheory/ExtensiveGame/`
    (game trees, behavior strategies, imperfect information, backward induction, SPE) but no file
    matching regret, CFR, learning, Hedge or Blackwell.
    https://leanprover.zulipchat.com/#narrow/channel/579630-Project-announcements/near/599728423

11. Older threads, no formalization: **maths > Game theory** (2022-07-11..12),
    https://leanprover-community.github.io/archive/stream/116395-maths/topic/Game.20theory.html ;
    **new members > Game Theory** (2021-11-07..08),
    https://leanprover-community.github.io/archive/stream/113489-new-members/topic/Game.20Theory.html .
    Both say Nash-style game theory was absent and blocked on Brouwer.

### A.3 Search-term results (live Zulip, web-public)

| Term | Result |
|---|---|
| "counterfactual regret" | 1 hit: item 1 |
| "CFR" | 9 hits; relevant: items 1 and 3 (the rest are unrelated uses of the letters) |
| "regret matching" | 4 hits; relevant: item 1 |
| "regret minimization" | 1 hit, 2019, a remark that a search for it found nothing |
| "Blackwell approachability", "approachability" | item 1 only |
| "no-regret" | 0 hits |
| "multiplicative weights" | 39 hits, mostly Tau Ceti bot posts; no game-theoretic thread |
| "Hedge regret" | 3 hits, all Tau Ceti bot posts |
| "extensive form game" / "extensive-form" | items 2, 4, 8, 10 |
| "minimax theorem", "von Neumann minimax" | items 2, 7 and Tau Ceti bot posts |
| "Nash equilibrium" | items 8, 9 and a Lean Pool bot post |
| "imperfect information" | 3 hits, not inspected |
| "regret", "online learning", "game theory", "poker", "perfect recall" | truncated at 100 newest hits; nothing further relevant among those shown |

---

## B. Isabelle Archive of Formal Proofs

Topic index https://www.isa-afp.org/topics/ has a single relevant topic, **Mathematics / Games and
economics**, 23 entries: https://www.isa-afp.org/topics/mathematics/games-and-economics/ . There is no
separate "Game theory" or "Economics" topic. Only the topic page and the Nash entry page were opened;
the overlap column for the other entries is judged from titles.

Entry URLs are `https://www.isa-afp.org/entries/<name>.html`.

| Entry | Authors | Date | Overlap with (i)–(iv) |
|---|---|---|---|
| Nash_Equilibrium — Nash Equilibria for Finite Games in Isabelle/HOL | A. Freitas Ramos, D. Barros Hulak, R. de Queiroz | 2026-05-07 | None. Strategic form only; pure NE in potential games, mixed NE via Brouwer. Entry page opened: no zero-sum, minimax, extensive form, regret or learning |
| Neumann_Morgenstern_Utility — Von-Neumann-Morgenstern Utility Theorem | J. Parsert, C. Kaliszyk | 2018-07-04 | None (utility representation) |
| GaleStewart_Games — Gale-Stewart Games | S. Joosten | 2021-04-23 | None (infinite perfect-information determinacy) |
| Parity_Game — Positional Determinacy of Parity Games | C. Dittmann | 2015-11-02 | None |
| Alpha_Beta_Pruning | T. Nipkow | 2024-06-13 | None for (i)–(iv); game-tree minimax search with perfect information, not the matrix-game theorem |
| Galois_Energy_Games | C. Lemke | 2025-05-23 | None |
| Weak_Spectroscopy — The Weak Spectroscopy Game | Barthel, Hübner, Lemke, Mattes, Mollenkopf, Bisping | 2025-11-17 | None |
| Coupledsim_Contrasim | B. Bisping, L. Montanari | 2023-08-18 | None |
| Gale_Shapley | T. Nipkow | 2021-12-29 | None |
| Stable_Matching | P. Gammie | 2016-10-24 | None |
| Vickrey_Clarke_Groves — VCG Combinatorial Auctions | Caminati, Kerber, Lange, Rowat | 2015-04-30 | None |
| First_Welfare_Theorem | J. Parsert, C. Kaliszyk | 2017-09-01 | None |
| Randomised_Social_Choice | M. Eberl | 2016-05-05 | None |
| SDS_Impossibility | M. Eberl | 2016-05-04 | None |
| Fishburn_Impossibility | Brandt, Eberl, Saile, Stricker | 2018-03-22 | None |
| PAPP_Impossibility | Delemazure, Demeulemeester, Eberl, Israel, Lederer | 2022-11-10 | None |
| SWF_Impossibility | M. Eberl, P. Lederer | 2026-01-22 | None |
| SenSocialChoice | P. Gammie | 2008-11-09 | None |
| ArrowImpossibilityGS | T. Nipkow | 2008-09-01 | None |
| Actuarial_Mathematics | Y. Ito, M. Hirata | 2026-08-20 | None |
| Arbitrage_Probability_Correspondence | M. Doty | 2026-01-12 | None |
| Risk_Free_Lending | M. Doty | 2022-09-18 | None |
| DiscretePricing | M. Echenim | 2018-07-16 | None |

Explicit verdicts for the AFP:

- (i) regret minimization / no-regret learning: **none found**
- (ii) minimax theorem for matrix games: **none found**
- (iii) extensive-form games with information sets / perfect recall / Kuhn's theorem: **none found**
- (iv) CFR: **none found**

Caveat: entries filed under other topics (linear programming duality, Markov decision processes,
game-based cryptography, differential game logic) were not examined; a web search restricted to
isa-afp.org for "zero-sum", "minimax theorem", "extensive games", "regret" returned none of them as
matches.

---

## C. Mathlib and Mathlib PRs

Title and body searches on `leanprover-community/mathlib4` for: minimax, von Neumann, regret, online
learning, zero-sum, Nash, Nash equilibrium, extensive form, multiplicative weights, Blackwell,
GameTheory.

- **#31560** (merged, opened 2025-11-12, A. Chambert-Loir): `feat(Topology/Sion): the minimax theorem
  of von Neumann - Sion`. This is the known `Topology/Sion.lean`.
  https://github.com/leanprover-community/mathlib4/pull/31560 (listing only; page not opened)
- **#39393** (**open**, opened 2026-05-14, jayscambler; labels `merge-conflict`, `LLM-generated`,
  `new-contributor`; last updated 2026-09-04): `feat(GameTheory): von Neumann minimax theorem for
  finite matrix games`. Adds `Mathlib/GameTheory/MatrixGame.lean` with `Matrix.exists_saddle_point`
  and `Matrix.exists_mixedNash`, specialising `Sion.exists_isSaddlePointOn`; would create the first
  `Mathlib/GameTheory/` directory. Tau Ceti's roadmap copies its names.
  https://github.com/leanprover-community/mathlib4/pull/39393
- **#13248** (closed unmerged 2026-10-24, opened 2024-05-26, hcWang942): `feat: basic concepts of
  auction theory`. Origin of the "separate GameTheory repo" proposal.
  https://github.com/leanprover-community/mathlib4/pull/13248
- **Issue #41384** (open, 2026-07-05, SMC17): reviving a `leanprover-community/GameTheory` satellite
  repo. Says `math-xmum/gametheory` has `Zerosum.lean`, a sorry-free ~830-line von Neumann minimax via
  Loomis's theorem. Dillies replies: make the repo yourself.
  https://github.com/leanprover-community/mathlib4/issues/41384
- Issue #41252 (closed, 2026-07-01, empty body): "Add strategic game theory to Mathlib".
- **No Mathlib PR or issue** has "regret", "online learning", "multiplicative weights", "Blackwell" or
  "Nash" in its title. Body hits for "regret" are unrelated uses of the word.

So Mathlib today has Sion's theorem and nothing on matrix games, regret, extensive-form games or CFR.

---

## D. Other formalizations found by general search

### D.1 Lean 4: CFR and extensive form

- **elazarg/GameTheory** — new detail on a known repo. https://github.com/elazarg/GameTheory
  (pushed 2026-11-18). Files opened through the GitHub API, headers and theorem names read, proofs not
  audited; all five have 0 `sorry`:
  - `GameTheory/Analysis/Protocol/CounterfactualRegret.lean` (795 lines): counterfactual continuation
    values and action regret; identities linking counterfactual regret to Bayes deviation gain via own
    reach; "perfect recall discharges" the common-own-reach certificate
    (`..._of_decisionRecall` lemmas).
  - `.../CounterfactualRegretMatching.lean` (237 lines; commits 2026-08-10..2026-10-14): local regret
    matching at one information site via Blackwell/Hannan, `counterfactualRegretMatch_sq_infDist_avg_le`
    and `counterfactualRegretMatch_approaches`. Its header says: "It is local learning at one
    information site, not global CFR exploitability."
  - `.../CounterfactualRootRegret.lean` (266 lines): "Finite local CFR bounds control root
    deviations", `counterfactualRegretMatches_positiveRootGains_tendsto_zero`. Its header says the
    premise is "a scalar root-gain decomposition or upper decomposition for a family of deviations".
  - `.../CounterfactualZeroSumLearningTest.lean`: `empiricalMarginals_isεNash` ("Same-trace
    CFR-to-Nash consumer") and `empiricalNashTolerance_tendsto_zero`, stated for a matrix game encoded
    as a protocol with one initial site per player.
  - `GameTheory/Analysis/ZeroSumLearning.lean` (287 lines): `saddleGap_eq_externalRegret_add`,
    `marginalProfile_isεNash_of_externalRegret_le` (no-regret ⇒ ε-Nash in matrix games).
  - `GameTheory/Math/OnlineLearning.lean` (327 lines): multiplicative weights,
    `externalRegret_le_sqrt`. Also `Analysis/Approachability`, `Analysis/Minimax.lean`,
    `Languages/EFG/Kuhn.lean`.
  - No file name or README line mentions Monte Carlo, sampling or MCCFR.
  - **Assessment:** the closest prior work. It has the ingredients and a conditional aggregation
    theorem; from what was read, a single headline theorem "CFR self-play average is ε-Nash in every
    perfect-recall two-player zero-sum EFG with explicit rate" was not seen, and no sampled variant.
    This deserves a direct read before any novelty claim.
- **Tau Ceti roadmap** — see A.1 item 1. CFR is planned, not started.
- **mrakgr/CFR-in-Lean** (Lean 3, 2019) — see A.1 item 3. Definitions only.
- **JD-Jones-ASES/kuhn-poker-lean** — https://github.com/JD-Jones-ASES/kuhn-poker-lean (2026-10-19).
  Kuhn poker in behaviour strategies: value −1/18, all optimal strategies, normal form, general ante
  and bet; 37 theorems. Solves one game by certificates; no CFR or regret.
- **math-xmum/gametheory** — https://github.com/math-xmum/gametheory . Tree has `GameTheory/Zerosum.lean`
  and `GameTheory/ExtensiveForm/Def.lean`, `Defn.lean`; no regret or CFR files.
- **brettkoonce/lean4-mlir** — https://github.com/brettkoonce/lean4-mlir (search fragments only).
  Lean used as a programming language: ES-MCCFR, CFR+ and Deep CFR on Leduc hold'em implemented in C
  behind `@[extern]`. An implementation, **not a proof**.

### D.2 Lean 4: regret matching, Blackwell, matrix games

- **Arthur742Ramos/verified-regret-matching-lean** — https://github.com/Arthur742Ramos/verified-regret-matching-lean
  (2026-09-08; same first author as the AFP Nash entry). README opened. RM and RM+ external regret
  `≤ √(nT)` for payoffs in `[0,1]` against any sequence; simultaneous self-play in an `n × m` matrix
  game gives an ε-Nash average with `ε = (√(nT) + √(mT))/T`; executable rational implementation with
  refinement and certificate soundness. Follows Farina's MIT 6.S890 lectures 4–5. README states: "this
  package does not implement extensive-form CFR+", and no sampled-action concentration.
  **This is the closest match to the regret-matching and self-play layers.**
- **Arthur742Ramos/blackwell-approachability-lean** — https://github.com/Arthur742Ramos/blackwell-approachability-lean
  (2026-09-11). Description: "quantitative Euclidean core of Blackwell approachability". The README
  that was opened documents a different result (irreducible improper φ-regret examples from Dann et
  al., COLT 2025); the files `BlackwellApproachability.lean`, `BlackwellGame.lean`,
  `BlackwellMinimax.lean` exist but were not read.
- **Arthur742Ramos/minimax-theorem-lean** — https://github.com/Arthur742Ramos/minimax-theorem-lean
  (2026-10-01). `Minimax.Palomar.minimax_theorem : maxminValue u = minmaxValue u` for finite `A`, `B`
  and real payoffs, from Mathlib's Sion theorem.
- **wpoverman/lean4-game-theory** — https://github.com/wpoverman/lean4-game-theory (2026-12-03).
  Matrix games, `mixedLowerValue_eq_mixedUpperValue`, `exists_isMixedSaddlePoint`, potential games.
  No learning.
- **facebookresearch/atlas-lean** — https://github.com/facebookresearch/atlas-lean (code-search
  fragments only; repo page not opened). `MathlibExt/GameTheory/` has regret,
  `counterfactualCost`, swap regret and the Blum–Mansour "swap regret ⇒ ε-correlated equilibrium"
  statement for normal-form games, plus a "no-regret dynamics" roadmap. Here "counterfactual" means
  the fixed-deviation cost in a normal-form game, not CFR.
- **RemyDegenne/Ito2026Adversarial** — https://github.com/RemyDegenne/Ito2026Adversarial (2026-11-12).
  Formalizes Ito et al., COLT 2026 (maximin regret in zero-sum games with bandit feedback); has
  `Game/ZeroSum.lean`, `Game/Regret.lean`, `OnlineLearning/FTRLRegret.lean`. Matrix games with
  sampled feedback; not extensive form.
- Repo-search hits not opened, descriptions only: `Arthur742Ramos/correlated-swap-regret-lean`,
  `Arthur742Ramos/correlated-equilibrium-lean`, `CoffeeAndConvexity/AltOMD-Lean` (alternating mirror
  descent regret), `velvetmonkey/online-learning-lean`, `Sheltercosmo/minimax-universality`, and
  several bandit-regret repos.
- **Not relevant despite the name:** `subeidiyixiaoqianfeng/counterfactual-regret-lean-proofs`
  (https://github.com/subeidiyixiaoqianfeng/counterfactual-regret-lean-proofs , artifact for arXiv
  2610.14790, "Counterfactual Regret for Reflective Agents"). README opened: 102 modules, conditional
  bounds for "reflective agents"; not game-tree CFR.

### D.3 Coq / Rocq, Isabelle, Agda, HOL

- **Coq, multiplicative weights:** https://github.com/OUPL/MWU (Coq 8.8.1, "Verified Multiplicative
  Weights Update"; README opened) is the artifact line of the known Merten–Bagnall–Stewart work. A
  web search also names the Cage project at github.com/gstew5/cage (**not opened**).
- **Coq, extensive games without information sets:** Vestergaard (2006, Kuhn's backward-induction
  result for binary trees), Le Roux, Lescanne (infinite extensive games, also in Agda), and Le
  Roux–Martin-Dorel–Smaus (Nash existence in Coq and Isabelle, arXiv 1709.02096) appeared in web
  search summaries. **None of these pages were opened**, and none concerns regret.
- **CFR or regret matching in Coq, Isabelle, Agda or HOL: none found.** GitHub repo search for
  "regret" with language Coq, Isabelle and Agda returned zero repositories. Two general web searches
  returned no mechanized CFR or regret-matching proof outside Lean.

### D.4 Hits left uninspected because of the GitHub code-search rate limit

`gh search code` returned these repositories for "counterfactual regret" or "regret matching"; their
contents were not read: `geometrikz/econlib` (Lean, "regret matching", 4 files),
`elazarg/VegasCore` (Lean, 1 file), `AleryBerry/praxeology-lean` (Lean, 1 file),
`CharlesCNorton/escalation-theory` (Coq, 1 file), `bmorphism/boxxy` (Isabelle, 1 file).
