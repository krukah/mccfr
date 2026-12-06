# feat(Analysis/OnlineLearning): regret matching and its regret bound

Status: prepared and **held**. Do not submit before a Zulip design thread settles where online
learning lives in Mathlib. Branch `C-regret-matching`, based on Mathlib tag `v4.36.0`.

## Description

This would be the first online-learning content in Mathlib. A learner repeatedly chooses a mixed
strategy `p t : Convexity.StdSimplex ℝ ι` over a finite type of actions, then observes a payoff
vector `u t : ι → ℝ`. The PR defines regret and regret matching, proves the `O(√T)` regret bound by
the potential argument, and deduces that two regret-matching players of a matrix game approach a
Nash equilibrium on average.

New file `Mathlib/Analysis/OnlineLearning/RegretMatching.lean`, namespace `OnlineLearning`:

Definitions

* `regret p u : ι → ℝ := fun i ↦ u i - p.weights ⬝ᵥ u`
* `cumRegret p u T : ι → ℝ := ∑ t ∈ range T, regret (p t) (u t)`
* `regretMatching r : StdSimplex ℝ ι`: proportional to `r⁺`, or the barycenter if `r⁺ = 0`
* `IsRegretMatching p u : Prop := ∀ t, p t = regretMatching (cumRegret p u t)`
* `average p T : StdSimplex ℝ α`: the time average of `p 0, …, p (T - 1)`, for `[NeZero T]`

Statements

* `sum_posPart_mul_regret_regretMatching : ∑ i, r⁺ i * regret (regretMatching r) u i = 0`
  (Blackwell's condition)
* `sum_sq_posPart_add_le` (the potential step)
* `IsRegretMatching.cumRegret_le : IsRegretMatching p u → (∀ t i j, u t i - u t j ≤ L) →
  cumRegret p u T i ≤ L * √(Fintype.card ι * T)`
* `sum_dotProduct_mulVec_sub_le_of_cumRegret_le`: for `A : Matrix m n ℝ`, if the row player's
  regret against `fun t ↦ A *ᵥ (y t).weights` is at most `a` and the column player's against
  `fun t ↦ -((x t).weights ᵥ* A)` is at most `b`, then
  `∑ t ∈ range T, (x'.weights ⬝ᵥ A *ᵥ (y t).weights - (x t).weights ⬝ᵥ A *ᵥ y'.weights) ≤ a + b`
  for all `x'`, `y'`
* `dotProduct_mulVec_average_sub_le_of_cumRegret_le`: hence
  `x'.weights ⬝ᵥ A *ᵥ (average y T).weights - (average x T).weights ⬝ᵥ A *ᵥ y'.weights ≤
  (a + b) / T`: the averages form an `(a + b) / T`-Nash equilibrium
* `dotProduct_mulVec_average_sub_le_of_isRegretMatching`: for `|A i j| ≤ B` and both players
  regret matching, the bound is `2 * B * (√(card m * T) + √(card n * T)) / T`

Also adds `blackwell1956` and `hartmascolell2000` to `docs/references.bib`.

## Design choices, all open for the Zulip thread

* **Folder.** `Mathlib/Analysis/OnlineLearning/` is a proposal, not a decision. Alternatives:
  `Mathlib/GameTheory/` (which the open matrix-game PR uses), `Mathlib/Probability/` (if regret is
  to be stated for random play), `Mathlib/Optimization/`.
* **Namespace.** `OnlineLearning` is a placeholder for the same reason.
* **Payoff vectors are arbitrary sequences**, possibly depending on the learner's past strategies,
  so one theorem covers both the adversarial setting and self-play. Nothing is probabilistic: the
  learner is credited its expected payoff `p.weights ⬝ᵥ u`.
* **The bound assumes a spread** `∀ t i j, u t i - u t j ≤ L`, not a bound on `|u t i|`, so it is
  invariant under shifting the payoffs.
* **`IsRegretMatching` is a predicate** on a sequence of strategies, not a recursively defined
  sequence, because in self-play each player's payoffs depend on the other's strategies.
* **Approximate Nash equilibrium is stated inline** as a bound on the duality gap. Mathlib has no
  `IsNashEquilibrium` for matrix games yet; if the open matrix-game PR adds one, the last two
  theorems should be restated with it.
* **No general approachability.** The proof is the specialisation of Blackwell's argument to the
  nonpositive orthant. A general approachability theorem would subsume
  `IsRegretMatching.cumRegret_le`.
* `average` is defined through `StdSimplex.barycenter` and `iConvexComb`; it could move to
  `Mathlib/Geometry/Convex/ConvexSpace/` if wanted elsewhere.

## Overlap and dependencies

* **elazarg/GameTheory** has Blackwell approachability (`GameTheory/Math/Approachability.lean`:
  `blackwell_sq_infDist_avg_le`, `blackwell_approaches`) and learning dynamics
  (`GameTheory/Analysis/Learning.lean`). The roadmap this branch comes from intends Tier C to be
  written with that library's author, so that Mathlib gets one version: their general
  approachability lemma against this potential bound, with a rate.
* **Mathlib PR #39393** (matrix games, open with merge conflicts at the time of preparation) may
  introduce the definitions the matrix-game statements here should use.
* Independent, as a patch, of the other prepared branches: it applies on the bare tag. The
  standard-simplex branches would shorten it if merged first (`abs_regret_le` and
  `sum_dotProduct_sub_le_of_cumRegret_le` are instances of the bounds on `iConvexComb`, and
  `coe_weights_average` could use the generalised `weights_iConvexComb`). Together with the
  minimax branch, the last theorem gives a second, quantitative proof of the minimax theorem; that
  corollary is not included.

## Before submitting

- [ ] **Open a Zulip thread** (`#mathlib4` or `#maths`) on where online learning and regret
      minimisation should live and how they should be stated; link this branch as a concrete
      proposal. Do not open the PR before the thread converges.
- [ ] Fill in the copyright header of `RegretMatching.lean`. It contains two visible placeholders:
      `Copyright (c) 2026 <owner>. All rights reserved.` and
      `Authors: <to be filled by the owner>`. Mathlib's header linter accepts them syntactically,
      so nothing will flag them for you.
- [ ] Reset the commit author: the patch carries a placeholder author
      (`noreply@example.com`). Use `git commit --amend --reset-author` under your own identity.
- [ ] Check Mathlib's current policy on AI-assisted contributions and disclose accordingly in the
      PR description: this branch was prepared with the help of an AI assistant.
- [ ] Contact the author of elazarg/GameTheory about co-authoring; add them to `Authors:` and as
      `Co-authored-by:` if they agree.
- [ ] Check the two new `docs/references.bib` entries against the papers (they were filled in from
      a reference list, not from the papers themselves).
- [ ] At 330 lines the file is slightly above the usual size of a first PR in a new area; if
      reviewers ask, split it into the regret bound (up to `IsRegretMatching.cumRegret_le`) and the
      matrix-game section.
- [ ] Rebase onto current `master` (regenerate `Mathlib.lean` with `lake exe mk_all`) and re-run
      the commands of `VERIFIED.md`.
