# feat(Geometry/Convex/ConvexSpace): monotonicity and square bound for `iConvexComb` in ordered modules

Status: prepared, not submitted. Branch `A-bounds`, based on Mathlib tag `v4.36.0`.

## Description

For `w : Convexity.StdSimplex R I` and `f : I → M` with `M` an ordered `R`-module, the convex
combination `w.iConvexComb f` is the expectation of `f` under `w`. This PR adds a new file
`Mathlib/Geometry/Convex/ConvexSpace/Order.lean` with its order properties.

For `[AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] [Module R M] [PosSMulMono R M]`:

* `iConvexComb_le_iConvexComb : (∀ i, w.weights i ≠ 0 → f i ≤ g i) →
  w.iConvexComb f ≤ w.iConvexComb g`
* `iConvexComb_mono : (∀ i, f i ≤ g i) → w.iConvexComb f ≤ w.iConvexComb g`, tagged `@[gcongr]`
* `iConvexComb_le_of_forall_le`, `le_iConvexComb_of_forall_le`
* `iConvexComb_nonneg`, `iConvexComb_nonpos`

For `[AddCommGroup M] [LinearOrder M]`:

* `abs_iConvexComb_le_of_forall_abs_le`
* `abs_iConvexComb_le : |w.iConvexComb f| ≤ w.iConvexComb fun i ↦ |f i|`

For scalar-valued families over `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`:

* `sq_iConvexComb_le : w.iConvexComb f ^ 2 ≤ w.iConvexComb fun i ↦ f i ^ 2` (Jensen's inequality
  for the square)
* `sq_iConvexComb_abs_le : (w.iConvexComb fun i ↦ |f i|) ^ 2 ≤ w.iConvexComb fun i ↦ f i ^ 2`

## Design choices

* The hypotheses quantify over `w.weights i ≠ 0`, the form `iConvexComb_congr` uses, so only the
  points that carry weight matter.
* The square bound is stated without square roots, so it holds over any linearly ordered
  commutative ring and the file needs no analysis import. Over `ℝ` it gives
  `w.iConvexComb |f| ≤ √(w.iConvexComb (f ^ 2))` through `Real.le_sqrt`.
* `sq_iConvexComb_le` is proved from the Cauchy–Schwarz form
  `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`. A general Jensen inequality for `ConvexOn`
  functions and `iConvexComb` would subsume it, and is left for later.
* A new file rather than an addition to `Module.lean`, to keep the ordered-module imports out of
  that file.

## Overlap and dependencies

* No overlap found at `v4.36.0`: no lemma in `Mathlib/Geometry/Convex/` relates `iConvexComb` to
  `≤`. The classical `Finset.centerMass`/`ConvexOn.map_sum_le` API in `Mathlib/Analysis/Convex/`
  covers Jensen for explicit finite sums, not for `StdSimplex`.
* Independent of the other prepared branches: the proofs do not use the linearity lemmas of the
  sibling branch on `Module.lean`. If that one merges first, `abs_iConvexComb_le` can use
  `iConvexComb_neg` and lose three lines.

## Before submitting

- [ ] Fill in the copyright header of `Order.lean`. It contains two visible placeholders:
      `Copyright (c) 2026 <owner>. All rights reserved.` and
      `Authors: <to be filled by the owner>`. Mathlib's header linter accepts them syntactically,
      so nothing will flag them for you.
- [ ] Reset the commit author: the patch carries a placeholder author
      (`noreply@example.com`). Use `git commit --amend --reset-author` under your own identity.
- [ ] Check Mathlib's current policy on AI-assisted contributions and disclose accordingly in the
      PR description: this branch was prepared with the help of an AI assistant.
- [ ] Rebase onto current `master` (`Mathlib.lean` will conflict trivially; regenerate it with
      `lake exe mk_all`) and re-run the commands of `VERIFIED.md`.
