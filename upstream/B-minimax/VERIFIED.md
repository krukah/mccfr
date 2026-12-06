# Verification of `B-minimax`

Mathlib checkout at tag `v4.36.0` (Lean `v4.36.0`), with `lake exe cache get`. Branch `B-minimax`,
one commit on top of the tag (`4a2d68ef07` in the local checkout; the hash will change when the author is
reset). Verified on 2026-12-05.

## On the branch

```
lake build Mathlib.Analysis.Convex.Minimax Mathlib.Topology.Sion
```

Outcome: `Build completed successfully`, with no warning on the final state of the branch.

```
lake exe lint-style Mathlib/Analysis/Convex/Minimax.lean Mathlib/Topology/Sion.lean
```

Outcome: exit code 0, no output.

```
lake exe runLinter Mathlib.Analysis.Convex.Minimax
lake exe runLinter Mathlib.Topology.Sion
```

Outcome:

```
-- Linting passed for Mathlib.Analysis.Convex.Minimax.
-- Linting passed for Mathlib.Topology.Sion.
```

`Mathlib/Topology/Sion.lean` changes only in its module docstring (the TODO is removed and a pointer
to the new file added). `Mathlib.lean` gains one import line, in alphabetical position;
`lake exe mk_all --check` was not run.

## From the patch, on the bare tag

The check `prepared` of `scripts/roadmap.sh` was run through

```
MATHLIB_DIR=<mathlib checkout> scripts/roadmap.sh 6
```

It detaches the checkout at `v4.36.0`, resets it, applies `upstream/B-minimax/*.patch` with
`git apply --index`, then runs `lake build`, `lake exe lint-style` and `lake exe runLinter` on the
added and modified Lean files other than `Mathlib.lean`. Outcome:

```
  ok    upstream/B-minimax has a patch and a PR description
  ok    upstream/B-minimax/PR.md does not mention this repository's house style
  ok    upstream/B-minimax builds and lints in Mathlib at the pinned tag
```

## Caveats

* `lake build` succeeds even when a file has warnings, so the `prepared` check alone does not show
  their absence; that was read off the output of the `lake build` above.
* Several builds ran on the machine at the same time, and `lake build` or `lake exe lint-style`
  sometimes failed with `Too many open files in system` / `file table overflow`. Those runs were
  repeated until they ran to completion; the outcomes above are from completed runs.
* The patch contains no `sorry` (`grep -c sorry *.patch` gives 0).
* Not checked: the whole of Mathlib was not rebuilt on this branch, and Mathlib's CI was not run.
