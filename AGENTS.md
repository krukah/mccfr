# AGENTS.md

Guidance for coding agents working in this repository.

## Project Overview

A Lean 4 + Mathlib formalization of the convergence of Monte Carlo CFR to Nash equilibrium. It
mirrors the game-agnostic Rust crate `mccfr` in robopoker (`noether-labs/crates/mccfr`). We prove
the algorithm over `ℝ`, not the Rust code: no `f32`, no concurrency, no trait plumbing.

Scope: finite two-player zero-sum games with perfect recall.

```mermaid
flowchart LR
  M[Regret matching bound] --> F[Folk theorem, matrix games]
  M --> C[Vanilla CFR → Nash]
  G[Game tree + perfect recall] --> D[Regret decomposition]
  D --> C
  F --> C
  C --> S[MCCFR → Nash, any unbiased scheme]
```

## Status

| Milestone | Directory | State |
|---|---|---|
| Spec types (`CfrEdge`, `CfrTurn`) | `Mccfr/State/Spec/` | done |
| Regret matching bound (Blackwell) | `Mccfr/Policy/`, `Mccfr/Regret/` | done, 2 exercises open |
| Folk theorem + self-play convergence, matrix games | `Mccfr/Normal/` | done, 1 exercise open |
| Game tree, perfect recall, reach | `Mccfr/Tree/` | — |
| Regret decomposition | `Mccfr/Tree/` | — |
| Vanilla CFR → Nash | `Mccfr/Cfr/` | — |
| MCCFR → Nash | `Mccfr/Sample/` | — |

## Build

```bash
lake build                                     # whole library; the only gate
lake env lean Mccfr/Regret/Blackwell.lean      # one file, fastest signal
```

A green `lake build` means every proof checks. Run `#print axioms <theorem>` to see whether a result
still depends on `sorry` (it shows `sorryAx`).

## Taste

- **Deep, narrow tree.** One definition and the theorems about it per file. A headline result that
  ties several definitions together (`Orthogonal`, `Blackwell`) gets its own file.
- **Path = namespace.** `Mccfr/Regret/Gain.lean` declares inside `namespace Regret`. Every function lives in a
  namespace; this is the Lean form of "no free functions". Types mirror Rust's flat re-exports: `CfrEdge`, `CfrTurn`
  and `Policy` sit at the root, and their directories follow the Rust module path (`state/spec/edge.rs` →
  `Mccfr/State/Spec/CfrEdge.lean`).
- **Rust parity first.** A concept the Rust crate names keeps that name, translated mechanically:
  `fn iterated_strategy` → `def iteratedStrategy`, `fn cum_regret` → `cumRegret`, `fn gain` →
  `gain`, `trait RegretSchedule` → `RegretSchedule`. The file takes the def's name in UpperCamel
  (`IteratedStrategy.lean`).
- **One word for Lean-only concepts.** Proof devices with no Rust counterpart (`potential`) get a
  single word.
- **Theorems are `snake_case` statements** built from the names they mention, Mathlib-style:
  `cumRegret_succ` states `cumRegret … (epoch + 1) = …`.
- **Reuse Mathlib vocabulary.** `R⁺` (`posPart`), `⬝ᵥ` (`dotProduct`), `•`, `∑`. Do not redefine
  what Mathlib names.
- **Blank lines between declarations, never inside a proof.** If a proof wants sections, split it
  into lemmas.
- **Typeclass binders go in `variable`.** It is the Lean analogue of `where` bounds. Put a binder on
  one theorem only when the others do not need it. Require only what a file uses: `cfactual` needs
  `[CfrEdge Vill]`, not `[CfrEdge Hero]`.
- **Inline single-use `have`s.** Keep a `have` only when it is used twice or names a real step.
- **Words for named things, letters for bound ones.** Types, arguments, hypotheses, `let`s, and `intro`s get
  words, taken from the Rust crate where it has one: `Edge`, `regret`, `policy`, `cfactual`, `epoch`, `delta`.
  The two seats of a zero-sum game are `Hero` and `Vill`: equal length, so paired lines align.
  Name a hypothesis by what it asserts (`bounded`, `nonneg`, `normalized`), not `h`. Variables bound inside one
  expression (`∑ e`, `∀ t e e'`, `fun e`) get one letter, like a Rust closure's `|e|`. Values are lowercase;
  `UpperCamel` is for types only.
- **Compact expressions.** Prefer a short named definition over a long inline term (`Policy.normalize`,
  `Policy.uniform`), and `open Fintype` to write `card Edge`. A statement should read like a sentence.
- **Invariants live in types.** A value with an invariant is a structure that carries its proofs (`Policy`:
  `nonneg`, `normalized`), so callers never pass those hypotheses separately. A value without one stays a plain
  `Edge → ℝ`, keeping Mathlib's vector algebra.
- **120 columns,** matching robopoker's `rustfmt.toml`; the Mathlib linter enforces it.

## Layout

Lean has no autoformatter. Write vertically so a declaration reads top to bottom, one idea per line, the way a
Rust method chain does. `Mccfr/Regret/RegretDenom.lean` is the reference.

- **Declarations:** the keyword alone on a line; the name indented 2; each binder on its own line indented 4;
  `:` indented 2; the statement indented 4; `:=` indented 2; the body indented 4.
- **Tactic bodies:** `by` alone on a line at indent 4, tactics below it at the same indent, one per line.
- **Structures and classes:** `where` / `extends` at indent 2, fields or parents at indent 4.
- **Lemma lists:** one lemma per line once a `rw`/`simp` list has more than one entry.
- **Inequalities:** `calc lhs`, then one `_ ≤ rhs := by` per step, with its justification indented below.
- **`if` and `match`:** `then`, `else`, and each arm on their own lines.

```lean
theorem
  regretDenom_nonneg
    (regret : Edge → ℝ)
  :
    0 ≤ regretDenom regret
  :=
    by
    apply Finset.sum_nonneg
    intro edge _
    exact posPart_nonneg regret edge
```

## Comments

The default is no comment. A `/-- -/` docstring states what a definition means or why a theorem
matters, in one line. Never restate the signature, never leave a banner or a `TODO`.

Exercises are the one exception: a `sorry` proof for the user, preceded by a one-line `-- Exercise:`
hint. Nothing else may contain `sorry`.
