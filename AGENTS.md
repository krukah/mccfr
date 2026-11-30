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
| Spec types (`CfrInfo`, `CfrTurn`) | `Mccfr/State/Spec/` | done |
| Regret matching bound (Blackwell) | `Mccfr/Simplex/`, `Mccfr/Regret/` | done |
| Folk theorem + self-play, matrix games | `Mccfr/Normal/` | done |
| Game tree, perfect recall, reach | `Mccfr/State/`, `Mccfr/Strategy/` | done |
| Regret decomposition | `Mccfr/State/Spec/CfrGame/`, `Mccfr/Extensive/` | done |
| Vanilla CFR → Nash | `Mccfr/Memory/`, `Mccfr/Extensive/` | done: `nash_average` |
| MCCFR → Nash | `Mccfr/Lottery/`, `Mccfr/Extensive/` | done: `exploit_train_le` |

## Build

```bash
lake build                                     # whole library; the only gate
lake env lean Mccfr/Regret/Blackwell.lean      # one file, fastest signal
```

A green `lake build` means every proof checks. Run `#print axioms <theorem>` to see whether a result
still depends on `sorry` (it shows `sorryAx`).

## Taste

Reference files: `Mccfr/Simplex.lean` (a type), `Mccfr/Measure/Denom.lean` (a definition and its theorems).

- **Many small types, composed.** Each concept or invariant gets its own small type, and richer types build on
  smaller ones, each layer adding one invariant: `Weights` (any sign) → `Measure` (`semipos`) → `Nonzero`
  (`nonzero`). A field implied by later ones gets a default proof.
- **Mathlib first.** When Mathlib has the concept, use it and give it this repo's names on top. `Simplex` is
  `Convexity.StdSimplex ℝ Edge` (weights `≤ 1`, `map`/`join`, compactness, convex combinations), with
  `Simplex.mk`/`density`/`semipos`/`unitary` as the local vocabulary and `toNonzero`/`toMeasure` back into the
  chain above. Unfolding a `Simplex.mk` needs `Simplex.density_mk` in the `simp` set. A normal-form `View`
  and a zero-sum `Game` are `Matrix Row Col ℝ`: `cfactual` is `Matrix.mulVec`, and `Game.flip` is the negated
  transpose, so the game is zero-sum by construction and proofs use Mathlib's matrix lemmas.
  A precondition becomes a type: `normalize` takes a `Nonzero`, not a `Measure` plus `0 < denom`. Put an
  operation on the type it measures (`Measure.denom`), so callers reuse it.
- **No proof walls.** A proof longer than about ten tactic lines is missing a lemma or a type. Extract the lemma,
  or move the obligation into a constructor so callers never prove it.
- **Deep, narrow tree.** One definition and its theorems per file; a headline result (`Blackwell`) gets its own.
- **Path = namespace.** `Mccfr/Regret/Gain.lean` declares in `namespace Regret`, the Lean form of "no free
  functions". Types sit at the root like Rust's re-exports, in directories that follow the Rust module path
  (`state/spec/turn.rs` → `Mccfr/State/Spec/CfrTurn.lean`).
- **Rust parity.** Rust names translate mechanically: `fn cum_regret` → `cumRegret`, `trait CfrInfo` → `CfrInfo`. A Rust trait
  with no math of its own is the Mathlib class it needs: `trait CfrEdge` is `[Fintype Edge]`.
  Files take the name in UpperCamel. Lean-only concepts get one word (`potential`).
- **Theorems are `snake_case` statements** of the names they mention: `cumRegret_succ`.
- **Aligned lengths.** Sibling names share a character count so paired lines align: `density`/`semipos`/`unitary`,
  `Row`/`Col`, `rows`/`cols`, `keep`/`flip`, `current`/`average`, `cfactual`/`expected`. Prefer one such
  word to a multi-word Rust name, and keep the Rust name in the docstring: `current` is
  ``Rust: `Profile::iterated_strategy` ``.
- **Words for named things, letters for bound ones.** Arguments, hypotheses, `let`s and `intro`s get words
  (`regret`, `cfactual`, `epoch`). Hypotheses say what they assert, never `h`: `bounded`, `positive`, `semipos`
  (`0 ≤ x`), `semineg` (`x ≤ 0`). Variables bound inside one expression get one letter, like a Rust closure:
  `∑ e`, `∀ t e e'`. `UpperCamel` is for types.
- **Compact, explicit expressions.** Name a long term (`Simplex.normalize`). Never `open`; qualify (`Fintype.card`). No
  hidden conversions: no coercions or `CoeFun`, write `policy.density e`.
- **Invariants live in types.** A value with an invariant is a structure carrying its proofs (`Nonzero`); one
  without is a `Weights Edge`, an `abbrev` for `Edge → ℝ` that keeps Mathlib's algebra. Reuse Mathlib vocabulary:
  `R⁺`, `⬝ᵥ`, `∑`. A side condition callers would thread everywhere becomes an instance: `[NeZero epochs]`, not
  `(positive : 0 < epochs)`.
- **Bundle what travels together.** Arguments that always appear as a group become one structure with methods:
  `Play` holds `payoff`, `rows`, `cols`, so `play.cumRegret epochs` replaces a five-term chain. Get the mirror
  side by symmetry (`play.flip`), never by a second definition. `Game` holds both seats' `View`s and the
  `zerosum` invariant; `Play` holds a game and both seats' policies. Neither has per-seat methods: `keep` and
  `flip` reach a `View` or `Seat`, so every `.flip` sits beside a `.keep`.
- **Bounds.** Typeclass binders go in one `variable` block per file, Rust's `impl<E> … where E: CfrEdge`. Require
  only what a file uses. A supertrait is `extends`, so one binder `[CfrInfo Info Edge]` brings its parents with it.
- **Per-infoset objects are tables.** `Menu info` is the infoset's legal edges as a type, so a local object is
  `∀ info, X (Menu info)`: `Strategy` holds simplices, `Table` holds weights, `Memory` holds two tables. Every
  one-infoset result (Blackwell) then lifts by applying it at each `info`.
- **Folds over the tree.** `CfrGame` is inductive; a computation is one recursion with one arm per constructor.
  What flows down (reach, `seen`) is an argument; what flows up (`value`) is the result. A theorem over the tree
  is a `Prop` per node (`Decomposes`) with one lemma per constructor, and an `induction` that only dispatches.
- **Mathlib clashes.** `Tree`, `Perfect` and `Random` are taken at the root, and `recall` is a command, so it
  cannot name a hypothesis or field.
- **Equations point simple-ward.** `∑ e, density e = 1`, not `1 = …`, so `rw` and `simp` simplify.
- **120 columns,** matching robopoker's `rustfmt.toml`.

## Layout

No autoformatter exists; write vertically, one idea per line, so a declaration reads like a Rust method chain.

- **Declarations:** keyword alone; name at 2; each binder at 4; `:` at 2; statement at 4; `:=` at 2; body at 4.
- **Tactic bodies:** `by` alone at 4, one tactic per line at the same indent. No blank lines inside. A field,
  `have` or `calc` step proved by a single tactic stays on one line: `semipos _ := by positivity`.
- **Structures:** `where` / `extends` at 2, fields at 4.
- **Header:** imports, then `namespace` directly below, a blank line, and a `variable` block with one binder per
  line at 2. Split grouped binders: `{Row : Type*}` and `{Col : Type*}`, not `{Row Col : Type*}`.
- **Alignment:** in every vertical run, pad names so the separators line up. Binders in a signature or `variable`
  block align their `:`; structure fields align their `:`; fields in a `where` block align their `:=`. A sign
  counts: pad the unsigned sibling one space so `payoff` sits under `-payoff`, and stack a seat law's two sides
  (` play.flip.value epochs =` over `-play.keep.value epochs`).
- **Runs:** consecutive `have`, `obtain` or `let` lines at one indent align their `:=`, one run per keyword, so a
  `have` never pads to an `obtain`. One-line `match` arms align their `=>`: `| 0     =>` over `| t + 1 =>`.
- **Parallel lines:** when two adjacent lines say the same thing to different arguments, pad *inside* the
  expression so the shared parts start in one column, and pad the trailing operators too:
  `value (comparator.splice strategy seat) seat -` over `value                    strategy seat       =`. Pad
  arguments of unequal length (`first  0 1` over `second 1 0`) and prefixes that play the same role (`epochs *`
  padded to the width of `∑ t ∈ Finset.range epochs,`), so the column that varies is the only one that moves.
- **Products:** a long product breaks one factor per line, operator trailing: `reach *`, then `policy ⬝ᵥ`, then the
  table. A sum of two named terms breaks after `+`, so `budget … 0 +` sits over `budget … 1`. A pair breaks after
  its comma, its second component one column in.
- **Lists:** a multi-entry `rw`/`simp` puts one lemma per line and `]` alone at the tactic's indent. When an entry
  starts with `← `, indent the others 2 more so lemma names align.
- **Chains:** `calc lhs` then one `_ ≤ rhs := by` per step; `then`, `else`, and each `match` arm on their own lines.
- **Long statements:** past about 80 columns, break after the top-level operator, which trails its line; each side
  starts at the statement's indent (`lhs =` then `rhs`). Applications break one argument per line.

## Comments

Default to none. A docstring is one short line saying what a thing means, ending in ``Rust: `Name` `` when it has a
counterpart. Never a banner or `TODO`. The one exception: an exercise is a `sorry` under a one-line `-- Exercise:`
hint; nothing else may contain `sorry`.
