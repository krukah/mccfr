# Tasks

Sisyphus (homestead, the mini) works through every open item below, top to
bottom, around the clock. It reads this file from your local `master` branch, so
commit it there (no push needed); new items are picked up within five minutes.

One line per task, written as an open checkbox: a dash, a space, then [ ] and the
task. Make each one a change that verifies on its own. Sisyphus plans it into
subtasks, commits each to the `sisyphus` branch here, and ticks the box there
when the whole task is done. Failures go to ~/.local/state/sisyphus/FAILED.md.

- [x] Prove `potential_nonneg` in src/Mccfr/Regret/Potential.lean (follow the hint comment above it)
- [x] Prove `posPart_mul_self_le_potential` in src/Mccfr/Regret/Potential.lean (follow the hint comment above it)
- [x] Prove the `game.flip.expected` sorry in src/Mccfr/Normal/Game/Expected.lean
