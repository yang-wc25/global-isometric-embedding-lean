# Independent check of the first packet

The independent-audit direct agent separately compared all 62 public names in
the source, `declarations.json`, `Checks.lean`, the actual `strict-Checks.log`,
and `axioms.json`. No name is missing or duplicated. Every closure contains
exactly `Classical.choice`, `Quot.sound` and `propext`.

It also recomputed all 17 source SHA-256 values (16 modules plus `Checks`) and
compared them with the final summary. All match. All 36 recorded commands exit
zero, including explicit Lake targets, root Lake build, and strict standalone
checks. The completed summary reports `passed: true` and `unchanged: true`.

The SHA-256 of the strict declaration-and-axiom output is
`1e69c2a2d4f58dfe797c5cb394de75367a38e88301c734cb36fab4eeb92bc73e`.
These are checks of this auxiliary packet. They do not prove the target
proposition in `Foundations.Target` or discharge the global theorem gate.

The four concrete consumer theorems check a disconnected positive-measure
node set, a nonconstant positive multiplier and a second-order zero, a moving
linear angular reading over a compact infinite set of marks, and equality at
a zero-order threshold. Their kernel closures are included in the same list.
