# TL2 model-product notation repair

The first actual Lake attempt exited 1 after 30.18 seconds. The five source
files and the unchanged runner were archived before that command. Its receipt
is `Logs/physical-tensor-first/receipts.json`, SHA-256
`ea486c5238cae9007f99ae6245de6f761ed5f9bb904efbfbe66f9ae4bf42aaf9`.

The only errors were at PhysicalTensorExtension.lean:32:18 and :52:33:
Lean reported `Unknown identifier «IM».prod`. The local notation `IM`
denotes `𝓘(ℝ,D)`, but the unparenthesized dotted text was parsed as a
qualified identifier rather than as a field applied to that notation.
Both occurrences now read `(IM).prod`. The occurrence in the public
conclusion changes its concrete token sequence. The intended product model
remains the original `ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,Form)`; no carrier,
smoothness order, assumption, quantifier or mathematical output changes.
The original registered plan is retained unchanged.

The first Lake also built PhysicalTensorSupport with two deprecation
warnings for `if_pos` and `if_neg`. Their existing replacement names are
`ite_eq_left` and `ite_eq_right`. Those two proof terms and the corresponding
one proof term in PhysicalTensorExtension now use the replacement names.
No linter or warning policy was disabled. The residual-germ and supported
residual modules built in the first attempt, but the complete check target
and fresh strict processes had not yet passed.

The exact five-source before/after hashes and all permitted substitutions
are in `Logs/physical-tensor-syntax-repair.json`. Root checked that only
these five occurrences changed across the two files and that the other
three files remain byte-identical. The original failure and deprecated
terms remain in the pre-command snapshots and raw Lake output. Actual
success is recorded only by a later completed Lake/strict receipt.
