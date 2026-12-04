# Endpoint proofs and verification

## Current proof continuation

[CONTINUATION_NEXT.md](CONTINUATION_NEXT.md) records the same actual scheduled
history, its finite installation splice, fixed-chart residuals, and physical
prices selected before the correction allowance. The explicit audit now checks
95 proved theorems and separately lists eight data constructions or predicates.
[CONTINUATION.md](CONTINUATION.md) retains the preceding physical-series packet
and uniform arithmetic inventory. `SeriesEndpoint`, `PhysicalSeries` and
`DerivativeSeries` now prove smoothness, global embedding and the exact original
metric for the same explicit sum in the critical target. Their actual-sequence
inputs are still geometric construction obligations; no unconditional theorem
of type `PrescribedMetricTarget` is claimed. `ContinuationChecks.lean` audits
the individually proved declarations without changing the public entry.

The record below describes the already published first packet and its historical
validation. It is retained rather than restarted as a new inventory.

This directory belongs to window 10. The paper is fixed at commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The first inspected Lean main was
`9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`. The public DAG and interfaces remain
unfrozen. These files are a proposal and independently checked local deductions;
they do not export a proof of `CriticalEmbedding.PrescribedMetricTarget`.

## Review package

- [BLUEPRINT.md](BLUEPRINT.md) splits E01–E03 and maps the incoming dependencies.
- [PROOF_ANALYSIS.md](PROOF_ANALYSIS.md) lists the numerical requirements behind
  manuscript line 3720, the order of quantifiers, and the first unclosed inputs.
- [INTERFACES.md](INTERFACES.md) spells out the proposed Lean consumers.
- [REUSE_AUDIT.md](REUSE_AUDIT.md) identifies exact upstream declarations,
  revisions, licenses and the scope of each available build receipt.
- [AUDIT.md](AUDIT.md) independently checks the statement, empty source, same
  witness, disconnected source, hidden hypotheses and axiom scope.

The main statement and definitions stay in Foundations. This directory does not
modify Lake, the public import, the public DAG, or another window's files.

## Checked deductions

`InterfaceChecks.lean` derives injectivity of the actual differential from the
positive prescribed metric, combines smoothness/global injectivity/exact metric
for the same map, and constructs the empty-source witness. These are thin
adapters to the three corresponding proved Foundations phase-one declarations
published at `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`. The nonempty-source
map and its global injectivity are still upstream inputs. Compilation of these
deductions is evidence about these implications, not evidence that those inputs
exist.

`DimensionChecks.lean` proves two particular integer fees for `n ≥ 30000`, proves
the Schur fee implications from an explicit loss budget, and combines a fixed
finite list of already established tails. It also bounds a dyadic integer
overestimate for the pencil dimension. Neither 30000 nor the dyadic threshold
is asserted to be the threshold for Theorem 1.

`LogarithmicChecks.lean` relates the exact real logarithm/ceiling formula in the
paper to that integer overestimate. Its five deductions have compiled and
passed the axiom audit. They prove the
exact logarithmic comparison and the numerical Schur budget conditional on a
specified uniform square-root bound. The source of that geometric bound remains
upstream; neither numerical threshold is the full theorem threshold.

## Open inputs for the coordinator

The actual closed list of dimension-only predicates and their coverage of the
construction are not yet implemented. In particular, a proof of the uniform
absolute bound on `J`, over every eligible mark, is needed before the Schur
budget can be produced. A separate input must construct one physical sequence
whose one smooth limit has vanishing original residual and the two strict
height reserves. These require the corresponding G/C/S/P/I/Q/L declarations.

The three elementary geometric bridges can now be reviewed against Foundations
and Convergence. Changes to the shared signatures, Lake and public DAG require
the coordinator's freeze. No conditional assembly lemma is the proposed final
theorem.

## Validation scope

Raw logs are in `validation/`. The initial cache attempt exhausted shared disk
space and failed; its log is preserved. Subsequent checks used the pinned Lean
binary and the completed artifacts of the exact dependency revisions. The
versioned lakefile and manifest were not changed.

The actual default `lake build` completed successfully (2608 jobs). Its public
entry only imports the target definition and dependencies. The explicit
`lake build CriticalEmbedding.Endpoint.AxiomChecks` also completed successfully
(3327 jobs). A separate `lake env lean -j1` invocation then printed the axiom
closures of all 17 proved helpers: each is a subset of `propext`,
`Classical.choice` and `Quot.sound`. The independent public-entry compile also
exited 0. See `validation/lake-build-endpoint.log` for the current source hashes.

The final project gate still requires a proved unconditional theorem of type
`PrescribedMetricTarget`, its integration into the public entry, and an axiom
audit of that theorem and its entire proof dependency closure. The successful
build of a target definition and these helper theorems does not meet that gate.
No such main theorem is declared here.

## Publication and continuation

The first packet was published as
`29aa23ca8817ef803ae45b3dfb2bfd2b4015fd66`, on synchronized main
`62a455e528d6780822d5c4f66cdec69dae439cee`. All 22 published files were then
fetched individually and verified byte-for-byte and by Git blob. The source
files materialized from those responses passed the default build, explicit
Endpoint build, individual compilation of all four Endpoint Lean files, and
independent public-entry compilation. The raw receipt is
[postpublication-build.log](validation/postpublication-build.log).

[The Issue #1 handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7416574877)
requests review of the concrete dimension-only condition table and its
construction coverage, the uniformly absolute C04 bound, and the same physical
limit supplied by Convergence. The coordinator review at the synchronized
parent explicitly retains phase one and prohibits shared proof integration on
the strength of those proposals. The public DAG remains unfrozen. The next
proof-producing inputs are stated in the blueprint and proof analysis; no new
assumption or placeholder theorem replaces them.
