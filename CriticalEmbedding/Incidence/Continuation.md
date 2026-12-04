# Incidence continuation: actual construction leaves

This continues the published phase-one packet at `d554c5a9bbf660cbe0e7b1df6613220f6df82c35`.
The continuation began on actual main `30676dd7be8eb291d098ab7e43e70dc29ea32e38`
and has synchronized the Foundations continuation at
`2734904cf1c66bfe4403bc1f542aadd75517e29f`. Only
`CriticalEmbedding/Incidence/` is changed. The common entry point, Lake pins
and public DAG are not changed. The original three direct workers continue;
there are no descendants, new branches or scheduled tasks.

## Proved chain on common selected data

The following are Lean theorems with proof bodies, not proposition definitions.
They retain the same actual compact cores, scalar fields, material matrix and
copy weights wherever these are shared in the manuscript.

| Module | Actual conclusion | Fixed TeX location and remaining input |
|---|---|---|
| `IncidenceCover` | Finite buffered cover and compact shrinking; one positive thickening radius for all forbidden intersections, open buffers and a monotone total turnoff cost, valid at every smaller radius. | 639–641, 668–704. Starts with an actual open cover and compact cores. The radius argument treats empty members directly. |
| `ManifoldSiteCover` | Construct compatible metric internally on the compact Hausdorff charted material space; choose open buffers whose **closures preserve every finite incidence pattern exactly**. | 688–704. No extra `MetricSpace M`, global frame, connectedness or nonemptiness hypothesis. |
| `SiteCutoffs` | One family of actual smooth nonnegative functions, one on its original cores, with closed supports inside eligibility/strength buffers; all empty core intersections persist on closed supports. Same-color closed-support counts are bounded by the number of colors. Repeated targets form one smooth amplitude; at each covered point some actual `w_i * z_i` is nonzero. | 693–719, 725. Eligible labeled compact cores and the color assignment are inputs. It does not construct a colored refinement from the host dimension bound. |
| `CommonCover` | From the same receiving core and bad-copy cores with empty common intersection, construct one family of incidence-preserving buffers. Complements of those same closed bad buffers cover the whole closed receiving buffer. Choose **one** smooth copy partition before quantifying over **every** later supported coefficient. | M2, 681–719. `Option κ` indexes the receiving core (`none`) and the bad-copy cores (`some c`); two copies specialize to M2. |
| `GoodCopyPartition` | Exact global reconstruction of each supported coefficient by that fixed partition; smooth pieces have their entire closed supports in their good regions. Strength-C plateaus yield exact weighted reconstruction. | 705–719, 2122–2132. The chosen good regions and actual plateau identities remain explicit inputs. |
| `BoundaryConsistency` | On the actual boundaryless material manifold, a differentiable nonnegative cutoff has zero differential at its zeros. The same `φ + ρ F` agrees with `φ` to first order there, including arbitrary zero-pattern boundaries. Positive `ρ` preserves fixed-value first-jet freedom in the same variation family. | 390, 489–511, 636–641. Uses genuine `mvfderiv`, not a formal stand-in for a cotangent vector. |
| `FlagSecondJets` | Actual smooth chart-polynomial fields with prescribed value, first derivative and symmetric Hessian. Recentring changes coefficients inside a fixed chart/bump family. A fixed nonzero scalar reading is varied through one true free slot. One finite collection of chart plateaus covers the whole compact manifold, including the empty case. | 388–390, 639–641. The same finite parameter space is finite-dimensional; this is not Sard or a generic Morse election. |
| `FiniteJetFamily` | Fix one finite atlas and parameter array before the material point. Its actual globally smooth finite sums realize every slot's second jet simultaneously in a covering chart, and every slot's actual value and cotangent vector simultaneously. The same family realizes positive-cutoff rewrites at fixed values and is affine along parameter lines. | 388–390, 456–462, 636–641. No global frame is introduced. Parameter-by-material joint smoothness and the generic election are separate subsequent obligations. |
| `SparseNull` | Real symmetric-product congruence under the same rectangular P; exact zero-product criterion; support of both factors; signed semidefinite congruence criterion; spectral construction of a factorization for every real indefinite symmetric matrix of rank at most two. | 363–365, 539–547. Rank and evaluated-null conditions refer to the same actual matrix. |
| `ShortNullReduction` | For signed semidefinite nulls, the actual range lies in the supported first kernel, hence has rank at most one when that kernel does. Combine both signs and the indefinite case to factor every short null. With the union-of-supports kernel bound, a nonzero anchor selects one common first factor for the whole relation family, including zero relations. | 363–365, 539–547. The actual rank-at-most-two and supported-kernel dimension conditions remain inputs supplied by the raw tests. |
| `AlgebraLemmas`, `PairPayment` | Five private moments determine all five coefficients; exact normalized quintuple and triple tensor identities; explicit pair payment with only `ac + bd ≠ 0` as denominator condition. | 528–536, 798–833. Material primary covectors may coincide or vanish. |
| `PulseReservation` | Injectively allocate every donor name around one prescribed pulse slot, including zero donors. A positive quadratic stock margin implies room for this allocation. | 407–448. The full stock margin still needs its numerical proof; this is not Theorem 1's dimension threshold. |
| `CodeDistance` | One explicit rectangular Vandermonde code at integer nodes has every maximal row minor nonzero. For this same matrix every nonzero input has at least `k-m+1` nonzero output coordinates; with `k=m+12` this is thirteen. | 586–590, 752–755. This constructs the constant linear code, not the later detector vectors chosen on the true relation graph. |

## First unclosed implications

The first geometric implication is still **TeX 361–365**: construct a single
common tuple of actual smooth scalar fields, after the fixed numerical data,
which satisfies the raw sparse exclusions and the union-of-short-supports
loss-two exclusions on every permitted layout and every material point.
The exact existing candidate predicate consumed here is
`CriticalEmbedding.Incidence.FixedPlaneRankExclusion n P rows publicBlocks unrelated`
in `Interfaces.lean`. Its conclusion is formal rank at most two when the
evaluated relation vanishes and at most `3*n` genuinely unrelated coefficients
are nonzero. The missing producer must choose the scalar-family parameter
**before** all layouts, marked points and coefficient tuples. Pointwise jet
surjectivity alone does not prove this quantified statement.

For the continuation's preferred coverage chain, the first remaining producer
is **TeX 668–677**: from the countable smooth hosts of dimension at most `d-1`,
construct the finite eligible labeled compact cores with at most `d` colors
and pairwise disjoint same-color cores. The proofs above start from those
cores and construct the actual common buffers and smooth amplitudes. The
radial simplex argument, host dimension bound, actual baseline line and its
smooth local representatives are not inferred merely from compiling these
consumers.

The two-copy common-cover theorem does not assume a partition with the desired
conclusion: it constructs the buffers, proves their good complements cover the
closed receiving region, and invokes the pinned Mathlib partition existence
theorem. Its remaining incidence hypothesis is exactly the original compact
core intersection being empty, which M2 must supply from baseline classification.

## Actual checking and replay

Before this checkpoint the actual remote Reference continuation was also
synchronized at `63c2e913b473876c1bbf22be22d35852e18e70cf`; all 53 changed
files were fetched at that exact commit and checked against their Git blobs.
The subsequent Correction and Coefficients continuations were then synchronized
at `0577312e4abd5a7891a4d02c24dfb2584d6b885b`: all 127 changed files were
fetched and blob-checked, and both the root build and this standalone audit
were actually rebuilt successfully on that parent.

The fixed runtime is Lean 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib remains
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and the reusable export remains
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The unchanged root manifest is
the same pinned manifest as in the first packet.

`StandaloneAudit.lean` imports the proved leaves directly, without importing
the public entry point, and prints axioms for their actual theorem constants.
It also checks nonempty material with an empty copy index, empty material with
an empty index, zero donors, and coinciding material covectors. The source
and isolated-import receipts are retained under `logs/`; earlier failed build
attempts remain labeled with their real nonzero exits. No successful retry
retroactively changes those failure receipts.

With the pinned Lake dependencies present, run from the repository root:

```bash
lake build
lake build CriticalEmbedding.Incidence.StandaloneAudit
lake env lean -j1 CriticalEmbedding/Incidence/StandaloneAudit.lean
python CriticalEmbedding/Incidence/verify_continuation.py --label replay
```

Every newly claimed public theorem is audited; only `propext`,
`Classical.choice`, and `Quot.sound` occur (the pulse-allocation proofs need
only the first and third). Exact commands, source hashes, raw outputs and
exit codes are recorded in the logs. The default root `lake build` still
checks the existing root target: it is not a proof of the main existence
theorem. No `#print axioms` of a proposition definition is presented as such
a proof. The full Theorem 1 release gate remains open.

This checkpoint has 14 modules of proved leaves: 83 public theorem constants
and six private helper theorems. The actual audit prints 89 axiom lists and
checks four empty/degenerate interface examples. The prepublication replay
compiles the full owned import closure of 17 Lean files individually, as well
as the root and audit Lake targets, with every command exiting zero and all
source hashes unchanged during the replay. See
`logs/continuation-prepublish.json` and `logs/standalone-audit.log`.

## Continuation after a checkpoint

A publication is a durable checkpoint, not a stopping condition. Work continues
on the same fixed global finite jet family, short-null common-factor reduction,
copy-strength derivative boundaries, and further constructive leaves. New
modules are added to the audit only after their source and isolated consumers
actually compile. Public integration still awaits the coordinator's interface
freeze; standalone proofs continue independently of that freeze.
