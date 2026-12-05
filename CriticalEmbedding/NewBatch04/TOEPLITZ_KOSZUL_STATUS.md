# Actual sphere Hardy completion, Toeplitz compression, and compact Dirac square

Eight producer sources contribute exactly 30 public declarations. Their
source-matched strict checks and four group native queries passed. The
combined `ToeplitzKoszulAll` and existing root entry build exited 0 in
4.094 seconds. A separate strict native process exited
0 in 2.399 seconds and returned all 30 expected names,
in order, with only standard Lean axioms. The import closures match before
and after each command. The full receipts, raw logs, source digests and
ordered names are in `TOEPLITZ_KOSZUL_MANIFEST.json`.

## Scope and exact objects

| Group | Public declarations | Proved output |
|---|---:|---|
| M4, three sources | 17 | Actual polynomial evaluation on the same probability sphere, exact L2 Gram/norm/injectivity, its closed image Hardy space, and a complex linear isometry equivalence with the original coefficient Hardy space |
| M5, three sources | 10 | Actual continuous-symbol Holder multiplication, orthogonal Hardy compression, operator norm at most the symbol sup norm, preservation by coordinate multiplication, and the same unitary's coordinate-shift intertwining |
| K6a, one source | 2 | The exact square of the same bounded Dirac operator, with its negative commutator-times-contraction-after-creation error |
| K6b, one source | 1 | Genuine compactness of that square minus identity in every positive complex dimension |

The sphere Hardy space is precisely the closure of the polynomial image
in the previously constructed probability L2 space. Its dense image and
coefficient isometry are proved, not supplied as premises. Density is not
claimed in all ambient sphere L2. The Toeplitz operator is the orthogonal
projection of the actual multiplier to that same closed subspace. The
multiplier's almost-everywhere formula is verified on Lp equivalence classes.

The compact error is

`D^2 - I = -sum_i sum_j mapL ([S_j*, S_i], C_i.comp W_j)`.

It uses the original normalized shifts, genuine Hilbert adjoints, and B03's
same actual exterior coordinates. CP16's published finite-right-factor
tensor theorem supplies compactness from the proved Hardy commutators;
there is no compactness premise or finite-dimensional Hardy assumption.
Its fixed source and full readback are in `CP16_CP17_REUSE.json`.

`KoszulCompact.lean` uses `set_option maxRecDepth 2048 in` only for its one
theorem, to elaborate the actual tensor term. Warnings remain errors in
the strict checks. Earlier failed elaborations and their exact logs are
preserved, together with `logs/k6b-elaboration-evidence.json`. The source
and actual axiom closure are independently checked in K6B_INDEPENDENT_AUDIT.md.

## Previous fixed publication

The fourth commit is `c84f8c4112ddd864677eb3af7bdbe5b2c76f29e3`.
All 86 changed files were read back completely with matching UTF-8 bytes
and Git blobs. An isolated snapshot with initially empty local build
artifacts contained 1316 fixed files: 992 foreign and 324 cumulative B04.
Its actual cumulative build completed 3244 jobs with exit 0 in 96.662 seconds.
The corrected additional audit query checked all 239 prior declarations,
exactly, with standard axioms only and exit 0 in 3.331 seconds. The initial
query's module-header incompatibility is retained as an actual failed
receipt; no published source was changed for that correction. All 1316
original file hashes remain equal. See READBACK_SPHERE_KOSZUL.json and
POST_SPHERE_KOSZUL_INDEPENDENT_AUDIT.md.

Only that completed snapshot's reproducible `.lake/build` directory was
removed after independent verification, reclaiming 72207874 file bytes.
Its original sources, full receipts and hashes remain available. The
cache-only operation is recorded in POST_SPHERE_CACHE_RECLAMATION.json.

## Open downstream work

K7 homotopy weights, normalized derivatives, the actual vacuum and the
completed harmonic kernel have separate preimplementation plans and are
excluded from these 30 declarations. General continuous-symbol Toeplitz
compact semicommutators still need the actual mixed-symbol and approximation
bridges. B03 retains generic Hilbert, grade/parity and multiplier-adjoint
producers. Original window 6 retains parity, Fredholm index and the
real-pencil assembly. The bundle obstruction and the global geometric
embedding theorem remain open. No fatal counterexample has been established.

The cumulative count after these 30 declarations is 269. This counts the
verified public definitions and lemmas in these owned modules; it is not
a proof of Theorem 1 and does not assert that all other owners' modules
have been compiled. The repository root still imports a target proposition
definition, whose successful build is recorded separately from proof completion.
