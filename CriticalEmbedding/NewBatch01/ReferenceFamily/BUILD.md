# Reference-preserving ordinary families

The author build covers two production sources and two public theorems in
`CriticalEmbedding.NewBatch01`. Each production source compiled under Lean
4.35.0 with `-j1 -DwarningAsError=true`. Each query imported its freshly
compiled source, ran `#check @…` and `#print axioms …`, and returned exactly
`propext`, `Classical.choice` and `Quot.sound`.

| Production source | Public theorem | Successful source | Successful query |
|---|---|---:|---:|
| [Chart.lean](Chart.lean) | `exists_reference_preserving_submersion_family` | 4.202 s, exit 0 | 2.332 s, exit 0 |
| [Quadratic.lean](Quadratic.lean) | `exists_reference_preserving_quadratic_family` | 2.223 s, exit 0 | 2.021 s, exit 0 |

The first Chart compilation exited 1 with three elaboration errors. The
proof passed explicit parameters to the implicit `finrank_prod` lemma and
used field notation on two neighborhood-membership proofs. Rewriting with
`finrank_prod` and combining the filters with `filter_upwards` fixed those
three lines. The first Quadratic compilation passed. Both successful runs
emitted no source diagnostics. [Original Chart failure](Logs/reference-family-chart-first-attempt.log)

| File | SHA256 of source | SHA256 of compiled object |
|---|---|---|
| Chart | `4377ef33541b57df041638358b2358fccdb0bfc57fc34ff88aae18fb65b689bb` | `b17d7ae8a04323aa2d09302b1de55b16f7e9852c3930f853873ef13aef7b72ad` |
| Quadratic | `81ad394f455fba48c7b91bfabe93a4097b463df067b9cdeee733f16a201cb60e` | `f68c632f55b13bf00a814259aeb31856641fe0d618fb5f07f6bd48a0ee8bea72` |

The verbatim command records include the input hash, command, working
directory, UTC timestamps, elapsed time and exit status.

| Theorem | Exact query input | Source run | Kernel output | Receipt |
|---|---|---|---|---|
| Chart | [Query](Logs/ReferenceFamilyChartQueries.lean) | [Strict log](Logs/reference-family-chart-strict.log) | [Query log](Logs/reference-family-chart-axioms.log) | [Receipt](Logs/reference-family-chart-receipt.json) |
| Quadratic | [Query](ChecksQuadratic.lean) | [Strict log](Logs/reference-family-quadratic-01.log) | [Query log](Logs/reference-family-quadratic-axioms-01.log) | [Receipt](Logs/reference-family-quadratic-receipt.json) |

The author receipt hashes are
`813b71b4c3ab369421f536ac5692dfd064be7080883f808c29a1a30e67a96fc5`
and `ccee12220ac1486881757c4db90eb5b10949679972fe6684af002e74df861882`,
respectively. The P04 source, producer build log and imported object are
recorded separately. [Original dependency receipt](Logs/original-implicit-receipt.json)

At the author handoff, independent verification and the aggregate canonical
Lake gates were pending.

## Completed independent and canonical verification

The independent auditor freshly compiled Chart and Quadratic and queried
both exact declarations in three commands taking 8.279 seconds, all exit 0.
The prerequisite was the original verified P04.SmoothImplicitPatch object;
neither target object was reused. Its receipt SHA256 is
`cc0a9cc8364ba903104797184dc873f302d9b34c2db6647c778ac64c3a4f478e`.
The raw full query SHA256 is
`39e31c9c641bb161bef2f2507a14f9fc82ae1aa3001cbe44a809e9be546a07cb`.

| Canonical gate | Actual result | Seconds | Raw log SHA256 |
|---|---|---:|---|
| Explicit All and Checks | exit 0; 2496 jobs | 13.563958 | `11223c24fa66d0d0a004dc697510dd773e19757a35928f5afffbe63b8738cfb6` |
| Default lake build | exit 0; 2608 jobs | 1.653516 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Fresh strict two-name query | exit 0; both exact declarations | 2.778179 | `39e31c9c641bb161bef2f2507a14f9fc82ae1aa3001cbe44a809e9be546a07cb` |

The canonical receipt is ../Logs/lake-reference-family-01/receipt.json,
SHA256 `fdf05918f198847097695a60ff990cca5ef5749b0419dcb6da2c618febb05362`.
All 10 recorded project source/configuration inputs were unchanged. Each
exact public declaration has only propext, Classical.choice and Quot.sound.
The independent and canonical two-name query outputs are identical bytes.

## Domain and differential contract

The given reference germs imply dR composed with dσ is zero and dΨ
composed with dσ is the identity. For an arbitrary target (f,z), first
lift f through the actual surjective dR, then correct its Ψ-reading by
a tangent vector in the image of dσ. This proves surjectivity of the
paired derivative. The actual finite dimension equality then proves
bijectivity. No paired derivative inverse is supplied as a hypothesis.
The existing original implicit-branch theorem produces joint smoothness,
and actual uniqueness identifies the chosen family with σ on its entire
reference angular neighborhood.

The uniqueness equivalence classifies x in X for each prescribed z in W.
It does not assert that every zero of R in X automatically has Ψ(x) in W.
Only the reference slice is analytic. The actual physical equation, its
identification with corank two, and its allowed-direction normal
surjectivity remain upstream. ReferenceSublevel, RadialImmersion,
GramCoefficients and RadialMeasure are excluded from this two-source scope.
