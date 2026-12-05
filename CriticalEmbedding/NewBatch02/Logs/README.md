# B02 compiler receipts

The successful final explicit Lake build, default build and strict axiom
check are recorded in `lake-1796487737122603852-{0,1,2}.log` and their JSON
manifest. The default root is a definition-only target, not the theorem.

The two direct-compiler manifests `1796487390027732918-manifest.json` and
`1796487573614745515-manifest.json` record full-import compilation and the
actual input hashes. The first includes the initial failed coercion proof in
HyperplaneFrame; the second contains its successful correction and consumers.
Lean's error recovery in that failed attempt reported `sorryAx`. It is absent
from every final successful axiom report and from the final source.

`initial-dependency-attempt.json` records the interrupted first dependency run
as exit 130, not success. The subsequent successful unchanged PulseRotation
profiler output was 11,750,454 bytes and is stored losslessly as
`1796487312892946975-CriticalEmbedding_Installation_PulseRotation.log.gz`.
Its uncompressed SHA-256 is
`5c042fb905033d4753989ed7e09f5ceaf9ce94c94cc74e8915143b7034069ca3`.
The corresponding original manifest retains the original uncompressed path.
`validation.json` at the parent directory maps this archived path explicitly.

All other log files are the complete raw output of the named actual attempt.
No failed or interrupted attempt is used as evidence of success. The later
Lake build independently revalidated the same original dependency chain.

## First publication readback and recheck

The first package was published as `39fa74c5c73065ee001b42b4e853d0925110895f`.
Its complete content and Git blob readback receipt is
`../first-publication-readback.json`. `post-publication-39fa74c5/manifest.json`
records ten actual exit-zero commands: the explicit target, the unchanged
default target, and eight strict direct-source checks. The final thirty-five
named axiom queries match the source exactly. Source hashes before and after
this run agree with the published source and the readback.

## Immersion and critical-seed adapters

The adapter chain has four direct-compiler runs, with complete raw logs and
source hashes in each manifest:

| Run | Actual result |
| --- | --- |
| `1796488844888599705` | HB1 strict success; initial HB2 ample proof stopped on elaboration and instance errors. |
| `1796489487762503852` | Corrected HB2, the pinned Gromov/OpenAmple dependency chain and HB3 succeeded; the initial HB4 proof stopped on a shadowed named argument. |
| `1796490057889693623` | Corrected HB4 and original reference seed imports succeeded; initial HB5 failed to unify two presentations of the extended tangent norm. |
| `1796490922955879087` | HB5 using the supplied metric's explicit fiber norm and the combined twelve-query check both succeeded under strict settings. All twelve queries contain only the three standard Lean axioms. |

The three failed attempts above are retained. Their error-recovery output
is never a successful axiom receipt. `../adapter-validation.json` ties each
of the six final source hashes to its actual successful command and keeps
the failed attempts separately. The later portable Lake verification is
stored in `adapter-prepublication/`: all eight commands actually exited zero,
including the 3092-job explicit target, the 2608-job unchanged default target
and six strict source checks. The exact twelve-query list and unchanged
source hashes are recorded in that run's manifest. None of these statements is a proof of
the manuscript's main theorem or of the formal input's universal existence.
