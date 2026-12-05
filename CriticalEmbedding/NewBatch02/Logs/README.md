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
