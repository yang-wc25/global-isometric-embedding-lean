# Publication and full readback: first group

Published on main as
`d75ef15b3be1ffb308fd2a1b7c8320c2634090d1`, parent
`d3e8ba0e8e62c52473125ca63c3c8f55901abd39`, tree
`cb1023d691c00d403f7d65a5a6d81e8e89c76fbf`.
The update used exactly that parent as expected_sha and force=false.
The compare API confirmed one commit and 64 added files, all under
CriticalEmbedding/NewBatch06/. No branch or other owner's path was changed.

The immutable commit's 64 files were fetched in full and compared with the
actual submitted UTF-8 contents and their Git blob hashes. The ten Lean
source files and final build/axiom logs preserve their exact bytes.
The cache-download progress log originally contained carriage returns;
the text serialization normalized those line endings. That difference is
explicitly recorded in logs/cache-signature-serialization.json, and the
original bytes remain reconstructible from logs/cache-signature-original.base64.
It does not affect any source or proof/build result.

For independent postpublication compilation, the actual downloaded files
were put into a fresh repository snapshot alongside 691 verified public
baseline Lean/configuration files, with a separate initially empty local
build directory and the same pinned dependency cache. The downloaded
verify_first_batch.py then ran the following actual commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.065 s |
| lake build CriticalEmbedding.NewBatch06.Checks | 0 | 32.226 s |
| lake build | 0 | 6.618 s |
| lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch06/Checks.lean | 0 | 4.186 s |

All ten source hashes were unchanged. The final fresh process printed 60
theorem axiom reports, whose union remains exactly propext, Classical.choice
and Quot.sound. The complete machine-readable receipt is
first-publication-readback.json; the full command outputs are under
logs/20261205T171218.600047Z-postpublication-d75ef15/.

This closes only the first helper-group publication/verification checkpoint.
The global embedding theorem is still open; later physical and spectral
consumers have separate verification records.

## Second group: published, fully read back and rebuilt

Published on main as `af9b4fe67dd755247e8c2466f095686384d8de0a`, with
parent/expected_sha `a249026dce380858371e56fe2700fc467569c6f2` and tree
`2d01fdec79884a71d33632cb319045ffe83e3e2c`; force=false succeeded.
All 41 changed files are inside CriticalEmbedding/NewBatch06/ and match
their complete downloaded contents and Git blob hashes. All submitted
bytes, including historical logs, were preserved in this second payload.

The independent downloaded snapshot contains 904 verified public baseline
source/document files and 100 cumulative owned files read back from the
two immutable publications. It began with an empty local .lake/build and
used only the pinned shared package cache. The downloaded second verifier
then completed all four actual commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.065 s |
| lake build CriticalEmbedding.NewBatch06.ContinuationChecks | 0 | 50.816 s |
| lake build | 0 | 7.201 s |
| strict Lean ContinuationChecks | 0 | 3.492 s |

All six checked source hashes agree before and after. The fresh audit
prints 35 declarations' axiom reports, with only propext, Classical.choice
and Quot.sound. See second-publication-readback.json and the complete
logs/20261205T174147.014378Z-postpublication-af9b4fe/ outputs.
Further spectral, compatibility and physical-election consumers continue
with their separate actual checks; this checkpoint is not the global theorem.

## Third group: published, fully read back and rebuilt

The third commit is `6956dcbb70a8aac73a281b83a940c283be57aab1`, parent and
expected_sha `b4664b32c378f24a97842aee77c39a096b313f22`, tree
`55f9519da245a5583e14fcb8a39ceb44c6cc174b`. The force=false update succeeded.
Its 26 changed files were read back in full and match the submitted bytes
and Git blob hashes. The parent/child compare is exactly the owned allowlist.

The actual downloaded snapshot has 995 verified public baseline files and
120 cumulative owned files, with an initially empty local build directory.
The downloaded verifier completed all four postpublication commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.064 s |
| lake build CriticalEmbedding.NewBatch06.SpectralConsumersChecks | 0 | 40.299 s |
| lake build | 0 | 7.026 s |
| strict Lean SpectralConsumersChecks | 0 | 2.236 s |

All three source hashes stayed fixed, and the fresh audit has exactly six
expected signatures and six standard-three-axiom reports. Complete evidence
is in third-publication-readback.json and
logs/20261205T181130.460156Z-postpublication-6956dcb/.
This publication does not include the later compatibility/election or
Hessian-realization adapters. Their verification continues separately.

## Fourth group: published, fully read back and rebuilt

The fourth commit is `390285f369f4e53786cd272ccb2609dba6b7e463`, parent and
expected_sha `4c15bdc83fef604e1c24cfa37496c17e6ca54516`, tree
`aac0239bfe95fc904c16533c804c7cde99b46652`. The force=false update succeeded.
All 37 changed files were downloaded in full and match the exact submitted
UTF-8 contents and Git blob hashes. The compare API reports precisely one
commit and the 37-path owned allowlist, without any other-path changes.

The actual downloaded snapshot contains 1086 verified public baseline files
and 151 cumulative owned files. Its local build directory was initially
absent. The downloaded verifier then performed the complete actual sequence:

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.064 s |
| lake build CriticalEmbedding.NewBatch06.PhysicalElectionChecks | 0 | 57.715 s |
| lake build | 0 | 6.369 s |
| strict Lean PhysicalElectionChecks | 0 | 2.729 s |

All five source hashes stayed fixed. The fresh process printed exactly
twenty expected signatures and twenty standard-three-axiom reports.
The complete downloaded build evidence is archived in
`logs/20261205T183341.710349Z-postpublication-390285f/` and
`fourth-publication-readback.json`. This is the physical compatibility and
plane-election checkpoint only; later realization and opened-root consumers
continue with separate exact verification scopes.

## Fifth group: published, fully read back and rebuilt

The fifth commit is `44cbd33f690da29e857d2129bd506921b178a64b`, parent and
expected_sha `0a9f473ff233d8252602e940b5ceeca2d47ff7d8`, tree
`c0da96777867ac8a438dec2cc65fcaea68b0b4bb`. Its force=false update succeeded.
All 37 changed files were downloaded in full, with matching exact UTF-8
contents and Git blobs. The compare API reports one commit and precisely
the 37-path owned allowlist.

An earlier candidate's update returned a GraphQL service error. Reading main
and comparing histories showed that another owner's commit had advanced
from the expected parent, and that the candidate had not entered main.
The new external sources were synchronized and the tree/commit rebuilt on
that observed parent. The failed attempt and complete observed comparison
are retained in logs/fifth-publication-first-cas-attempt.json; no force push
or branch was used.

The actual downloaded snapshot contains 1157 verified public baseline files
and 182 cumulative owned files, starting without a local build directory.
Its downloaded verifier ran the following actual commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.065 s |
| lake build CriticalEmbedding.NewBatch06.PhysicalRealizationChecks | 0 | 102.378 s |
| lake build | 0 | 5.838 s |
| strict Lean PhysicalRealizationChecks | 0 | 2.024 s |

All six source hashes stayed fixed. The seven exact signatures and axiom
lists matched again, with only the three standard axioms. Full evidence is
in fifth-publication-readback.json and
logs/20261205T184822.467048Z-postpublication-44cbd33/.

## Sixth group: published, fully read back and rebuilt

Commit `34763f93c4340e6be3fc2671ea75a0f039c7e28b` has parent and
expected_sha `2e634036ced75121993cd076e259f9daaaa3280b` and tree
`4b1cbf72f8549692e2e7e50f0a51c046c47b9a73`. The force=false update
succeeded. All28 changed files were fetched in full, with exact UTF-8 and
Git blob equality. The one-commit comparison equals the owned allowlist.
The first unsuccessful candidate was not on main: another owner's commit
advanced the expected parent. Its exact error, observed head and diverged
comparison are retained in logs/sixth-publication-first-cas-attempt.json.
The publication was rebuilt on the observed main without force or branch.

The actual downloaded snapshot contains1186 verified external baseline
files and204 cumulative owned files, with an initially absent build
directory. The downloaded verifier actually completed all four commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.064 s |
| lake-explicit | 0 | 107.011 s |
| lake-default | 0 | 7.213 s |
| strict-axioms | 0 | 2.224 s |

All four source hashes stayed fixed. The exact three signatures and three
axiom reports match, with only propext, Classical.choice and Quot.sound.
The complete immutable output is in
logs/20261205T190936.936090Z-postpublication-34763f9/ and
sixth-publication-readback.json. This is H4/H5/H6 only; later continued-root,
regularity and common-parameter-window consumers retain separate checks.

## Seventh group: published, fully read back and rebuilt

Commit `b74fc0943d1597a7ea45ca996b894b68a3b8a6b0` has parent and
expected_sha `bab014fc980a6f2af239e6cc263ece892078a5d0` and tree
`930f222dd3cd32f593b94fbe11bde632395720a4`. Its force=false update
succeeded. All29 changed files were fetched in full with exact UTF-8 and
Git blob equality; the one-commit comparison equals the owned allowlist.

The actual downloaded snapshot contains1215 verified external baseline
files and227 cumulative owned files, with an initially absent build
directory. Its downloaded verifier completed all four actual commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.065 s |
| lake-explicit | 0 | 79.181 s |
| lake-default | 0 | 6.294 s |
| strict-axioms | 0 | 2.071 s |

All four frozen source hashes stayed fixed. Exactly four signatures and
four transitive axiom reports matched, with only the standard three axioms.
The complete raw output is in
logs/20261205T191832.678173Z-postpublication-b74fc09/ and
seventh-publication-readback.json. Later regularity, common-window and
physical-reading consumers are not counted in this group's four names.

## Eighth group: published, fully read back and rebuilt

Commit `90cdafb3ad620b7bfffa44d2221b8705de9a9507` has parent and
expected_sha `5141253d4fad314a0e434eb17ea376110eb2055b` and tree
`cb46ef0dcd72785c88fd9220541d50895a6eb592`. Its force=false update
succeeded. All27 changed files were fetched in full with exact UTF-8 and
Git blob equality; the one-commit comparison equals the owned allowlist.

The actual downloaded snapshot contains1260 verified external baseline
files and248 cumulative owned files, with an initially absent build
directory. Its downloaded verifier completed all four actual commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.065 s |
| lake-explicit | 0 | 24.443 s |
| lake-default | 0 | 5.850 s |
| strict-axioms | 0 | 2.073 s |

All three frozen source hashes stayed fixed. Exactly three signatures and
three transitive axiom reports matched, with only the standard three axioms.
The complete raw output is in
logs/20261205T193438.390022Z-postpublication-90cdafb/ and
eighth-publication-readback.json. Later same-root windows, actual spectral
reserves and the physical-family producer are outside this three-name scope.

## Ninth group: published, fully read back and rebuilt

Commit `3f9eb1faca0aa9a9734f0cdad00ed13659d7f339` has parent and
expected_sha `239525aa85eddb4a3c1dcd0d220c53b2c5295433` and tree
`1cd753133d0ea1a909b1e34dcb7cbf94e302c05e`. Its force=false update
succeeded, with no failed CAS attempt. All32 changed files were fetched
in full, with exact UTF-8 and Git blob equality. The one-commit comparison
contains exactly the32 owned paths. The independently audited payload
SHA-256 is `631432259b9950d09c7fb3790d3f7933c9197214426a9fe16c1134732237570a`.

The actual downloaded snapshot contains1326 verified external baseline
files and274 cumulative owned files, starting without build outputs.
Its downloaded verifier completed all four actual commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.066 s |
| lake-explicit | 0 | 100.161 s |
| lake-default | 0 | 5.833 s |
| strict-axioms | 0 | 2.020 s |

All three source hashes stayed fixed. Exactly two complete signatures and
two transitive axiom queries matched, with only the standard three axioms.
Full evidence is in ninth-publication-readback.json and
logs/20261205T195452.103737Z-postpublication-3f9eb1f/. This verifies H14/H15
only. Later physical bounds, root reserves, complete frame certificates,
smooth times and arithmetic conditions keep separate exact-name scopes.

## Tenth group: published, fully read back and rebuilt

Commit `f0f965ac118b79ad2f1ed8d42d93ccee5dee058b` has parent and
expected_sha `65098f81cc11a8cfa7ca03aca12137fb846bb605` and tree
`753c4597bf4f256aca26f0a451ad052c4945f171`. Its force=false update
succeeded without a failed CAS attempt. All28 changed files were fetched
in full with exact UTF-8 and Git blob equality; the one-commit comparison
contains exactly the28 owned paths. Payload SHA-256 is
`596bf90cb66abdb0c803a5bba26f22d52ddd8d346177fcb966e0fd67d71c5242`.

The actual downloaded snapshot contains1364 verified external baseline
files and296 cumulative owned files, starting without build outputs.
The downloaded verifier completed all four actual commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.065 s |
| lake-explicit | 0 | 25.705 s |
| lake-default | 0 | 7.091 s |
| strict-axioms | 0 | 2.027 s |

Both source hashes stayed fixed. Exactly one complete signature and one
transitive axiom query matched, with only propext, Classical.choice and
Quot.sound. The complete raw evidence is in tenth-publication-readback.json
and logs/20261205T200741.424872Z-postpublication-f0f965a/. Its result
SHA-256 is `ba0b963dbdf318fc0940da082b886f0578b4a96f23e75af99279fab3e092f06f`.
This verifies H16 only. The root default build still defines the unrestricted
main theorem proposition; it does not prove Theorem1. Later consumers retain
separate exact-name verification scopes.

## Eleventh group: published, fully read back and rebuilt

Commit `e19957e9f5d92c1286939be12f3b3b935d4cffa4` has parent and
expected_sha `72b57b61356d763029a4da446841def3339f924e` and tree
`4a4d702055f3602e347d5b358580aef9dad9ab63`. The force=false update
succeeded without a failed CAS attempt. All28 changed files were read back
in complete UTF-8 with exact Git blob equality; compare equals the28 owned
paths. Payload SHA-256 is
`4609624e5c7d8a88550f43a693177715eab29943411cfcdcbf6ed2a2dbccd4a7`.

The actual downloaded snapshot has1446 verified external baseline files
and318 cumulative owned files and began without a build directory. The
downloaded verifier executed all four commands:

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.064 s |
| lake-explicit | 0 | 110.080 s |
| lake-default | 0 | 6.399 s |
| strict-axioms | 0 | 2.022 s |

Both frozen source hashes stayed unchanged. Exactly one full signature
and one transitive axiom query matched H17, using only propext,
Classical.choice and Quot.sound. Full raw evidence is preserved in
eleventh-publication-readback.json and
logs/20261205T203513.108912Z-postpublication-e19957e/. Result SHA-256:
`51c3b8123930c8d8e8bbfdd06d48544538b1093030107dc4696782b27853faa7`.
The root default target still only defines the unrestricted main theorem
proposition. Later complete-frame, smooth-time and arithmetic consumers
retain separate verified scopes; none is counted by this single H17 query.


## Twelfth publication: actual downloaded retry passed

Commit `7170a6bf73ce656de91a95354f95de7cc25feb16`, parent/expected SHA
`1bab1f1209b54ac018f4109d68e10d187b5d16bd`, tree
`f16603757e8a6359738bd9d1dc3e4da994444b5c`, non-force CAS succeeded.
All 78 changed files were read back as full UTF-8 and exact Git blobs; the
parent comparison contains exactly those 78 paths (ahead 1, behind 0).
The downloaded snapshot contains 1503 verified external files and 389
actual downloaded owned files, excluding unpublished production.

The first postpublication run failed with ENOSPC: only versions succeeded;
the partial explicit-build log did not durably establish a final status.
Default/strict did not run. Its original logs and separate storage failure
receipt remain failures. Own caches were copied byte-for-byte to `/tmp`,
with file-set, size and SHA256 checks before replacing paths by symlinks.
The retry used a new empty build target and the actual downloaded verifier.
It did not reuse the failed build products.

Retry logs: `logs/20261205T205617.709489Z-postpublication-7170a6b-retry/`.
Actual versions / explicit Lake / default Lake / strict native queries:
all exit 0, elapsed 0.114 / 149.256 / 6.198 / 2.327 seconds.
Ten signatures and ten actual axiom queries contain only Classical.choice,
Quot.sound and propext. All nine source hashes stayed fixed. Historical E1
full public declaration and proof suffix are identical; E2 and H6 remain
byte-for-byte unchanged, checked before and after.
Result SHA256: `48d18317f060c23ad91ba9208b7b5e09a5e52970ea8e0a2bca94b62cbbf08b34`.
This validates the seven new results and three established consumers in
this release scope. The unrestricted PrescribedMetricTarget / Theorem 1
is still unproved; the default target's proposition definition is not a
proof of that theorem.


## Thirteenth publication: downloaded empty-build verification passed

Commit `45d03991ff271ea8a7619afaffdba39ebe4a971e`, exact parent/expected SHA
`dba769b24b3f0da4dfdc4e3f36ea91ba9aaad533`, tree
`9f1ebbd0e6721289573c68dc09c5089b3e26d85f`; non-force CAS succeeded.
All 48 changed files were fully read back as identical UTF-8 and Git blobs.
Both complete parent/child trees and compare give exactly the 48 owned
paths (ahead 1, behind 0). The independent payload audit SHA256 is
`4e6436f5dc9d85ac57453566b6f12e7f391eddc443841d2381285e6447e24f37`.
Payload SHA256 `f3a0a966dbd7d47a6c635f46b6a7472b56202a11b9c3ee950561846b09603b35`,
465195 content bytes / 486541 serialized bytes.

The actual downloaded snapshot has 1549 verified external files and 427
verified owned files. It was assembled from the prior downloaded bytes
and new full remote readback, excluding unpublished local production.
The project build path was initially absent; a new empty target on `/tmp`
was created and linked before the actual downloaded verifier was run.
Logs: `logs/20261205T210807.566206Z-postpublication-45d0399/`.
Versions / explicit Lake / default Lake / strict native queries all exit 0,
with elapsed 0.117 / 77.430 / 7.937 / 2.381 seconds. All four source hashes
match before and after. Three full signatures and three actual axiom
queries contain only Classical.choice, Quot.sound and propext.
Result SHA256: `9b63788c3c91db7a9f2f94431f833fc76e174a467f5a2546c6bcea1d7a9ace50`.

This validates H25 fixed-material regularity, H26 the actual central
reference identities and H27 the moving-material partial-derivative
regularity. Original physical kernel sections, actual right-null data,
trivialization identities and the full unrestricted Theorem 1 remain
upstream obligations. H28/H29/H30 were only plans in this source packet.
