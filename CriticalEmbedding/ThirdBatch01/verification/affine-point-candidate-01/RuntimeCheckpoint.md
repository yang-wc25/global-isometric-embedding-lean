# A1 candidate and actual validation preparation

## Mathematical status

**A1 is UNCOMPILED. Theorem 1 is OPEN.** This checkpoint publishes the proof candidate as text, its proposed importing query, a source-level consumer, and the complete preparation evidence. It adds no canonical Lean module, accepted public declaration or `All` import. The only A1 native lease attempt returned wrapper exit 75 before any native command started. There is no Lean build result or axiom output for A1 in this checkpoint.

The phase-one contract was published at `dbc9e07595ec15adac5900fee0d6786b0c3684bb` and independently read back by both roles before the body was authorized. The two original phase-one publication/readback records are preserved here without changing their historical fields. The 4,160-byte `Producer.lean.txt` begins with the exact 960-byte frozen head. It retains the three independent universes, both finite index types, an algebraically closed coefficient and value field, constructibility, and the specified base point.

The forward proof selects a locally closed constructible piece containing the original spectral witness, intersects it with the closed fiber over the prescribed point, and obtains a closed point in that nonempty intersection. The finite-variable Nullstellensatz supplies coordinates in the same field. Evaluating `X i - C (x i)` recovers every original base coordinate. The reverse implication uses the supplied coordinate tuple directly. This argument does not replace the field-valued point by a point over an extension, or change the prescribed base point.

`SignatureQuery.lean.txt` is a 411-byte proposed importing check and axiom query. Its commands have not run. `ChevalleyConsumer.lean.txt` is a separate 1,276-byte anonymous composition sketch. It has the additional import `Mathlib.RingTheory.Spectrum.Prime.Chevalley`, which is not among A1's three producer imports and is not part of this validation closure. It uses the existing finite-presentation composition and Chevalley APIs; it does not introduce a new Chevalley theorem. The consumer is also UNCOMPILED.

The accompanying consumer handoff specializes A1's coordinates to the existing NI1 contract. NI1, CT2, CT3 and CP2 remain specified-uncompiled in the observed upstream DAG. The handoff preserves one common witness for all labels at a fixed right pair, while allowing the witness to vary with the pair. The first remaining moving-pair chart and physical evaluation obligations belong to original SignedPencils P01.04.c; real descent remains P01.05.a. C04's held-form incidence and dimension obligations retain their original owner. This checkpoint makes no additional mathematical claim or ownership reservation.

## Actual preparation and activation

The fixed Lean 4.35.0/Lake runtime, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, all ten manifest revisions, and the three project configuration files were checked against the earlier accepted input guard. The dependency closure is the union of A1 and the existing `ThirdBatch01.All`: 2,411 Mathlib modules, 280 other package modules, 1,656 toolchain modules and eight project modules. The local validation overlay contains 28 Lean source files, including `lakefile.lean`; the configuration check also names that file.

The preparation script was revised only after independent static review. Its final 22,855 bytes require exactly 2,684 complete seven-artifact seeds and the seven specified missing modules, and use the same XDG cache directory as the runner. The earlier unrun script and both earlier unrun runner variants are preserved as historical drafts. Their existence is not a native attempt or a failed Lean build.

Root executed preparation once, from 2026-12-07 00:24:12.848942 UTC to 00:25:40.918763 UTC. The wrapper actually returned 0. The resulting private runtime is `/tmp/tb01-affine-runtime-01`. Root and the independent reviewer each checked all 54,392 recorded entries and the complete actual file set. The evidence includes:

| Actual object | Verified count or size |
|---|---:|
| Tracked files across ten fixed package revisions | 14,070 files; 144,887,466 bytes including the one internal link's text |
| Ordinary private copies, including sidecars | 35,603 files; 158,551,893 bytes |
| Individual links to existing regular build artifacts | 18,788 links; 2,328,684,918 target bytes read in full |
| Internal tracked symlink | One Batteries documentation link, resolving inside the private mirror |
| Complete seven-artifact module seeds | 2,684 |
| Deliberately unseeded modules | Seven |
| `.ltar` archives in the private mirror | Zero |
| Actual file leaves including receipts and Git alternates | 54,404 |
| Private directories below the runtime root | 2,794 |
| Physical allocated bytes at preparation/readback | 311,451,648 |

The seven unseeded modules are `Mathlib.RingTheory.Artinian.Ring`, `Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian`, `Mathlib.RingTheory.Nullstellensatz`, `Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet`, `Mathlib.RingTheory.Spectrum.Prime.Jacobson`, `Mathlib.RingTheory.Spectrum.Prime.Noetherian`, and `Mathlib.Topology.JacobsonSpace`. They still require actual compilation. Presence of the other artifacts is evidence of available inputs, not an A1 build.

Source files, Git metadata, hash/trace sidecars, package configuration outputs and ProofWidgets custom outputs use private ordinary files. Git object alternates point to existing object stores for reading. Only the seven reviewed large build-artifact roles use individual external links. The reviewed Lake code clears these output leaves before rebuilding them, and the configured artifact cache is disabled. The fixed runtime has no LLVM backend. No donor directory or package link was modified by preparation. Space checks passed the 400 MiB private allocation limit and 512 MiB free-space floor at their recorded observation times; they do not reserve space against later unrelated writers.

Root then executed the separately reviewed activation script once, from 00:30:43.652845 UTC to 00:30:45.444421 UTC, with actual wrapper exit 0. It replaced this project's ten package symlinks, one at a time, and read back all ten target paths, Git HEADs, source/configuration identities and evidence bindings before writing `ACTIVE_VERIFIED`. Root and the independent reviewer separately checked the physical result. Each link replacement is atomic; the ten-link sequence is not an all-or-nothing transaction. Failure and in-flight states are retained by the controller and would not satisfy the native runner's activation guard. No failure occurred in this actual activation.

The earlier preparation records still say `activated: false`, correctly recording their own time. The later 34,043-byte activation receipt records the successful change. Neither history was rewritten.

## Exact first native opportunity

At 00:32:34.517758 UTC root invoked the reviewed 9,796-byte runner with the single-use label `affine-projection-lease-01`. The existing shared lock was attempted once with `LOCK_EX | LOCK_NB`. At 00:32:34.518091 UTC the runner recorded `LOCK_UNAVAILABLE_NO_NATIVE`, `commands: []`, wrapper exit 75 and zero native commands. The tool returned exit 75, chunk `b90584`, and no session ID. The independent reviewer checked the exact tool return, the 388-byte lease record and the control flow before the command loop.

No native command log, command source snapshot, retry queue or automatic wake-up was created. Lock contention does not identify its holder or establish another session's outcome. In particular, old analytic-family session `77845` remains `UNKNOWN_AFTER_TRANSPORT_LOSS`; the later accepted analytic-family recovery has its own separate `[1, 0, 0]` history.

The next A1 native opportunity must be an explicit root-controlled attempt on the same original lock. If acquired, the required commands are a targeted producer `lake build` and a fresh importing full-type/axiom query. Any failure must retain its original output and input identity. Only after successful independent acceptance may A1 be added to `All`, followed by an actual aggregate build. None of those gates is paid by this checkpoint.

## Exact archives

`records.json.gz` preserves 33 complete original UTF-8 files, including both source inventories, all runner/preparation revisions, the activation controller, actual wrapper outputs, root and independent readbacks, the actual lock-busy record, its actual tool return, the two phase-one POST records, and the candidate source identities. The 33 originals total 5,456,450 bytes. The archive is 1,672,254 bytes, Git blob `e923c7d0ca3a36db2b3a172bcf34cb41e5762cb2`, SHA-256 `b1336958bdf622dc0d0f473e7bae5795e067af6991d45f1483f1df462e40610a`; it decompresses to 5,740,205 bytes. `archive-manifest.json` lists every original file identity. Both reviewers independently decoded and compared the contents with those originals.

`preparation.json.gz` is the exact original preparation receipt: 5,792,757 compressed bytes, Git blob `00b5b33f5adfc3ea8561caabf077b95c9cb32beb`, SHA-256 `15ec2cc05f4c9c69dd70fa9df4186141faf303ff4b5aea74578a78af3cb7abfb`. Its 32,665,072-byte uncompressed content has SHA-256 `2baef6c1add6ad8691ce6cbf1e728523f7bd97e9b5389f3478b995b06d8fdba6`. It retains every source, output, sidecar, mtime and link record from the actual preparation. These archives provide complete evidence; their hashes alone are not substituted for the files.

The main-branch update and its fixed-commit readbacks are separate publication gates recorded after this checkpoint is assembled. Work continues within the original team and claim. The exact main theorem and its full dependency graph remain open.
