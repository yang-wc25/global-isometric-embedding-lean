# AH32 author verification

Lean 4.35.0 compiled the single new theorem and a fresh process imported it for the public signature and axiom checks. The complete header, including both imports and the elaboration option, matches the registered code block byte for byte. The first and only author run succeeded.

| Author command | Exit | Seconds | Input SHA256 | Raw output SHA256 |
|---|---:|---:|---|---|
| Compile `Transport.lean` | 0 | 12.46340 | `1e3f07bb09cc65ec41d0334a0919ffe4dff17f5a04d877cc776530c254965ec0` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Import the target and query its public theorem | 0 | 2.16022 | `daa29ab62a89930b3f4463f9e3f64e1cc559509123a419cc669dcf4883f7e1d3` | `3695452f2d6256f5ac8abda908679203dd50162c560b5194cc0a4b1626158bf1` |

Both commands ran under one shared lock with `lean -j1 -DwarningAsError=true`. Source output was empty. The query ran `#check @CriticalEmbedding.NewBatch01.exists_central_kernel_mixedStress_joint_schur_data` and its matching `#print axioms`. The output contains only `propext`, `Classical.choice` and `Quot.sound` in the axiom list. The recorded UTC interval was 22:27:05.276510 to 22:27:19.900766 on 2026-12-05.

| Evidence | SHA256 |
|---|---|
| Author receipt `Logs/author-01/receipt.json` | `3c1ba8aa66742138bc3f1077476e8f4c5d0f510f2a8e00b5396e65c70680c830` |
| Input closure `Logs/dependency-intake.json` | `3e6af2c8d7cf96080c837b0a399b1d9c5639808a1dcaae151f632f35794bd6f0` |
| Single target object `Transport.olean` | `b775e09db05b3e4bf4445545655cb33eaf17670f61dd5ea983a8a61c1a930a67` |

The receipt includes both commands, input hashes before and after execution, raw output hashes and timestamps. Both original source snapshots are in the same directory. The closure check in `Logs/postbuild.json` compares all 186 input artifacts against their pre-build digests. The production source has Git blob `bff9fc7e556cd813e5d49913442c70f8398b6e60`. The author object is under `proof_notes/moving-schur-olean/CriticalEmbedding/NewBatch01/MovingSchur/`. Independent and canonical runs have separate receipts.

## Canonical verification
The explicit All/Checks, default root and fresh strict query all actually exited zero with35 unchanged source/control inputs. The full type has no depth ellipsis and its unique native closure is propext, Classical.choice, Quot.sound.
| Gate | Jobs | Seconds | Raw SHA256 |
| --- | --- | --- | --- |
| moving-schur | 2681 | 15.348240092 | `7cc8b438386c39b8f6516ac38d50859c5648af6224953850894390cc9ab326da` |
| default | 2608 | 1.852680047 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| canonical-axioms | one fresh query | 2.717261036 | `25f6c614947cf00cb35466ff7011aba73e1d013890c64a0692be889633e1e63d` |

[Canonical receipt](../Logs/lake-moving-schur-01/receipt.json), SHA256 `63c8bd8e4f8223480d06f22191bc242ed87fcbfe61e06413fcb046f0d8a94788`. These scoped cached builds do not prove Theorem1. A separate postprocessing check initially required an unwrapped axiom list; the actual output wraps this three-name list across lines. Whitespace-normalized parsing verifies the unchanged raw output, as recorded in Logs/canonical-format-review.json.
