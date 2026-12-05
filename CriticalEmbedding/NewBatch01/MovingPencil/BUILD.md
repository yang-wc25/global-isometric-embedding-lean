# AH30 author verification

Lean 4.35.0 checked the frozen source and imported its one public theorem into a fresh process. The public statement from the theorem name through its conclusion is byte-for-byte identical to the registered header in `DAG.md`. The object contains the operator-norm smooth family on the fixed central kernel and the physical right-kernel equality for every material and every angle in the chart.

| Run | Input | Exit | Seconds | Source SHA256 | Raw output SHA256 |
|---|---|---:|---:|---|---|
| deps01 | KernelReadings | 1 | 3.65627 | `a3c5223790081d45a5ade4d289b98d7cb25b5a2a0a275002f009a1ad2dd95fd0` | `845ed268e6870c1771e5f13344fa688a5023521d9c1d745bd38b88fd0d3fb590` |
| deps02 | KernelReadings | 0 | 3.64725 | `a3c5223790081d45a5ade4d289b98d7cb25b5a2a0a275002f009a1ad2dd95fd0` | `f0b030397503b69a4845c36d20b89c0a21e9cf1624184f5d61a842221358a575` |
| deps02 | CoordinatePencil | 0 | 7.16438 | `37f9c197ea4deb1164fd026d229dfbbe76939924d0bccef7b5d29903af212f4d` | `f02d5b1b851ad3e49bb864f80b6d372790c5593e5d680a156ae3946a2df3f9c0` |
| 01 | Source | 1 | 14.58669 | `842de81285ff0782ce740ff760be028a2c0a07775e15e2611e133b420439e32a` | `08288de0fd5313838b7ecf0c3cc8cbd7af6856ee8e36ca30d11b9a741c5aed8e` |
| 02 | Source | 124 | 34.18900 | `65e5b658ef7e9fc3f9bd6e8cf49135be45fe0ef078ee9e2fad8efdaca08689a5` | `450e33af01513c73f51edbaa70eeb4c67076544aad2c05529f1d7a6049b6c2e8` |
| 03 | Source | 0 | 6.78406 | `c6fa73a711fdbe87490980fe07f9895a1d7cbe9f557a84d2454ef039e669dedc` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| 03 | Query | 0 | 2.48354 | `973dcb3014ea46ec710e06644b79e7d4f98df4ab7e7ec75e69c447ec054462ea` | `1d349b90428442e70a153611d3bb09a08a52c66423a15d3b88fe59ddb59eef9c` |

Every row has a matching source snapshot and unedited raw output in `Logs/author-<run>/`. Each receipt records the absolute Lean executable, exact arguments, input, working directory, start/end UTC, exit status and elapsed time. Commands were sequential under `/workspace/shared/critical-lean-build.lock`. All AH30 production and query commands used `-j1 -DwarningAsError=true`.

The first dependency run promoted four existing unused-section-variable warnings in the published `KernelReadings` to errors. The second rebuilt unchanged published `KernelReadings` and `CoordinatePencil` with the original warning policy. Their two actual zero exits and resulting object hashes are recorded separately from the AH30 source gates.

Author run 01 reached the default pending-depth limit while synthesizing the canonical norm on the twice-curried operator. Author run 02 raised the size limit on the first proof and reached the controller’s 34-second lock budget. Its stored exit 124 comes from the controller. The final proof directly constructs the physical contraction for a fixed frame and applies Mathlib’s finite-dimensional criterion `contDiffOn_clm_apply`. A file-local elaborator setting `maxSynthPendingDepth 4` resolves the canonical instances. All operator norms are the existing Mathlib norms.

Author run 03 compiled the source with empty raw output. Its second command imported the target and ran `#check @CriticalEmbedding.NewBatch01.exists_smooth_central_kernel_mixedStress_family` and the matching `#print axioms`. The printed axioms were `propext`, `Classical.choice` and `Quot.sound`. The full query source and output are retained.

| Artifact | SHA256 |
|---|---|
| `Logs/dependency-intake.json` | `b279cf9c827afc5e4284fe50f896a1d08f2a8185765116b036d682198fa8d4b7` |
| `Logs/family-intake.json` | `060e1f0429b10c4bcbed385835f2deb58232deea6187827c4ae1da934bf12224` |
| `Logs/FamilyQueries.lean` | `973dcb3014ea46ec710e06644b79e7d4f98df4ab7e7ec75e69c447ec054462ea` |
| `Logs/author-deps01/receipt.json` | `f007ce9fa6ad45d52ae441b8765e70749fe55650004c19621d36b38690deb922` |
| `Logs/author-deps02/receipt.json` | `8e881586a72fc1a535dafac9c2ac3a1bc0cc2ae4831cea69b668b40c41a3f450` |
| `Logs/author-01/receipt.json` | `3cfc15aa598aa7c4fb1cc11a9708a8e104d48dd72446dd18e01df3f1aa7d7bee` |
| `Logs/author-02/receipt.json` | `b2170d24abe7c700e39d184ba6f54714fc24414ea21fa65475e8ee84d9da1cea` |
| `Logs/author-03/receipt.json` | `7c982f6d62071b6d90b4846b13b06fa0b18757a74e5c5431b9d023a09bef4e81` |
| `Family.olean` | `a4504545395234981cae00df62b35aa9542d59839759d418777ebc8ea1e7a6b4` |

The target object is the single output file for this legacy-format module at `proof_notes/moving-pencil-olean/CriticalEmbedding/NewBatch01/MovingPencil/Family.olean`. The strict author evidence ends at the two successful commands in run 03. Independent audit, canonical Lake integration and remote publication have separate evidence.

## Canonical verification
The actual explicit All/Checks build completed2680 jobs; the default root completed2608 jobs. The fresh strict query prints the one complete public type and its native axioms. All three gates exited zero with34 unchanged source/control inputs. These are scoped cached builds, not a clean proof of the main theorem.
| Gate | Seconds | Exit | Raw SHA256 |
| --- | --- | --- | --- |
| moving-pencil | 44.267625473 | 0 | `96c8b0183039282a1cf3e54691036d4c3970c9c0e34135e7fdb91025c9a62a91` |
| default | 5.188543893 | 0 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| canonical-axioms | 3.322242647 | 0 | `debddb9d4c9fb60e0bcf19f82aaac75fc8d20f069a4a7f3e167e9beb2c8cea34` |

[Canonical receipt](../Logs/lake-moving-pencil-01/receipt.json), SHA256 `54ae002b5e3ad3b5a3b7853bea6dfc5037911f00f246c272d91b9b870c409f58`. The exact public closure contains only propext, Classical.choice and Quot.sound.
