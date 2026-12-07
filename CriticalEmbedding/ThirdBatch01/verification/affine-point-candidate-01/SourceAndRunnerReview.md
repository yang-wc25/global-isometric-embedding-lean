# A1 source, public query and runner — independent pre-run review

At this review A1 has zero native invocations, zero lock acquisitions and no queued run. The private package mirror has yet to be prepared or activated. The published phase-one plan at `dbc9e07595ec15adac5900fee0d6786b0c3684bb` fixes one public statement. This report checks the proposed implementation and execution path. Mirror contents and actual Lean results require separate evidence.

## Proof and public query

`AffinePointProjection.lean.txt` is 4160 bytes, Git `2b6f4596a0dc84cb2ef962b224a1d29c24c415d3`, SHA-256 `855e3351dc700c674f4c440d3f3f6c14bd38c549c4bc2a5c5ae8ce1d62004a73`. Its first 960 bytes match the published header including its final LF. It introduces one public theorem, two local facts inside its proof, and no new assumption, placeholder or axiom. For a given spectral witness it picks an actual basic constructible piece inside `S` and intersects it with the closed fiber of the specified `x`. Jacobson closed-point existence and the Nullstellensatz give a tuple `z` over the coefficient field `K`. Testing `X i − C (x i)` in the contracted evaluation ideal recovers each coordinate of `x`. Restricting `z` to `Sum.inr` supplies `y`. Conversely the supplied pair is a witness by naturality of evaluation under `rename Sum.inl`. Both arguments allow empty coordinate types. Native elaboration still has to check definitional reductions of piece membership, set difference and singleton fibers.

`AffinePointProjectionSignatureQuery.lean.txt` is 411 bytes, Git `3d86f7abf87ebb570394985868f96b655863aa18`, SHA-256 `e95c1d838bade4b09e104e4757aa128d6076c534cff318effa88360ce7b58184`. It imports the producer and runs `#check @CriticalEmbedding.ThirdBatch01.pointToPoint_mem_comap_rename_image_iff` with universes, explicit arguments, proofs, deep terms and a million printer steps. It locally turns off universe printing for `#print axioms` on that same public name. The printed type, any ellipses and actual axiom list must be read from the future query output.

## Runner snapshots

Each version received static source review and Python AST parsing only.

| Version | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| v1 | 7612 | `0e0f314545619115a24e9f7ae59c43605c63c346` | `8d9d7232699d84ad5ef5c353efa590d5e15d4f2efe20f74e1c6e260832add873` |
| v2 | 9465 | `330b5e1d8d4568b9ce0b98b458729136d64d6b81` | `4c540f826dff2325fa84f720bf2dd2ea6a80153b1b5222738dde8db4848c0515` |
| v3 | 9796 | `45d888c889bf2e4fa2806c76d788835747d5f167` | `799480b30b8c3c82d633bffd18c225927a3e242de6ac66c2310f8b6a4bb0aa91` |

v1 opens the existing flock with `r+`, tries it once nonblocking and passes the acquired FD to Lake. Busy gives wrapper 75 and zero native commands. v2 sets private cache paths, disables artifact caching/restoration, and checks activation and resolved package paths under the lock. v3 hashes the same activation bytes it parses, verifies the pinned ten-package manifest hash before parsing, and catches malformed JSON types. A rejected guard records wrapper 2 and zero native commands. A launcher failure has null native exit.

## Mirror conditions

Use private directories and regular copies for source, Git metadata, traces, hash sidecars, setup JSON and response files. Link only verified large artifact leaves. Omit `.ltar` and use normal hash checks without `--old`. Lake may unpack a local archive over partial outputs without first clearing those paths. Otherwise stale module builds clear their output leaves before compiling. All ten package roots and cache paths must resolve inside the private runtime. ProofWidgets also consumes `widget/package-lock.json` and `widget/js/lake.trace` outside its build tree. Isolate these custom targets. Preserve source mtimes on copy and verify the prepared mirror before the first native attempt.
