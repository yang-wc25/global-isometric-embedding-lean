# Independent audit of the first signed-pencil publication

The published commit adds **32 files**, all under `CriticalEmbedding/SignedPencils/`. I compared the two complete GitHub trees, fetched the full contents of six files at the child commit, and checked the coordinator's subsequent build receipts. The publication covers Phase 1 interfaces and isolated checks. The global embedding theorem remains unproved. [Published commit](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/b0aec9fa24b1ce8f80379122e81c621344b351a5)

## Git history and file scope

| Git object | Commit | Root tree |
| --- | --- | --- |
| Parent | `022f92c63763a4ef85a7072afd11859d9b9a71bf` | `19bca6da9b99de187df9a876a28c0f490669de91` |
| Child | `b0aec9fa24b1ce8f80379122e81c621344b351a5` | `0914c40ba30b015197f2261822e9e66fb62f66c3` |

I read both commit objects directly from GitHub. The child has the listed parent as its sole parent. Both recursive tree responses were complete. Comparing leaf paths, object types, modes and IDs gave 32 additions of regular files with mode `100644`, zero modifications and zero deletions. The diff includes all five files under `Checks/`. Root Lake files, the manifest, the root entry point and other windows have no file changes in this commit.

I recomputed the Git blob ID from the local bytes for **all 32** added files and matched every ID to the child tree. For the following **six** I also fetched and decoded the entire file at the exact child commit, compared its bytes directly with the local file and independently computed the Git blob ID. The remaining 26 files were checked against their remote tree/blob IDs. I did not separately fetch their full remote contents in this review.

| Full file read from GitHub, relative to this directory | Bytes | Git blob ID |
| --- | ---: | --- |
| `Checks/Numeric.lean` | 1820 | `ca325250e13d7fa3f1e67aec74b3cb44657ea4ed` |
| `Checks/Pointwise.lean` | 1292 | `4c438280aea832ef7b44ba342eccb3243069a1c0` |
| `Checks/Reuse.lean` | 1450 | `059a907782367b1772f2227f099139bc7eeb30c8` |
| `Checks/WeakReading.lean` | 2371 | `45e9a6823f530d1c4eebf606ffe16c1873e4041c` |
| `Checks/WeakReadingLinear.lean` | 5734 | `45959e1d48f9418bc6d949db23e1d3c029cc710c` |
| `Interfaces.md` | 15590 | `aca8bcc7f30d555c1a70033ab1f92a026576cbe1` |

A token scan of the five exact Lean sources found zero occurrences of `sorry`, `sorryAx`, `admit`, a custom `axiom` declaration or `unsafe`. The files contain arithmetic checks, pointwise definitions and proofs, weak-reading descent, and import/signature probes. In particular the weak-reading probe uses the actual right kernel and obtains the kernel modulo a finite-dimensional span of earlier readings. The geometric choice of the groups remains an obligation in the interface.

## Post-publication compilation and axiom receipts

I checked the local `postpublication-build.json` against `postpublication-build.log`, both produced after the audited commit. Neither receipt is one of its 32 additions. I parsed the six recorded commands and their exit markers in execution order, and the full axiom lists, including wrapped output lines. This independent audit did not repeat Lean compilation. [Build summary](logs/postpublication-build.json) · [Command output](logs/postpublication-build.log)

| Command checked | Exit | Axiom printouts |
| --- | ---: | ---: |
| `lake build` on the default target, reusing cached objects, 2,608 Lake jobs | 0 | 0 |
| `lake env lean -j1` on `Checks/Pointwise.lean` | 0 | 0 |
| Same command on `Checks/WeakReading.lean` | 0 | 1 |
| Same command on `Checks/WeakReadingLinear.lean` | 0 | 5 |
| Same command on `Checks/Numeric.lean` | 0 | 5 |
| Same command on `Checks/Reuse.lean` | 0 | 5 |

The **16 printouts cover 15 distinct declaration names**. `SignedPencilScratch.existsUnique_weakReading` is printed by both weak-reading probes. Two numerical declarations show an empty axiom list. All other reported axioms belong to `propext`, `Classical.choice` and `Quot.sound`. The post-publication log contains no Lean error or `sorryAx` diagnostic. The default build checks the public entry importing the target proposition. The five individual runs establish the recorded probe outcomes. There is no axiom printout for a proof of the global embedding theorem.

| Receipt | SHA-256 of the file reviewed |
| --- | --- |
| `logs/postpublication-build.json` | `f4c9e3d7fbf1f546243ae9b80cc6338980b3ba7a383d526d443245791bc219db` |
| `logs/postpublication-build.log` | `a95254994cc68c9149c0a084ce710ee7670d48b68cacd9e21db0fa2a483d61a2` |
