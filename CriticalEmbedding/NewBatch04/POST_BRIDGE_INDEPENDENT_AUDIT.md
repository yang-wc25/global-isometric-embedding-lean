# Independent post-publication verification of the third packet

The isolated snapshot at commit `0a9f473ff233d8252602e940b5ceeca2d47ff7d8`
passed both recorded gates. The aggregate Lake build completed 3005 jobs.
The fresh native axiom audit returned exactly 191 distinct declarations
in the order queried. Every closure is contained in the three standard
axioms. This review recomputed the evidence from existing files and
scheduled no compilation.

## Publication and snapshot identity

An independent GitHub comparison from parent
`83cdb6fdf70f87f272cbbf69e3e2d4e1eeca03a5` to the published commit
returned one commit and exactly 84 changed paths. Their set equals the
84 paths in bridge_publication_payload.json, and every path is inside
`CriticalEmbedding/NewBatch04/`. For each of those paths, the isolated
file bytes agree with the publication payload, its SHA-256 and its Git
blob identity.

I recomputed SHA-256 and the Git SHA-1 over the length-prefixed blob
contents for all 1147 files listed in READBACK_BRIDGE.json. All 1147
match both recorded digests. The 906 paths outside the owned prefix
also match the exact parent source inventory path by path and blob by
blob. The remaining 241 are cumulative published files in the owned
prefix. PostBridgeAxioms.lean is a separate verification input outside
the 1147-file published snapshot. Its actual SHA-256 is
`39c3b7f5c1ee1d69c0356332b19896acc7e56fcf04f6abc046c2527c1e58ac19`.

## Commands and native output

| Receipt | Actual command in the isolated checkout | Command time | Exit | Recomputed raw log SHA-256 |
|---|---|---:|---:|---|
| post-bridge-build | Lake build of `NewBatch04.All`, `NewBatch04.ContinuationAll`, `NewBatch04.BridgeAll` and the `CriticalEmbedding` root target | 69.494 s | 0 | `fe1818b3f4dfcd9b2febadf8190057b6680a0a17de1c954d1e469e660090768e` |
| post-bridge-axioms | `lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/NewBatch04/PostBridgeAxioms.lean` | 2.980 s | 0 | `027174a509e108b207e74504ca5d6bcf18a0ec3fa3160c79ca09d501122de2ac` |

Both receipts identify the exact commit and isolated working directory.
All 30 source hashes tracked for the build and all 29 tracked for the
native audit match their before-and-after records and the current files
in that checkout. The commands completed on 2026-12-05 at approximately
18:52:58 and 18:53:01 UTC.

The 191 targets are the disjoint union of 154 prior targets and 37 new
bridge targets. I compared the generated query source, the native log,
and POST_BRIDGE_AXIOM_TARGETS.json in order, including multiline axiom
lists and Lean's separate message for an empty closure.

| Exact closure | Declarations |
|---|---:|
| `propext`, `Classical.choice`, `Quot.sound` | 185 |
| `propext`, `Quot.sound` | 2 |
| `propext` | 3 |
| Empty | 1 |

These checks establish the identity, buildability and stated axiom
closures of the published intermediate packet at this commit. The
global embedding theorem remains a separate open proof obligation.
