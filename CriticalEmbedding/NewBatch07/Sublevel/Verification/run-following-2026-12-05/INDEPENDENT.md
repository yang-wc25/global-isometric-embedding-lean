# Independent check of the uniform-inverse and intrinsic-area gate

All 14 recorded commands exited zero. These were the Lean version check, six explicit module/check builds, the repository root build and six strict Lean checks. All six current source SHA-256 values matched the successful gate. The raw gate interval was `2026-12-05T18:55:08.602012+00:00` to `2026-12-05T18:55:51.767494+00:00`.

The eight new public roots consist of the three uniform-inverse family results and the five Hausdorff results. Independent parsing of `strict-ChecksFollowing.log` agreed with `axioms.json` and both manifests. The native cumulative check contained exactly 119 distinct names. All eight new roots and all 119 cumulative roots reported exactly `Classical.choice`, `Quot.sound` and `propext`. The earlier failed attempts remain in their own receipts. The geometric or polynomial consumers under development in the subsequent bridge are separate.

## Dependency traversal

The reporter exited zero with its source unchanged. The raw stdout and the formatted dependency file parsed to equal JSON. The 119 names and modules all agreed with the manifests. Traversal of both type and body dependencies reached all 134 local nodes, including 129 theorem bodies and five definitions. There were 184 distinct directed local edges and 1,621 external leaves, each with a defining module. Every referenced target was accounted for and every local body was inspected. The prior 111-root graph's 125 local nodes matched field for field. The extension adds eight roots and one private compact-germ-to-Lipschitz helper, for eight named private helpers and seven additional generated nodes overall.

The guarded Hausdorff comparison has direct edges to the distinct forward and reverse image estimates. The weighted compact-image theorem directly uses the unweighted comparison and the established density-transfer theorem. The weighted family theorem directly uses its own same-family raw comparison and that density-transfer theorem. The local graph stops at external declarations. The recursive public axiom checks cover the proof dependencies beyond that boundary.

| Artifact | Recomputed SHA-256 |
|---|---|
| `summary.json` | `7d4fb26ad7c931dec164ad35bfeafef03b9c2d28e057b362ee0acdc2dd5f3555` |
| `strict-ChecksFollowing.log` | `36013e0f35b599bfdd87f42c8de1919359ea00173e1b3ff8c9e3a0e5d0c1b16d` |
| Native strict `AllChecksFollowing` output | `13f7264a56cfb6d880f3dcaf6f9e37a3faae2a751513e0bc70201498154bfd22` |
| `../DependencyReport119.lean` | `2901b6b1671feff159a778e0c59f443dbe8847f7e22795b948986e386ffb9c8a` |
| `../dependency-report-119/strict.log` | `9894f8c2325f88757594fb4a934614275ab3bb94da690de3178bdbfb8239056d` |
| `../dependency-report-119/dependencies.json` | `b82a26cce7db16897a6727a2d7dfa22a1a7113fad51a89a363adf90be53a449f` |
