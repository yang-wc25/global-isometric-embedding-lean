# Independent check of the coefficient and inverse-chart gate

The final 18 commands passed. They checked the Lean version, built the seven new modules and their check module as explicit Lake targets, built the repository root target, and ran strict Lean checks on those eight source files. All eight recomputed SHA-256 values matched the final gate. Its process records `2026-12-05T18:23:12.950710+00:00` through `2026-12-05T18:24:15.844740+00:00`. Earlier unsuccessful attempts remain recorded separately.

The 23 declarations in the new manifest match the union of the 16 coefficient/fiber and seven chart declarations. Independent parsing of `strict-ChecksNext.log` reproduced `axioms.json` entry for entry. Independent parsing of the all-packet raw log found 111 distinct roots. Every declaration in both checks reported exactly `Classical.choice`, `Quot.sound` and `propext`. The repository root target continues to check the public proposition. The paper's main theorem remains open.

## Kernel dependency graph

The reporter exited zero, and its raw output parsed as the same JSON object as `../dependency-report-111/dependencies.json`. A separate traversal of all type and body edges gave the following results.

| Check | Independent result |
|---|---:|
| Public roots with the exact name and module in the manifests | 111 of 111 |
| Reachable local nodes with inspected bodies | 125 of 125 |
| Local theorem bodies / definition bodies | 120 / 5 |
| Distinct local edges in the union of type and body dependencies | 174 |
| Named private helpers / generated helpers outside the roots | 7 / 7 |
| External leaves with a named defining module | 1,603 of 1,603 |
| Missing bodies or unresolved targets | 0 |

All 98 nodes in the earlier two-packet dependency report matched the new graph field for field. The extension adds 23 public roots, the private coefficient-sum proof and compact inverse-Lipschitz proof, and two generated constant proofs. Every external leaf occurs in a local type or body. The graph records the local dependency closure and the defining module at each external boundary. The separate recursive axiom checks cover the public proofs through those boundaries.

The rectangular polynomial sublevel theorem reaches 22 local nodes including itself. Its area proof uses the quantitative large-fiber theorem and the one-dimensional length-to-coefficient theorem. The arbitrary-coefficient estimate reaches the private finite symmetric-sum helper. The weighted compact chart theorem reaches seven local nodes including itself. Its unweighted germ-based predecessor directly calls both the private compact inverse-Lipschitz theorem and the inverse-map Haar comparison, which in turn directly calls the Haar image bound with exchanged spaces.

## Recomputed SHA-256 values

| Artifact | SHA-256 |
|---|---|
| `summary.json` | `fdb8346f882eec08d39bc6e777e02ea2719202b841104b53d6d1689e9f85bba6` |
| `axioms.json` | `25efe253bd89b8621337116ee0363cb186b61a29b57a3aa3bfe332cb82c8ad4e` |
| `strict-ChecksNext.log` | `8dcfbd1887e56e674095cfe50bc594b0378f1b93e43fdf0b3e2ed82abc10ddf0` |
| Native strict `AllChecksNext` log | `484c61260499ba0d7629127e4dbcf19654e2452f327cfce2020f4567886271b2` |
| `../DependencyReport.lean` | `9d8e1344c6fa658cb93560813967ea03c10df4b0f4fe97a535bcf49ebc307e1a` |
| `../dependency-report-111/strict.log` | `759958316359e7a9f858897bbeb90b595aa456cd3240bd76e482670edba5d40a` |
| `../dependency-report-111/dependencies.json` | `929635828526329851e2dec03899bbe81267cbebfd0ee42da161ed6117e7e596` |
