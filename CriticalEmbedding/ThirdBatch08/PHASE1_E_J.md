# T8-E.J: continuous column-jet scaling

This phase-one refinement reserves one scalar producer and one anonymous physical consumer inside the existing ThirdBatch08 scope. Registration: [Issue 1, 7466433828](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7466433828). The registration was read back as all 5,127 UTF-8 bytes, SHA-256 `0eaced3a43127b93587581ad96852e56e94b751a06dcce2c5b9d56566125a2d8`. Intake main is `be34784b83a75c6c2d271c52473595b7eb79a79b`; the root controls, pinned dependencies and existing owned tree `27448c3cb09898ae4ce9b1f810f4a86a30baaed9` were unchanged. Issue bodies were read through entry 921 / 7466402234 before registration.

This is a refinement in the existing claim thread and phase-one documents, not a second project ledger. Root definitions, the root dependency graph, the original E signature and every previously frozen validation input remain unchanged. No production proof body existed at registration. Implementation may start only after the coordinator and the original independent reviewer have completely read back this phase-one packet at its actual published commit.

## Frozen interfaces

| Item | Exact file | UTF-8 bytes | Git blob | SHA-256 |
|---|---|---:|---|---|
| One public producer | `Specifications/ColumnJetNumerator.lean.txt` | 567 | `7865c01ea498bf68c1dab63f37f4133de7fab419` | `3b4b21555ff7481f3bd1438756385012900f500bc17ccf00065730176a5ea87b` |
| One anonymous consumer | `Specifications/ColumnJetNumeratorChecks.lean.txt` | 1118 | `6bbb5e06eed771dcb1cb17ae1377a27c407c49fe` | `f003b997b01c70510b3873c5b7752c7a91936910fbe1520abab014291a1c564d` |

Both text files are complete bodyless specifications with ordinary imports, namespace and terminal LF. They are not imported as Lean modules and contain no proof placeholders. The eventual canonical paths are `ColumnJetNumerator.lean` and `ColumnJetNumeratorChecks.lean`. The sole public name is `CriticalEmbedding.ThirdBatch08.column_jet_numerator_eq_det_cube_mul`. Private proof helpers are permitted; additional public definitions or theorems are outside this claim.

For arbitrary real functions b, d, B, D, delta and a real point t, the producer takes four actual ambient `HasDerivAt` witnesses, `ContinuousAt delta t`, and one common neighborhood on which B(s)=delta(s)b(s) and D(s)=delta(s)^2 d(s). It proves
`2 * D t * B' - B t * D' = delta t ^ 3 * (2 * d t * b' - b t * d')`.
No positivity, nonzero value, differentiability of delta, matrix representation, global regularity, measurability, interval interior, orientation or probability law is a premise.

## Producer dependency refinement

Put c=delta(t) and q_f(s)=slope f t s.

| Local obligation | Existing inputs | Exact result |
|---|---|---|
| E.J.0: center values | The same ambient hframe; `Filter.Eventually.self_of_nhds` | B(t)=c b(t) and D(t)=c^2 d(t). |
| E.J.1: common difference identity | E.J.0, hframe, `slope_def_field`, ring arithmetic | Eventually d(t)(delta(s)+c)q_B(s)-b(t)q_D(s) = d(t)delta(s)(delta(s)+c)q_b(s)-b(t)delta(s)^2 q_d(s). |
| E.J.2: actual limits | Four `HasDerivAt.tendsto_slope` witnesses; continuity of delta restricted with `nhdsWithin_le_nhds`; limits of sums, products and differences | The two functions in E.J.1 have respective limits 2c d(t)B'-b(t)D' and c^2(2d(t)b'-b(t)d'). |
| E.J.3: compare limits | E.J.1–2; the existing real `nhdsNE_neBot` instance; `tendsto_nhds_unique_of_eventuallyEq` | Those two real limits are equal. |
| E.J.4: cubic law | E.J.0 and E.J.3 | Multiply the equality by c and normalize polynomial expressions to obtain the frozen conclusion. |

The proof never divides by b(t), d(t), c, or a spectral root. The difference identity can be proved even at s=t because Lean's field division uses zero inverse at zero; only the derivative-limit step restricts to the punctured neighborhood. Both sides are multiplied by the same formal inverse of s-t; the proof does not cancel that inverse. The same argument covers c=0, d(t)=0 and b(t)=0.

The chosen continuity premise cannot simply be deleted. At t=0 set b(s)=s, d(s)=D(s)=1, B(s)=-s, delta(0)=1 and delta(s)=-1 for s nonzero. Both scaling equalities hold globally and the four scalar curves are smooth, but the claimed numerator equality without continuity would assert -2=2. This is an interface boundary example, not a counterexample to the manuscript. Endpoint applications must supply actual ambient germs and two-sided derivatives; within-interval or almost-everywhere identities do not replace them.

## Consumer dependency refinement

The consumer imports only the new producer and the original `OrientedPhysicalGram`. Its four raw curves are the actual imaginary off-diagonal entry and real determinant of `phaseRowGram`, before and after the same real matrix A(s) acts on both X(s) and F(s). The full frozen head preserves those literal definitions.

| Local obligation | Inputs | Output |
|---|---|---|
| E.J.C.0 | The actual hreg neighborhood | det A(s) is nonzero and the original physical Gram determinant is positive on the same neighborhood, including t. |
| E.J.C.1 | E.J.C.0 and `phaseRowGram_real_change_signed_ratio (X s) (F s) (A s)` | Its first and second conclusions produce the actual merged scalar hframe. The consumer does not assume these equalities. |
| E.J.C.2 | E.J.C.1, the four actual raw-reading derivatives and continuity of det A | Invoke the new public scalar theorem to get K=(det A(t))^3 J. |
| E.J.C.3 | E.J.C.2 and the center's nonzero determinant | `pow_ne_zero` and the nonzero product equivalence give K nonzero iff J nonzero. |

The scalar producer does not depend on E. Only this physical consumer does. Positivity and invertibility are thus caller obligations for E's existing interface, not hidden extra hypotheses in E.J. The row index is an arbitrary finite type; no nonempty assumption is added. The consumer demands no derivative of H or of A, and it does not invent a public name for TB10's anonymous C3 example.

## Reuse and existing ownership

The prior [moving-frame handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d5bd7f13d56d0e5a4dcc2704125b59f18b25d028/CriticalEmbedding/ThirdBatch08/MOVING_FRAME_COLUMN_JET_REUSE.md) already states the invertible physical special case for either determinant sign. This leaf formalizes a scalar statement including degenerate points and a direct physical consumer. It does not claim that the physical formula had never been discussed.

TB10 C3's frozen blob `baef2f72ed9e0bf61c02b2f45846cf02fe38ccab` gives the derivative of one actual weighted-column spectral ratio with positive determinant. C2's complete blob `ce6bdb92464868decf6198dd75ea8912c8731953` is its separate normalized-ratio pushforward interface. T8-E's complete blob `388dce8f6364c4873dbf15b9006107ccc42ccac0` gives the zero-order real two-column transformation. The inspected B06 physical Gram, transport, smooth spectral ratio and material-reading interfaces do not supply E.J's four-jet cubic conclusion. The original owner still supplies actual column jets, physical curves, uniform full-buffer lower bounds, branch identification and the same joint sampling law. E.J produces none of those inputs.

All Mathlib sources remain at `56a005855ea17e0b0958f73ec801ae140b0a1679`, already present in the unchanged Lake manifest under Apache 2.0. The exact relevant declarations were inspected in fixed source:

| Source | Reused declarations | Git blob |
|---|---|---|
| `Analysis/Calculus/Deriv/Slope.lean` | `HasDerivAt.tendsto_slope` (73–76) | `6a258b1131e8405d3180328b403e87085cf811db` |
| `LinearAlgebra/AffineSpace/Slope.lean` | `slope_def_field` (42) | `d0b6a711e8845b5e024067dcbf24b1f0362aecba` |
| `Topology/Neighborhoods.lean` | `Filter.Eventually.self_of_nhds` (89) | `664a41d5be85fe2ca5e3b8b8e5ab2c71b4f61cc6` |
| `Topology/NhdsWithin.lean` | `nhdsWithin_le_nhds` (188) | `ee49ca3a276909be1576891a425f09b148f92ea9` |
| `Topology/Separation/Hausdorff.lean` | `tendsto_nhds_unique_of_eventuallyEq` (188) | `7abf16a7dfbdf1f3404c52c9e956265221bbd7b3` |
| `Analysis/Normed/Field/Basic.lean` | `nhdsNE_neBot`, an instance (248–249) | `b6352ad10ddbbf4b3b3d4e49e2024113dfe4aab1` |

Mathlib's `Polynomial.wronskian` uses polynomial formal derivatives and does not replace this continuous real-function germ theorem. No new package, duplicate Wronskian definition, global orientation or parallelization is introduced.

## Later verification and the execution boundary

After both complete phase-one readbacks, the original proof role may implement the producer, the original reuse role may implement the one independent consumer, and the original audit role must review both exact heads and bodies. Every new source remains a candidate until its own actual verification. Stage-one document hashes, source review and archived old runs are not compilation results.

Execution is currently unavailable. D02's last actual observation was waiting-for-existing-lock at 2026-12-06 22:09:54.594900 UTC with no steps and null exits; its later result remains UNKNOWN_AFTER_TRANSPORT_LOSS. No E.J process or attempt has been launched. Recovery must first reconcile the original D02 receipt, outputs, process and existing lock, then frozen inputs and pins. The original D, BCD, J1 and E serial sequence stays ahead of E.J. There is no second native team, replacement lock, new environment, schedule or automatic wakeup.

For E.J acceptance, freeze the two actual source byte strings and dependency provenance, then run strict native Lean on the producer and consumer under the original serial lock and private workspace. Record actual commands, complete stdout/stderr, process and wrapper exit codes, source and artifact hashes, Lean/Lake identities and commit. Check the producer's complete printed type against the frozen statement and actually run `#print axioms`. For the anonymous consumer, independently compile its exact source and query an ephemeral named copy of the same declaration body with the full type printed; archive the exact relation between that temporary copy and the anonymous bytes. No new public theorem is left by this audit. Both actual queries must contain only standard Lean axioms, without sorryAx.

Then perform explicit Lake targets for both new modules, followed by the original default target in the same coherent private overlay; preserve failures and logs rather than replacing them. None of these commands has run for E.J. Passing an auxiliary gate or the current default proposition-definition target would still not prove Theorem 1. The exact global theorem, its full dependency closure and final complete build remain open.
