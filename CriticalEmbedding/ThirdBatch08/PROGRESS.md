# Third batch #8: verified arithmetic support and next consumer

## Verified T8-A

`DiophantineBadSet.lean` contains one public definition and two public theorems in
`CriticalEmbedding.ThirdBatch08`. For the actual set

\[
B(R,\varepsilon)=[-R,R]\cap\{r:\exists j\in\mathbb N,\ j>0,
\ \exists i\in\mathbb Z,\ |jr-i|<\varepsilon/j^2\},
\]

the producer proves Borel measurability for every real tolerance and, for
`0 ≤ ε ≤ 1`, the bound

\[
\operatorname{volume}(B(R,\varepsilon))
\le \operatorname{ofReal}\bigl(4(2R+3)\varepsilon\bigr).
\]

The denominator quantifier is infinite. Each denominator has a finite integer
numerator menu; the interval lengths are summed using the existing Mathlib
reciprocal-square estimate, then the proof passes to the increasing union.
There is no assumed bad-set measure bound or finite denominator truncation in
the public statement. The source reuses `Int.card_Icc_of_le`, `Real.volume_Ioo`
and `sum_Ioo_inv_sq_le` from the fixed Mathlib revision.

The five independent anonymous consumers check zero tolerance, the zero-radius
window, a negative numerator, the same pushed-forward source law, and the
existence of one positive ratio meeting the floor for every denominator at
once. The last consumer uses the interval `[1/2,1]` and tolerance `1/100`.

The exact current source hashes are in `Validation/FINAL_INPUTS.json`.
`INDEPENDENT_AUDIT.md` records the independent verdict and all earlier failures.
The final producer and independent checks introduce no `sorry`, `admit`, custom
axiom, `unsafe` declaration or `native_decide`.

## Actual validation

| Gate | Actual result | Scope |
| --- | --- | --- |
| `producer-04`, native Lean with `-j1 -DwarningAsError=true` | exit 0 | Final arithmetic producer |
| `checks-02`, fresh native Lean with the same strict flags | exit 0 | Final independent file, including three actual axiom queries |
| `lake-A-03`, explicit two-module Lake build | exit 0, 2604 jobs, no warnings in this output | Final producer and checks |
| `lake-default-01`, original default Lake build | exit 0, 2608 jobs | Unchanged public root and its target-definition dependencies |

Every actual query for `boundedRatioBadSet`,
`measurableSet_boundedRatioBadSet` and `volume_boundedRatioBadSet_le` reports only
`propext`, `Classical.choice` and `Quot.sound`. The default build retains seven
module-format warnings in the existing `GlobalEmbedding.Paper.InducedMetric`
and `CriticalEmbedding.Foundations.Target` files. It does not import T8-A.
Its success is not a proof of Theorem 1 or a build of every separately owned
module in the repository. The final two-line module-format edit affected only
the independent check file; the default root and its imports were unchanged.

The native and Lake jobs used the existing shared build lock. Lake reused the
ten original pinned packages inside a read-only filesystem view with private
copy-on-write package outputs; the root Lake config, manifest, target and
package revisions were not changed. The raw commands, full outputs, source
snapshots and exit statuses are retained in the validation archive. Failed
attempts remain failures: missing cache, redundant tactic diagnostics, a cast
error in an independent consumer, and the initial sandbox device failure.

## Reuse and remaining obligations

This is the T8-A support leaf under the original `Q02.03`, tied to source commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 2693–2696 and 2846–2851.
`CONDITION_A_REUSE.md` identifies the original owner's actual
`DiophantineRatio` predicate and the already proved occupation-division
consumers. Passing to the complement needs the same ratio's interval range;
uniform spectral inverse constants require the actual uniform spectral
margins.

T8-B is separately registered in Issue #1 comment `7461030493`. Its frozen
interface and independent phase-one review were published in commit
`e4b399082d0f71d09c8aede4f4550cf04016db79` and fully read back by both reviewers.
It will combine this arithmetic bound with third-batch #10's genuine
`map_restrict_prod_Icc_le_of_abs_deriv_ge` and domination of the same actual
source law. This packet does not publish a T8-B proof. A candidate body is not
accepted until the actual upstream module has been obtained and verified.

The original owners retain the geometric ratio map, its uniform submersion
floor, the actual stratum density and coordinates, the two-width joint sample,
the full local-lemma construction and the physical Schwartz inverse. No new
global geometry, manifold, orientation or parallelization premise is being
used to claim the main theorem. Theorem 1 and the complete Q02.03 remain OPEN.

The earlier T8-A phase-one commit is
`e9a525cda412393dcc6947c2d804ebec87f4dcfc`, registered in Issue #1 comment
`7460520651`. All additions remain inside `CriticalEmbedding/ThirdBatch08/`;
the original Correction, NewBatch08, root graph, public entry and dependency
pins keep their existing ownership. The same three direct agents continue.

## T8-D phase-one refinement and ongoing B/C validation

The complementary pure real Gaussian leaf is registered as
[Issue 1 comment 7462299636](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462299636).
Its single frozen type, five internal dependencies and Mathlib reuse are in
`PHASE1_D.md`, `GAUSSIAN_REUSE.md` and `INDEPENDENT_D_PHASE1.md`.
It belongs beneath existing Correction Q01.04–05 and constructs an actual
`SchwartzMap E ℝ` equal to `Real.exp (-(‖x‖ ^ 2) / 2)` on any real inner-product
space. No D Lean body or D native result is present in this phase-one packet.
The physical matrix/carrier, normalization, Hermite completeness, parameter
bounds and physical Schwartz inverse retain their original owner and remain
separate obligations. This paragraph extends the same window progress record.

B's required actual `ThirdBatch10.SubmersionSlicing` source is now published:
commit `0c08d07afe618e7f0112f546e8eca9f77c6ccef5`, source Git blob
`3cd89cfff3484a29c8370215d146bf67856eca7f`. Root and independent review matched
all 4,485 bytes against the frozen published source. The first B native run
compiled this actual prerequisite with strict warnings and exit 0, then the B
module-format import failed before its proof body was elaborated. That failure
and its original source are retained. B's second attempt changes only its own
legacy import format; its frozen mathematical header and proof body are
unchanged. Its existing queue has waited since 2026-12-06 17:25:16.728 UTC.
The last prepublication receipt inspection still has no started Lean steps.

C's exact guarded converse for the two original Correction predicates was
registered as `7461599088`; its phase-one commit
`a01a62f60a43ed02e7ffd19735c09ee1aa4693da` was fully read back by root and the
independent reviewer. The single existing fresh native run has waited since
2026-12-06 17:36:16.384 UTC and also has no started Lean steps at the same
inspection. Both original Correction sources, the C producer and its checks
are frozen. No successful C proof is asserted.

The combined B/C Lake runner has passed an actual isolation probe only. Once
both actual native gates pass, it will build the four explicit B/C modules
and then the original default entry under one existing lock lease, recording
separate actual commands, full outputs, source identities and exit statuses.
Neither an isolation probe nor an unchanged target definition proves the main
theorem. The same shared lock, existing queues and original three direct
agents continue. Theorem 1, the true all-dimensional sampling construction
and the complete physical inverse remain OPEN.

## T8-BC.J1: one anonymous test of the actual failure event

The next consumer is registered in [Issue 1 comment 7462895300](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462895300).
It extends the original B/C ownership under Q02.03 and adds only
`DominatedShiftedCurlChecks.lean`, with one anonymous example and no public
name. `PHASE1_BC_JOINT.md` gives the six-node plan;
`Specifications/DominatedShiftedCurlChecks.lean.txt` freezes the entire
1,527-byte file with its proof omitted. The independent review is in
`INDEPENDENT_BC_JOINT_PHASE1.md`, and `BC_JOINT_REUSE.md` gives the exact
source-level bridge to existing physical spectral reserves. The two failure
events are local lets in the conclusion, not new public definitions.

For the same dominated source law Q, the planned conclusion is equality
almost everywhere of the original shifted-curl failure and the full
arithmetic failure, equality of their masses, and the original B estimate.
Every B premise through its Q-almost-everywhere range remains byte for byte
unchanged. The two spectral signs, scalar guard and ratio identification
also hold under this same Q. The guard removes the zero-numerator branch
when proving reverse inclusion. The one-sided bound by itself needs no
such extra guard. The original predicates, the whole closed interval in
the derivative floor and the exact extended-real constant are retained.
No global measurability assumption is added for the spectral fields.

The geometric caller can obtain the guard from the existing branch reserves
0 < l < u, l < pos < u and l < |neg| < u by taking epsilon <= l/u; the same reserves
bound the ratio by u/l, for which `exists_nat_ge` supplies a natural window.
The derivative floor c is a separate input. Identification with the actual
angular/radial sampling coordinate, its density and Jacobian, and a derivative
floor on every full slice remain obligations of the original geometry and
sampling owners. The selected material hitting time does not supply that
identification. Positive divisor reserves still require positive tolerance.

This phase-one refinement has no new canonical Lean source or native result.
Its complete declaration, plan and review are published before its proof
body is written. After coordinator and independent full readback, only that
new body may be implemented. Its native and explicit Lake checks will follow
the current B/C/D six-target gate and have separate receipts. D is not a
mathematical dependency. The six current sources, their 21 frozen inputs,
the six-target invocation and all previously published A evidence stay fixed.

The preceding queue paragraphs are historical observations from the D
phase-one packet. Subsequent actual results are distinct: the complete
b-native-02 run lasted from 2026-12-06 18:23:06.913 to 18:24:08.969 UTC.
Within it, B's producer exited 0 after 29.632 seconds of strict native
compilation; the following independent check exited 1 after 32.306 seconds.
Both steps and the failed check source are preserved. Its three API-name
repairs are being checked in b-checks-03.
C's c-native-01 ran at 18:33:28.150-18:35:16.678 UTC: both original Correction
inputs, the C producer and its independent file each exited 0 under strict
warnings. The actual public C theorem axiom list contains only propext,
Classical.choice and Quot.sound. These are native results, not Lake results.
At the 18:53:17 UTC receipt inspection, b-checks-03 and d-native-01 still had
no executed steps and were waiting on the original shared lock. The BCD
isolation probe exited 0 with all 61 read-only and 22 writable boundaries
checked and all 21 inputs unchanged; it invoked no Lean or Lake build.

Before this registration, root read all 759 Issue comments through
7462860747, the full root and CriticalEmbedding shallow trees at
bd96b4002e9908c6f53c4d659eb5de3fd60c1cb7, and the unchanged own subtree.
The 15 required existing source/configuration files, 52,528 bytes in total,
were fully read back at dc059d6c94df3949c7ae35cb725dbcf87a5aeb5d and matched
local bytes and Git blobs. Between those heads only the ThirdBatch01 and
ThirdBatch07 subtrees changed. There was no competing consumer claim or
new applicable AGENTS/claims file. The original three direct agents remain
in place. Theorem 1, the actual sampling construction, the physical inverse
and end-to-end convergence remain OPEN; work continues.

## Reuse handoff: the missing first derivative in the actual draw

`ACTUAL_SAMPLING_REUSE.md` and `INDEPENDENT_SAMPLING_INTERFACE.md` locate a
specific geometric obligation needed by Q02.03. They are source-level
mathematical reviews, with no new ownership claim or formal theorem.
`FIXED_MATERIAL_SOURCE_SKETCH.md` preserves the earlier conditional
one-dimensional sketch and its explicit application boundary. The current
B/C/D sources and the anonymous BC.J1 source remain unchanged by this packet.

The AH38 ordinary chart and AH34 radial readout are actual existing APIs.
For an opened covector, ordinary corank, the same projective chart/readout,
a positive first homogeneous coordinate and membership in the smaller
guards identify it with the chart reconstruction. A positive opening
parameter alone does not prove these facts. To transfer H31's derivative,
the geometry owner must additionally identify the actual wave's ordered
physical readings with H31 on a neighborhood of the selected curve point.
An equality of values at that point or of unordered kernel planes is
insufficient. The notes allow an equivalent first-derivative certificate;
they do not assume such a certificate has been constructed.

Once that identification is proved, existing direction coordinates,
physical spectral smoothness, derivative-neighborhood and Haar-factor
lemmas apply. The half-derivative lemma gives the whole-box floor mu/4
from H31's center bound above mu/2. The complete closed box must lie
strictly inside the larger smooth guard. The earlier scalar sketch already
uses an outer IccExtend and a strictly interior closed interval, including
its endpoints. A fixed-radius physical curve gives an angular direction;
a general joint tangent only establishes a joint angle/radius direction.

The law is the original bounded normalized stratum density, including any
correlation between angle and radius. In normalized adapted coordinates
the contraction a_h = r_S h^sigma enters once, in the derivative. The same
bound in physical coordinates uses a_h^(-d_v) in the density and
a_h^(d_v-1) in the transverse measure. In the AH38 model d_v = n-4 and
the transverse dimension is n-5. Uniform choices of openings, directions,
Haar factors, guards, support and spectral ranges remain necessary before
claiming a constant uniform in h. The notes retain these obligations and
the original owners of physical sampling, frames and the joint selection.

This publication introduces no Lean source and reports no new compiler
result. At the 2026-12-06 19:11:49 UTC inspection, the original b-checks-03
and d-native-01 sessions were still waiting; the validated C native results
and earlier B producer result are unchanged. The BC.J1 body has been written
only after its f105579e phase-one double readback and has passed static
review, with no native or Lake result yet. Theorem 1 and all remaining
geometric, inverse and convergence obligations stay OPEN.

## T8-E: the same real change of two physical columns, phase one

On 6 December 2026 the coordinator registered the complementary T8-E leaf in
[Issue 1 comment 7463453742](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7463453742).
Only `OrientedPhysicalGram.lean` and `OrientedPhysicalGramChecks.lean` are reserved.
The one proposed public name is
`CriticalEmbedding.ThirdBatch08.phaseRowGram_real_change_signed_ratio`.
The full registration was retrieved and compared byte for byte with the submitted
body; both fenced complete specifications match their separately frozen files.
This publication contains their bodyless `.lean.txt` specifications, the six-node
plan, the reuse inventory, and the independent review. It adds no Lean body.
Implementation starts only after the coordinator and independent reviewer have
fully read back this phase-one packet at its immutable commit.

The existing B06 `phaseRowGram_mul` supplies the actual simultaneous right
congruence. The proposed new conclusion reads both invariants from that same
transformed table: the imaginary cross entry is multiplied by `det A`, and the
real part of its complex determinant is multiplied by `(det A)^2`. The existing
positive-to-negative spectral ratio is preserved for positive real determinant
and inverted for negative determinant. Its only scalar hypotheses are nonzero
`det A` and a strictly positive original Gram determinant; its only ambient class
is `Fintype`. This covers both signs without assuming orientation or a global
frame on the material manifold. Identifying the actual two tables by the same
real transition along the opened curve remains the original geometry owner's
obligation. The signed ratio formula is algebraic; the existing phase-graph and
weighted-Gram hypotheses are still required when interpreting it as the wave's
physical spectrum.

The bodyless producer is 728 bytes, Git
`388dce8f6364c4873dbf15b9006107ccc42ccac0`, SHA-256
`00125684e9d8a5eb23551f5070bfff047ffab2d73719c9a2ccb184d6b265ee45`.
The three bodyless anonymous checks are 1,554 bytes, Git
`79223c580be4e59d5fc871cc47f5e011fe5efd1d`, SHA-256
`1443159f2eef73a53b6f6022c47980caf7b53bc92b982468071bfd4fb393bbf5`.
The first two must consume the new theorem on the old actual-Hessian fixture:
a nonorthogonal real determinant-two transition and a real reflection. The third
computes a determinant-one complex transition that changes the ratio. The plan
also records why changing only the forcing table can change the ratio even when
both data admit positive symmetric phase Hessians.

The source inventory at `c98f62256f31790bb2e0d3fe2240a5313854aa31` checked 1,663
Lean paths and 1,573 independent Git blobs. The coordinator separately read six
B06 files, 31,050 bytes, and rehashed their Git objects. The subsequent intake at
`fab51465d2c96d5558af6fb0f5a3fee7c4b46292`, root tree
`3a4268fd160b0d2df5a610e43f4c5bd0ec8569f3`, verified the complete root and
CriticalEmbedding trees, unchanged controls/pins, the unchanged mathematical
source subtrees, and this scope's unchanged 23 entries. All 789 Issue comments
through `7463431059` were included in the continuing ownership check. No matching
producer or competing ownership was found. ThirdBatch10's already published
positive-orientation discussion is credited explicitly in the reuse report;
the new leaf formalizes that matrix law with its negative-determinant alternative.

At the actual 19:31:40 UTC inspection, the existing B checks-03 and D native-01
receipts still reported `waiting-for-existing-lock`, with no steps and no exit.
Their pending sources and the six-target B/C/D Lake gate are unchanged. C's prior
strict successful source and check runs retain their own evidence. BC.J1 remains
a separate anonymous integration check; E adds no dependency to it. No new E
native or Lake invocation has run. Its eventual source, complete type and actual
`#print axioms` query, independent numeric consumers, and explicit Lake targets
will be recorded under separate actual runs. Theorem 1 and its outstanding
geometric, inverse and convergence dependencies remain open.

## 2026-12-06 — fixed Gaussian and orientation-sampling reuse follow-up

This entry preserves the complete 19,240-byte prior progress record from E phase-one commit `0982920bc3d4c1da4d26384507e78ffe2558767b`. It adds no claim, public Lean declaration or acceptance result. The new documents extend the existing D/E reuse discussion and retain the original owners of physical phases, sampling, the two-row inverse and global geometry.

- `COMPLEX_GAUSSIAN_REUSE_SUPPLEMENT.md` independently checks the four TB10 notes at `d01c3f7a7a25701f3a7c4bf3c88d04cb76c82484`. Their explicit seminorm estimate is valid for a real covector, symmetric continuous real-bilinear complex form and a common positive coercivity constant. The two zero indices give the sharp value one. Applying the estimate to the full carrier in material coordinates requires the actual linear coefficient `ell * xi / d`. The stripped envelope can use zero linear coefficient. The normalized whitened vacuum additionally contributes `(ell / pi)^(n/4)` to each seminorm. The original physical identification, parameter derivatives and Jacobian are still required.
- `ORIENTATION_SAMPLING_CALLERS.md` reviews the original condition-A callers and recommends no additional arithmetic reciprocal theorem. Each label uses its actual ordered rows and actual sampled ratio; constant row combinations in the displayed inverse occur after the small-divisor step. If the actual chosen frame gives the reciprocal ratio, its own derivative and range can feed B before the sample is chosen. On a whole protected slice with `0 < L <= kappa <= U` and derivative floor `c`, this gives reciprocal floor `c/U^2`; the actual frame, law and closed-slice hypotheses remain geometric obligations.

Issue `7463918262` records TB10's request that the original physical-Gaussian owner release a separate general quantitative leaf. It is explicitly a request, and no release was observed in the coordination readback for this entry. This window neither claims that leaf nor grants the original owner's scope. T8-D retains its already registered real radial Gaussian statement.

### Actual validation boundary

At **2026-12-06 20:12:23 UTC**, the original B `b-checks-03` and D `d-native-01` receipts both read `waiting-for-existing-lock`, had empty step lists and had no actual exit code. The original sessions are 9458 and 63280. Their frozen source bytes and the device 65040/inode 934756 lock are unchanged. C's earlier four native steps remain actual exit-zero records; its public theorem's actual axiom query reported only the three standard Lean axioms. No BCD combined Lake gate has executed, and neither J1 nor E has a native or Lake result.

After the published E specifications had both complete readbacks, the original roles prepared and statically reviewed the 3,994-byte producer and 6,376-byte checks. Removing the proof insertions restores the published 728-byte and 1,554-byte specifications exactly. The producer and checks SHA-256 values remain `ed952399c732d49bdf88f64827f6499fdfb5ddb06434a28915109a3fc73c6b7d` and `f047db7163665b4c02f43c41f9d23382eb8333c4a68985aba4119c3e8ebfc416`. They have not been promoted as verified modules.

The prospective validation scripts are statically prepared locally, with these hashes:

| Gate | SHA-256 | Current status |
| --- | --- | --- |
| J1 strict native consumer | `244832a7c6e0a4d2d0ca27ff1a94c6df9ca9e9e5f4f84d9a493cd3f3226fa7af` | Not executed |
| J1 explicit Lake consumer | `d24a1b8489569724a9e414328b71f00dc599268be34152ca79da4c0fcd468012` | Not executed |
| E strict native producer/checks and typed query | `381e555d9a597c799cae41752485bca4464a01277b838b4f07759af7f0071794` | Not executed |
| E explicit two-target Lake gate | `39928aa8785673d9bd487dd66fddda012186e8795fce8f35046ed3529b4c15d4` | Not executed |

The E query retains the same-head anonymous consumer, actual `#print sig`, `#check @` and `#print axioms`. Only the axiom command locally disables universe/all printing, keeping the strict three-name whitelist. Its exact 997-byte source has SHA-256 `dd9d45a4e52293d18f4bdeda390f3240a6e4fea41e0ef1bc97a0487f7ab9b13f`. Expanded proof-term printing is not an additional gate. The separate E Lake preparation will use exactly 18 original project source files in a read-only source layer, copied genuine caches and its own writable project output. Static checks reject any extra source-layer file, directory, symlink or special node and bind the eventual native result to the same Lake sources. These design and review facts are not build evidence.

The execution order remains the existing B/D requests, actual BCD explicit and default Lake stages, J1 strict native and separate explicit Lake, then E strict native/query and its own two-target Lake. Actual failures retain their original logs and exits before any repair. No additional native queue, lock replacement, team, descendant agent, branch or automation was created.

The unchanged root entry point still imports the proposition definition `PrescribedMetricTarget`. Its threshold precedes the manifold and metric, it keeps the exact critical dimension and the same map for embedding and metric equality, and it has no orientation, connectedness or parallelization assumption. It is not a proved main theorem. Theorem 1 and its remaining geometric/analytic dependencies stay open.

## Pending candidate preservation and AH41.CO reuse — 2026-12-06

`Validation/PendingSnapshot01/` preserves nine already-registered candidate source
texts, eight exact current validation programs and two helpers, frozen headers
and configuration, full historical attempts, and existing reviews **as data**.
The snapshot spans 20:33:56.331551–20:33:56.383214 UTC. Its seven files total
610390 UTF-8 bytes; every one of the 89 embedded original text records was
rehashed and compared before and after capture. The six payload files are
enumerated by `MANIFEST.json` (SHA256
`f20afd3c4ad8dac527f11dc25f83301d22efb824d3d7e3ffa5309e7462769acf`).
This is preservation, with no new canonical Lean module, public declaration,
validation command, or accepted result.

The actual status remains separated by gate. B's b-native-02 producer exited 0;
its old checks exited 1, and the three reference repairs remain in the original
b-checks-03 request. C's four c-native-01 stages really exited 0, with the public
axiom output in their actual logs; C has no explicit Lake result yet. B03 and D01
at capture both have `waiting-for-existing-lock`, empty steps and null exits.
Their original sessions 9458/63280 were polled without input after recovery and
returned the same live sessions with no output. D has no native result. J1/E
have reviewed proof candidates and programs but no native or Lake command.
BCD's recorded probe has `is_build=false`; its successful sandbox exit is not a
proof result. The six explicit BCD targets and original default target are still
the next common Lake gate after the pending native prerequisites succeed.

Old B failures retain their original source snapshots and complete logs. In
particular the old source hashes are not retroactively replaced by the repaired
current source. The data packet preserves the exact E query-printing correction
and the final E source-directory guard. It does not claim to include binary
caches or reproduce absent object inventories. Later commands must retain their
own actual source, input, exit, log, object and axiom evidence.

The new [AH41.CO reuse note](AH41_COMPACT_OPEN_REUSE.md) and
[independent mathematical review](INDEPENDENT_AH41_COMPACT_OPEN.md) concern the
fixed upstream phase-one commit `af64a514008c3550ab6013c63aaee3fb0fe3e05b`.
Its compact-to-open argument works for a pseudometric material space: one compact
set formed from a convergent sequence and its limit supplies the three common
parameters, with the real-power comparison in the required direction. This
mathematical review is not native acceptance of the upstream proposed theorem.
The frozen import `Mathlib.Data.ENNReal.Real` is deprecated at the actual Mathlib
pin; the precise replacement `Mathlib.Basic.ENNReal.Real` was sent to the original
owner in [Issue 1 / 7464487754](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464487754)
and the full posted body was read back. No upstream source or queued command was
changed by this window.

The additional native-family head keeps the same AH38 witnesses and all compact
conclusions, then fixes angular Haar measure before selecting a smaller material
neighborhood and common constants. That is a proposed Q02.04 second-angle edge.
It does not identify the physical determinant half-Hessian, admit the installed
material records, construct the actual joint sampling law, or supply Q02.03's
full-slice derivative floor for the actual spectral ratio. These original owner
obligations, and the B/C/J1/E premise boundaries, remain unchanged.

Only the original three direct agents were used. The shared lock inode is
unchanged; the prior TB09-to-TB02 handoff and TB02's later failed attempt are
other windows' evidence, not this window's results. No new native queue, branch,
forced ref update, automation, descendant, or competing claim was created.
Theorem 1 and its complete end-to-end validation remain OPEN; work continues
through the original pending requests and the previously frozen next gates.


## Actual B03 / D01 and repair02 evidence (2026-12-06)

This entry follows the PendingSnapshot01 capture chronologically; its historical bytes are preserved. B `b-checks-03` actually completed at 20:39:37.633768 UTC with native/wrapper exit 0. Its 147-byte public axiom report contains exactly `[propext, Classical.choice, Quot.sound]`; receipt SHA-256 `63521cb8e27923e2ccc0c90d0dfe7f31762fe7999aa3bd15a9149e641b07607b`. The earlier B producer pass remains separate. B's explicit Lake gate is still outstanding.

D `d-native-01` actually returned 1 at 20:39:57.597447 UTC. Hermite.Basic and Hermite.Gaussian passed first and supplied genuine five-facet native outputs; the 384-byte GaussianVacuum diagnostic identifies its missing explicit real argument. GaussianVacuumChecks was not started. The sole repair inserts the four ASCII bytes `|x| ` in the call to `Real.pow_div_factorial_le_exp`; the public head and all assumptions remain unchanged. The new 4130-byte candidate is `05d6d51a3f59656a693d1f8688ab7f6a3423704cc44d56a9ea43b3687dfa79a7`, while the failed snapshot remains `9e02cdb5948508ee8e2accaa1a53ed06211711266ccf7aab0966d203fef25e1c`. The original D02 request queued at 20:42:01.180004 UTC is the only native request of this window. Its separately timestamped archived waiting observation has no steps or exit result and is not counted as success.

`Validation/ActualBD01/` retains the complete actual receipts/logs/frozen inputs and the independent actual-event audit, plus the distinct repair and historical waiting records as UTF-8 data. There is no new canonical Lean publication or accepted theorem in this evidence entry. BCD's real six-target/default gate, J1 and E still follow actual D success. Source review confirms zero downstream configuration edits are required by the four-byte repair; the actual BCD snapshots must record the new source hash.

The already posted N01.C2 handoff is now recorded in `N01_C2_QUANTITATIVE_REUSE.md` and `INDEPENDENT_N01_C2_ORIENTATION.md`: with `L=1+U`, `L⁻²≤spectralRatio(u,4)≤L²`, derivative floor `α/L³`, and the sufficient J1 cutoff `0≤ε≤L⁻²`. A real moving-frame change needs an actual ambient-germ identity and continuous nonzero determinant to preserve the absolute normalized variable and derivative. Pointwise/within/ae identities alone do not supply this derivative assertion; the physical source law and joint measurability are still required. These are mathematical/source reviews of existing claims, not new implementations. All other owners and original three-agent roles are preserved. Exact Theorem1 and the full chain remain OPEN; work continues.

## Manual collector recovery and unavailable native session

The execution environment was reported reconnecting and then offline after the
last successful D02 read at 2026-12-06 22:09:54.594900 UTC. That read still had
waiting-for-existing-lock, no steps and null native/wrapper exit codes.
Subsequent execution and resume calls failed at the transport layer. D02's
later native outcome remains UNKNOWN_AFTER_TRANSPORT_LOSS; no replacement
request, lock or downstream gate was started.

Validation/OfflineRecovery01 preserves eight exact original texts (166,421
bytes): both BCD manual collectors, both J1/E manual collectors and four
independent static review tickets. The coordinator and original authors
recovered them from retained full tool output and original patch text, then
matched the previously recorded full UTF-8 size, Git blob and SHA-256.
Neither collector was run. Three additional root observation/review records
are listed as metadata-only because their full original bytes are not yet
recovered; this entry does not reconstruct their timestamps or contents.
The previous PendingSnapshot01 and ActualBD01 bytes remain unchanged.

MOVING_FRAME_COLUMN_JET_REUSE.md records a source-level handoff to the existing
TB10.N01.C3 owner. For the same actual ambient parameter, J=2*d*b'-b*d'
transforms by det(A)^3, while |J|/(d*sqrt(d)) is unchanged. Both frames must
supply their genuine derivatives and a neighborhood comparison; joint
measurability, same-law identification and uniform whole-box bounds remain
physical inputs. The fixed C3 and E heads were read in full at 85ba5255.
The original independent reviewer checked the algebra and its weaker
continuous-determinant route. This adds no Lean declaration or acceptance.

On recovery, inspect the original D02 attempt and process/lock state before
any next native request. The existing D -> BCD -> J1 -> E sequence and all
frozen public statements remain in force. Exact Theorem 1 remains open.

## 2026-12-06 22:49:55 UTC: E.J phase-one registration and frozen scalar/physical interfaces

[Claim 7466433828](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7466433828) registers one complementary scalar leaf T8-E.J and one anonymous consumer T8-E.J.C after fresh main be34784b83a75c6c2d271c52473595b7eb79a79b and 921 issue bodies. The sole public head in Specifications/ColumnJetNumerator.lean.txt is 567B/SHA256 3b4b21555ff7481f3bd1438756385012900f500bc17ccf00065730176a5ea87b; the independently designed physical consumer is 1118B/SHA256 f003b997b01c70510b3873c5b7752c7a91936910fbe1520abab014291a1c564d.

Four real ambient derivatives, continuity of delta, and one common scaling germ imply the raw numerator's cubic law, including zero d or delta. The uniform difference-quotient proof requires no derivative of delta and no division by any reading. The consumer obtains the two actual scaling identities from the existing E public theorem on the same X/F/A and derives nonzero-numerator equivalence. Existing E/C3 heads, actual-curve construction, uniform bounds and sampling-law ownership are preserved. PHASE1_E_J.md gives the exact dependency refinement, inspected pinned APIs and future native/type/axioms/Lake gates; INDEPENDENT_E_J_PHASE1.md is the independent review's exact original 3787B.

Validation/EJ also preserves the exact root 4077B and independent 1467B postpublication records for the prior d5bd7f13 recovery packet, as well as its actual published notice. These are cloud readback observations, not native receipts. No E.J proof body or native/Lake attempt exists at this phase-one capture. Original D02 remains UNKNOWN_AFTER_TRANSPORT_LOSS; recovery must reconcile its actual process, lock, receipt and inputs before the existing serial D/BCD/J1/E sequence and any later E.J verification.

The previous 33232 bytes of this progress file remain an exact prefix. Implementation is authorized only after actual phase-one publication and the root/original-audit fixed-commit full readbacks. The exact Theorem 1 and complete end-to-end validation remain open.

## 2026-12-06 23:22 UTC — same-workspace recovery and uncompiled E.J bodies

Issue #1 was fully read through comment 7466771498 (934 comments), then restoration/D03 facts were posted as 7466936794 and read back exactly. Main was re-read at 959b005a8d55336bdc26a352695e6eaaefb4c164; no new claim or public name was added.

The same executor returned at 23:09:31. Original D02 remains UNKNOWN after transport loss; its persisted 7194-byte waiting receipt, empty steps and null exits do not give its process outcome. The original lock inode was observed free once and immediately released. The explicit at-least-once recovery request d-native-03 then returned actual wrapper76 before Lean: selected cache paths were missing. Its six frozen source/control copies are exact to D02. The independent reviewer confirms 11455 missing donor facets and D01's intact ten Hermite facets; these are infrastructure observations, not new Lean acceptance.

Validation/Recovery02 preserves the actual reconnection identity record, recovered original tickets, lock probe, pre-execution decision, D03 failure, independent admission review, six-copy readback and published Issue notice without rewriting historical status. Exact donor recovery or an explicitly new reconstructed dependency context is still required.

After the 92a114fe phase-one double readback, E.J's 1952-byte producer and 1753-byte anonymous consumer were implemented and independently source-reviewed. Both full frozen heads are recoverable by deleting their sole recorded body insertion. Validation/EJ/Candidate01 saves those bodies, the original 4292-byte review, reversible V1/V2 typed/axiom query sources, and the complete phase-one POST records. All remain IMPLEMENTED_UNCOMPILED. No native/Lake/type/axiom acceptance is added.

GAUSSIAN_MEASURE_REUSE.md records existing pinned integral/characteristic-function/covariance APIs and the precise Q01 handoff; its original 1117-byte independent review is preserved. No physical normalization, uniform reconstruction, global theorem or new owner obligation is discharged by this source-only note. Existing owners and all prior failure records are retained; work continues.
