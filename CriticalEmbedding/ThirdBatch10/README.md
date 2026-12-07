# Third batch 10: derivative-to-density slicing

`TB10.N01` is a proved, independently checked support lemma for Q02.03. It turns a lower bound on the **actual derivative of the same scalar function on every whole real slice** into an inequality of measures. The initial explicit Lake build and the independent full-type/axiom query both exited with code 0. The public theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

This checkpoint does not prove the manuscript's Theorem 1. The global DAG is still unfrozen, and the public project entry remains unchanged. The actual spectral ratio, physical chart, sampling measure and constants required by the original Q02.03 owner are identified in `REMAINING_INPUTS.md`; they are not inserted as unchecked instances or axioms.

## Sources and ownership

The fixed manuscript is `yang-wc25/global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, file `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Relevant passages are 2428–2441, 2808–2829 and 2846–2851. The only public declaration added by this window is registered in [Issue #1, comment 7460598164](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460598164).

The four phase-one documents were published and completely read back at commit `26ba8dabbf2117d6f66bd659dd1e9c6acc55caca`, before proof implementation. `BLUEPRINT.md` records the exact public interface and N1–N7 graph. `PHASE1_REVIEW.md` is retained as a historical preimplementation review. No other owner's path, Lake dependency, public entry, branch or existing claim has been changed.

Third-batch #8 retains its arithmetic bad set, quantitative Lebesgue estimate, already-dominated-law consumer and probability normalization. This window's originally contemplated arithmetic leaf was withdrawn before registration or proof writing. The new derivative-to-density producer complements that work.

## Public theorem

In `SubmersionSlicing.lean`, namespace `CriticalEmbedding.ThirdBatch10`:

```lean
theorem map_restrict_prod_Icc_le_of_abs_deriv_ge
    {Y : Type*} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
    {B : Set Y} (hB : MeasurableSet B) {lo hi c : ℝ} (hc : 0 < c)
    {f : Y × ℝ → ℝ} (hf : Measurable f)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi,
      c ≤ |deriv (fun u : ℝ => f (y, u)) t|) :
    MeasureTheory.Measure.map f
        ((μ.prod MeasureTheory.volume).restrict (B ×ˢ Set.Icc lo hi)) ≤
      (μ B * (ENNReal.ofReal c)⁻¹) • MeasureTheory.volume
```

The 507-byte header matches the frozen interface byte for byte; SHA-256 is `d6313d814834e6cde22933c8df3f8ac43ec897f5c0adeb71cc94cf55da6a1443`. The independent Lean query also checks its complete type at an arbitrary universe `u`.

There is no finite-measure or SFinite assumption on the transverse measure, no condition `lo ≤ hi`, no inverse-map input, and no supplied sign or continuity assumption on the derivative. Empty and singleton intervals, empty bases, infinite transverse mass, and arbitrary measurable targets are retained. Positivity of `c` excludes the totalized derivative's nondifferentiable case, so genuine differentiability follows from the stated hypotheses.

The proof first applies the real mean value theorem to any distinct pair with equal image. This would give a zero derivative in the same interval, contradicting the positive absolute floor; hence each slice is injective. Mathlib's one-dimensional Jacobian formula applied to the measurable preimage of an arbitrary target yields

```text
ofReal(c) * volume(slice preimage) ≤ volume(target).
```

Only the positive finite factor `ofReal(c)` is inverted. Existing B07 `prod_measure_le_of_section_le` then integrates the slice bound, and the map/restrict formulas give the inequality of measures. No second Fubini or inverse-function development is introduced.

The whole-interval hypothesis matters. On the disconnected set `[-2,-1] ∪ [1,2]`, the function `t ↦ t²` has absolute derivative at least 2, but the preimage of `[1,4]` has length 2, exceeding `3/2`. This example marks the boundary of the claimed statement; it is not a counterexample to N01.

## Checked weighted contraction

`Checks.lean` contains one anonymous consumer, with its interface reviewed before implementation. It uses the actual affine contraction

```text
Tδ(y,t) = (b + δ • y, s + δ*t),       δ > 0,
σ = (volume.prod volume).restrict (B ×ˢ Icc lo hi).
```

For an actual longitudinal derivative floor `c > 0` on `Tδ(B ×ˢ Icc lo hi)` and an actual source density `w ≤ᵐ[σ] D`, it proves

```text
Measure.map (f ∘ Tδ) (σ.withDensity w)
  ≤ (D * (volume B * (ENNReal.ofReal (δ*c))⁻¹)) • volume.
```

The chain rule produces the floor `δ*c` for this same composed function. B07 `map_withDensity_le_of_map_le_smul` transfers N01 to the same weighted source measure. It works for `d = 0`, `D = 0`, and infinite transverse mass; no such factor is canceled. With a fixed normalized source and `δ = r_S h^σ`, this supplies the required inverse-contraction price once the physical inputs and uniform constants have been established.

The independent query replays this anonymous proof byte for byte except for replacing its declaration introducer with a temporary private name. That permits an actual transitive axiom query on the whole proof, in addition to querying N01 and the extra B07 weighted dependency. All three outputs contain only the standard three axioms. The temporary name is not a second public theorem.

## Native verification and reproducibility

Lean is 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`); Lake is 5.0.0-src+eb6cafb. Existing pins remain Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, with the same ten dependency pins. The initial local copies of the three control files contain one additional terminal line feed; their exact bytes and canonical hashes are recorded in `verification/INITIAL_CONTROL_COPIES.json`, and those local formatting differences are not proposed for publication. All ten dependency HEADs and their tracked source cleanliness were checked after filling the missing Mathlib cache.

The first explicit command was:

```bash
lake build CriticalEmbedding.ThirdBatch10.Checks
```

It ran from 2026-12-06 16:41:59 to 16:42:46 UTC, completed 2,838 Lake jobs, and exited 0. Both new sources were actually compiled. The independent fresh Lean process ran from 16:45:32 to 16:45:45 UTC, checked the full polymorphic type, replayed the weighted proof, printed all three axiom sets, and exited 0. Raw logs, receipts, query input and source hashes are in `verification/`.

The target build emits module-system migration warnings from existing legacy dependencies and one such warning from the new producer. Its legacy import style is compatible with those dependencies. The independent query emits one unused instance-binder-name warning. These warnings are recorded rather than suppressed; neither command reports a proof error or a use of `sorryAx`.

To reproduce the independent query from a checkout, copy `verification/NativeVerification.lean.txt` to a temporary `.lean` file, then invoke `lake env lean -j 1 -R` with that file's containing directory and its path. The copy must preserve the archived bytes. `verification/SOURCE_MANIFEST.json` identifies the actual project source closure used in the initial build.

Default `lake build` ran from 16:47:34 to 16:47:55 UTC, completed 2,608 jobs, and exited 0; it is recorded separately. After this run, the three local control copies were restored to their exact canonical bytes, as recorded in `verification/CANONICAL_CONTROLS.json`. Its root currently imports only `Foundations.Target`, which defines the theorem's proposition; success there is not a proof of Theorem 1 or a build of every unimported project module. Publication requires another current-main/claim comparison and a nonforced expected-SHA update, followed by complete readback. Initial local native receipts do not claim a later remote HEAD.

## Remaining proof work

The original geometry owner must identify the same spectral ratio in the same broad sampling chart, supply a fixed transverse direction whose derivative floor holds on the whole relevant rectangle, and identify the actual normalized source density. Constants must be chosen over the fixed finite menu before the grid is refined. The arithmetic bad-set estimate is then consumed from third-batch #8.

The manuscript's main theorem additionally needs the actual global reference and update producers, compatible bundle/index constructions, and all original residual and height budgets on one physical sequence. No result in this directory supplies those missing constructions or triggers the main-theorem release gate.


## Current-base validation and further reuse

At synchronized main `4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca`
(tree `520fd79036b6ffcf2e94be9fd5289bdc19a826a3`), the full tree had
12,471 entries and was not truncated. The 650-comment claim snapshot was
reviewed before renewal comment 7461142721. None of this theorem's existing
source dependencies, shared control files, target, or dependency pins had
changed. `verification/CURRENT_BASE.json` records their exact blob identities.

With canonical control bytes restored, four commands ran under the shared
build locks from 16:57:40 to 16:58:02 UTC. The explicit target build, a fresh
Lean compilation of `SubmersionSlicing.lean`, the independent full-type and
three-axiom query, and the default build all exited 0. The target and default
builds explicitly report replayed results; the two `lake env lean` commands
start fresh Lean processes. The production-source process is silent and
successful. All 21 recorded inputs are identical before and after, and all
ten package HEADs match the manifest with clean tracked sources.
`verification/rebased-native-01.json` and its four raw logs record this run.
The independent reviewer separately recalculated the hashes and package
state in `verification/rebased-independent-review.md`.

The continuing mathematical reviews are in `reviews/`. They check smooth
zero extension of the mixed inverse on the same closed forcing support,
net-label dispatch, and the complete old neutral quartic coefficient,
including cross-ancestor cancellations. These are proof reviews, not new
Lean theorems. The subsequent inverse-jet reuse search found the existing
`GlobalEmbedding.Continuation.actual_inverse_slow_weighted_jets_on_samples`
and the earlier B10/Q03 handoff. Its normalization already yields the
single inverse-gap price at each fixed grade; no duplicate wrapper or new
claim was introduced. Actual carrier and symbol derivative inputs remain
the original owner's work.


The next synchronized baseline was `a5ff86a016203157b07e9ddd28cec088fa480428`.
With exactly the same 21 source/query inputs and ten package pins, a further
actual explicit target and default build ran 17:04:43–17:04:51 UTC; both exited
0. Those receipts are `verification/rebased-native-02.json` and its two logs.
The final publication preflight records the newest parent and full tree,
compares every actual tracked input and the four existing local-scope files
by immutable Git blob, and preserves all other contributors' changes.
This establishes input identity with the successful native run; it does not
relabel the recorded run as having occurred at a later commit. A further
already-queued validation remains a post-publication check, with no success
claimed before its command actually starts and finishes.

## Published N01 and next phase-one leaf

The first source packet was actually published at commit `0c08d07afe618e7f0112f546e8eca9f77c6ccef5`, sole parent/expected SHA `3c5c8e161897fd0893fbfbdb8c1edfbf15902493`, force=false. Root fully read back all 38 files (178054 bytes); an independent reviewer fully read back six critical files (44925 bytes) and checked all manifest hashes locally. The evidence is in `verification/first-source-publication-readback.json` and `verification/first-source-publication-independent.md`.

The queued post-publication validation subsequently ran on `4b104ddf41c74d879a4e4ae2419ff7d039dcfd2f` from 17:22:46 to 17:23:01 UTC. The explicit N01 target and default Lake build both exited 0. The 21 inputs were unchanged and all ten pinned dependency worktrees were tracked-clean. See the raw `publication-native-01` logs/receipt and the separate independent review. This is actual incremental validation on that recorded base, not an N02 compilation or a proof of the target proposition.

`TB10.N02` now specifies one complementary actual-carrier derivative theorem plus two anonymous consumers. The exact scope, headers, fine DAG and reuse decisions are in `CARRIER_PHASE1.md`; the existing local graph is extended without changing the public DAG. At this phase-one publication N02 has no proof bodies, native compilation or axiom-query results. The original three roles proceed only after complete phase-one publication readback.

`MANIFEST.json` is preserved as the historical first-source-packet manifest and is valid for the immutable 0c08d07a snapshot. It does not claim to hash later README/BLUEPRINT/subgraph revisions. `CARRIER_PHASE1_MANIFEST.json` separately lists the current phase-one additions/changes. The main theorem remains OPEN; original #8 keeps physical carrier instances, sampled guards and mixed inverses.

## Original-occurrence consumer specification

N02.J6c adds one anonymous consumer specification in CARRIER_TREE_PHASE1.md (claim 7462140899). It starts from the literal original occurrence product, computes net integer multiplicities with mapDomain, and needs positive wavelengths and phase regularity only for surviving labels. This phase-one extension adds no public theorem and has no native result. The earlier N02 phase-one manifest remains historical to commit 6463e385; CARRIER_TREE_PHASE1_MANIFEST.json separately lists this extension. The exact f2a3f777 reuse-publication readbacks are archived alongside it.


## Controlled-segment consumer specification

N02.J6d adds an anonymous, finite-order segment consumer (claim 7462578794). Its full interface, actual differentiability step and five-node graph are in CARRIER_SEGMENT_PHASE1.md. Only after complete phase-one readback will its body be written. Existing mean-value and chart-composition APIs are reused; the original physical carrier and guard constructions remain open. This packet also archives the preceding J6c phase-one readbacks and new mathematical/API reviews. CARRIER_TREE_PHASE1_MANIFEST.json remains historical to 8960d9f0; CARRIER_SEGMENT_PHASE1_MANIFEST.json lists this increment. The first actual N02 target attempt exited 1 at 18:35:47 UTC on 2026-12-06; its complete evidence was preserved before a minimal producer repair and a separate second run. No N02 native success or main-theorem closure is asserted.

## First N02 failure archive and continuing integration

`CARRIER_NATIVE_FAILURE.md` records the actual failed first target, its complete 29-file byte-preserving archive, the minimal 5752-byte repair, and the dated observation of the one existing second native operation. No N02 source is accepted by that evidence update. J6d's phase-one publication at 264cc9b4 has since received complete root and independent readback; its body and independent replay are statically reviewed candidates awaiting their own later native gate. Further reviews connect actual integer carriers, changing stress frames, the marked Schur opening, and source-measure domination to existing APIs while retaining the physical producers as explicit obligations. Earlier phase-one manifests describe their original commits, not this later README.


## Quadratic carrier integration specification

N02.J6e (claim 7464028117) tests the original N02 interface on the actual P04 quadratic real carrier at wavelength d squared. CARRIER_QUADRATIC_PHASE1.md gives the full anonymous head, fixed reuse, exact normalized-field formula and constant-one endpoint bound. This packet adds no canonical Lean proof or native acceptance. It records the width distinction between a stripped envelope and a full fast wave, the previous d01c3f7a dual readbacks and the reviewed manual archive helper. The distinct Schwartz proposal remains unclaimed pending explicit original-owner release. All earlier manifests retain their original scope.


## Scalar spectral-ratio integration specification

N01.C2 (claim 7464546208) consumes the accepted slicing theorem and the existing B06 spectralRatio directly. Its exact head and six-node proof plan are in SPECTRAL_RATIO_PHASE1.md. The input is the range and actual slice derivative floor of the same normalized scalar u; the final ratio's floor is derived with explicit cubic price. Actual geometric u, chart, branch and sampling inputs remain their original producers' work. This phase-one packet contains no canonical C2 source or new native acceptance. It also preserves the preceding J6e dual readbacks. Earlier manifests keep their historical scope; Theorem 1 remains OPEN.


## N02 and original-occurrence consumer: actual native acceptance

The repaired normalized_carrier_fderiv_and_jet_bound and its three original anonymous consumers now have five actual successful gates (2026-12-06, 21:13:53–21:16:27 UTC). The targeted Lake build completed 2195 jobs; the producer separately passed warning-as-error source checking; both exact private replay queries and the default 2608-job build exited 0. Actual transitive axioms for the producer and all three replays are only propext, Classical.choice and Quot.sound. The consumer warnings are retained with their true non-strict scope.

verification/n02-author-02/ preserves the complete 35-file completed snapshot, exact source identities, all raw logs and the independent native review. The three canonical Lean sources have the same published heads. The first failed source and its real failure logs remain separate. verification/candidate-snapshot-01/ keeps the earlier six source candidates, five private queries, six interfaces and 15 review records, including the historical waiting receipt; those captures are not retroactively changed into completed results.

J6d, J6e and N01.C2 remain outside the completed run and await their own native validation. The two new physical-ratio review files describe the determinant derivative required by normalization and the direct N01 route when B06 already gives the final-ratio floor. Original producer ownership and all nine historical manifests are preserved. The default entry remains a target proposition definition, the public DAG remains unfrozen, and Theorem 1 is OPEN.

## TB10.N01.C3: actual column jets at a positive-determinant opening

Issue #1 comment 7465823737 registers one further anonymous consumer,
SpectralRatioColumnJetCheck.lean. The complete 1171-byte ordinary-import
header is frozen in interfaces/N01ColumnJet.lean.txt; its six internal
obligations are in COLUMN_JET_PLAN.md and the existing subgraph.json.
It calculates the derivative of the same sqrt-weighted physical ratio
from the actual entrywise first derivatives of X and F. The numerator
retains 2 d b-prime minus b d-prime. The derivative is allowed to vanish.
The actual sampled direction, a uniform nonzero floor, chart buffer and
same source law remain physical-owner obligations. No new public name,
producer, phase graph, eigenvalue definition or matrix-root regularity
assumption is introduced.

This is phase one only: no implementation body or new native acceptance
is included. The coordinator and original independent reviewer must both
read back the fixed publication completely before the original proof
developer begins. The existing 38-input successor request remains intact.
The five canonical B06 dependency sources and three ownership documents
are preserved in verification/column-jet-phase1-01/dependency-originals.json.
The two actual 79c5c62f postpublication receipts are copied unchanged.
The global-target review records the same-history and branch-separation
obligations; it neither changes Target nor claims its proof. Theorem 1
and the public unfrozen DAG remain open.

## TB10.N01.C4 — actual weighted ratio under the same restricted source

Claim 7466616542 freezes the complete 1271-byte anonymous interface in
[interfaces/N01PhysicalLaw.lean.txt](interfaces/N01PhysicalLaw.lean.txt). Its
[plan](PHYSICAL_RATIO_LAW_PLAN.md) adds six obligations to the existing graph.
The raw X,F entries are jointly measurable. Their literal B06 spectral ratio has
the stated ordinary derivative floor on every entire closed slice. The same
restricted measure sees the actual H-graph and PSD relation almost everywhere;
B06 then identifies the actual weighted-column reading with that measurable raw
representative. The consumer derives both AEMeasurable and the N01 image bound.
It does not assume either conclusion, a measurable H, an SFinite transverse
measure, or positivity away from the sampling graph.

The complete header, explicit complex Borel import, source and ownership
reviews, and fixed source originals are stage-one material. No C4 body or native
result exists in this publication. The original three roles may implement only
after root and independent full fixed-commit readbacks. Physical directions,
whole-box floors, signed spectral branches and the actual sampled law keep their
existing owners.

C3 candidate 02 and its exact private replay were published and fully read back
at b77200d019787416599f8386c0d61de674a765c4. The canonical C3 path remains absent.
Its graph status now records that uncompiled candidate without changing its
1171-byte head or six original mathematical steps. The old 35669 request never
contained C3 or C4; its final outcome is still UNKNOWN after transport loss.
Its 38 inputs are recoverable from the published index, not evidence of a run.
The previous C3 publication's four actual PRE/POST notes are preserved in this
stage-one evidence. Accepted results remain 2 public theorems and 4 anonymous
consumers; the exact Theorem 1 remains OPEN.

## C4 candidate and actual recovery history

C4 passed its complete phase-one gate at d16b9438de7a2bc567c054a4f393a1cec12b7ccb:
root and the original independent reviewer had both read the fixed packet in full
before implementation began. The 3724-byte anonymous candidate and 5965-byte v2
private replay now appear as text under verification/physical-law-candidate-01/.
The candidate strips back to the same 1271-byte head. The replay has the identical
body, a full two-universe type, a separate complete anonymous application, and an
actual private-name axiom command prepared for a later run. The earlier unrun v1
is retained because it omitted that separate application. No C4 canonical source
or native acceptance is installed by this archive; C3 remains uncompiled too.

The physical handoff keeps the elected zero crossing: for b(t)=eta*t and
 d(t)=D0+D1*t+D2*t^2, the numerator is eta*(2*D0+D1*t), so a sufficiently small
buffer gives a floor when eta is nonzero and D0 is positive. On positive signed
branches, 16*J=m^2*(p+m)*R-prime connects that numerator to the actual ratio.
The same chart, positive opening and full closed-buffer derivative must be fixed
before sampling. Joint measurable table extensions agree on the required buffer;
AE equality alone does not transfer derivatives. Angular contraction pays its
inverse scale once. The existing R03/E02 global height path already covers empty
and disconnected M, so the ownership review adds no component-translation node.

The original successor 01 terminal is still UNKNOWN. Restored attempt 02 actually
exited 255 at its single missing cache-executable command; no theorem was checked.
A separate, fully hashed private view was copied and finalized after preserving a
real initial copy failure caused by 44 omitted Git directory paths. The complete
4526-module inventory and 57287-file copy index are losslessly archived as gzip.
This is a new derived context, not a reconstruction of the lost runtime history.
Attempts 03, 04 and 06 each actually exited 75 on the original primary lock with
zero child commands and no queue. Attempt 05 actually exited 1 at the argument
check because the coordinator omitted the required spec hash; it never reached a
lock or created a receipt. All failures, exact scripts/specs and original reviews
remain separate. None of these attempts supplies native theorem or axiom output.

Accepted results remain two public theorems and four anonymous consumers. The
pending J6d/J6e/C2 ten-command sequence still precedes the separate C3/C4 native
gates. The default Lake entry still defines only the target proposition. The
exact Theorem 1, its physical producers and the public unfrozen DAG remain OPEN.

## TB10.N01.C5 — original scalar law from a common measurable buffer

Issue #1 comment 7468260132 registers one public scalar corollary of the accepted
N01 theorem. Its complete 826-byte head is in interfaces/N01BufferedLaw.lean.txt;
BUFFERED_SUBMERSION_PLAN.md and the existing subgraph give six small obligations.
The original total scalar f need only be jointly measurable on the same measurable
buffer W. Every point of the original closed slicing box has a vertical ambient
neighborhood contained in W, and the original f has the positive derivative floor
there. A measurable extension preserves these full germs, allowing one application
of N01 including both endpoints. Equality almost everywhere for the same restricted
source then returns AE measurability and the actual pushforward bound for f itself.

The sole proposed public name is map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer.
B07's existing map_withDensity_le_of_map_le_smul consumes precisely those two
conclusions for the same f and source. A downstream caller still supplies its
density bound. The earlier suggestion to use an anonymous check is preserved
unchanged, alongside this concrete public-consumer rationale and both role reviews.
This result does not imply T8-B's full-domain measurability input. The germ guard
is sufficient for the single closed-interval proof, not a claim of minimal
hypotheses for the final measure inequality. Physical buffers, elected directions,
whole-box floors and the true sampling law remain their owners' obligations.

This publication is phase one: no BufferedSubmersion.lean body or C5 native result
is included. Root and the original independent reviewer must each completely read
the final main commit before proof implementation starts. The proposed source
imports only SubmersionSlicing; no packages, pins or Lake settings change.

The recovery archive preserves all 18 actual C3/C4 incremental and combined-01
inputs as lossless gzip, plus 13 exact orchestration records. Incremental copying
really completed with exit 0 and all 3145 regular files (184139403 bytes) were
fully read back by root and independently. Combined-01 really exited 75 on the
original primary lock: all 17 commands remained unrun, no gated child started,
and no waiting task was created. These data and admission outcomes establish no
Lean proof. Successor-01 remains UNKNOWN; all earlier failure and busy histories
remain unchanged. The previous C4 publication's six full PRE/POST notes and its
actual Issue notice are retained as original text. Accepted results remain two
public theorems and four anonymous consumers; the exact Theorem 1 remains OPEN.

## C5 candidate checkpoint after actual native attempts 01 and 02

The frozen buffered-law contract at `4aeafd154522337ffeb11e53c3cb278ccea04c49` has an exact 1814-byte candidate, preserved as text in [buffered-law-candidate-01](verification/buffered-law-candidate-01/README.md). Its body was started only after the root and original independent audit completed the fixed-commit publication readback. Removing bytes [789,1777) recovers the complete 826-byte frozen head.

No new theorem is accepted. C5-01 actually timed out (wrapper 124) while rebuilding DifferenceBound. After an independently verified copy of nine authentic prerequisite bundles (63 files, 1301832 bytes), C5-02 actually replayed six B07 modules and N01, generated the C5 setup, and ended with Lake leader -9 / wrapper 137 after 123.451448 seconds, before the controller deadline. There is no C5 source diagnostic, olean, public-type result or axiom output. All three subsequent gates were unrun in each attempt; the supervisor's nonzero-exit descendant limitation is documented without asserting an OOM cause or a surviving orphan.

The packet contains the exact candidate and public query, complete native receipts/raw logs, all data-stage originals, independent reviews and full setup snapshots. Its deterministic gzip preserves 55 original records totaling 1236617 bytes; the earlier 18 phase-one recovery originals remain referenced in their existing archive. A separate bounded execution of the original single-thread strict-source command is being prepared; it is not a substitute for the outstanding Lake, public-axiom or default gates. The older 17-command backlog is unchanged. Acceptance remains two public theorems plus four anonymous consumers, and the exact Theorem 1 remains OPEN.

## 旧门输入复核与离线证据保全（2026-12-07 UTC）

[完整原件与审查](verification/legacy-gates-input-review-01/README.md) 保存离线前旧 17 门的依赖盘点、六束供件来源、N02 专用 15 文件物化程序及绑定规格、原 9,839 字节私有视图清单，并归档 f314 发布及 strict01 的 10 份完整记录。三份恢复原件均与离线前 Git/SHA-256 相同；现场物化尚未运行。B06 的 43 件候选继续待核，当前供方的部分依赖不可读，历史严格源码通过不能代替现产物的完整来源证据。

C3、J6d、J6e 增加固定源码数学静审：谱比值导数的分母与芽方向、闭线段统一 4H、同一实二次载波的 d² 抵消及算子范数。冻结头和候选正文均未改。J6d 后续只可按原第 2 门作独立严格源码观察，其余原门与 C5 各门仍须真实检查；没有最终新运行规格。原执行环境 offline，继续原三直属的云侧复核，不重开团队或排自动重试。

本次没有 canonical Lean、公共配置、既有 subgraph 或他人路径变动，没有新公理输出与原生验收。计数仍为 2 个公开定理、4 个匿名消费者。旧 UNKNOWN、C5 超时/非零与 busy 历史逐字保留，精确 Theorem 1 仍 OPEN。

## C2 候选 02 与 C4 全域可测静审

原 C2 的两处 `<;> ring` 按固定 FieldSimp/UnusedTactic 实现调整，生成新的 4510B 匿名源与 5616B 同体私验。只有两处可逆战术编辑，878B 已公布无体头、数学前提、查询完整类型与四条公理请求均保持。未观测旧稿实际 linter 失败，新稿尚未执行 Lean。原17门输入与忙锁实录仍使用旧稿，不能回填为候选02结果。

见 [候选02及静审](verification/spectral-ratio-candidate-02/README.md)。C2 只需单独重建 B06.SpectralRatio 这一新增项目叶；它的九项目导入图含消费者、N01及六个B07，不用N02或209增量。八个既有源码与新候选共43248B已全文核对；此前私有输出状态仅为历史观察，B06的43件供件仍待核。单叶构建后须实际执行候选目标、严格源码、同体私验三门，默认入口等未付验收保持原状。

C4 原3724B源码及5965B私验不改。[全域可测审查](reviews/physical-law-raw-measurability.md)逐步核对全域raw、同一限制测度下的AE Gram身份和map转移；[代数样例](reviews/physical-law-discontinuity-example.md)说明raw未必连续，同时明确样例不满足物理AE相位前提，非论文反例。两个既有节点仅追加上述版本或审查指针，没有更改既有依赖和原生结果。

原执行器最新只读恢复检查仍在启动前HTTP502。此包无原生编译、无数据暂存或新marker，无canonical Lean安装。仍为2公名+4匿名消费者，精确Theorem1 OPEN。原三直属继续原分工，不新增团队或自动唤醒。

## 实际源律与 H31 缓冲盒接线的静审

[同一实际源律交接](verification/actual-source-law-review-01/README.md) 保存原三直属的六份完整说明、两稿的可逆修订和固定源码身份。给定 Q≤M•σ，应先对 raw 在 σ 上建立可测性与推前界，再在 Q 上用真实的 AE Gram 身份换成实际读数；现有 Mathlib 的 AEM 版 map 单调、缩放和同源等价接口已经足够。两组同一 2×2 矩阵的例子分别核查 AE 等值不能移送点态导数，以及 Q-AE 不能逆推 σ-AE；均非论文反例。

H31 自身已给实际谱比在整块闭保护区的环境光滑性和固定参数的时间地板。降至有限 C¹ 后取正则集内部，可为可测仿射参数族构造 C5 的纵向缓冲；全闭盒映入原保护区时，收缩因子 a 精确给 aμ/2。无需补全域可测性、参数球紧性或统一正行列式下界。实际角径抽样与这些模型参数的身份及源支配仍归原几何/抽样 owner。raw 版本在双方已有环境可微且原 H31 窗非退化时，也可保留两个端点的导数。

此包只增本窗审查资料及本 README 追加，不改现有 subgraph、冻结头、候选、查询、canonical Lean 或公共配置。C5 尚未原生验收；已有两公名、四匿名消费者的计数及全部旧运行状态不变。执行器最新恢复仍启动前502；B06 单叶的独立执行绑定、现场核对与实际编译尚待完成。精确 Theorem1 OPEN，原三直属持续原任务。

## TB10.N01.C5.A1: affine-time buffer interface

Issue #1 comment 7472126042 registers one anonymous consumer under the existing C5 scalar-law scope. The frozen 954-byte head is in interfaces/N01BufferedAffine.lean.txt; BUFFERED_AFFINE_PLAN.md contains five mathematical leaves. The observation remains the literal r(p(y),s₀(y)+a*t), with arbitrary measurable Y and arbitrary μ. Ambient C¹ on the entire closed-box image supplies a measurable buffer, and the fixed-time derivative floor c becomes a*c once.

The prior TB08 fixed-p/Unit scalar-draw sketch is retained in verification/buffered-affine-phase1-01/ownership.md. Physical charts, opening choices and actual sampling-law identities remain with their original owners. This source review records 31 fixed originals, 812787 bytes, and the original independent mathematical review. It does not supply the recursive native closure or an accepted C5 import.

This is phase one: no implementation body, canonical Lean module, new public declaration, Lean run or axiom output. Body development requires root and independent full actual POST for this publication. This window's accepted count remains two public theorems plus four anonymous consumers. Exact Theorem 1 remains open.

After the environment update, root and the original auditor independently observed the seven historical workspace/view/lock/binary paths absent in the current visible namespace. Only an isolated source-review directory was created for text and AST checks. No original lock was recreated and no native gate launched. B06 controller revision and the theorem work continue with the same three direct agents.

## C5.A1 candidate and B06 first-target source review

The original proof agent supplied the complete anonymous affine-buffer consumer after both actual phase-one publication readbacks for 8b71041425718dd95b0fa25608e907258570cabb were complete. The candidate is 3494 bytes (Git f489806c147db735cc3675f4e0b650a427e72e6c); deleting UTF-8 [917,3457) exactly restores the frozen 954-byte head. Its 5815-byte private query preserves the whole same body, two independent universes and all 23 parameters/instances. The original reuse and independent roles passed the source/type review. See verification/buffered-affine-candidate-01/ and its combined MANIFEST.json.

The construction obtains a measurable pullback of the open finite-C1 locus and full time neighborhoods at both closed endpoints. The actual chain rule yields a*c once, and C5 receives the same Phi and sigma. The actual subtype_mk API supplies the W-to-O restriction intended in the frozen plan. C5 remains unaccepted, so A1 still has no executable import or native acceptance. No canonical Lean file, public name or actual axiom output is added here.

The same checkpoint preserves all three B06 single-target controller drafts and independent reviews in verification/b06-single-gate-review-01/. The reviewed v3 admits missing compiled configurations from fixed source instead of requiring old C5 artifacts. It still demands a fresh Built target, real setup/trace and all actual payload hashes, plus the original locks and complete descendant cleanup. All four configuration traces and source hashes were independently verified; this is source review, not a run. Its spec remains DRAFT_NOT_AUTHORIZED. The latest seven-anchor lstat observation is recorded with its real time and does not prove old process termination or lock release. No alternate runtime or native queue was created.

The accepted contribution remains two public theorems and four anonymous consumers. C2/C3/C4/C5/A1 and J6d/J6e gates remain unpaid. Exact Theorem 1 is open; the original team continues the actual H31 sampling-source and uniformity interfaces while native prerequisites remain unavailable.

H31 source-law and uniform-constant handoffs now record the exact same-time Lipschitz condition for a common center margin, arbitrary dominated-source and original-sample-space pushforward, and the cost of any new conditioning. Their independent review preserves the original physical same-germ and uniformity obligations. A separate read-only coverage check of NB10's official archive index finds all 1656 platform sources plus 6624 facets, with the five Lake source paths explicitly mapped under src/lean/lake. It verifies no payload hashes and authorizes no native run.

## Opened Schur geometry, physical inputs and original P04 avoidance

The [opened-Schur review packet](verification/schur-opened-germ-review-01/README.md) records the original team's mathematical and fixed-source handoff. Review03 supersedes the two preserved initial drafts. H31's central certificate already forces real independence of its right pair and independence of the three actual left rows; no equivalence of the whole auxiliary left space with the true cokernel is needed. Actual right-kernel membership and the three left-range annihilations remain physical tests.

A single right inverse for the three left rows yields a globally affine projection and the prescribed rank block, so the existing P04 Schur-family lift receives a global smooth center-line-zero target. The actual opened curve and root/readout identities remain local. The packet also records positive radial and oriented-frame invariance, the finite material-contraction tests, and the basis constant and finite patch choices needed to obtain an ambient scalar derivative floor for A1.

For the original P04.02 owners, the low-rank alternating-combination theorem, Numeric.lean's n>=12000 election inequality and the finite-parameter projection theorem are already reusable. Ordered bordered determinants remove the matrix inverse denominators. The same real parameter family must still pay the joint derivative rank, common physical domains, mark coverage and earlier constraints. The isolated raw Gram example is a countermodel only to weaker input implications, not to Theorem 1.

Four original c382 PRE/POST receipts are retained unchanged. This checkpoint changes no subgraph, frozen signature, Lean candidate, query or execution draft. No new claim, public theorem, native command or axiom output is recorded. Accepted ThirdBatch10 remains 2 public theorems and 4 anonymous consumers; C2/C3/C4/C5/A1 and the final gates remain unpaid. The exact Theorem 1 is OPEN. The original three direct agents continue, and shared recovery remains under the original coordinator.

## 同一实右对和联合变分的后续复用

`verification/joint-variation-and-b06-reuse-01/` 归档原 P03/P04 的同点子式选择、实际联合 Gram 右逆、四槽保能量保值截面和有限共同参数球审查。它复用已有开集多项式、弱读数、全法向 Gram、球变化和紧标记原像界接口；真实同一高点选举、复化识别、原有限参数族及最终物理场仍由原路径装配，无新正式节点。

同包保存 B06 的8280项平台身份表与跨窗回执：1656历史源码身份相同；2073外包源码/有序边和实际ILEAN结构已交叉，2072个ILEAN单体摘要相同。TB01的工具链数据完成不等于运行启用，v3仍草案；首命中、外包新产物、ProofWidgets前驱新鲜度、后继隔离/队列和实际编译仍需支付。旧记录按原时点保持。保存20003c发布的八份完整PRE/POST原票；本包零新Lean执行/公理输出，精确Theorem 1仍OPEN。


## Signed-sheet and fixed Cli source handoff

`verification/signed-sheet-and-cli-source-01/` preserves six mathematical review/audit originals, four B06 recovery review/audit originals, and the complete twelve-file Cli source bundle with author and independent receipts. Same-sheet selection reuses the existing analytic submersion and kernel graph interfaces. Successive hyperplanes keep one definite D while reducing the A/B slice bounds; full complex transversality still needs its actual algebraic charts and evaluation certificates. Original P01/P02/P03/P04 ownership and remaining geometric inputs are retained. The smaller P02 test plane has no additional invertible-value premise.

The Cli pin is c24fe6078c630e89b489bffe59b3e20ac30d12c8, twelve original files total 115346 B, reconstructed root 915a71e36b9b7067b2bdf21c7362ec883bcbb214. This is complete fixed source material, not a new private checkout or native result. The B06 notes identify actual LTAR short-text semantics, the binary rehash caller requirements and the preflight order. The later host-capability observation is separately dated and does not activate a B06 queue.

All thirteen originals total 171195 B. The fixed source roster has 48 identities/1055365 B; the preceding f87d publication's four original PRE/POST receipts total 10701 B. No formal body, claim, public name, native or axiom output is added; the subgraph and all old candidates/controllers remain unchanged. Accepted own totals stay two public theorems and four anonymous consumers; exact Theorem 1 is OPEN.

## J6d/J6e 已冻结源的独立文本入口

`verification/j6-native-plain-inputs-01/` 无损提取旧 candidate-snapshot JSON 的四份源码/同体查询，共14758B，附原source-map、独审和七节点固定输入名册。两冻结头及证明体原字均保持，不新增节点或canonical Lean。root和独审已各自按固定578d源核对提取；发布读回及之后的实际编译回执分别记录。旧17门、新C2 V2、C5/A1仍按原边界逐门验收；精确Theorem1 OPEN，已接受计数保持2公共+4匿名。前次8cd29cf双POST原文见Issue1 #7474993947。


## Actual Colab feedback and same-signature repairs

The [native results packet](verification/native-results-and-repairs-01/README.md) preserves four real jobs: B06 build/15 standard-axiom queries and C5 build/public import succeeded; C2 V2 and J6d V1 failed. The packet supplies single-line, frozen-head C2 V3 and J6d V2 repairs, still uncompiled. Strict source/query/default gates are not inferred from ordinary jobs. Existing I04/Q main-chain integration is the next focus under OWNER_DIRECTIVE.md; no new peripheral node or owner scope. Accepted own count remains 2 public + 4 anonymous; Theorem1 OPEN.
