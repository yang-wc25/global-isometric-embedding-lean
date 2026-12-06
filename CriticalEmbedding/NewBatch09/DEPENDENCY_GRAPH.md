# B09 local dependency graph and continuation signatures

Owner: new batch B09, Issue #1 comments 7440966497 and 7441366443.
Write boundary: `CriticalEmbedding/NewBatch09/` only.
The original Convergence and Endpoint owners retain their paths and producers.
This graph refines the local signatures registered in README before proof work;
it does not claim that the repository-wide Phase 1 gate has been frozen.

## Checked sources and reused interfaces

The manuscript is fixed to repository `yang-wc25/global-isometric-embedding`,
commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
The supplemental full Gram-series check is at lines 3662–3686.

| Source | Existing input used without replacement | Purpose |
|---|---|---|
| Mathlib, locked revision | Continuous bilinear operators; unconditional sums; finite products; smooth finite sums | Algebra, absolute convergence and exact derivative operations |
| `GlobalEmbedding.Offline.SmoothSeries` | `smooth_series_on_of_eventually`, derivative-of-sum statements | Smoothness of the same pointwise series and all derivative limits |
| `Convergence.Smoothing.PhysicalTransport` | `gramPair_jet_le`, `nativeRealInner` | Original scalar Leibniz estimate and actual inner product |
| `Endpoint.ChartSeriesLimit` and its dependencies | `chartControl_of_finiteBlocks` | Finite graded blocks produce one summable physical budget |
| `Endpoint.ChartBuffer` | `chartJets_of_material_atlas` | Receiving chart buffer and actual transition estimates |
| `Endpoint.PhysicalScaling` via chart transport | Actual affine rescaling of the same increment | Factor `(s * μ) * (s⁻¹)^k`, with the same scales and maps |
| `GlobalEmbedding.Paper.InducedMetric` | Original `inducedMetric` | Identification with the actual manifold differential |
| `Convergence.Smoothing.TensorSectionCoordinates` (continuation) | `chartTensorField_originalResidual_eqOn` | Pull the independent `g` and actual Gram back through the same real chart |

The root lakefile already pins Lean-compatible Mathlib and the globalEmbedding
export; no new dependency or public Lake change is needed. The repository's
`REUSE.md` records the local Janet–Cartan, parallelization and other export
audits. None is claimed to manufacture the missing global prescribed-metric
correction. The present package directly imports only the checked exports it uses.

## Finite proof nodes

| Node | File and owner | Inputs | Exact output | Dependencies |
|---|---|---|---|---|
| GS1.1 | BilinearSeries, proof | Actual continuous bilinear B; absolute scalar norms | All ordered pairs are norm-summable | Mathlib infinite sums |
| GS1.2 | BilinearSeries, proof | Same B and finite s,t | Exact finite rectangular identity | GS1.1 algebra |
| GS1.3 | BilinearSeries, proof | Complete target and both absolute sums | Product-index sum equals B of the same vector sums | GS1.1 |
| GS1.4 | BilinearSeries, proof | Same finite rectangle | Remainder norm and absolute omitted mass, including both infinite strips | GS1.1–3 |
| GS2.1 | GramOperators, proof | Actual continuous linear A,D | Continuous bilinear ordered Gram with operator norm at most one | Mathlib inner-product operators |
| GS2.2 | GramOperators, proof | Same initial A and increment operators D_j | Finite and infinite full tensor Gram, both mixed rows and all pairs | GS1, GS2.1 |
| GS2.3 | SymmetricGramSeries, proof | Same ordered operators and absolute summability | Paper's symmetric G and justified (i,j) reindexing | GS2.2 |
| GS2.4 | SymmetricGramSeries, proof | Same real functions and independently fixed coordinate g | Full operator-norm residual difference bounded by the actual derivative tail | GS2.2, GS3.2 |
| GS3.1 | ChartGramSeries, bridge | Smooth terms, compact K inside open O, eventual derivative bounds | Nonnegative summable price for every term, including finitely many early terms | Compactness and actual derivatives |
| GS3.2 | ChartGramSeries, bridge | Same chart increments and summable eventual budget | Norm-summable actual differentials; differential of that same sum | Pinned SmoothSeries |
| GS3.3 | ChartGramSeries, bridge | Complete target and all-order product-index majorants | Smooth same sum; all finite-set and injective-subseries derivative limits | Pinned SmoothSeries, Nat.pairEquiv |
| GS3.4 | RectangularLimits, coordinator | Full finite-set limit | Cofinal square-prefix limit, also uniformly on a set | Finset product cofinality |
| GS3.5 | TensorGramSeries, coordinator | Actual differential operators and GS3.1 prices | Binomial bound for complete tensor jets, full smooth series and square limits | GS2.1, GS3.1–4 |
| GS3.6 | PhysicalGramSeries, bridge | Actual global F,U and graded finite-block controls | One buffer for all k; original induced-metric expansion of same F+sum U | Existing chartControl, GS3.1–3 |
| GS3.7 | FullPhysicalGramSeries, bridge | Same physical blocks and reference F | Complete tensor limit, same-map identity, actual stage l equals square l+1 | GS3.4–6 |
| GS3.8 | NativePhysicalGramSeries, bridge | Same U represented by actual native maps at scales s,μ | GS3.7 on receiving buffer with exact physical scale factor | Existing chartJets_of_material_atlas, GS3.7 |
| GS4.1 | IndependentChecks, auditor | The ten real files, no replacement imports | Independent strict compile and all 58 declared axiom queries | GS1–GS3 |
| GS4.2 | AUDIT, auditor | Original manuscript and complete signatures | Ordered-pair, same-map, early-prefix, chart and endpoint review | GS4.1 and fixed source |

Each proof node has an actual Lean statement. None takes a field asserting the
desired global theorem. A theorem with explicit estimates is recorded as a
consumer of those estimates, not as their producer.

## Registered next nodes (before implementation)

| Node | File / owner | Required signature and limit |
|---|---|---|
| GS3.9 | `OriginalMetricGramTail.lean` / proof | Given the actual independent metric g, one maximal chart e, an open observation set contained in e.target, and the same smooth reference/increments, bound the two actual `Installation.originalResidual g` coordinate tensors. Both slots of g and Gram use the same inverse chart differential. The physical finite-block consumer retains those exact entities. |
| GS3.10 | `TargetRestrictedGram.lean` / bridge | Restrict an already proved `PhysicalGramBuffer` to a smaller open buffer containing the observation centre, with compact closure contained in the true chart target. Preserve every k, all finite subsets and subseries, and the same-map equality. |
| GS3.11 | `TensorGramTails.lean` / coordinator | For explicit nonnegative summable all-order prices of the augmented reference-and-increments sequence, bound the complete tensor kth-derivative tail outside the same square. Let T be all prices, P the actual prefix, S the omitted tail. The bound is `Σ(d≤k) choose(k,d) * (S[d+1]*T[k-d+1] + P[d+1]*S[k-d+1])`. A physical stage l uses augmented length l+1. |
| GS3.11b | `PhysicalTensorJetTails.lean` / bridge | Consume GS3.11, original finite-block budgets and the same smooth physical F,U. Choose one precompact true-chart buffer and one family of augmented prices. At every order and every actual physical prefix, bound the actual differential-Gram jet difference by those prices; record convergence of that scalar price to zero. Intersections of already constructed buffers may be used, with the same fixed maps throughout. |
| GS3.11c | `OriginalMetricJetTails.lean` / proof | Consume GS3.9 and GS3.11b to bound every derivative of the difference of the two actual `originalResidual g` chart tensors. Cancel the same pulled-back g before differentiating; keep the reference and all cross-stage terms. No global atlas norm or residual-to-zero producer is inferred. |
| GS4.3 | Separate continuation checks / auditor | Independent strict build, actual signatures, standard axiom closure, and a nonzero-reference check that detects lost linear terms. |

The quantitative GS3.11 statement is uniform in the point of the chosen
buffer. It is not labeled a global atlas norm until an actual fixed finite
atlas and its price aggregation have been supplied. The elementary example
`dF=1`, one tail `dU=ε` has Gram change `2ε+ε²`; omitting the reference would
incorrectly give only `ε²`.

## GS3.12: a single finite observing atlas (registered before implementation)

The latest claims and the actual Convergence/Endpoint/export source were
checked again at main `bc6d492ec9c5960e8c165b3aa7f051f61dc71361`.
`Endpoint.FiniteAtlasHeightBudget` already supplies the operation-independent
native first-derivative price and remains with its owner. The following nodes
concern the same already specified physical sequence and its actual limit.

| Node | File / owner | Exact inputs and outputs |
|---|---|---|
| GS3.12a | `FiniteAtlasJetLimit.lean` / coordinator | A finite type I, actual functions f_l,i, chart observation sets W_i, nonnegative actual jet bounds b_i,k(l), and their limits zero. Directly reuse `GlobalEmbedding.Initialization.finiteAtlasCjNorm` and `finiteAtlasCjNorm_le_sum_of_jet_bounds`; bound the actual C^j norm by the finite sum over i and 0≤k≤j, and prove its limit zero. No redefinition of the supremum norm. |
| GS3.12b | `CompactObservationAtlas.lean` / bridge | For compact M, select the existing one-buffer-for-all-orders W_x and price a_x for each x, form the actual open source-side chart windows, and apply `isCompact_univ.elim_finite_subcover` once. Output a genuine finite cover with true chart targets and the same all-order prices. The finite index set is independent of derivative order and physical prefix; no Nonempty M premise. |
| GS3.12c | `CompactMetricJetLimit.lean` / proof | Apply GS3.12a on GS3.12b's fixed finite observing atlas to the same actual original-residual function differences from GS3.11c. For every j prove that literal finiteAtlasCjNorm tends to zero, including order zero. The independently given g, physical F,U and real prefixes are unchanged. |
| GS4.4 | `AtlasLimitChecks.lean`, `ATLAS_AUDIT.md` / auditor | Strict actual compilation and all public axiom queries; coverage and one-time choice audit; empty M/atlas compatibility and an order-zero regression. |

This observing atlas is selected after the given F,U. Claims about a different
prescribed atlas require actual transition estimates. These nodes do not
produce the original Q04 uniform correction data, residual-to-zero estimate,
or quantitative embedding separation. The direct reused norm export is
`Initialization.Assembly.AtlasCjNorm` in the pinned globalEmbedding package;
its input is a finite family of genuine normed-space functions and it has no
parallelizability, orientation, or connectedness premise.

## Remaining upstream obligations

The original Q04 producer must construct one actual correction with the joint
velocity and full tensor-defect bounds and the required uniform constants.
The global endpoint additionally needs the actual prescribed residual to go
to zero and its quantitative embedding separation to persist. Full Gram
summability alone supplies neither assertion. The default target remains a
proposition definition. No fatal counterexample to the manuscript is claimed.


## TR1–5: fixed material tensor observations (verified separate package)

The graph was fixed in `TRANSFER_PLAN.md` before implementation, at Issue #1
comments 7442410227 and 7442648388. The five source modules are independent
of the earlier quantitative-tail package.

| Node | File | Actual reused edge and output |
|---|---|---|
| TR1 | `Transfer/FiniteMaterialCharts.lean` | The same covariant tensor in two maximal charts, composed with the actual transition derivative in both slots. A fixed finite family gives a point-dependent sum of squared transition norms. |
| TR2 | same file | The full operator estimate bounds each two-unit-basis coefficient with no additional dimension factor. |
| TR3 | `Transfer/BlockResidualBounds.lean` | Strict block entries and the original h recurrence spend the budget at the actual update's block, including its last operation. |
| TR4 | same file | Genuine outgoing tensor estimates plus TR1–3 feed the existing Endpoint normalization, preserving the original g and actual F(j+1). |
| TR5 | `Transfer/NormalizedMaterialBounds.lean` | Already normalized full-tensor tables in the same finite material family directly feed `FixedChartResidualBounds` for the same physical history. |
| TR review | `Transfer/Checks.lean`, `Transfer/NormalizedChecks.lean` | Both transition slots, empty family, exact stage boundary; fourteen actual standard-only axiom queries and all five fresh strict compiles. |

The existing `MetricHistory` mu-only divided residual is not the h-normalized
residual required by TR5. The full comparison estimate at selected scalar
slots does not by itself give the actual original residual's full tensor.
These producers remain explicit upstream obligations. TR1–5 change no public
root theorem, lakefile, or other window's file.

## NS1–4, PN1–4, LN1–4: verified normal-strain consumers

The preimplementation graphs are in `NORMAL_PLAN.md` (7442760146),
`PROJECTED_NORMAL_PLAN.md` (7443026730), and `LOCAL_NORMAL_PLAN.md`
(7443228935). The twelve-source fourth package retains the actual open
normality germ, both tensor slots, and the necessary finite-order regularity.

| Edge | Actual result and its boundary |
|---|---|
| NS1 -> NS2 | A continuous bilinear normal/Hessian pairing of norm at most one gives the whole mixed tensor identity and order-k bound. The field is still C1 at k=0. |
| NS2 -> NS3 | The actual maximal-chart first jet transports true normal-space membership; the original linearStrain contributes exactly the absolute mu-inverse factor. |
| NS1 + actual projected array -> PN1/2 | A normal vector pairs with the true projected Hessian as with the raw one. Differentiating the projected array separately requires its actual C^k regularity. |
| Pinned finite initial radius + PN1/2 -> PN3 | One fixed immersion and finite compact menu select the radius before all later normal fields and orders. This is not a future-history uniformity theorem. |
| Pinned smooth normal projection -> LN1/2 | Local derivative injectivity and F C^(k+2) supply the true projected-array C^k regularity and its strain consumers. No numerical shape price follows automatically. |
| PN3 + actual weighted field table -> LN3 | The same radius yields the divided weighted pointwise bound with factor 2^(k+1) epsilon B for 0 < delta <= 1, at the guarded compact observations. |
| All twelve sources -> NS4/PN4/LN4 | Actual Lake 3879 jobs, twelve fresh strict Lean processes, 28 public declarations, 34 exact standard-only axiom results, and complete source/log hash matching. |

`Verification/NORMAL_BUILD_REPORT.md` and the three independent audit documents
preserve the successful evidence and earlier failures. Genuine historical
cross terms and the quadratic self-Gram remain separate upstream obligations.

## FR1–4: verified absolute rows and finite normal fields

`FRAME_NORMAL_PLAN.md`, registered at 7443494826, fixes the actual normalized
absolute shape rows and finite coefficient sum. It reuses the original donor
row, actual normal/projection identity, Mathlib scalar derivative estimate,
and B08's published finite-sum jet bound. The five-source fifth package passed
actual Lake (3770 jobs), five fresh strict Lean processes, and thirteen exact
standard-only axiom queries covering eleven public declarations and two reused
exports. Source and raw output hashes match the original frozen receipt.
The first failed empty-family check remains fully archived. The general
strengthened-frame formula uses the adjoint of strength; a self-adjointness
hypothesis is explicit when writing strength itself. No Hilbert structure is
invented on the full operator-norm bilinear tensor space.

## IL1–5: verified actual image reconstruction

`IN_IMAGE_PLAN.md` (7443856107) fixes five finer nodes: faithful ordered-slot
reading, actual finite row synthesis, the existing Gram half-coefficient and
its regularity, the same generated normal field with exact negative forcing
strain, and independent verification. The actual entry operator must be
injective and the forcing must genuinely lie in its image. The five-source
scope passed actual Lake (3773 jobs), five fresh strict processes, sixteen
explicit producer signatures and twenty standard-only axiom queries.
There are eighteen new public declarations including two regressions.
The default independent validator was actually reproduced without any CB
source present. Both failed IL attempts and their exact sources remain
archived; the successful combined driver's later failed CB scope is separate.
The abstract Gram identity and smooth inverse are reused, not reconstructed.
No off-image projection identification, common normal field across distinct
column spans, uniform inverse budget or global Q04 conclusion follows.

## CB1–4: verified quantitative scope in the sixth release

`COEFFICIENT_BUDGET_PLAN.md` (7444112248) fixes the actual tensor-to-entry
tables, the existing free-Gram-adjoint budget for the same half coefficient,
the actual shape-row application and independent audit. A genuine common
positive reserve for the actual entry operator is an explicit input. CB
consumes IL; its four sources form a separate verified scope in the sixth release.
Its first actual build failed at a coordinate-projection definitional
unfolding. The separate second actual batch passed Lake and four strict
processes; its independent audit and root validator passed sixteen exact
standard-only queries covering ten public declarations and six reused exports.
No coefficient budget is inferred from pointwise injectivity alone.

## SP1–5: verified support continuation in the seventh package

`SUPPORTED_NORMAL_PLAN.md` (7444448294) fixes the literal same displacement,
its zero-forcing and closed-support consequences, arbitrary-order local and
global Euclidean regularity, full global normal strain and unchanged-price
extension of a supplied position jet table. The closed support of the actual
forcing must lie in the actual local window. Existing Mathlib support,
smoothness and derivative exports are reused directly. SP consumes IL and
has no CB dependency. Its five sources are included as a separate verified
scope in the seventh release. Lake completed 3777 jobs, all five fresh strict
processes passed, and sixteen exact standard-only queries cover twelve new
public declarations and four reused exports. Both complete source versions
and the failed first attempt remain archived. No manifold atlas extension
or upstream image/reserve producer is claimed.

## PB1–5: verified same-displacement position, velocity and self-Gram

`POSITION_VELOCITY_PLAN.md` (7444734748) precedes the five-source scope.

| Node | File | Exact edge |
|---|---|---|
| PB1 | `Normal/FramePositionBudget.lean` | Literal coefficient-weighted strengthened columns equal frame(strength(coefficient)); actual three jet tables give the original position JetBudget by two existing bilinear estimates. |
| PB2 | `Normal/VelocitySelfGramBudget.lean` | A genuine grade-(J+1) position JetBudget at positive delta gives full derivative price P/delta and complete ordered self-Gram price 2^J(P/delta)^2 at grade J. |
| PB3 | `Normal/InImagePositionBudgets.lean` | Actual row and forcing tables plus the common entry reserve produce the same coefficient's table through CB, then PB1 constructs the position table. |
| PB4 | `Normal/InImageVelocityBudgets.lean` | PB3 at grade J+1 feeds PB2. The closed-support version uses SP to extend the same position field and its table before deriving global velocity and Gram bounds. |
| PB5 | `Normal/PositionVelocityChecks.lean` | Five full producer signatures, nine exact standard-only queries, and anonymous zero-dimensional and ordered-cross-term regressions. |

Actual Lake completed 3805 jobs and all five fresh strict processes passed.
The first failed field-inference attempt and both full source versions remain
archived. The theorem counts are five new public producers and four reused
queries. The same Euclidean material field is preserved, including every
derivative of a supplied cutoff. True geometric normality and image membership
are needed separately for the exact strain; frame and strength higher jets
are real inputs to these quantitative conclusions.

## EN1–5: verified original-norm bridge in the eighth package

`ENTRY_NORM_PLAN.md` (7445035148) freezes six producer signatures across five
source paths before implementation. The ordered-entry square norm is the
sum of squared row-dual norms, its pointwise upper factor is sqrt(n), and the
original full operator norm is bounded by the entry norm. The sharp reading
operator norm is sqrt(n), including n=0 and nonsymmetric forms. Composing an
actual synthesis operator transports its original floor unchanged. The
coefficient consumer takes that genuine floor, actual row and forcing tables,
and produces the actual entry numerical class internally from the zeroth
table grade. The same existing half coefficient gets the explicit sqrt(n)
prices. This removes a redundant upper/class input without producing the
geometric lower floor. All five sources passed actual Lake (3780 jobs) and
five fresh strict processes, with six producer signatures and ten exact
standard-only queries. Three anonymous regressions check dimension zero,
nonsymmetric ordered slots and the actual synthesis operator. The first
missing-scalar-argument failure and the second empty-log failure remain
archived with all original sources and runners; no internal cause is inferred
from an empty raw log. Independent and root static replays passed. This
verified scope is the eighth release.

## MU1–4: verified actual original-metric effect

`METRIC_EFFECT_PLAN.md` (7445325195) freezes three producer signatures in
four source paths before implementation, after independent reuse and
signature review. Only the graph entered the eighth package; the complete
four-source verified scope is the ninth package.

| Node | File | Exact dependency and remaining input |
|---|---|---|
| MU1 | `Normal/OriginalMetricUpdate.lean` | Original actual metric transfer, original chartHistoryTensor and SP identify the full compensated divided residual of the same g/F/Fbar/Werr/N with minus its complete self-Gram. The true history cross term and nonzero mu remain explicit. |
| MU2 | `Normal/OriginalMetricUpdateBudget.lean` | MU1 and PB2 turn a genuine grade-(J+1) position table into the grade-J full compensated residual price, without another mu-squared factor or an output error-table premise. |
| MU3 | `Normal/FrameMetricUpdateBudget.lean` | Actual frame/strength/row/forcing tables and genuine full-form floor, together with EN and PB4, produce the same global position table and feed MU2. Actual normality and image membership remain geometric inputs. |
| MU4 | `Normal/OriginalMetricUpdateChecks.lean` | Three full signatures and all kernel closures; an independent nonzero-history, mu=2 test guards the sign and divided normalization. |

The native source is the actual Euclidean material manifold with its
independently given smooth positive g and exactly criticalDim n ambient
coordinates. Global chart gluing, physical scale/transition factors and the
Q04 joint estimates are not supplied by these consumers. Actual Lake (3926
jobs) and all four fresh strict processes passed in the fourth attempt.
Three full types and six exact standard-only axiom reports cover three new
producers and three reused exports. The independent validator and root
repeat matched every actual raw output, source and runner. Earlier failed
scope-name, tensor-negation elaboration and unused-simp-argument attempts
remain fully archived. The mu=2 realized-velocity regression detects the
history sign and the already divided normalization.

## HC1–4: verified full supported history and uncompensated change

`HISTORY_CROSS_PLAN.md` (7445550190) fixes all three heads and four source
paths before implementation. Only the graph entered the ninth package;
the complete four-source verified scope is the tenth package.

| Node | File | Exact reused edge and remaining input |
|---|---|---|
| HC1 | `Normal/SupportedHistoryCross.lean` | The original bilinear budget pays both full ordered Gram terms using history prices only on a set containing tsupport N. Actual derivative-support inclusions extend every paid order to univ. |
| HC2 | `Normal/OriginalMetricChangeBudget.lean` | The same N position table on tsupport W, SP, PB2, MU2 and HC1 give the uncompensated original-residual price with the full history term. |
| HC3 | `Normal/FrameMetricChangeBudget.lean` | Actual frame/strength/row/forcing tables and full-form floor generate the same P internally; only the genuine supported history price H remains an additional input. |
| HC4 | `Normal/HistoryCrossChecks.lean` | Three full signatures and all closures; empty support and collinear actual velocities test the support and complete cross term. |

The price is `2^J * ((P/delta)^2 + 2*H*(P/delta))` in the
original full bilinear operator norm. It does not follow from a zeroth-order
history bound or from normality relative to Fbar. Actual smoothing must
produce H through J on the true support. The second actual batch passed
Lake (3928 jobs) and four fresh strict processes. Three complete types and
six exact standard-only axiom reports cover three new theorems and three
reused operations. Empty support and collinear actual velocities supply
two anonymous checks. The first term-application layout failure retains
all four frozen sources, runner and raw output; only that proof-body
application changed. Independent and root validators matched both runs.

## SM1–4: verified actual smoothing-to-history bridge

`SMOOTHING_HISTORY_PLAN.md` (7445956535) freezes four full public heads while
all four production paths are absent. Fresh claim registration precedes writing the
producers. The original three direct agents review the actual signatures;
the coordinator remains the sole compiler and uploader.

| Node | File / owner | Dependency and exact output |
|---|---|---|
| SM1 | `Normal/SmoothingHistoryBudget.lean` / reuse_bridge | Original chartSmoothing_weighted_mom2, uniformMomentCost, widthRatio_moment_le and the actual derivative-norm identity give a supported history-velocity table for the same global smoothing in one true observing chart. |
| SM2a/b | `Normal/ChartHistoryGerms.lean` / proof | The same Fstar and nonzero mu, actual current/comparison chart germs and F-Fbar=mu*Werr identify Werr; Mathlib derivative locality transfers all its real velocity jets. |
| SM3 | `Normal/SmoothedMetricChangeBudget.lean` / root | With Q=tsupport W, SM1+SM2 produce the actual H consumed by HC3 for the same native original metric and canonical N. |
| SM4 | `Normal/SmoothingHistoryChecks.lean` / audit | Four full signatures, their actual kernel closures, reused exports and independent reference/scale/observation review. |

The partition may be locally finite on noncompact M. Double-radius chart
buffers and cutoff plateaux are demanded only at active charts over Q.
No finite compactly supported family is asserted to cover all Euclidean
space. The same Wold and literal smoothing occur in the current/comparison
germs; the tensor forcing W is separate data. The explicit history price
is `uniformMomentCost m L CP CT 0 BW * u^2 * h^(epsilon*(m+2))` for J≤m and
delta/u≤h^epsilon. True geometry/source tables, physical chart compatibility
and all global Q04/embedding obligations remain explicit upstream inputs.
The tenth package contained only its preimplementation graph and phase-one
record. The eleventh contains the four verified sources and all failed and
successful runtime evidence: second Lake3994/32.98s and four fresh strict
processes passed; four full types and eight exact standard-only axiom
queries were checked. All 105 project imports and three controls were
frozen before/after every command. Independent and root validators passed.
The first parser failure and unchanged proof heads are explicitly archived.

## CF1–5: verified common cutoff and canonical-field invariance

`CUTOFF_HISTORY_PLAN.md` (7446351147) fixes four complete theorem heads while all five
production paths are absent. Fresh Issue registration precedes production.
The unchanged actual chart-smoothing and cutoff operators are reused.

| Node | File / owner | Exact small edge |
|---|---|---|
| CF1 | `Normal/ClosedObservationCutoff.lean` / reuse_bridge | Mathlib's zero/one neighborhoods choose one smooth cutoff and open plateau from fixed closed Q inside the actual chart target. Q need not be compact. |
| CF2 | `Normal/CutoffHistoryEndpoints.lean` / proof | The same actual cutoff extends current, comparison and discrepancy; original smoothness and linear identity give three global smooth functions and both true plateau germs. |
| CF3 | `Normal/CutoffSmoothingHistory.lean` / root | Original canonical smoothing regularity, CF2 and SM1/SM2 produce those literal functions and their supported actual history-velocity table. |
| CF4 | `Normal/ComparisonGermInvariance.lean` / proof | Same columns/forcing and comparison germs on ordinary support preserve the actual canonical coefficient and normal displacement as global functions. |
| CF5 | `Normal/CutoffHistoryChecks.lean` / audit | Four full types, native closures, reused producers and independent plateau/zero-forcing checks. |

The cutoff is chosen for fixed a and Q before other compatible data. A
global cutoff does not preserve immersion or true shape rows on its
transition region. Existing material geometric hypotheses must be used on
the actual open plateau intersection. These nodes do not supply common
geometric floors, Q04 estimates or global manifold gluing. The first finite
batch passed Lake3948/24.91s and all five fresh strict processes, with
65 actual project imports and three controls frozen at every boundary.
All four complete source heads match the plan and eight actual queries
report only the standard three axioms. Independent and root validators
passed; two anonymous regressions compiled and there were no CF repairs.


## MC1–5: verified same prescribed metric in the material chart

`MATERIAL_METRIC_PLAN.md` (7446534808) fixes four complete heads while five production
paths are absent. CF1 fixes geometry before g and later fields. The literal
full chart pullback mixed with the standard form is globally C∞ and
pointwise positive (MC1); singleton lower bounds package its native metric
and exact identity-chart readout (MC2). Each actual physical endpoint's
full original residual then agrees as a true germ (MC3), and the same
physical update and forcing retain the existing weighted change budget
(MC4). MC5 independently checks the four signatures and closures.
No global positive metric floor or automatic source-side gluing is claimed.
The real globally smooth Nphys and its representative germ remain explicit.
The original type expression is preserved in the plan and its exact real
bilinear repair is recorded separately. Fifth Lake3232/16.25s and five
fresh strict processes passed, with 30 actual project imports and three
controls frozen in all five attempts. Four complete deep types, nine
standard-only native queries and four anonymous consumers passed.
Independent and root validators checked all ten actual processes and all
25 pre-command source snapshots. The four failed attempts remain archived.


## PL1–5: verified physical lift with source-side support control

`PHYSICAL_LIFT_PLAN.md` (7446886625) freezes four complete heads while all five production
paths are absent. PL1 gives the literal source indicator's exact support
and target germs; PL2 uses the true closure of a.symm''Q in M to prove
global smoothness and physical support. PL3 produces that buffer from a
compact coordinate set inside the target and T2 on M. PL4 removes the
given Nphys and its germ from MC4 by constructing the same physical
increment, keeping the original metric, forcing and budget. PL5 audits
the real signatures and closures. The buffer is a sufficient fixed-window
condition, not a necessary condition for every field. PL2 allows noncompact
Q and does not inherit PL4's extra target or global-manifold assumptions.
Global covariant forcing and off-support residual invariance are subsequent
edges. Fresh registration preceded production. The first Lake built all
four producers but failed at one anonymous interval-membership proof.
The only retry change replaced le_rfl with Set.self_mem_Ici in that
consumer. Second Lake3230/12.58s and five fresh strict processes passed.
Both Lake logs retain six module-format notices; all strict processes
passed without warnings. Two five-source snapshots and seven process
logs are archived, with 30 real project inputs and three controls frozen
at each boundary. Four full types, eight standard-only native queries
and two independent anonymous consumers passed.

## TL1–5: verified physical tensors and original-residual locality

`PHYSICAL_TENSOR_PLAN.md` (7447131962) freezes five complete theorem heads
while all five production paths are absent. TL1 gives the actual
dependent covariant section's exact nonzero carrier and both complete
coordinate readouts. TL2 consumes TL1 and the true source-side closure
to produce global smoothness of the Hom-bundle section, comparing the
source-complement germ to the genuine zero section. TL3 gives two
original-residual locality producers on the same tangent fibers and in
any actual observing chart target. TL4 applies them to the actual update
F+μN outside tsupport N and retains every derivative order including zero.
TL5 independently checks all five heads and off-diagonal/support boundary
examples. These are two independent subgraphs TL1→TL2 and TL3→TL4.
No new support definition, new physical map choice, diagonal-only tensor
carrier or point-value replacement for a zero germ is introduced.
The original metric, tangent slots and normalized residual are preserved.
The third Lake3229/22.12s and five strict processes passed; all eight
actual processes, fifteen pre-command source copies and three runner
snapshots are retained. Each round froze 29 actual project inputs and
three controls. One TL2 public-head product-notation occurrence needed
explicit parentheses; the original plan and syntax-repair record preserve
that exact history. The other four heads are token-identical. The first
two failed attempts remain archived. Five complete types, ten native
standard-only queries and two off-diagonal/support regressions passed.

## PC1–5: verified actual physical tensor error and whole-target tables

`PHYSICAL_CORRECTION_PLAN.md` (7447354075) fixes five complete heads while
all five production paths are absent. PC1 gives two original-tensor
readout/locality leaves. PC2 extends the material support-based table to
the installation chart's whole target with unchanged L. PC3 restores the
actual unscaled residual error with price μ²L, including μ=0 via the
actual updated endpoint. PC4 consumes these leaves, PL4 and TL2 to
construct the same literal physical increment and forcing section and
the actual Err/Raw covariant sections. Their physical closed carriers
lie in the same fixed K. The normalized and raw tables apply on the
installation target; in every other observer the conclusion is the full
zero germ and all zero jets outside K. A transition price is still needed
for estimates inside another chart. The original g and the positive
residual forcing +μ²T remain unchanged. PC5 audits all five public heads.
The graph and Issue registration preceded all production. Third
Lake3238/42.01s and five fresh strict processes passed; all five complete
heads remain token-identical. The three attempts preserve fifteen source
snapshots, three runners and eight actual processes with 38 project inputs
and three controls at every boundary. The first two proof-only failures
are retained. Ten native queries contain exactly the standard three
axioms; two independent anonymous regressions cover real signs/scales and
the two-slot chart factor. Independent and root validators passed.

## SE1–4: verified regularity and symmetry of the same errors

`SMOOTH_PHYSICAL_ERROR_PLAN.md` (7447636146) fixes three complete heads
while four production paths are absent. SE1 reuses the actual height-Gram
and original bundle section algebra for smooth Err and Raw. SE2 uses
true-target W symmetry and the literal two-slot reconstruction for the
same forcing and error symmetry. SE3 uses the existing supported canonical
strain identity and symmetricGram_swap_slots to derive full W symmetry
without cancelling mu. Its inherited SP assumptions are sufficient, not
claimed mathematically necessary. SE4 consumes both regularity and symmetry
as the original IsSmoothSymmetricTensor, and audits three public types,
actual axiom closures and independent skew/zero-scale/zero-dimension cases.
There are no new definitions or generic section-algebra wrappers. The
sixteenth package carried this graph, phase-one and registration only.
The seventeenth adds all four verified sources. Second Lake3895/78.07s
and four fresh strict processes passed. All three full heads stayed
token-identical. The first two IsSymm proof-annotation failures and the
coordinated consumer conversion are preserved, without attributing a
compiler failure to a consumer that had not run. Two attempts archive
eight source copies, two runners and six actual processes with 53 project
inputs and three controls. Three full types, eight standard-only native
queries and three actual consumers passed; independent and root validators
are zero. The separate sign review identifies the exact original Q04
comparison receiver and the remaining target-sign and rate obligations.

## TO1–3: verified full tensor prices in other observation charts

`PHYSICAL_OBSERVATION_PLAN.md` (7447789408) fixes two complete heads and
three absent production paths. TO1 first fixes the compact genuine chart
overlap and selects C, then transports all actual section budgets with
0<delta<=1. Original maximalTensorCoordinates_transition and
chartTensorField_eq_maximalCoordinates supply the same two slots; the
actual coefficient composition pays factorial bounds, and the existing
tensorAtlasSum_le cost includes both Jacobians through order J+1. TO2
uses a physical closed buffer contained in the installation source and
any compact observation set in a true target. Its intersection is compact
without T2 M, and the exterior zero germ covers the complement. Both
prices retain the same future-independent C. TO3 audits both heads and
actual simultaneous-scale and nonlinear-transition consumers. No new
cost, chart or tensor definition and no uniform arbitrary-chart price is
introduced. The seventeenth package included these three planning and
registration records only. The eighteenth adds three verified sources
and all four attempt archives. The first consumer proof failure and
second consumer strict-lint failure remain archived. A third Python
preflight rejected an incorrect space expectation before any lock or
Lean command. The exact consumer line was already correct and did not
change again. Fourth Lake3847/78.19s and fresh strict consumer65.53s
passed. The second-attempt strict producers60.01s/63.23s are explicitly
reused after verifying their unchanged sources, actual individual
import closures and controls. Seven actual compiler processes preserve
43 project inputs and three controls; twelve sources and four runners
were archived before their respective attempts. Both public heads are
unchanged; six native queries have only the standard three axioms.
Both real error-price and nonlinear-coordinate consumers pass. The
independent and root validators are zero.

## FB1–2: verified finite physical changes with all mixed terms

`FINITE_PHYSICAL_CHANGE_PLAN.md` (7448018638) fixes one complete public
head while the two production paths are absent. FB1 uses the original
actual induced-metric update identity to expand each step about the
same incoming F and prescribed g. The original cross-difference
identity supplies finite additivity, and original metric rescaling
supplies the same-scale square without cancelling mu. Its full
dependent tensor conclusion is the sum of the individual residual
changes minus mu^2 times all original metricCrossTerm(Nj,Ni), j<i.
Each such term already contains both ordered tangent-slot pairings.
Only the finite active increments require smoothness; no separation,
normality, injectivity, compactness or nonzero-scale premise is added.
FB2 audits the full head and real equal/opposite-increment examples,
including mu=0 and empty ranges. This is an exact identity with no
numerical mixed-term estimate or Q04 contraction conclusion. The
eighteenth package included plan, phase-one and registration only.
The nineteenth adds both verified sources and all three attempts.
The first four failing producer proof sites were repaired by evaluating
both tangent slots before real cancellation. A consumer zero-section
proof was changed preventively before it first ran. The second producer
built with two unused-private-instance notices; its consumer failed at
the actual model-to-tangent rewrite in the identity-map example. Omitting
only the private unused instances and explicitly evaluating mfderiv_id
on the true tangent vector repaired those sites. Third Lake2668/20.18s
and fresh strict producer9.88s/consumer7.94s all passed. The public head
is unchanged. Three attempts preserve six sources, three runners and
five actual processes with five project inputs and three controls.
The complete type, four standard-only queries and three independent
consumers pass; both validators are zero.

## FL1–2: registered numerical budgets for the same finite raw error

`FINITE_PHYSICAL_BUDGET_PLAN.md` (7448326282) fixes one complete public
head while both source paths are absent. FB1 identifies the same batch
error using every individual same-base error and all triangular crosses.
The original chartTensorField_metricCrossTerm_eqOn reads each actual
cross as two ordered pairings of the actual coordinate velocities.
Existing JetBudget.bilinear, add, const_smul and the B08 weighted finite
sum estimate give sum_i L_i + mu^2 sum_{j<i} 2^J(2 V_j V_i).
No new tensor, norm, chart or generic sum interface is introduced.
Forcing symmetry and separate forcing smoothness are unnecessary when
the individual actual errors have the explicit incoming JetBudget.
The fixed numerical set B may be empty or a singleton inside the true
target; singleton prices can vary with the point in separate uses of
the same declaration. Whole-target C^J regularity remains explicit.
The positive price does not supply the Q04 cancellation or spatial
estimates. FL2 independently checks the complete signature, closures
and physical repeated-increment sharpness. The nineteenth package
contains only this plan, phase-one and registration.
