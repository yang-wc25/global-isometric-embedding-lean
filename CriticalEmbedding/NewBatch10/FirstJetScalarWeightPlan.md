# T22 — actual first-jet span under a common nonzero scalar weight

## Stage-one scope and purpose

Freeze one public declaration at `CriticalEmbedding/NewBatch10/FirstJetScalarWeight.lean`:

`CriticalEmbedding.NewBatch10.span_firstJets_smul_eq_top_iff`.

No Checks module, anonymous example, new equivalence API or named private helper is proposed. The theorem is independent of uncompiled T19/T20/T21. It uses Mathlib directly and gives the precise pointwise common-weight step needed before a relative-family caller applies its existing parameter calculation.

The original Reference R02.b/L15–L16 owner, claim 7415607827, retains the actual normal bundle and global family, time collars, common chart domain, joint smoothness, uniform small-parameter buffer, incidence/avoidance and one final regular parameter. This conditional normed-space lemma does not assemble those inputs or prove the manifold embedding theorem.

Latest initial root observation: main `8877b8baf671d4dd63861a22fe93174ee8357e27`, complete nontruncated tree `a7401203dddee5e0c7764ee3db080e93dc707822`, 10884 blobs. The complete Issue ledger at 2026-12-06 04:22:08 UTC had 550 comments through 7451413425; ID/body SHA-256 `7153d238957c7d8e787c01ea9f3bedf5b275544f97bb319ab8147a7dc502ba8b`. No same-name or same-path claim was found. The shared controls and toolchain/Lake pins remain unchanged. AGENTS.md and a claims/ directory are absent in the complete tree; COORDINATION.md, DEPENDENCY_GRAPH.md and Issue #1 govern the work.

This is still a proposal, not registration. T22 has one header, zero complete proof candidates, zero canonical sources and zero Lean/type/axiom commands. T19/T20 each have two complete uncompiled archival texts; T21 has one. Completed published B10 names remain 98, latest joint native scope 96, T18 postpublication round 3 UNKNOWN, and **Theorem 1 OPEN**.

## One complete frozen header

The exact extracted header below has 504 UTF-8 bytes, nine lines and no terminal LF. Git blob `d9a590b2ea7f590471765b1b9ec034ae5298e2ce`; SHA-256 `6a7646ab89f4f621e5105c50b4a4986202be5edabd171da392df83dc3e57228a`. All three existing roles have independently approved these same bytes for stage-one planning.

```lean
theorem span_firstJets_smul_eq_top_iff {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : X → ℝ) (g : ι → X → F) (x : X)
    (hη : DifferentiableAt ℝ η x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hηx : η x ≠ 0) :
    Submodule.span ℝ (Set.range fun i ↦
      (η x • g i x, fderiv ℝ (fun y ↦ η y • g i y) x)) = ⊤ ↔
    Submodule.span ℝ (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤
```

All four caller class binders are in the header. The index type is arbitrary: no Finite, Fintype or Nonempty instance. No finite-dimensionality, completeness, nontriviality, positivity, global nonvanishing or quantitative inverse bound is added. The two span statements concern the same x and same family g. The weight η is common to every index, and the left derivative is the actual fderiv of the product function.

## Reuse, source identities and import boundary

The sole planned public import is:

```lean
public import Mathlib.Analysis.Calculus.FDeriv.Mul
```

Use the established module/public-section structure and the existing B10 namespace. Only the one theorem is exported. Local abbreviations in its proof may identify the jet family and existing equivalence; they do not create another declaration.

Pinned Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and existing globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. No Lake or package change is needed. The local JanetCartan, parallelizable/globalEmbedding and SphereEversion comparison remains the shared [Foundations reuse inventory](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/Foundations/Phase1/ReuseInventory.md). None of those endpoint statements provides this exact conditional pointwise calculation, and none is newly imported or copied.

The original reuse role broadly scanned 297 selected production sources, 1503376 bytes, in Reference, Coefficients, Incidence, Stress, B04, B08 and B10. Its exact predicate and both metadata/body manifest digests are recorded in the accompanying inventory. Root independently reproduced the entire tree-only selection/digest and read the three nearest actual source bodies. Root does not claim to have reread all 297 bodies.

| Nearest existing API | Actual scope | Difference at this leaf |
|---|---|---|
| Incidence `cutoff_rewrite_first_jet_variation` and `cutoff_rewrite_realizes_first_variation` | Scalar manifold perturbations vanishing at the mark, preserving their value while varying their differential | Does not transport arbitrary vector values together with the derivative component. |
| Incidence `finiteJetField_positive_rewrite` | A fixed global scalar family realizes specified zero-value variations in its positive-cutoff region | Uses a geometric atlas and a specified family; not arbitrary vector-family span equivalence. |
| Coefficients `existsPositiveCutoffScalarJet` | Chooses an affine scalar perturbation of zero value whose weighted manifold derivative is prescribed | The value is deliberately zero, so its product-rule off-diagonal term vanishes. |
| T19/T20/T21 and the geometry handoff | Product-family span, actual coefficient derivatives, temporal extension, and an explicit paper-level weighting formula | No accepted or candidate public common-weight vector-jet span iff was found. Those uncompiled files are not imports of T22. |

Root has complete immutable texts for 18 selected Mathlib import witnesses, 475178 bytes; one additional Mathlib FDeriv.Basic source for the total-derivative boundary audit, 44688 bytes; and these three neighboring project sources, 20727 bytes. These are 22 selected inputs, 540593 bytes. Sixteen import-witness texts and one neighbor are exact prior complete root reads; five sources totaling 85088 bytes were newly retrieved for this leaf. The 18 import witnesses verify 17 exact public-import edges from the single Mul root to the product rule, continuous skew product and unit action, rank-one map, and span/map criterion. These counts are selected inputs, not the complete Mathlib dependency closure. Two separately read existing aggregate modules, 938 bytes, are native-gate context and excluded from the 22-source total.

## Reused mathematical construction

At the fixed point let a=η(x), l=Dη(x), and D=(X →L[ℝ] F). The existing continuous linear rank-one map
T = ContinuousLinearMap.smulRightL ℝ X F l
takes v to l.smulRight v. It acts on the original value v.

Use u=Units.mk0 a hηx. Existing unit scalar multiplication on ContinuousLinearEquiv turns u • refl on F and on D into the two invertible diagonal blocks. Their existing `ContinuousLinearEquiv.skewProd`, with T as the lower block, is exactly

E(v,A) = (a • v, a • A + l.smulRight v).

Mathlib's existing inverse is
E⁻¹(w,B) = (a⁻¹ • w, a⁻¹ • (B − l.smulRight (a⁻¹ • w))).
No inverse identity, shear operator, continuity lemma or second public theorem needs to be recreated.

The actual product rule `fderiv_fun_smul hη (hg i)` identifies E applied to each original jet with the weighted jet in the conclusion. Transport the range and span through E.toLinearEquiv using the existing set-image and Submodule.map_span/span_image_linearEquiv APIs. Finally `Submodule.map_eq_top_iff` yields the exact iff. The proof needs invertibility of one fixed linear map, not regularity of a reciprocal function on a neighborhood.

Pinned locations: [skew product and its actual inverse](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/Equiv/Basic.lean#L683-L694), [unit action](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/Equiv/Basic.lean#L795-L803), [actual scalar product derivative](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L108-L110), [rank-one continuous map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/Bilinear.lean#L511-L512), [span image](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Span/Basic.lean#L73-L75), [top criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/Submodule/Map.lean#L443-L444).

## Small dependency graph and module boundary

| Node | Dependencies | Verifiable output |
|---|---|---|
| SW0 | Current complete main/Issue, unchanged shared controls, reuse inventory | Register this one path and exact header, then publish/read back phase one before any body |
| SW1 | hηx and existing unit action, smulRightL, skewProd | One local existing continuous linear equivalence E with the stated pointwise action |
| SW2 | hη, hg and actual scalar product rule | Actual weighted jet equals E applied to the original jet, for each i |
| SW3 | SW1–SW2, range-image and map-span APIs | Weighted span is the image of the same original span under E.toLinearEquiv |
| SW4 | SW3 and map_eq_top_iff | The precise frozen iff, without extra premises or public helpers |
| SW5 | Original executor recovery, strict source/import/public-type/axiom/Lake gates | Accept or reject the actual compiled theorem with complete retained evidence |

Edges are SW0→SW1; SW1+hη+hg→SW2→SW3→SW4→SW5. The same E is used for every i. There is no dependency on an uncompiled T19, T20 or T21 declaration. The definition/reuse role fixes exact existing APIs and ownership, the proof role prepares only this theorem, and the independent role audits its actual source and all eventual native evidence. Root remains the sole ref/Issue writer and actual compiler.

## Boundary checks and unclaimed geometric work

The following are paper calculations at X=F=ℝ and x=0. They are not additional Lean examples or compiled results.

| Changed condition | Original and weighted data | Consequence |
|---|---|---|
| Drop η(0)≠0; take η(y)=y and g=(1,y) | Original jets (1,0),(0,1); weighted jets (0,1),(0,0) | The derivative projection may stay full while the joint value/derivative span loses its value direction. |
| Give each column its own nonzero weight; take g=(1,1+y), weights (1,1−y) | Original jets (1,0),(1,1); weighted jets both (1,0) | All weight values equal one at the mark, yet joint rank drops. |
| Give columns different positive weights; take g=(1,1), weights (1,exp y) | Original jets both (1,0); weighted jets (1,0),(1,1) | Different weights may also create full span; the common-weight iff does not extend on nonzero values alone. |
| Drop hη; take η=1+abs y and g=(1,1+y) | Original jets (1,0),(1,1); both products are nondifferentiable and their total fderiv values are zero | The proposed universal statement needs a justified product-rule premise. |
| Drop hg; take η=1+y and g=(1−y,1+abs y) | Original total jets (1,−1),(1,0); products have total jets both (1,0) | The second product has distinct one-sided derivatives 0 and 2; assuming only differentiability of η is insufficient. |

The total-fderiv assertion in the last two rows is the pinned [fderiv_zero_of_not_differentiableAt](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Basic.lean#L233-L235), whose full source was read for this audit. These examples show why those weakened universal statements fail; they do not assert that the premises are necessary for every individual family.

If ι is empty, both spans are bottom. If F is trivial, both jet spaces are trivial, so both spans are also top. If F is nontrivial, an empty family cannot span the value component. Negative nonzero a is allowed. No connectedness, orientation, global frame or nonempty material manifold assumption is involved in this normed-space leaf.

A relative geometric caller must use the same cutoff's first-order data for its entire tested family, or separately justify an appropriate spanning subfamily. Pointwise nonzero weights for unrelated columns do not suffice. On the cutoff's zero region, this theorem is inapplicable; the original geometric construction must preserve or establish its endpoint transversality there. The pointwise inverse may grow as a tends to zero and supplies no uniform C1 buffer estimate. These restrictions are recorded as application boundaries, not alleged fatal flaws in the manuscript.

## Stage-two and unavailable-executor discipline

Only after exact shared registration and actual root/independent readbacks of the complete phase-one package may the existing proof role prepare a body. No proof body exists at preparation. No new direct agent, descendant or separate team is started.

While the original executor is unavailable, one complete candidate can only be archived as explicit UNCOMPILED OFFLINE DRAFT text under verification, after all three reviews. No canonical .lean, public completion count or native type/axiom result is created from that text. T22 being independent of T19/T20/T21 does not waive its own native gates.

The latest manual pwd attempt in the original environment was **2026-12-06 04:27:48–04:27:54 UTC**, HTTP 502 before process creation. The public receipt omits the internal connection endpoint and records the exact raw diagnostic length/hash. No substitute executor is created. T18 postpublication round 3 stays UNKNOWN; the old session's Unknown process id is not a Lean exit or retrieved build log.

## Future actual native gates

On recovery, inspect the original T18 round-3 receipt, logs, processes and objects before retrying or overwriting anything. Verify the same toolchain, fixed dependencies and actual current disk/source state. The historical complete foreign synchronization f0c850cff2b84692d17d762f44a7e0209e06e466, 2151 files, does not certify current local contents.

Use the original root compiler and `/workspace/shared/critical-lean-build.lock`, one Lean worker. Stage the exact candidate in the original working tree for verification. Its only dependency build is Mathlib's Mul module; no uncompiled B10 predecessor is required. Run and retain the actual outputs for:

```text
lake build Mathlib.Analysis.Calculus.FDeriv.Mul
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetScalarWeight.olean CriticalEmbedding/NewBatch10/FirstJetScalarWeight.lean
```

In a fresh actual single-import query, inspect the complete type and native axiom list, without eliding caller classes or premises:

```lean
import CriticalEmbedding.NewBatch10.FirstJetScalarWeight
set_option pp.all true
set_option pp.deepTerms true
#check @CriticalEmbedding.NewBatch10.span_firstJets_smul_eq_top_iff
#print axioms CriticalEmbedding.NewBatch10.span_firstJets_smul_eq_top_iff
```

Root executes that query through the original Lean command under the same lock. The independent role must inspect the accepted bytes, full printed signature, actual exits and actual axiom list; source-level reports never stand in for them. Only standard Lean axioms are permitted. There must be no sorry/admit, custom axiom, opaque unchecked premise or weakened statement.

The current PublishedAll source explicitly covers its older 91-declaration aggregate. A build of that aggregate alone is not a fresh check of all subsequently published B10 modules. Therefore the joint gate records every current canonical B10 module explicitly, together with this new leaf and CriticalEmbedding; at this phase-one snapshot this is 44 targets:

```text
lake build CriticalEmbedding.NewBatch10.FirstJetScalarWeight CriticalEmbedding.NewBatch10.All CriticalEmbedding.NewBatch10.BundleProductProjections CriticalEmbedding.NewBatch10.BundleProductProjectionsChecks CriticalEmbedding.NewBatch10.CancellationChecks CriticalEmbedding.NewBatch10.Checks CriticalEmbedding.NewBatch10.ExtensionChecks CriticalEmbedding.NewBatch10.HermiteWickChecks CriticalEmbedding.NewBatch10.HermiteWickCoordinates CriticalEmbedding.NewBatch10.HermiteWickOperators CriticalEmbedding.NewBatch10.LocalImmersionCoercivity CriticalEmbedding.NewBatch10.LocalImmersionCoercivityChecks CriticalEmbedding.NewBatch10.NormalInclusionExportChecks CriticalEmbedding.NewBatch10.ObliqueTangentCancellation CriticalEmbedding.NewBatch10.ObliqueTangentProjection CriticalEmbedding.NewBatch10.OperatorEvaluationRange CriticalEmbedding.NewBatch10.OperatorEvaluationRangeChecks CriticalEmbedding.NewBatch10.PolynomialFactorialPairing CriticalEmbedding.NewBatch10.PolynomialFactorialPairingChecks CriticalEmbedding.NewBatch10.PolynomialSubstitutionDegree CriticalEmbedding.NewBatch10.PolynomialSubstitutionDegreeChecks CriticalEmbedding.NewBatch10.PolynomialSubstitutionDerivative CriticalEmbedding.NewBatch10.PolynomialSubstitutionDerivativeChecks CriticalEmbedding.NewBatch10.ProjectedStableInverse CriticalEmbedding.NewBatch10.PublishedAll CriticalEmbedding.NewBatch10.PublishedChecks CriticalEmbedding.NewBatch10.SectionZeroDerivative CriticalEmbedding.NewBatch10.SectionZeroDerivativeChecks CriticalEmbedding.NewBatch10.SectionZeroNaturality CriticalEmbedding.NewBatch10.SectionZeroNaturalityChecks CriticalEmbedding.NewBatch10.SmoothBundleTrivialization CriticalEmbedding.NewBatch10.SmoothTwoFrame CriticalEmbedding.NewBatch10.StabilizedNormalChecks CriticalEmbedding.NewBatch10.StabilizedNormalColumns CriticalEmbedding.NewBatch10.StabilizedNormalSections CriticalEmbedding.NewBatch10.StableBundleCancellation CriticalEmbedding.NewBatch10.StableBundleRestriction CriticalEmbedding.NewBatch10.StableSplitAlgebra CriticalEmbedding.NewBatch10.StableTrivializationInput CriticalEmbedding.NewBatch10.TangentStableCompatibility CriticalEmbedding.NewBatch10.TransverseComplement CriticalEmbedding.NewBatch10.TwoNormalProjection CriticalEmbedding.NewBatch10.TwoProjectedStableEquiv CriticalEmbedding
lake build
```

If further canonical B10 modules are legitimately published before recovery, refresh that explicit module list against the then-current full tree and retain the exact command actually run. Do not pretend that uncompiled .lean.txt archives were part of such a build. Preserve every failed candidate version, raw log, source/pin digest and command start/end/exit. After actual strict/import/type/axiom/joint/default gates and independent review, canonical publication may be considered with fresh expected_sha and force=false.

Those native gates validate this conditional leaf. They do not change the global release gate: an actual proof of Theorem 1 with its original absolute-threshold quantifiers and unrestricted closed smooth manifold and prescribed metric must itself compile and receive the required complete axiom audit.

## Publication and unresolved work

The phase-one packet must contain the frozen plan, exact-source reuse inventory, actual claim/review record and the previous T21 archive's actual postpublication receipts. Use current main as sole parent, compare complete trees, change only the owned prefix and perform a non-force expected-SHA update. Fully read back root and independent views after the actual update. No branch or schedule is used.

At present SW1–SW4 are an audited design and existing-API route, not accepted Lean statements. SW5 has no executed command. The original global-family and relative-geometric obligations remain open. Work continues through the same three existing roles after this plan is published.
