# T24 — first jets under a nonlinear source reparametrization

## 1. Purpose, ownership and phase order

This phase-one proposal isolates the pure normed-space source-coordinate step for the original Reference R02.b / L15–L16 dependency. The fixed paper uses finite compactly supported frame perturbations in TeX lines 100–107 and a relative difference-map perturbation in lines 122–124. The owner still must construct the actual charts, sections, common coefficient space and simultaneous perturbation. The proposed lemma only re-reads the same already-given family in another source model.

The sole proposed canonical path is CriticalEmbedding/NewBatch10/FirstJetReparametrization.lean; the sole proposed public name is CriticalEmbedding.NewBatch10.span_firstJets_comp_eq_top_iff. No Checks module, anonymous example, named private helper, new jet structure or new equivalence API is planned. A local proof binding is not a top-level declaration. All mutations stay under CriticalEmbedding/NewBatch10/. Original Reference claim 7415607827 and every other owner remain active.

At the 2026-12-06 05:46:25 UTC checkpoint, main is 29a30878ba1051788a94edca2d887d8459144842, its nontruncated tree has 10917 blobs, and all 564 Issue #1 comments have been read and compared by ID and literal body. Their ordered [id,body] JSON SHA-256 is ebba3dd51ffb769fc6a0d1df2b69c37a87a73784ece1a50c050b2a97feb20b2a. No exact proposed name or path is claimed. Fourteen nearby full project inputs were checked; the pre-existing 297-file broader audit is used only with its previous body provenance and unchanged current tree identities, not represented as a new full-body sweep.

This plan does not itself claim the node. A separate exact registration must be read back before phase-one publication. Proof-body authorization comes only after publication and root plus independent actual postpublication readbacks. Use the same existing three direct agents, with no descendants, extra teams, branches, timers or automatic wakeups. Root is the sole remote writer and compiler.

## 2. Exact proposed public contract

The declaration below is exactly 533 UTF-8 bytes, 10 lines, no terminal LF; Git blob 16cf4aab1d18c51db3382abb636b090d1eb16bab; SHA-256 9582d96d70df62e3369b4bcfae099c0395ff4e892e41bbdf796b302c1dbc055e.

```lean
theorem span_firstJets_comp_eq_top_iff {X Y F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : X → Y) (g : ι → Y → F) (x : X)
    (hg : ∀ i, DifferentiableAt ℝ (g i) (φ x))
    (hφ : (fderiv ℝ φ x).IsInvertible) :
    Submodule.span ℝ (Set.range fun i ↦
      (g i (φ x), fderiv ℝ (g i ∘ φ) x)) = ⊤ ↔
    Submodule.span ℝ (Set.range fun i ↦ (g i (φ x), fderiv ℝ (g i) (φ x))) = ⊤
```

Use one public import, Mathlib.Analysis.Calculus.FDeriv.Add, inside the existing module / exposed public section / CriticalEmbedding.NewBatch10 namespace convention. The six caller instances are exactly those displayed. The index can be empty; X, Y or F can be trivial; X and Y need not be definitionally the same type. There is no completeness, finite dimensionality, nontriviality, finite-index or inhabited-index premise.

The explicit proposition (fderiv R phi x).IsInvertible is Mathlib's existing existential continuous-linear-equivalence witness, not an unchecked class or a new axiom. The existing differentiableAt_of_isInvertible_fderiv derives phi's differentiability from it, including the zero-source case. An earlier design with a separately supplied derivative is unnecessary. Given `HasFDerivAt φ L x` and `L.IsInvertible`, the derivative equality transports the latter to `(fderiv ℝ φ x).IsInvertible`. A derivative value L and HasFDerivAt alone do not imply its invertibility.

Both sides read the same original value g_i(phi x). The left derivative is that of the actual composition g_i composed with phi, evaluated at x; the right derivative is that of g_i at phi x.

## 3. Reuse inventory and existing stronger special cases

The selected full-input inventory has 40 distinct objects / 1007833B:

| Input category | Files | UTF-8 bytes |
| --- | ---: | ---: |
| Mathlib public-import witness sources | 21 | 496544 |
| Additional Mathlib reuse/boundary sources | 3 | 84616 |
| Nearby project inputs: 13 Lean files and one owner-obligation document | 14 | 132874 |
| Foundations reuse inventory | 1 | 31323 |
| Fixed original paper | 1 | 262476 |

These are selected source objects, not a complete import closure, theorem count, request count or sum of different reviewers' reads. Root acquired 9 fresh selected inputs / 163036B in this phase and preserved 31 prior full inputs / 844797B, verifying applicable project identities against the current complete tree. The machine-readable inventory records each object and its provenance. The legacy provenance wording for FDeriv/Basic.lean and Data/Set/Operations.lean is preserved from earlier T22 records. Both are among the 31 prior full inputs in this T24 phase; historical words such as fresh and additional do not classify them as new T24 reads.

Mathlib remains pinned at 56a005855ea17e0b0958f73ec801ae140b0a1679. Add.lean lines 8–10 publicly import Comp, Const and Linear. Seventeen previously checked public edges below Linear reach the needed operator equivalence, product, span and map APIs. Together these are 21 witness files and 20 chosen edges. Const also imports Invertible directly; that redundant shortcut is not counted as a twenty-first edge.

The three additional Mathlib files are FDeriv/Equiv, FDeriv/Basic and Data/Set/Operations. Equiv supplies an existing stronger special case: when the actual phi itself is a continuous linear equivalence, ContinuousLinearEquiv.comp_right_fderiv gives the total derivative formula for arbitrary outer functions, even without hg. Use that API directly for such a linear change. A nonlinear phi having an invertible derivative at one point is not that special case.

The existing surjective_fderiv_globalAtlasChartJets in Coefficients/Continuation/GlobalJetAtlasChartRank.lean already transports the parameter derivative of a specified finite scalar atlas to arbitrary qualified source charts. It retains [I.Boundaryless] and the source-domain guards. Original scalar consumers should continue to use it. FiniteJetFamily supplies its actual scalar chart chain rule; neither result states the present arbitrary vector-family joint-span iff.

NativeChartTransitions controls higher-order derivatives of particular translated/dilated chart transitions. TensorSectionCoordinates identifies and proves smoothness of actual tensor coordinates. Endpoint/ChartTransport transfers increment derivative estimates. B05 MaterialRowPullback proves smooth Hom/section coordinate equivalences for actual pulled and marked bundles. Installation/FirstJetClass treats bounded/coercive derivative records, while Reference/HeightCharts proves local and global chord bounds. These conclusions should be reused in their scopes; none replaces this model statement.

The previously checked Foundations inventory aligns all upstream assets before implementation. JanetCartan at bfbed1e1b5b191c0932f05b597406dc6e9374db1 has local, shrinkable-domain conclusions; its full endpoint native audit remains separate from the historically checked narrow adapters. The parallelizable global export at 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b requires its actual parallelizability hypothesis and has target dimension s_n+1. SphereEversion at 33ab3d626854a0f0f04ed5772e3102d652e96475 supplies immersion-related material with its stated hypotheses, not prescribed-metric isometry. Their endpoint restrictions and recorded license/build status are preserved; no new source from them is copied or imported here. Mathlib's existing Apache-2.0 dependency supplies this leaf, so Lake files and all dependency pins remain unchanged.

Two optional repository code-search queries returned no hits. This is supplementary evidence only; no claim of search completeness or of a new whole-repository body audit is made.

## 4. Small dependency DAG

| Node | Required statement or operation | Existing inputs | Acceptance boundary |
| --- | --- | --- | --- |
| SR0 | Freeze header, source/claim inventory and this DAG; register; publish; perform two actual postpublication reads | Current main and complete Issue ledger | No proof body yet |
| SR1 | Derive DifferentiableAt R phi x | differentiableAt_of_isInvertible_fderiv hphi | No added public differentiability premise |
| SR2 | Extract e : X equivL Y with forward map equal to Dphi(x) | Existing IsInvertible definition | No inverse field, local inverse or completeness theorem |
| SR3 | Identify P(D)(h)=D(e(h)) | e.symm.arrowCongr (refl R F) | Correct source direction Y-to-X for operator spaces |
| SR4 | Form E(v,D)=(v,P(D)) as a linear equivalence of the two jet spaces | Existing LinearEquiv.prodCongr | No new product-equivalence API |
| SR5 | E sends each original jet to the actual composed jet | SR1–SR4, hg, fderiv_comp | Same original phi and same mark; only its derivative equals e |
| SR6 | Identify the new range as E image of the old range and transport span=top both ways | SR5, explicit same-i witnesses, existing span/map lemmas | Empty index allowed; no reselected family |
| SR7 | Run strict source, fresh-import full type/axioms and actual Lake gates | Complete candidate and recovered original executor | Entirely pending; static inspection cannot close it |

The transport has the ordinary linear-equivalence type `E : (F × (Y →L[ℝ] F)) ≃ₗ[ℝ] (F × (X →L[ℝ] F))`; its operator block is already a continuous linear equivalence. Its action is (v,D) maps to (v,D composed with e). An ordinary product linear equivalence is enough for the span result. The inverse precomposes the derivative block with e.symm and preserves v.

## 5. Precise API and mathematical cautions

The source records these exact locations:

| API | Fixed source location | Required use |
| --- | --- | --- |
| differentiableAt_of_isInvertible_fderiv | FDeriv/Const.lean 351–353 | Derive phi differentiable, including trivial source |
| ContinuousLinearMap.IsInvertible | ContinuousLinearMap/Invertible.lean 34–35 | Extract pointwise continuous inverse witness |
| ContinuousLinearEquiv.arrowCongr, arrowCongr_apply | Spaces/ContinuousLinearMap.lean 533–537 | e.symm on the source gives D(e h), not D(e.symm h) |
| LinearEquiv.prodCongr, prodCongr_apply | LinearAlgebra/Prod.lean 774–784 | Identity on the value component |
| fderiv_comp | FDeriv/Comp.lean 177–179; x declared explicit at 45 | Call with x, hg i, and the derived inner differentiability |
| Set.range and Set.image | Data/Set/Operations.lean 146–174 | Keep the same i in each witness direction |
| Submodule.span_image_linearEquiv | LinearAlgebra/Span/Basic.lean 259–261 | Transport the actual generating set |
| Submodule.map_eq_top_iff | Algebra/Module/Submodule/Map.lean 437–444 | Supply its implicit e and p |

The equality of e with Dphi(x) does not identify phi with e as functions. Use the actual chain rule before comparing derivative evaluations. It produces Dg_i(phi x) composed with Dphi(x), with no derivative of e and no fiber-coordinate shear. T23's variable fiber-coordinate action is a different layer.

Use the ordinary chain-rule declaration, not its deprecated alias. Definition reduction of arrowCongr with e.symm, product/coercion elaboration and public visibility remain actual Lean gates. No source-level derivation is reported as a kernel check.

## 6. Boundary checks for the exact scope

These are mathematical checks, not Lean outputs and not counterexamples to the paper's Theorem 1.

**Dropping invertibility.** In R at zero, phi=0 and columns (1,y) have full original jets but composed jets (1,0),(0,0).

**Dropping hg can break either implication.** Let S={2^(-n):n>=1}. Set phi(t)=t+t^2 on S and phi(t)=t elsewhere; set b(t)=2t on S and b(t)=t elsewhere. For s in S, s<s+s^2<2s, so phi(R) avoids S. The bound |phi(t)-t|<=t^2 proves Dphi(0)=id. The outer b has difference quotients 2 along S and 1 along the negative half-axis, hence is not differentiable at zero and its total fderiv there is zero. Also b composed with phi equals phi.

For columns (1,b), the original jets are (1,0),(0,0), while the composed jets are (1,0),(0,1). Conversely, columns (1+t,1+b(t)) have original jets (1,1),(1,0), while their composed jets both equal (1,1). Thus a merely pointwise invertible source derivative does not justify removing hg in either direction. This phi is not a neighborhood diffeomorphism; the example does not contradict the stronger existing fixed-CLE formula.

**Different source maps for different columns.** With g1(y)=1+y, g2(y)=1+2y, phi1(t)=t and phi2(t)=t/2, every marked source derivative is invertible and every source mark is zero. Original jets (1,1),(1,2) span, but both composed jets are (1,1). One shared source map is what supplies one shared linear equivalence.

**The original mark is phi x.** For phi(t)=t+1, x=0 and columns (1,y^2), the original jets at phi x=1 span; those wrongly evaluated at x=0 do not. The frozen formula uses the correct point on both value components.

**A bounded algebraic bijection is insufficient.** Let X=c00 with the l1 norm and Y=c00 with the l2 norm, F=R, and let phi=C be the bounded identity bijection. Index the family by all a in R and continuous D:Y toL R, with g_(a,D)(y)=a+D(y). The original jets fill R times (Y toL R). The composed span is the linear image (a,D) maps to (a,D composed with C). It misses (0,Sigma), where Sigma sums the finite coordinates: Sigma is l1-bounded, but on the first-n-ones vector its value divided by the l2 norm is sqrt(n), so no continuous Y-functional extends it. Finite sums of pullbacks are still one such pullback. A continuous inverse, supplied by existing IsInvertible, is a real condition in this generality.

These checks refute universal weakenings; they do not say each premise is necessary for each individual family. Empty indices and trivial spaces remain within the stated contract.

## 7. Actual bundle and source-chart handoff

To apply the result to one genuine section family in two charts, the original owner must establish their relation on a common open overlap or as a suitable germ, with x and phi x representing the same material point. Equality at one value alone does not identify derivatives. Pointwise invertibility of the actual chart-transition derivative must be supplied, not assumed from an arbitrary map.

Boundary chart derivatives may be within-derivatives; their domain and uniqueness hypotheses cannot be dropped by writing an ordinary fderiv. The existing scalar atlas result's boundarylessness assumption remains. The current pure-space lemma does not create a manifold chart, smooth bundle transition, global frame or common compact buffer.

T23 handles a variable fiber-coordinate map, including its lower derivative term. T24 handles a source-coordinate change. Neither produces the finite global family, relative collar or common Sard parameter in Reference L15–L16, nor independent two-mark separation. The same finite family and coefficient space must be retained when these facts are eventually assembled.

## 8. Runtime and native acceptance

At 05:46:25 UTC the original pwd probe again failed with HTTP502 before process creation. There is no T24 Lean exit code, candidate, canonical source, type output or axiom output. Preserve the diagnostic length/digest, omitting the internal endpoint.

T18 round 2 is an earlier actual successful run. Its postpublication round 3 is UNKNOWN; session 84598 was not recovered. On executor recovery first inspect the original logs, receipt, processes and objects before retry or overwrite. Native work remains root-only under /workspace/shared/critical-lean-build.lock, with -j 1 -DwarningAsError=true and complete per-attempt inputs/output/exit recording.

After a complete candidate is reviewed, run the strict producer, a fresh observer importing only CriticalEmbedding.NewBatch10.FirstJetReparametrization, full #check @CriticalEmbedding.NewBatch10.span_firstJets_comp_eq_top_iff under pp.all/pp.deepTerms, actual #print axioms, the explicit snapshot list of 44 targets in the inventory, and default lake build. If the canonical tree changes before recovery, refresh that target list without dropping existing targets.

The proposed file is independent of uncompiled T19–T23 modules. At this snapshot B10 has 98 published completed names, the last fresh joint native check covers 96, and PublishedAll has the legacy scope 91. A 44-target build does not certify a fresh all-98-name axiom query.

## 9. Publication and continued work

Before every publication, refresh main, inspect the complete Issue ledger and complete parent/proposed trees, preserve all existing modes/blob identities/sizes, and create only the proposed B10 paths. Use the current expected_sha and force=false. On a changed parent, inspect and rebuild before retrying. Root and independent actual postpublication reads must compare every full payload.

Do not stop after a plan, source audit, candidate archive or partial compilation. Continue the same authorized work. Only the exact global Theorem 1 and every dependency with actual successful whole build and standard-only axiom audit, an independently validated fatal mathematical obstruction, or the user's explicit stop satisfies the stopping rule. The absolute dimension threshold must be chosen before M and g, with no orientation, connectedness or parallelizability restriction and the same smooth map realizing the metric and embedding in exactly s_n dimensions.
