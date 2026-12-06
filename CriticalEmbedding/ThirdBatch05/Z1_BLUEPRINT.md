# T05-Z1 — A smooth structure on the regular zero set with its subspace topology

## Phase one and scope

This draft specifies one public theorem and one anonymous consumer. For an open subset `U` of a real finite-dimensional normed space, only the derivative of `f` **at its zeros in `U`** has to be onto. The output is an atlas on the actual subtype `{x : E // x ∈ U ∧ f x = 0}` with its existing topology, a native smooth manifold for that atlas, and a native smooth embedding of its actual inclusion into `E`. The model is the same space `Fin (finrank ℝ E - finrank ℝ F) → ℝ` at every root.

The proposed paths under `CriticalEmbedding/ThirdBatch05/` are `Z1_BLUEPRINT.md`, `z1-declaration.txt`, `z1-checks-declaration.txt`, `RegularZeroManifold.lean` and `Z1Checks.lean`, with the dependency inventory and fixed upstream source/receipt readbacks in the existing `verification/` directory. The coordinator maintains `T05-Z1` in the existing `dag.json`. This draft records a proposed scope. Implementation starts only after the coordinator registers the scope, commits the plan and declaration, and the coordinator and independent auditor both read the complete fixed-commit plan packet back. Source, native, and release status are separate.

The paper uses a smooth incidence space, a projection and a normal bundle. Applying this library theorem there needs local coordinates on the *actual* source and target bundles, the zero predicate for the given section, the onto-derivative calculation, and agreement on chart overlaps for that section. These obligations, the manifold structure and projection of the actual `J` and `J'`, and the downstream actual discriminant stay with the original Stress/Incidence owners. The existing B01 rank and Schur host work retains its original scope. The graph proof for a locally regular equation, the ambient tangent-cone equality, and the I1/I2 immersion criteria use different inputs. Z1 constructs the smooth domain atlas from the stated regular-level inputs. [Paper, TeX lines 1497–1531][paper]

## Frozen public declaration

In namespace `CriticalEmbedding.ThirdBatch05`, with independent universes `uE` and `uF`, manifold and smoothness notation in scope, and `module` with a public theorem section. The frozen declaration has 679 UTF-8 bytes including its final LF and Git blob `33ef578513ac268a9e8edbddbbbb9f3fed0db686`.

~~~lean
theorem exists_regular_zero_set_smooth_embedding
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ x ∈ U, f x = 0 → Function.Surjective (fderiv ℝ f x)) :
    let Z := {x : E // x ∈ U ∧ f x = 0}
    let D := Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
    ∃ A : ChartedSpace D Z, letI : ChartedSpace D Z := A
      IsManifold 𝓘(ℝ, D) ∞ Z ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ (Subtype.val : Z → E)
~~~

The three direct public imports for `RegularZeroManifold.lean` are

~~~lean
public import CriticalEmbedding.NewBatch01.Continuation.SubmersionRankChart
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Geometry.Manifold.SmoothEmbedding
~~~

The first root publicly reaches `CriticalEmbedding.NewBatch01.OrdinaryHost`, `CriticalEmbedding.NewBatch01.SubmersiveOrdinary` and `CriticalEmbedding.NewBatch01.AnalyticSubmersion`. It exposes both the linear completion and predicate-chart producers and reaches `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv`. The second root supplies `ContDiffAt.hasStrictFDerivAt'` for the actual derivative. The third exposes the manifold, immersion and smooth-embedding constructors and reaches `Mathlib.Analysis.Calculus.ContDiff.Operations` for `OpenPartialHomeomorph.contDiffAt_symm`. [B01 predicate chart][pred] · [B01 completion][completion] · [Strict derivative][strict] · [Inverse chart][ift] · [Smooth inverse on its target][ops] · [Native embedding][embed]

## Private proof obligations and dependencies

1. **Complete the given derivative into fixed-size coordinates.** For each `z : Z` set `P = fderiv ℝ f z.val`. Apply `hreg` to `z.property` and use the actual `CriticalEmbedding.NewBatch01.exists_linear_coordinate_completion`. Its result is a continuous linear equivalence with first coordinate `P` and second coordinate indexed by `finrank ℝ P.ker`. Surjectivity and rank–nullity give `finrank ℝ P.ker = finrank ℝ E - finrank ℝ F` at this root. Transport the index in the second factor, preserving the first-coordinate equation everywhere, to obtain `A_z : E ≃L[ℝ] F × D`. This is a pointwise choice. [B01 completion][completion]

2. **Produce an inverse chart of the actual equation.** On `E` set `T_z(y) = (f y, (A_z (y - z.val)).2)`. On `U` this is `C∞`, its value at `z.val` is `(0,0)`, and its derivative there is exactly `A_z`. Use openness of `U` and `ContDiffAt.hasStrictFDerivAt'` to feed this same derivative to `HasStrictFDerivAt.toOpenPartialHomeomorph`. Its coercion is `T_z` on all of `E`. The resulting open partial homeomorphism has `z.val` in its source and `(0,0)` in its target. [Strict derivative][strict] · [IFT and forward coercion][ift]

3. **Choose a common open block for both smooth directions.** The derivative of `T_z` is continuous locally on `U` and invertibility of a continuous linear map is an open predicate. Shrink the IFT chart by `restrOpen` onto a source inside `U` containing `z.val` where every derivative is invertible. At every `a` in the resulting target, `y = e_z.symm a` belongs to that source. Represent `fderiv ℝ T_z y` by its continuous linear equivalence and use `OpenPartialHomeomorph.contDiffAt_symm` with the smoothness of `T_z` at `y`. Obtain `ContDiffOn ℝ ∞ e_z e_z.source` **and** `ContDiffOn ℝ ∞ e_z.symm e_z.target` for the same restricted `e_z`. Also retain `∀ y, (e_z y).1 = f y`, including points outside its source, using the forward coercions of the IFT chart and its open restriction. [Open invertible locus][invertible] · [Smooth inverse on the full target][ops]

4. **Restrict the same chart to the actual subtype.** Give `U` its open-subset subtype and use `e_z.subtypeRestr` there with the current point `z` witnessing `Nonempty U`. Apply `CriticalEmbedding.NewBatch01.submersionPredicateChart` with first-coordinate function `u ↦ f u.val`, predicate `(· = 0)`, and seed supplied by the same `z`. The source and target carry their existing subspace topologies. Identify the nested source `{u : U // f u.val = 0}` with `Z` by the identity on `E`, continuous both ways, and identify the target slice `{q : F × D // q.1 = 0}` with `D` by `snd` and `d ↦ (0,d)`. This yields `c_z : OpenPartialHomeomorph Z D`. Check `z ∈ c_z.source`, `c_z z = 0`, `c_z w = (e_z w.val).2` on its source, and `(c_z.symm d).val = e_z.symm (0,d)` for every `d ∈ c_z.target`. The forward equality in B01 is unconditional. Its `submersionPredicateChart_symm_apply` and `OpenPartialHomeomorph.subtypeRestr_symm_apply` give inverse equalities on the target. [B01 predicate restriction and both evaluation rules][pred] · [Open subtype restriction][subtype]

5. **Construct the atlas with the existing topology.** For this family use `ChartedSpace.mk`, taking the atlas to be `Set.range (fun z : Z ↦ c_z)`, the selected chart at `z` to be `c_z`, and the source membership from item 4. This constructs `A : ChartedSpace D Z` using the inherited `TopologicalSpace Z`. Keep this single `A` installed for all remaining conclusions. The proof chooses charts after a point `z : Z` is in scope. The same construction therefore covers an empty zero set. [Charted space structure][charted]

6. **Check every point of every chart overlap.** For arbitrary centers `z,w` and every `d` in the source of the transition `c_z.symm ≫ₕ c_w` one has `d ∈ c_z.target` and `c_z.symm d ∈ c_w.source`. On this whole overlap the transition equals `d ↦ (e_w (e_z.symm (0,d))).2`. The two preceding memberships give the domains needed for composition of the `ContDiffOn` proofs from item 3. Swapping the pair also treats the reverse transition. Eliminate atlas membership by its range witnesses and apply `isManifold_of_contDiffOn` with the self-model `𝓘(ℝ,D)`. This proves `IsManifold 𝓘(ℝ,D) ∞ Z` for the selected atlas. [Full atlas compatibility criterion][manifold]

7. **Give the literal inclusion its native normal form.** Keep the source chart `c_z`. In the ambient self-model of `E` use the chart obtained by postcomposing `e_z` with `A_z.symm.toHomeomorph` so its codomain is `E`. Item 3 gives the forward and inverse smoothness needed for `OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn`. For every `d ∈ c_z.target` the restricted inverse law yields `e_z ((c_z.symm d).val) = (0,d)`. In the self-models the written inclusion on that whole target is `d ↦ A_z.symm (0,d)`. Its normal-form equivalence `D × F ≃L[ℝ] E` is the factor swap followed by `A_z.symm`. Use `Manifold.IsImmersionAtOfComplement.mk_of_continuousAt` with the actual continuous `Subtype.val`, chosen source chart, and smooth ambient chart. [Maximal-atlas criterion][atlas] · [Native immersion normal form][immersion]

8. **Assemble the same inclusion, with one complement for all points.** Use `F` as a single fixed complement before quantifying over `z : Z` in `Manifold.IsImmersionOfComplement F`. Apply `.isImmersion` and pair the result with `Topology.IsEmbedding.subtypeVal` to construct `Manifold.IsSmoothEmbedding` of `(Subtype.val : Z → E)`. The chart instance in this conclusion is precisely the one used in item 6. The argument also applies when `Z` is empty, when `U` is disconnected, and when `D` is zero dimensional. If `Z` is empty, pointwise regularity gives no dimension inequality; the declaration already specifies natural-number subtraction, and items 1–4 need only a root when building the chart at that root. No chosen base point, compactness or component selection is required. [Immersion with a fixed complement][immersion] · [Native smooth embedding][embed] · [Subtype embedding][subembedding]

## Frozen project reader and native acceptance

The future reader `Z1Checks.lean` uses `module` and one ordinary import, `CriticalEmbedding.ThirdBatch05.RegularZeroManifold`. Its only anonymous head has 841 UTF-8 bytes including the final LF and Git blob `7df9f35209583c8558916c389b9892e0d8795e0c`. The probe universe `uP` is independent from `uE` and `uF`. The probe space has no finite-dimensionality or completeness assumption.

~~~lean
example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (c : F)
    (hreg : ∀ x ∈ U, f x = c → Function.Surjective (fderiv ℝ f x)) :
    let Z := {x : E // x ∈ U ∧ f x = c}
    let D := Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
    ∃ A : ChartedSpace D Z, letI : ChartedSpace D Z := A
      IsManifold 𝓘(ℝ, D) ∞ Z ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ (Subtype.val : Z → E) ∧
        ∀ g : P → Z, ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, D) ∞ g ↔
          ContDiff ℝ ∞ ((Subtype.val : Z → E) ∘ g)
~~~

Apply the producer to `y ↦ f y - c` on the same `U`. On `U` its derivative agrees with `fderiv ℝ f`. Use `sub_eq_zero` to identify the two predicates pointwise, and transport the atlas, manifold and embedding to the actual level-`c` subtype. For the resulting single inclusion `i`, `ContMDiff.iff_comp_isImmersion` gives smoothness of `g` exactly when `g` is continuous and `i ∘ g` is smooth. The backward implication obtains continuity of `g` from continuity of `i ∘ g` in the subtype topology, via `Topology.IsInducing.subtypeVal.continuous_iff`. For the ambient composition of maps between self-model vector spaces use `contMDiff_iff_contDiff`. This proves the equivalence for every given `g` under the same atlas. [Immersion test][immersion] · [Normed-space comparison][normed]

When native execution is authorized, the reader must emit the full type of `@CriticalEmbedding.ThirdBatch05.exists_regular_zero_set_smooth_embedding` with sufficient pretty-print depth, explicit universe settings and width, and a real `#print axioms CriticalEmbedding.ThirdBatch05.exists_regular_zero_set_smooth_embedding`. The anonymous example is independently elaborated under strict warnings. It has no registered public name for an axiom query. Under the coordinator's existing serialized gate, elaborate the strict producer and reader with a fresh output prefix on the pinned dependency path. Record the full public type and actual `#print axioms` output from that reader. Then run `lake --no-cache --wfail build CriticalEmbedding.ThirdBatch05.Z1Checks` as the explicit project gate. Record the default `lake build` invocation separately with the root entry points it covers and any existing warnings. Preserve exit codes, exact commands, source fingerprints and pins for the individual invocations. The existing fresh20-02/session 2020 inputs and runner remain frozen. This blueprint supplies no Z1 Lean, Lake or axiom result.

## Published upstream witnesses and local availability

Target source inventory uses `6e41a05930428d487f8969c5db6b0aa2177ec8a0`. The coordinator read all 14 project sources and the audit-final receipt and axiom report at `e8f83e3956d7709bea0cfee3e867b6fe4d941f94` and matched their Git blobs. The two continuation receipts were also checked there. The subsequent `ad925355140465b3f258efca84231fbf17e86b27` NewBatch10 recovery update retained these source blobs. Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`; Lean is v4.35.0, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. [Inventory revision][sourcefirst] · [Fixed target revision][sourcelast] · [Mathlib revision][mlpin] · [Lean revision][leanpin]

The public linear producer outputs an equivalence with prescribed first coordinate at *all* vectors. The public predicate-chart producer supplies the restrictions and their evaluation laws. Each has a recorded proof at the pinned toolchain. The following 14 published inputs are modern `module` sources. Paths are relative to `CriticalEmbedding/NewBatch01/`.

| Source | Git blob |
| --- | --- |
| [AnalyticRankCone.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/AnalyticRankCone.lean) | `100855a4daddee863ef2b70cffafe8c690565682` |
| [AnalyticSubmersion.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/AnalyticSubmersion.lean) | `bcce802fe080239dc4efe64d65b2319b5a3ce80c` |
| [Continuation/SubmersionRankChart.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/Continuation/SubmersionRankChart.lean) | `c293eb00d94a1acc9b47e8c278834ebdd278b444` |
| [CoordinateDetection.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/CoordinateDetection.lean) | `279695deed53a8ccc0ca339e772ad32f1034dec3` |
| [CoordinateGerm.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/CoordinateGerm.lean) | `c3a07a470c12aac44523a6f65a221f9d4914c6f2` |
| [LowRankCone.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/LowRankCone.lean) | `e5df52ce214e6db1c37a875b48e5daef185f2b9e` |
| [OrdinaryHost.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/OrdinaryHost.lean) | `eb87bea520332062e5bddbf2bc0ff7b30fcff63b` |
| [OrdinaryQuadratic.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/OrdinaryQuadratic.lean) | `05dad170ffc503586fe8e01625077f0a1161db77` |
| [ProjectiveQuadratic.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/ProjectiveQuadratic.lean) | `85792952fffe8e111c926ad37e6bdc9ecb6c9c49` |
| [QuadraticDetection.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/QuadraticDetection.lean) | `741cef5a29683a5e864aca0c4e3f1a258cbd9cc1` |
| [RankClosure.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/RankClosure.lean) | `a743caecb1d2ac4016a1f7d5bddaf3c14a25beea` |
| [RankFactorization.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/RankFactorization.lean) | `630509a2be50a6090836c2ec68d4b919f46ba83d` |
| [SchurCoordinateGerm.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/SchurCoordinateGerm.lean) | `090277fe9218ae2bd085558895521b3a80df3233` |
| [SubmersiveOrdinary.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/SubmersiveOrdinary.lean) | `adb75c2ac6dc347f13ea45d89a496a848e9561c2` |

The original B01 `audit-final/receipt.json` records strict exit 0 for the other thirteen modules with matching source bytes, including `AnalyticSubmersion` and `OrdinaryHost`. The accompanying `audit-final/axioms.json` reports all 50 requested declaration checks, including the linear completion, with only `propext`, `Classical.choice` and `Quot.sound` in their collective output. For `Continuation/SubmersionRankChart` the separate host-chain receipt records strict exit 0 for the matching source, before and after SHA-256 `7f238b653b3861177d7f98c5fa8a97b67908dfb35fa61e33b18d857392634564`. The independent Schur receipt checks `submersionPredicateChart`, `submersionPredicateChart_apply` and `submersionPredicateChart_symm_apply`, with the same three standard axioms. Their fixed receipt blobs, in that order, are `9a70c2bb02d62b0018c0af9bc715d54ac70a68e0`, `03809cc7a7ecbf9baea28a1228c3164630fc1ba6`, `5c7451cc50c1c6ef18fbb04dce94990ea44c741d` and `c71534d64d38ef9df1674f3eb0e596ea95c07535`. [Original strict run][origstrict] · [Original axiom report][origaxioms] · [Continuation strict run][host] · [Independent predicate-chart checks][schur]

The three-root source closure has 2,338 Mathlib modules, 280 other package modules and the 14 project modules above. The scan counted 204 directly mentioned toolchain/runtime modules separately. At the inventory checkpoint this workspace lacked 32 primary Mathlib `.olean` files and all 14 project sources and primary objects in its build tree. Fixed project source was separately read and matched in the upstream witness. The 280 other package primaries were present. These counts measure presence of files. Facet completeness, dependency traces, compatibility and compilation of the future Z1 modules require the later native preparation and strict run. This route uses published B01 and Mathlib inputs. It has no source dependency on pending K4/Q1/I1/I2/T1 work.

[paper]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1497-L1531
[completion]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/AnalyticSubmersion.lean#L28-L39
[pred]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/Continuation/SubmersionRankChart.lean#L110-L158
[strict]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/RCLike.lean#L45-L69
[ift]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean#L115-L137
[ops]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L888-L904
[embed]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L70-L94
[invertible]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean#L563
[subtype]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/OpenPartialHomeomorph/Constructions.lean#L264-L322
[charted]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ChartedSpace.lean
[manifold]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L791-L804
[atlas]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Atlas.lean#L161-L167
[immersion]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Immersion.lean
[subembedding]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Constructions.lean#L368
[normed]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/NormedSpace.lean#L69-L72
[origstrict]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/Logs/audit-final/receipt.json
[origaxioms]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/Logs/audit-final/axioms.json
[host]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/Logs/continuation-host-chain-01/receipt.json
[schur]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/NewBatch01/Logs/continuation-archive/schur-independent/receipt.json
[sourcefirst]: https://github.com/yang-wc25/global-isometric-embedding-lean/commit/6e41a05930428d487f8969c5db6b0aa2177ec8a0
[sourcelast]: https://github.com/yang-wc25/global-isometric-embedding-lean/commit/e8f83e3956d7709bea0cfee3e867b6fe4d941f94
[mlpin]: https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679
[leanpin]: https://github.com/leanprover/lean4/commit/eb6cafb7290e8bd5f2937522d8d804f58f02bafc

## Registration snapshot

The scope and both complete heads were registered in Issue #1, comment 7465652930, created at 2026-12-06T21:53:57Z. Its review-scope wording was clarified at 2026-12-06T21:54:29Z; both versions are preserved in verification/z1-claim-registration.json. The 23,490-byte plan above subsequently received independent full-text static review. The complete phase-one packet and its fixed-commit dual readback remain the prerequisite for producer and reader bodies. No Z1 native result is claimed.
