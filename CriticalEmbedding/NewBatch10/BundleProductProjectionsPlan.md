# T13 proposal for the two projections from a fiberwise product

A point of the total space of \(E_1\times_B E_2\) is \((b,(v_1,v_2))\). Its two projections must retain \(b\) to land in the total spaces \(E_1\) and \(E_2\). Original Reference L14 needs both maps for the tangent and normal bundles of the same immersion. The published T8 proof already used the first projection on a normal bundle stabilized by a trivial line. T13 proposes two named theorems for arbitrary model fibers over one charted base. L14 retains its immersion-specific splitting, formulas for that splitting, and relative orientation obligation. [L14](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5f3ad6f8a66ccf00af2ca094022773e965c37192/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md#L47) · [T8 use of the actual product chart](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5f3ad6f8a66ccf00af2ca094022773e965c37192/CriticalEmbedding/NewBatch10/StabilizedNormalColumns.lean#L131-L148)

## Proposed public signatures

Namespace `CriticalEmbedding.NewBatch10`. The two headers share the following binders. Both fibers have a chosen zero. The proposed source has one direct import, `Mathlib.Geometry.Manifold.VectorBundle.Basic`.

~~~lean
open Bundle Manifold
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} {E₂ : B → Type*}
  [∀ b, Zero (E₁ b)] [∀ b, Zero (E₂ b)]
  [∀ b, TopologicalSpace (E₁ b)] [∀ b, TopologicalSpace (E₂ b)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] {k : ℕ∞ω}

theorem contMDiff_fiberwiseProd_fst :
    ContMDiff (I.prod 𝓘(𝕜, F₁ × F₂)) (I.prod 𝓘(𝕜, F₁)) k
      (fun z : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
        TotalSpace.mk' F₁ (E := E₁) z.proj z.2.1)

theorem contMDiff_fiberwiseProd_snd :
    ContMDiff (I.prod 𝓘(𝕜, F₁ × F₂)) (I.prod 𝓘(𝕜, F₂)) k
      (fun z : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
        TotalSpace.mk' F₂ (E := E₂) z.proj z.2.2)
~~~

The field \(\mathbb k\) and order \(k:\mathtt{ℕ∞ω}\) are arbitrary. This includes finite grades, \(\infty\) and the analytic grade \(\omega\). The source uses `FiberBundle.Prod.topologicalSpace` and the canonical `FiberBundle.prod` built from the two given bundles. The latter explicitly requires `[∀ b, Zero (E₁ b)]` and `[∀ b, Zero (E₂ b)]` in the pinned version. An earlier inventory omitted these instances. The coordinate criterion for smooth maps itself requires only a charted base and a fiber bundle. Smooth vector bundles furnish the stated inputs automatically. There is no independent chart, topology or fiber-bundle argument for the product and no `IsManifold`, `ContMDiffVectorBundle`, fiberwise module, finite-dimension or completeness hypothesis. [Canonical product topology](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/FiberBundle/Constructions.lean#L101-L117) · [Two zeros and canonical product chart](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/FiberBundle/Constructions.lean#L225-L241) · [Charted-space assumptions and smoothness criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L123-L195)

## Proof dependencies

| Step | Pinned input | Consequence used by both projections |
| --- | --- | --- |
| Select the product chart at \(b\) | `FiberBundle.prod` uses the product of the two `trivializationAt` charts. The forward map of `Bundle.Trivialization.prod` uses `Bundle.Trivialization.Prod.toFun'`. | The product's two fiber coordinates are definitionally the coordinates of \((b,v_1)\) and \((b,v_2)\) in their respective charts. |
| Read the coordinates once | For \(Z=\operatorname{TotalSpace}(F₁×F₂)(E₁×ᵇE₂)\) and \(J=I.\mathrm{prod}\,\mathcal I(\mathbb k,F₁×F₂)\), apply `Bundle.contMDiffAt_totalSpace.mp` to `contMDiffAt_id` at \(z:Z\), at order \(k\). | The first component gives smoothness of \(z\mapsto z.\mathrm{proj}\); the second gives smoothness of the paired fiber coordinates. |
| Select one component | `ContinuousLinearMap.fst 𝕜 F₁ F₂` or `ContinuousLinearMap.snd 𝕜 F₁ F₂`, followed by `.contDiff.comp_contMDiffAt`. | This gives smoothness of exactly the chosen coordinate at the same \(z\). |
| Recover the map into the factor bundle | `Bundle.contMDiffAt_totalSpace.mpr` applied to the preceding base and fiber statements at every \(z\). | Each result has the displayed dependent total-space constructor and the original base point. |

The single import publicly brings in `Mathlib.Topology.VectorBundle.Constructions` and `Mathlib.Geometry.Manifold.VectorBundle.FiberwiseLinear`; the latter publicly imports `Mathlib.Geometry.Manifold.ContMDiff.NormedSpace`. The root pins are Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and GlobalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The proposed producer needs only the Mathlib import. The relevant Mathlib source blobs are `d92d5ddd8741ccf5cf789d38c5c70db93b435092` for manifold vector-bundle Basic and `32219ff47f919cd34c6e4f7d29b7a19a23b9faa1` for topological fiber-bundle Constructions. [Root dependency pins](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5f3ad6f8a66ccf00af2ca094022773e965c37192/lake-manifest.json) · [Product chart evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/FiberBundle/Constructions.lean#L132-L136) · [Coordinatewise composition at a point](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/NormedSpace.lean#L84-L95)

## Reuse and ownership

A review of the fixed Mathlib and GlobalEmbedding trees, published project sources and blueprints, and 437 Issue #1 comments through `7446151134` found no public theorem asserting smoothness of either literal dependent projection and no separate owner claiming the general pair. `FiberBundle.Prod.isInducing_diag` describes the topology. `Bundle.Prod.contMDiffVectorBundle` gives the smooth structure on a product of smooth vector bundles. Original Foundations' `jointProduct_isContMDiffVectorBundle` and `jointHilbertRows_contMDiff` concern chart transitions and stacked rows; B05's kernel constructions provide different maps. B10's earlier handoff reserves the actual tangent–normal application for Reference. The I1 publication comment describes these generic projections as proposals under review. The common-import release still accounts for 91 previously checked B10 names. [Mathlib's smooth product structure](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L622-L646) · [Foundations' joint row construction](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5f3ad6f8a66ccf00af2ca094022773e965c37192/CriticalEmbedding/Foundations/Phase1/JointRowBundle.lean#L78-L131) · [Reference handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445698006) · [I1 release and proposal status](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7446143666)

## Planned files and four verification gates

All paths below are relative to `CriticalEmbedding/NewBatch10/`. The complete tree at `5f3ad6f8a66ccf00af2ca094022773e965c37192` and the local workspace both lacked the two proposed Lean files at phase-one freeze. This plan precedes independent ownership review, Issue registration and compilation.

| File or directory | Planned contents |
| --- | --- |
| `BundleProductProjections.lean` | Two public theorems with the frozen heads above. |
| `BundleProductProjectionsChecks.lean` | Import the producer. Issue one native `#print axioms` and one full `#check @` for each of the two fully qualified names. Add one anonymous analytic-grade consumer combining the two actual maps with `ContMDiff.prodMk`. |
| `verify_bundle_product_projections.py` | The four commands below, source and control hashes, exit codes and timestamped raw logs. |
| `BundleProductProjectionsAudit.md` and `verification/bundle-product-projections-2026-12-05/round-N/` | Independent review of the hypotheses, two projections, checked types, axioms and attempt evidence. |

The single anonymous consumer uses a first fiber bundle modeled on ℝ over a charted base and the trivial second bundle with model `Fin 0 → ℝ`. At order `ω`, pairing the two projections produces the smooth map into the Cartesian product of the two total spaces. The two outputs carry the same original base point. This checks specialization to two different models, including a zero-dimensional second model, and reuses both public theorems in one expression.

1. Build the single pinned prerequisite with `lake build Mathlib.Geometry.Manifold.VectorBundle.Basic`.
2. Strictly elaborate the producer with `lake env lean -j 1 -DwarningAsError=true`.
3. Strictly elaborate the observer with the same flags. Read the two native axiom reports and both complete types. Verify the actual axiom set for each declaration against `propext`, `Classical.choice` and `Quot.sound`, and check that the printed types expose the two fiberwise zero instances.
4. Build `CriticalEmbedding.NewBatch10.BundleProductProjectionsChecks` and `CriticalEmbedding` in one Lake command. Preserve all four exit codes, source snapshots, raw logs and input-hash comparisons.

This phase contains no Lean result, new claim or change in the published declaration count. Theorem 1 remains open.

## T13 registration

Issue #1 comment `7446221202` registered these two projections after the plan and both public signatures were frozen. The repository revision at registration was `925ca9762631c14ca6eb936233e78ce8e28c92b0`, tree `bb014e0ec81cbd3e706284814cba021de63baa26`. The registration records the comparison of 1,826 published external source and control files, 439 prior comments reviewed through `7446197027`, and both candidate paths absent at freeze. The 10,206-byte plan prefix has Git blob `5b082fdca8ab74fb3bdc14221056f8ee15cabb45`. At registration, no T13 verification command had run; the existing published mathematical inventory comprised 91 declarations. [T13 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7446221202)
