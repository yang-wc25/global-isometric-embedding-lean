# T16. Make the original normal-bundle inclusion available to callers

The actual inclusion of the orthogonal normal bundle of a smooth immersion into its trivial ambient bundle already has a proof in T8. Reference L14 needs its total-space map for the tangent–normal splitting. Reference L19 can take its ambient component and apply T15 to the same normal section at its zero. Exporting the existing proof gives both callers the original normal atlas without repeating its transport from the kernel atlas. At the T15 release, B10 has 95 published declarations. The proposed visibility change would make 96 names publicly accessible. It introduces zero new named mathematical proofs. [T8 proof](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/76c54a399448c57ae01f35382b5da9eb8a97722d/CriticalEmbedding/NewBatch10/StabilizedNormalColumns.lean#L91-L112) · [L19 application](ZeroDerivativeReuse.md) · [T15 release tree](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/746db21536118418e2227da96600942a32145377)

## Exact change and public type

The only planned edit to `StabilizedNormalColumns.lean` deletes the eight ASCII bytes `private ` before `theorem contMDiff_normalTotalInclusion` at line 91, byte offset 3905 (zero-based). Its published 7,674 bytes have Git blob `0bff94717e0bf1612ea565fffd7ca52c27c8edd6`. The prospective 7,666 bytes have Git blob `0585d29849669be4cf58865c6a40fbc9e8deae05` and SHA-256 `f303f456da824cd2da63dc2099c7d4c0bd49f216ba1deffe6b43fb81c4dc66c8`. The proof, imports, section variables, existing six source queries and every byte outside the prefix deletion are preserved. The producer's proof will continue to use `Phase1.immersionNormalPrebundle_induction` and `Phase1.bundleKernelTotalInclusion_contMDiff`. There is no extra query in that source.

The fully qualified name is `CriticalEmbedding.NewBatch10.contMDiff_normalTotalInclusion`. Here is the unchanged header with both local notations expanded, in the source's namespace and opens.

~~~lean
open Bundle Manifold GlobalEmbedding.Paper
open scoped ContDiff

theorem contMDiff_normalTotalInclusion
    {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (i : M → E m)
    (hi : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) i x)) :
    let p := Phase1.immersionNormalPrebundle (I := 𝓘(ℝ, E n)) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff
      ((𝓘(ℝ, E n)).prod 𝓘(ℝ, Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n))))
      ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E m)) ∞
      (fun z : TotalSpace (Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n)))
          (fun x ↦ normalSpace (I := 𝓘(ℝ, E n)) i x) ↦
        TotalSpace.mk' (E m) (E := Bundle.Trivial M (E m)) z.proj (z.2 : E m))
~~~

The three caller instances are topology, charted space and smooth manifold for the stated source model. The three `letI` bindings install the topology and bundle structures of the original immersion's prebundle. `CriticalEmbedding.E`, `Phase1.KernelAtlasModel` and the prebundle are public. The original proof uses the public `Phase1.normalCotangentModelInner` as a local instance and privately named cotangent norm and space instances inside its module. No such instance appears as an additional hypothesis or a caller declaration. [Kernel model](../Foundations/Phase1/KernelAtlas.lean#L41-L45) · [Literal normal atlas](../Foundations/Phase1/NormalBundle.lean#L137-L181)

## One anonymous consumer on the same immersion

The only new Lean file would be `NormalInclusionExportChecks.lean`. Its four ordinary imports, in order, are `CriticalEmbedding.NewBatch10.PublishedAll`, `CriticalEmbedding.NewBatch10.BundleProductProjections`, `CriticalEmbedding.NewBatch10.SectionZeroDerivative` and `CriticalEmbedding.NewBatch10.SectionZeroNaturality`. It sets `pp.deepTerms true`, issues one fully qualified `#check @` and one native `#print axioms` for every manifest name, and has one anonymous example. The example's public inputs and conclusion are fixed below. In particular, the caller supplies the section derivative hypothesis, the zero and an atlas chart containing it. The total evaluation's differentiability is obtained inside the proof.

~~~lean
open Bundle Manifold GlobalEmbedding.Paper CriticalEmbedding
open scoped ContDiff

example {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (i : M → E m)
    (hi : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ i)
    (hinj : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) i y))
    (s : (y : M) → ↥(normalSpace (I := 𝓘(ℝ, E n)) i y))
    (x : M) (h0 : s x = 0) :
    let I := 𝓘(ℝ, E n)
    let K := Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n))
    let ν := fun y : M ↦ ↥(normalSpace (I := I) i y)
    let p := Phase1.immersionNormalPrebundle (I := I) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
      [MemTrivializationAtlas e], x ∈ e.baseSet →
      MDifferentiableAt I (I.prod 𝓘(ℝ, K))
        (fun y ↦ TotalSpace.mk' K (E := ν) y (s y)) x →
      mvfderiv I (fun y ↦ (s y : E m)) x =
        (normalSpace (I := I) i x).subtypeL.comp ((e.symmL ℝ x).comp
          (mvfderiv I (fun y ↦ (e (TotalSpace.mk' K (E := ν) y (s y))).2) x))
~~~

Inside that one example, use `Phase1.immersionNormalPrebundle_isContMDiff (I := I) i hi hinj` and `p.contMDiffVectorBundle (n := ∞) I` for the original atlas. Mathlib's smooth-to-C¹ instance supplies T15's C¹ bundle hypothesis. Let `z₀ : TotalSpace K ν := TotalSpace.mk' K x (0 : ν x)` and apply the exported theorem to `i hi hinj`, obtaining `ht`. The second component of `Bundle.contMDiffAt_totalSpace.mp (ht z₀)` in the trivial target, followed by `.mdifferentiableAt (by simp)`, gives the precise T15 hypothesis for `fun z : TotalSpace K ν ↦ (z.2 : E m)`. Apply `NewBatch10.mvfderiv_bundleMap_apply_at_section_zero` with `I`, `F := K`, `E := ν`, `Z := E m`, the same `e,s,x` and `J y := (normalSpace (I := I) i y).subtypeL`. The observer introduces no named declarations, instances or aliases. [T8's trivial-target readback](StabilizedNormalColumns.lean#L141-L144) · [Smooth-to-C¹ instance](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L312-L321) · [T15](SectionZeroNaturality.lean#L27-L39)

## Declaration inventory and inputs

The machine-readable manifest lists all 96 distinct fully qualified names, source lines, historical groups, kinds, source blobs and publication origins. Indices 1–91 reproduce the exact order of the historical I1 manifest. Indices 92–96 are `contMDiff_fiberwiseProd_fst`, `contMDiff_fiberwiseProd_snd`, `sectionVerticalDerivativeAtZero_eq`, `mvfderiv_bundleMap_apply_at_section_zero` and `contMDiff_normalTotalInclusion`. The 96 names comprise 79 theorems (including four existing named check theorems) and 17 definitions. Only index 96 changes visibility. Historical T8 remains an eight-declaration verification at its original blob. Historical I1 remains a 91-name integration at its original blobs. Their manifests, runners, receipts and source snapshots retain their original meanings. [New manifest](normal-inclusion-export-manifest.json) · [I1 manifest](published-integration-manifest.json)

Phase one used the full T15 tree `16485d306b69a88d4a29a50b9c6502452d01864c` at commit `746db21536118418e2227da96600942a32145377`. Source imports were followed recursively from **all four gates**, using only the proposed four imports for the absent observer. The producer still has its private declaration and the observer path is absent in that immutable tree and in the checkout at plan freeze. The union has 70 project modules, of which 69 exist and one is the virtual observer. The five root controls are `CriticalEmbedding.lean`, `CriticalEmbedding/Foundations/Target.lean`, `lakefile.lean`, `lake-manifest.json` and `lean-toolchain`. The first two are already counted as source modules. Thus verification has **73 distinct source/control paths**, comprising 71 unchanged published paths, one eight-byte edit and one new observer. Each of the 72 existing paths plus the I1 manifest and receipt and the eleven historical mathematical receipts matched the immutable Git tree (85 distinct matches). The 84 immediate external entry modules are pinned by Lean 4.35.0, Mathlib `56a00585` and GlobalEmbedding `3f5c2a6b`. They comprise I1's 83 plus `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`. [Pinned inputs](../../lake-manifest.json)

## Planned verification

| Gate | Command scope | Project modules in its own closure |
| --- | --- | ---: |
| 1 | `lake build` the five existing targets `StabilizedNormalChecks`, `PublishedChecks`, `BundleProductProjectionsChecks`, `SectionZeroDerivativeChecks` and `SectionZeroNaturalityChecks`, each under `CriticalEmbedding.NewBatch10`. This builds the existing dependent modules against the edited Columns source. | 68 |
| 2 | Strict Lean elaboration of `CriticalEmbedding/NewBatch10/StabilizedNormalColumns.lean`. Its six existing native print commands retain their original scope. | 16 |
| 3 | Strict Lean elaboration of `CriticalEmbedding/NewBatch10/NormalInclusionExportChecks.lean`. Observe exactly 96 full types, 96 native axiom lists and the one anonymous same-immersion specialization. | 64 |
| 4 | `lake build CriticalEmbedding.NewBatch10.NormalInclusionExportChecks CriticalEmbedding`. | 65 |

The root runner uses the shared compiler lock and `lake env lean -j 1 -DwarningAsError=true` for the strict gates. It should freeze the new observer bytes before running, compare all source/control hashes before and after, enforce the exact promotion, and preserve each attempt's source snapshots, timestamps, outputs and exit statuses. The acceptance set for each native query is `propext`, `Classical.choice`, `Quot.sound`. A completed Lake gate can reuse up-to-date dependencies. The 96 native observations come from the strict new observer itself. This is a new verification scope with a new manifest. Earlier records remain attached to their own immutable source blobs.

## Ownership and phase-one status

The B05 Hom/angle packet at `4d3379b3` was reviewed across all 14 changed Lean files. Its `contMDiff_bundleHom_iff_totalSpace` turns a globally smooth given Hom section into a smooth total action and conversely under a finite-dimensional source-model hypothesis. Taking that family to be the normal inclusion still requires one side of the equivalence. Its material kernel comparison concerns a map into a pullback kernel. The T8 helper supplies the literal original normal inclusion from `i, hi, hinj`. B05 owns its comparison and the much broader Reference L14 and L19 constructions remain with Reference. [B05 Hom equivalence](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4d3379b332b2ab00283979b8aa3277386fff0542/CriticalEmbedding/NewBatch05/HomEvaluation.lean#L33-L56) · [Original L14 and L19 boundaries](../Reference/LEAF_OBLIGATIONS.md#L47-L52)

At phase one, the change exists only as this plan and the manifest. The root will refresh the source and Issue inventory before registration. No T16 Lean elaboration or joint verification has run. The unrestricted Theorem 1 remains open.

## Registration checkpoint

Issue comment 7447543429 at 2026-12-05T23:23:59Z registered this exact 11,621-byte plan and manifest before the visibility edit or observer creation. The registration inventory used main 789b3743256e1ef3e0a6d149e00bbe61b5d912f5 and tree 76c16dfd79a331278d02c6d43cc486ee762bf968, 486 fully read Issue comments, 2,026 exact published external source/control files, and the 85 unchanged historical inputs. The comment was read back in full. The frozen plan above and manifest are unchanged; this checkpoint does not report a T16 build. Reference L14/L15/L19/L21 and the unrestricted Theorem 1 remain open.
