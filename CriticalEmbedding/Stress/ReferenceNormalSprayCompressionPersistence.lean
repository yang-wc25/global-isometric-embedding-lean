import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Stress.KernelSurjectivityPersistence
import CriticalEmbedding.Stress.ReferenceNormalSprayRankNeighborhood
import CriticalEmbedding.Stress.ReferenceNormalSprayCurrentKernelGraph

open Manifold GlobalEmbedding.Paper Filter
open scoped Topology BigOperators ContDiff

namespace CriticalEmbedding.Stress

variable {E H M Y Z ι V J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Z]
  [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J] {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Amb" => EuclideanSpace ℝ (Fin N)
local notation "Raw" => (ι → D₄ →L[ℝ] Amb)

/-- Surjectivity of the initial compression on the actual held kernels persists
on one ball of spray parameters over the complete compact mark space. The rows
are restricted to those kernels and the values lie in the moving normal spaces. -/
theorem referenceNormalSprayGlobalFamily_exists_ball_surjective_heldCompression
    (f : M → Amb) (π : Y → M) (R χ : ι → Y → ℝ) (A : ι → Y → D₄ →L[ℝ] Amb)
    (slow : Z → Y) (r : Z → ι → Fin 2 → D₄) (held : Z → V →L[ℝ] J)
    (row : Z → ι → V →L[ℝ] ℝ)
    (hslow : Continuous slow) (hrc : ∀ i, Continuous (fun z ↦ r z i 0))
    (hh : Continuous held) (honto : ∀ z, Function.Surjective (held z))
    (hrow : ∀ i, Continuous (fun z ↦ row z i)) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := fun z ↦ normalSpace (I := I) f (π (slow z))
    Continuous (fun p : Raw × Y ↦ Ω p.1 p.2) →
    Continuous (fun z ↦ (S z).starProjection) →
    ∀ hΩ : ∀ q y i u, Ω q y i u ∈ normalSpace (I := I) f (π y),
      let C := fun (q : Raw) (z : Z) ↦ ∑ i : ι,
        ((row z i).comp (held z).ker.subtypeL).smulRight
          (⟨Ω q (slow z) i (r z i 0), hΩ q (slow z) i (r z i 0)⟩ : S z)
      (∀ z, Function.Surjective (C 0 z)) →
      ∃ ε > 0, ∀ q ∈ Metric.ball (0 : Raw) ε, ∀ z, Function.Surjective (C q z) := by
  classical
  intro Ω S hΩc hP hΩ C hC₀
  let P := fun (z : Z) ↦ (S z).starProjection
  let L := fun p : Raw × Z ↦ ∑ i : ι, (row p.2 i).smulRight (Ω p.1 (slow p.2) i (r p.2 i 0))
  have hval (q : Raw) (z : Z) (w : (held z).ker) :
      ((C q z w : S z) : Amb) = L (q, z) (w : V) := by
    change (S z).subtypeL (C q z w) = _
    simp only [C, L, sum_apply, ContinuousLinearMap.smulRight_apply,
      map_sum, map_smul, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have hL : Continuous L := by
    apply continuous_finsetSum
    intro i _
    have harg : Continuous (fun p : Raw × Z ↦ (p.1, slow p.2)) :=
      continuous_fst.prodMk (hslow.comp continuous_snd)
    have hop : Continuous (fun p : Raw × Z ↦ Ω p.1 (slow p.2) i) :=
      (continuous_apply i).comp (hΩc.comp harg)
    have hv := hop.clm_apply ((hrc i).comp continuous_snd)
    exact ((ContinuousLinearMap.smulRightL ℝ V Amb).continuous.comp
      ((hrow i).comp continuous_snd)).clm_apply hv
  let B := fun p : Raw × Z ↦ (held p.2).comp (ContinuousLinearMap.fst ℝ V Amb)
  let T := fun p : Raw × Z ↦ (L p).coprod (ContinuousLinearMap.id ℝ Amb - P p.2)
  have hB : Continuous B := by
    apply continuous_clm_apply.2
    intro w
    exact (hh.comp continuous_snd).clm_apply (show Continuous (fun _ : Raw × Z ↦ w.1) from continuous_const)
  have hT : Continuous T := by
    apply continuous_clm_apply.2
    intro w
    change Continuous (fun p : Raw × Z ↦ L p w.1 + (w.2 - P p.2 w.2))
    exact (hL.clm_apply continuous_const).add (continuous_const.sub
      ((hP.comp continuous_snd).clm_apply (show Continuous (fun _ : Raw × Z ↦ w.2) from continuous_const)))
  have hinit (z : Z) : Function.Surjective (B (0, z)) ∧
      Function.Surjective ((T (0, z)).toLinearMap.domRestrict (B (0, z)).ker) := by
    constructor
    · intro j
      obtain ⟨v, hv⟩ := honto z j
      exact ⟨(v, 0), hv⟩
    · intro v
      let s : S z := ⟨P z v, (S z).starProjection_apply_mem v⟩
      obtain ⟨w, hw⟩ := hC₀ z s
      refine ⟨⟨((w : V), v), w.property⟩, ?_⟩
      change L (0, z) (w : V) + (v - P z v) = v
      have he : L (0, z) (w : V) = P z v := (hval 0 z w).symm.trans (congrArg Subtype.val hw)
      rw [he]
      abel
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_surjective_on_held_kernel B T (0 : Raw)
      (fun _ ↦ hB.continuousAt) (fun _ ↦ hT.continuousAt) hinit)
  refine ⟨ε, hε, ?_⟩
  intro q hq z s
  obtain ⟨w, hw⟩ := (he q hq z).2 (s : Amb)
  let v : (held z).ker := ⟨w.val.1, w.property⟩
  refine ⟨v, Subtype.ext ?_⟩
  change L (q, z) (v : V) + (w.val.2 - P z w.val.2) = (s : Amb) at hw
  have hnormal : P z (L (q, z) (v : V)) = L (q, z) (v : V) := by
    rw [← hval q z v]
    exact (S z).starProjection_eq_self_iff.mpr (C q z v).property
  have hPP : P z (P z w.val.2) = P z w.val.2 :=
    (S z).starProjection_eq_self_iff.mpr ((S z).starProjection_apply_mem _)
  have hs : P z (s : Amb) = s := (S z).starProjection_eq_self_iff.mpr s.property
  rw [hval q z v]
  simpa only [map_add, map_sub, hnormal, hPP, sub_self, add_zero, hs] using congrArg (P z) hw

variable {EY HY W : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY Y]
  [IsManifold IY 1 Y] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- One ball of the actual family preserves the prescribed energies, ranks
and held-kernel surjections, and realizes both the double readings and the
current kernel graph with second readings submersively at every mark. -/
theorem referenceNormalSprayGlobalFamily_exists_admissible_kernelGraph_ball
    (f : M → Amb) (π : Y → M) (R χ : ι → Y → ℝ) (A : ι → Y → D₄ →L[ℝ] Amb)
    (hf : ContMDiff I 𝓘(ℝ, Amb) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, Amb) f x))
    (hπ : ContMDiff IY I ∞ π)
    (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i))
    (hAs : ∀ i, ContMDiff IY 𝓘(ℝ, D₄ →L[ℝ] Amb) ∞ (A i))
    (hn : ∀ y i u, A i y u ∈ normalSpace (I := I) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2)
    (slow : Z → Y) (r : Z → ι → Fin 2 → D₄)
    (hslow : Continuous slow) (hrc : ∀ i j, Continuous (fun z ↦ r z i j))
    (hlin : ∀ z i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z i, χ i (slow z) = 1)
    (hrank : ∀ z i, 3 ≤ Module.finrank ℝ
      (((A i (slow z)).codRestrict (normalSpace (I := I) f (π (slow z)))
        (hn (slow z) i)).toLinearMap.range))
    (held : Z → W →L[ℝ] J) (row : Z → ι → W →L[ℝ] ℝ)
    (hh : Continuous held) (hheld : ∀ z, Function.Surjective (held z))
    (hrow : ∀ i, Continuous (fun z ↦ row z i))
    (hdetect : ∀ z (w : (held z).ker), (∀ i, row z i (w : W) = 0) → w = 0) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := fun y ↦ normalSpace (I := I) f (π y)
    let rowK := fun z i ↦ (row z i).comp (held z).ker.subtypeL
    let Cseed := fun z ↦ ∑ i : ι, (rowK z i).smulRight
      (((A i (slow z)).codRestrict (S (slow z)) (hn (slow z) i)) (r z i 0))
    (∀ z, Function.Surjective (Cseed z)) →
    ∃ hΩ : ∀ q y i u, Ω q y i u ∈ S y,
      let B := fun q y i ↦ ((Ω q y i).codRestrict (S y) (hΩ q y i)).toLinearMap
      let G := fun (z : Z) (b : Raw) i j ↦ B b (slow z) i (r z i j)
      let C := fun (z : Z) (b : Raw) ↦ ∑ i : ι, (rowK z i).smulRight (G z b i 0)
      ContMDiff (𝓘(ℝ, Raw).prod IY) 𝓘(ℝ, Raw) ∞ (fun p : Raw × Y ↦ Ω p.1 p.2) ∧
        (∀ y i, Ω 0 y i = A i y) ∧
        (∀ q y i, Phase1.energySq (B q) y i = R i y ^ 2) ∧
        ∃ ε > 0, ∀ q ∈ Metric.ball (0 : Raw) ε,
          (∀ y ∈ Set.range slow, ∀ i, Phase1.rankAtLeastThree (B q) y i) ∧
          ∀ z, (HasFDerivAt (G z) (fderiv ℝ (G z) q) q ∧ Function.Surjective (fderiv ℝ (G z) q)) ∧
            ∃ hC : Function.Surjective (C z q),
              let F := fun b ↦ (supportedRankKernelGraph (C z q) hC (C z b), fun i ↦ G z b i 1)
              HasFDerivAt F (fderiv ℝ F q) q ∧ Function.Surjective (fderiv ℝ F q) := by
  classical
  intro Ω S rowK Cseed hseed
  obtain ⟨hΩ, hs, hz, he, δ, hδ, hgood⟩ := referenceNormalSprayGlobalFamily_exists_admissible_ball
    (I := I) (IY := IY) f π R χ A hf hinj hπ hR hRs hχs hAs hn henergy
    slow r hslow hrc hlin hplateau hrank
  refine ⟨hΩ, ?_⟩
  intro B G C
  have hC₀ (z : Z) : Function.Surjective (C z 0) := by
    have hval (i : ι) : G z 0 i 0 =
        ((A i (slow z)).codRestrict (S (slow z)) (hn (slow z) i)) (r z i 0) := by
      apply Subtype.ext
      exact DFunLike.congr_fun (hz (slow z) i) (r z i 0)
    have heq : C z 0 = Cseed z := Finset.sum_congr rfl fun i _ ↦
      congrArg (fun v : S (slow z) ↦ (rowK z i).smulRight v) (hval i)
    exact heq.symm ▸ hseed z
  have hP : Continuous (fun z ↦ (S (slow z)).starProjection) :=
    (smooth_immersion_normal_projection (I := I) f hf hinj).continuous.comp (hπ.continuous.comp hslow)
  obtain ⟨η, hη, honto⟩ := referenceNormalSprayGlobalFamily_exists_ball_surjective_heldCompression
    (I := I) f π R χ A slow r held row hslow (fun i ↦ hrc i 0) hh hheld hrow
    hs.continuous hP hΩ hC₀
  refine ⟨hs, hz, he, min δ η, lt_min hδ hη, ?_⟩
  intro q hq
  obtain ⟨hr, hG⟩ := hgood q (Metric.ball_subset_ball (min_le_left δ η) hq)
  refine ⟨hr, fun z ↦ ?_⟩
  have hC : Function.Surjective (C z q) := honto q (Metric.ball_subset_ball (min_le_right δ η) hq) z
  refine ⟨hG z, hC, ?_⟩
  exact referenceNormalSprayGlobalFamily_hasSurjectiveFDerivAt_currentKernelGraph_readings
    (I := I) f π R χ A (slow z) (r z) (rowK z) (hdetect z) q
    (fun b i j ↦ hΩ b (slow z) i (r z i j)) (hG z) hC

end CriticalEmbedding.Stress
