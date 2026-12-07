import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Stress.KernelSurjectivityPersistence

open Manifold GlobalEmbedding.Paper Filter
open scoped Topology BigOperators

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

end CriticalEmbedding.Stress
