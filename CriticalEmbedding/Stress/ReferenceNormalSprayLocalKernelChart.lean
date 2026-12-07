import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Stress.Phase1.FiberInterface

open Set Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff InnerProductSpace

namespace CriticalEmbedding.Stress

universe u v w uY vY wY uι uX uZ uV uW uF

variable {E : Type u} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {EY : Type uY} {HY : Type vY} {Y : Type wY}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] {Z : Type uZ}
  {V : Y → Type uV} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
  {W : Type uW} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type uι} [Fintype ι] {N k : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Cols" n:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin n))
local notation "Raw" i:arg n:arg => (i → Cols n)

set_option maxHeartbeats 1200000 in
/-- In fixed held and normal coordinates over a marked chart, the actual spray
compression is jointly smooth. On the invertible right-block neighborhood of
an onto anchor, its graph parameterizes exactly the original signed kernel. -/
theorem referenceNormalSprayGlobalFamily_exists_smooth_signedKernel_chart
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N)
    (hΩs : ContMDiff (𝓘(ℝ, Raw ι N).prod IY) 𝓘(ℝ, Raw ι N) ∞
      (fun p : (Raw ι N) × Y ↦ referenceNormalSprayGlobalFamily (I := I) f π R χ A p.1 p.2))
    (hΩn : ∀ q y i u, referenceNormalSprayGlobalFamily (I := I) f π R χ A q y i u ∈
      normalSpace (I := I) f (π y))
    (slow : Z → Y) (mark : X → Z) (O : Set X) (hO : IsOpen O)
    (hslow : ContMDiffOn 𝓘(ℝ, X) IY ∞ (slow ∘ mark) O)
    (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin k → ℝ))
    (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ) (angle : Z → ι → Real.Angle)
    (r : ι → Real.Angle → D₄) (hr : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ r i (angle (mark x) i)) O)
    (eW : (x : X) → x ∈ O → W ≃L[ℝ] (held (mark x)).ker)
    (τ : X → ι → W →L[ℝ] ℝ) (hτ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ τ x i) O)
    (hτw : ∀ x (hx : x ∈ O) i w,
      τ x i w = Phase1.restrictedRow slow held row (mark x) i (eW x hx w))
    (eS : (x : X) → x ∈ O → (normalSpace (I := I) f (π (slow (mark x)))) ≃L[ℝ] F)
    (ν : X → EuclideanSpace ℝ (Fin N) →L[ℝ] F) (hν : ContDiffOn ℝ ∞ ν O)
    (hνs : ∀ x (hx : x ∈ O) (v : normalSpace (I := I) f (π (slow (mark x)))),
      ν x (v : EuclideanSpace ℝ (Fin N)) = eS x hx v)
    (p₀ : (Raw ι N) × X) (hp₀ : p₀.2 ∈ O) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let C := fun p : (Raw ι N) × X ↦ ∑ i, (τ p.2 i).smulRight
      (ν p.2 (Ω p.1 (slow (mark p.2)) i (r i (angle (mark p.2) i))))
    let familyAt := fun (q : Raw ι N) y i ↦
      ((Ω q y i).codRestrict (normalSpace (I := I) f (π y)) (hΩn q y i)).toLinearMap
    let B := C p₀
    ∀ hB : Function.Surjective B, ContDiffOn ℝ ∞ C (univ ×ˢ O) ∧
      ∃ (D : Set ((Raw ι N) × X)) (hDO : D ⊆ univ ×ˢ O), IsOpen D ∧ p₀ ∈ D ∧
        (∀ p ∈ D, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C p))).IsInvertible) ∧
        ContDiffOn ℝ ∞ (fun p ↦ supportedRankKernelGraph B hB (C p)) D ∧
        ∀ p (hp : p ∈ D),
          ((supportedKernelParametrization B hB (C p)).range).map
            (eW p.2 (hDO hp).2).toLinearMap =
          Phase1.signedKernel slow held row (familyAt p.1) angle r (mark p.2) := by
  classical
  intro Ω C familyAt B hB
  let U := Raw ι N
  let T : Set (U × X) := univ ×ˢ O
  have hT : IsOpen T := isOpen_univ.prod hO
  have hsnd : MapsTo (Prod.snd : U × X → X) T O := fun _ hp ↦ hp.2
  have hslow' : ContMDiffOn 𝓘(ℝ, U × X) IY ∞ (fun p : U × X ↦ slow (mark p.2)) T :=
    hslow.comp contDiff_snd.contDiffOn.contMDiffOn hsnd
  have harg : ContMDiffOn 𝓘(ℝ, U × X) (𝓘(ℝ, U).prod IY) ∞
      (fun p : U × X ↦ (p.1, slow (mark p.2))) T :=
    contDiff_fst.contDiffOn.contMDiffOn.prodMk hslow'
  have hfield : ContMDiffOn 𝓘(ℝ, U × X) 𝓘(ℝ, U) ∞
      (fun p : U × X ↦ Ω p.1 (slow (mark p.2))) T := hΩs.comp_contMDiffOn harg
  have hC : ContDiffOn ℝ ∞ C T := by
    apply ContDiffOn.sum (s := Finset.univ)
      (f := fun i (p : U × X) ↦ (τ p.2 i).smulRight
        (ν p.2 (Ω p.1 (slow (mark p.2)) i (r i (angle (mark p.2) i)))))
    intro i _
    have hop : ContDiffOn ℝ ∞ (fun p : U × X ↦ Ω p.1 (slow (mark p.2)) i) T :=
      (contMDiffOn_pi_module_iff.1 hfield i).contDiffOn
    have hread : ContDiffOn ℝ ∞ (fun p : U × X ↦ r i (angle (mark p.2) i)) T :=
      (hr i).comp contDiff_snd.contDiffOn hsnd
    have hval := (hν.comp contDiff_snd.contDiffOn hsnd).clm_apply (hop.clm_apply hread)
    have hrow := (hτ i).comp contDiff_snd.contDiffOn hsnd
    exact ((ContinuousLinearMap.smulRightL ℝ W F).contDiff.comp_contDiffOn hrow).clm_apply hval
  refine ⟨hC, ?_⟩
  let L : (W →L[ℝ] F) →L[ℝ] (B.kerᗮ →L[ℝ] B.kerᗮ) :=
    supportedKernelRightBlock.comp (supportedRankKernelChartOperator B hB)
  let D := T ∩ (fun p ↦ L (C p)) ⁻¹' {a | a.IsInvertible}
  have hD : IsOpen D := (L.continuous.comp_continuousOn hC.continuousOn).isOpen_inter_preimage
    hT ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hDO : D ⊆ T := inter_subset_left
  have hbase : p₀ ∈ D :=
    ⟨⟨mem_univ _, hp₀⟩, ⟨ContinuousLinearEquiv.refl ℝ B.kerᗮ,
      (supportedRankKernelChartOperator_right B hB).symm⟩⟩
  have hblock (p : U × X) (hp : p ∈ D) : (L (C p)).IsInvertible := hp.2
  refine ⟨D, hDO, hD, hbase, hblock, ?_, ?_⟩
  · intro p hp
    obtain ⟨e, he⟩ := hblock p hp
    exact ((supportedKernelGraph_contDiffAt_of_rightBlock B hB (C p) e he.symm).comp p
      (hC.contDiffAt (hT.mem_nhds (hDO hp)))).contDiffWithinAt
  · intro p hp
    let x := p.2
    have hx : x ∈ O := (hDO hp).2
    have hmodel (w : W) :
        C p w = eS x hx (Phase1.compression slow held row (familyAt p.1) angle r
          (mark x) (eW x hx w)) := by
      change (∑ i, (τ x i).smulRight
        (ν x (Ω p.1 (slow (mark x)) i (r i (angle (mark x) i))))) w = _
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, Phase1.compression_apply,
        map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hτw x hx i w, Phase1.restrictedRow_apply]
      exact congrArg (fun v : F ↦ row (mark x) i (eW x hx w : (held (mark x)).ker) • v)
        (hνs x hx (familyAt p.1 (slow (mark x)) i (r i (angle (mark x) i))))
    have hker (w : W) : w ∈ (C p).ker ↔
        eW x hx w ∈ Phase1.signedKernel slow held row (familyAt p.1) angle r (mark x) := by
      change C p w = 0 ↔
        Phase1.compression slow held row (familyAt p.1) angle r (mark x) (eW x hx w) = 0
      rw [hmodel]
      constructor
      · intro h
        exact (eS x hx).injective (h.trans (map_zero (eS x hx)).symm)
      · intro h
        rw [h, map_zero]
    obtain ⟨e, he⟩ := hblock p hp
    rw [supportedKernelParametrization_range B hB (C p) e he.symm]
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hker w).1 hw
    · intro hv
      let w := (eW x hx).symm v
      have hw : eW x hx w = v := (eW x hx).apply_symm_apply v
      exact ⟨w, (hker w).2 (hw.symm ▸ hv), hw⟩

end CriticalEmbedding.Stress
