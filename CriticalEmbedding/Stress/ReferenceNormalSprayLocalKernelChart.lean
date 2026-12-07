import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Stress.ReferenceNormalSprayCurrentKernelGraph
import CriticalEmbedding.Stress.Phase1.FiberInterface
import CriticalEmbedding.Stress.ReferenceNormalSprayNormalCoordinates
import CriticalEmbedding.Stress.ReferenceNormalSprayHeldCoordinates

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


set_option maxHeartbeats 1600000 in
/-- On one open chart of the physical spray, the fixed-anchor kernel graph and
all second readings are jointly smooth. Their parameter derivative is onto on
this same chart, and the graph recovers the original signed kernel. -/
theorem referenceNormalSprayGlobalFamily_exists_submersive_signedKernel_chart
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
    (p₀ : (Raw ι N) × X) (hp₀ : p₀.2 ∈ O)
    (P : Set (Raw ι N)) (hP : IsOpen P) (hpP : p₀.1 ∈ P)
    (r₁ : ι → Real.Angle → D₄)
    (hr₁ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ r₁ i (angle (mark x) i)) O)
    (hdetect : ∀ x ∈ O, ∀ w : (held (mark x)).ker,
      (∀ i, Phase1.restrictedRow slow held row (mark x) i w = 0) → w = 0) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let C := fun p : (Raw ι N) × X ↦ ∑ i, (τ p.2 i).smulRight
      (ν p.2 (Ω p.1 (slow (mark p.2)) i (r i (angle (mark p.2) i))))
    let familyAt := fun (q : Raw ι N) y i ↦
      ((Ω q y i).codRestrict (normalSpace (I := I) f (π y)) (hΩn q y i)).toLinearMap
    let B := C p₀
    let d := fun x i ↦ ![r i (angle (mark x) i), r₁ i (angle (mark x) i)]
    let G := fun (x : X) (q : Raw ι N) (i : ι) (j : Fin 2) ↦
      (⟨Ω q (slow (mark x)) i (d x i j), hΩn q (slow (mark x)) i (d x i j)⟩ :
        normalSpace (I := I) f (π (slow (mark x))))
    ∀ hB : Function.Surjective B,
      (∀ q ∈ P, ∀ x ∈ O, HasFDerivAt (G x) (fderiv ℝ (G x) q) q ∧
        Function.Surjective (fderiv ℝ (G x) q)) →
      let Ψ := fun p : (Raw ι N) × X ↦ (supportedRankKernelGraph B hB (C p),
        fun i ↦ ν p.2 (Ω p.1 (slow (mark p.2)) i (r₁ i (angle (mark p.2) i))))
      ContDiffOn ℝ ∞ C (univ ×ˢ O) ∧
        ∃ (D : Set ((Raw ι N) × X)) (hDO : D ⊆ P ×ˢ O), IsOpen D ∧ p₀ ∈ D ∧
          (∀ p ∈ D, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C p))).IsInvertible) ∧
          ContDiffOn ℝ ∞ Ψ D ∧
          (∀ p ∈ D, let Fp := fun b : Raw ι N ↦ Ψ (b, p.2)
            HasFDerivAt Fp (fderiv ℝ Fp p.1) p.1 ∧ Function.Surjective (fderiv ℝ Fp p.1)) ∧
          ∀ p (hp : p ∈ D), ((supportedKernelParametrization B hB (C p)).range).map
              (eW p.2 (hDO hp).2).toLinearMap =
            Phase1.signedKernel slow held row (familyAt p.1) angle r (mark p.2) := by
  classical
  intro Ω C familyAt B d G hB hG Ψ
  obtain ⟨hC, D₀, hD₀O, hD₀, hbase, hblock, hgraph, hkernel⟩ :=
    referenceNormalSprayGlobalFamily_exists_smooth_signedKernel_chart
      (I := I) (IY := IY) f π R χ A hΩs hΩn slow mark O hO hslow held row angle r hr
      eW τ hτ hτw eS ν hν hνs p₀ hp₀ hB
  let U := Raw ι N
  let T : Set (U × X) := univ ×ˢ O
  let D := D₀ ∩ (P ×ˢ O)
  have hDO : D ⊆ P ×ˢ O := inter_subset_right
  have hT : D ⊆ T := fun _ hp ↦ hD₀O hp.1
  refine ⟨hC, D, hDO, hD₀.inter (hP.prod hO), ⟨hbase, hpP, hp₀⟩,
    fun p hp ↦ hblock p hp.1, ?_, ?_, fun p hp ↦ hkernel p hp.1⟩
  · have hsnd : MapsTo (Prod.snd : U × X → X) T O := fun _ hp ↦ hp.2
    have hy : ContMDiffOn 𝓘(ℝ, U × X) IY ∞ (fun p : U × X ↦ slow (mark p.2)) T :=
      hslow.comp contDiff_snd.contDiffOn.contMDiffOn hsnd
    have harg : ContMDiffOn 𝓘(ℝ, U × X) (𝓘(ℝ, U).prod IY) ∞
        (fun p : U × X ↦ (p.1, slow (mark p.2))) T :=
      contDiff_fst.contDiffOn.contMDiffOn.prodMk hy
    have hfield : ContMDiffOn 𝓘(ℝ, U × X) 𝓘(ℝ, U) ∞
        (fun p : U × X ↦ Ω p.1 (slow (mark p.2))) T := hΩs.comp_contMDiffOn harg
    have hsecond : ContDiffOn ℝ ∞
        (fun p : U × X ↦ fun i ↦ ν p.2
          (Ω p.1 (slow (mark p.2)) i (r₁ i (angle (mark p.2) i)))) T := by
      apply contDiffOn_pi.2
      intro i
      have hop := (contMDiffOn_pi_module_iff.1 hfield i).contDiffOn
      exact (hν.comp contDiff_snd.contDiffOn hsnd).clm_apply
        (hop.clm_apply ((hr₁ i).comp contDiff_snd.contDiffOn hsnd))
    exact (hgraph.mono (show D ⊆ D₀ from inter_subset_left)).prodMk (hsecond.mono hT)
  · intro p hp Fp
    let x := p.2
    let y := slow (mark x)
    have hx : x ∈ O := (hDO hp).2
    have hrows (w : W) (hw : ∀ i, τ x i w = 0) : w = 0 := by
      apply (eW x hx).injective
      rw [map_zero]
      exact hdetect x hx (eW x hx w) (fun i ↦ (hτw x hx i w).symm.trans (hw i))
    let Gn := fun (b : U) (i : ι) (j : Fin 2) ↦ eS x hx (G x b i j)
    let Cn := fun b : U ↦ ∑ i, (τ x i).smulRight (Gn b i 0)
    have hread (b : U) (i : ι) (j : Fin 2) :
        ν x (Ω b y i (d x i j)) = Gn b i j := hνs x hx (G x b i j)
    have hcompression (b : U) : C (b, x) = Cn b := by
      change (∑ i, (τ x i).smulRight (ν x (Ω b y i (r i (angle (mark x) i))))) =
        ∑ i, (τ x i).smulRight (Gn b i 0)
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun v : F ↦ (τ x i).smulRight v) (hread b i 0)
    have heq : Fp = fun b : U ↦ (supportedRankKernelGraph B hB (Cn b),
        fun i ↦ Gn b i 1) := by
      funext b
      apply Prod.ext
      · exact congrArg (supportedRankKernelGraph B hB) (hcompression b)
      · funext i
        exact hread b i 1
    obtain ⟨e, he⟩ := hblock p hp.1
    have hright : supportedKernelRightBlock (supportedRankKernelChartOperator B hB (Cn p.1)) =
        (e : B.kerᗮ →L[ℝ] B.kerᗮ) := by
      rw [← hcompression p.1]
      exact he.symm
    rw [heq]
    exact referenceNormalSprayGlobalFamily_hasSurjectiveFDerivAt_fixedKernelGraph_readings_inCoordinates
      (I := I) f π R χ A y (d x) (τ x) hrows p.1
      (fun b i j ↦ hΩn b y i (d x i j)) (eS x hx) (hG p.1 (hDO hp).1 x hx) B hB e hright

set_option maxHeartbeats 1600000 in
/-- The material row coordinates and the fixed center normal projection give a
submersive chart of the actual signed kernel near a physical onto anchor. -/
theorem referenceNormalSprayGlobalFamily_exists_geometric_submersive_signedKernel_chart
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N)
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ m, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f m))
    (hΩs : ContMDiff (𝓘(ℝ, Raw ι N).prod IY) 𝓘(ℝ, Raw ι N) ∞
      (fun p : Raw ι N × Y ↦ referenceNormalSprayGlobalFamily (I := I) f π R χ A p.1 p.2))
    (hΩn : ∀ q y i u, referenceNormalSprayGlobalFamily (I := I) f π R χ A q y i u ∈
      normalSpace (I := I) f (π y))
    (slow : Z → Y) (mark : X → Z) (O : Set X) (hO : IsOpen O)
    (hslow : ContMDiffOn 𝓘(ℝ, X) IY ∞ (slow ∘ mark) O)
    (ha : ContMDiffOn 𝓘(ℝ, X) I ∞ (fun x ↦ π (slow (mark x))) O)
    (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin k → ℝ))
    (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ)
    (s : ∀ x, x ∈ O → V (slow (mark x)) ≃L[ℝ] W)
    (Bm : X → W →L[ℝ] EuclideanSpace ℝ (Fin k)) (ρ : X → ι → W →L[ℝ] ℝ)
    (hBm : ContDiffOn ℝ ∞ Bm O) (hρ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ ρ x i) O)
    (hBh : ∀ x (hx : x ∈ O) v, Bm x (s x hx v) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm (held (mark x) v))
    (hρh : ∀ x (hx : x ∈ O) i v, ρ x i (s x hx v) = row (mark x) i v)
    (angle : Z → ι → Real.Angle) (r r₁ : ι → Real.Angle → D₄)
    (hr : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ r i (angle (mark x) i)) O)
    (hr₁ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ r₁ i (angle (mark x) i)) O)
    (hdetect : ∀ x ∈ O, ∀ w : (held (mark x)).ker,
      (∀ i, Phase1.restrictedRow slow held row (mark x) i w = 0) → w = 0)
    (p₀ : Raw ι N × X) (hp₀ : p₀.2 ∈ O) (hheld : Function.Surjective (held (mark p₀.2)))
    (P : Set (Raw ι N)) (hP : IsOpen P) (hpP : p₀.1 ∈ P) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let familyAt := fun (q : Raw ι N) y i ↦
      ((Ω q y i).codRestrict (normalSpace (I := I) f (π y)) (hΩn q y i)).toLinearMap
    let S := fun x ↦ normalSpace (I := I) f (π (slow (mark x)))
    let ν := (S p₀.2).orthogonalProjectionOnto
    let d := fun x i ↦ ![r i (angle (mark x) i), r₁ i (angle (mark x) i)]
    let G := fun (x : X) (q : Raw ι N) (i : ι) (j : Fin 2) ↦
      (⟨Ω q (slow (mark x)) i (d x i j), hΩn q (slow (mark x)) i (d x i j)⟩ : S x)
    Function.Surjective (Phase1.compression slow held row (familyAt p₀.1) angle r (mark p₀.2)) →
    (∀ q ∈ P, ∀ x ∈ O, HasFDerivAt (G x) (fderiv ℝ (G x) q) q ∧
      Function.Surjective (fderiv ℝ (G x) q)) →
    ∃ U : Set X, IsOpen U ∧ p₀.2 ∈ U ∧ ∃ hU : U ⊆ O,
      ∃ (J : X → (Bm p₀.2).ker →L[ℝ] W)
        (eW : ∀ x, x ∈ U → (Bm p₀.2).ker ≃L[ℝ] (held (mark x)).ker)
        (eS : ∀ x, x ∈ U → S x ≃L[ℝ] S p₀.2),
        ContDiffOn ℝ ∞ J U ∧
        (∀ x (hx : x ∈ U) w, s x (hU hx) (eW x hx w : V (slow (mark x))) = J x w) ∧
        (∀ x (hx : x ∈ U) (v : S x), ν (v : EuclideanSpace ℝ (Fin N)) = eS x hx v) ∧
        let τ := fun x i ↦ (ρ x i).comp (J x)
        let C := fun p : Raw ι N × X ↦ ∑ i, (τ p.2 i).smulRight
          (ν (Ω p.1 (slow (mark p.2)) i (r i (angle (mark p.2) i))))
        let B := C p₀
        ∃ hB : Function.Surjective B,
          let Ψ := fun p : Raw ι N × X ↦ (supportedRankKernelGraph B hB (C p),
            fun i ↦ ν (Ω p.1 (slow (mark p.2)) i (r₁ i (angle (mark p.2) i))))
          ContDiffOn ℝ ∞ C (univ ×ˢ U) ∧
            ∃ (D : Set (Raw ι N × X)) (hDU : D ⊆ P ×ˢ U), IsOpen D ∧ p₀ ∈ D ∧
              (∀ p ∈ D, (supportedKernelRightBlock
                (supportedRankKernelChartOperator B hB (C p))).IsInvertible) ∧
              ContDiffOn ℝ ∞ Ψ D ∧
              (∀ p ∈ D, let Fp := fun b : Raw ι N ↦ Ψ (b, p.2)
                HasFDerivAt Fp (fderiv ℝ Fp p.1) p.1 ∧ Function.Surjective (fderiv ℝ Fp p.1)) ∧
              ∀ p (hp : p ∈ D), ((supportedKernelParametrization B hB (C p)).range).map
                (eW p.2 (hDU hp).2).toLinearMap =
                Phase1.signedKernel slow held row (familyAt p.1) angle r (mark p.2) := by
  classical
  intro Ω familyAt S ν d G hphysical hG
  obtain ⟨Uw, hw, hxw, hwo, J, ew, hJ, hjw, hτ, hτw⟩ :=
    referenceNormalSpray_exists_smooth_heldKernel_row_coordinates slow mark held row
      hO hp₀ s Bm ρ hBm hρ hBh hρh hheld
  obtain ⟨Us, hs, hxs, _, _, he⟩ :=
    exists_local_referenceNormal_projection_coordinates (I := I) (IX := 𝓘(ℝ, X))
      f hf hinj (fun x ↦ π (slow (mark x))) O hO ha p₀.2 hp₀
  choose es hes using he
  let U := Uw ∩ Us
  have hxU : p₀.2 ∈ U := ⟨hxw, hxs⟩
  have hU : U ⊆ O := fun _ hx ↦ hwo hx.1
  let eW (x : X) (hx : x ∈ U) := ew x hx.1
  let eS (x : X) (hx : x ∈ U) := es x hx.2
  have hνs (x : X) (hx : x ∈ U) (v : S x) :
      ν (v : EuclideanSpace ℝ (Fin N)) = eS x hx v := hes x hx.2 v
  refine ⟨U, hw.inter hs, hxU, hU, J, eW, eS, hJ.mono inter_subset_left,
    fun x hx w ↦ hjw x hx.1 w, hνs, ?_⟩
  intro τ C B
  have hmodel (w : (Bm p₀.2).ker) :
      B w = eS p₀.2 hxU (Phase1.compression slow held row (familyAt p₀.1) angle r
        (mark p₀.2) (eW p₀.2 hxU w)) := by
    change (∑ i, (τ p₀.2 i).smulRight
      (ν (Ω p₀.1 (slow (mark p₀.2)) i (r i (angle (mark p₀.2) i))))) w = _
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, Phase1.compression_apply,
      map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    have hrow : τ p₀.2 i w = row (mark p₀.2) i (eW p₀.2 hxU w : V _) := hτw p₀.2 hxw i w
    rw [hrow]
    exact congrArg (fun v : S p₀.2 ↦ row (mark p₀.2) i (eW p₀.2 hxU w : V _) • v)
      (hνs p₀.2 hxU (familyAt p₀.1 (slow (mark p₀.2)) i (r i (angle (mark p₀.2) i))))
  have hB : Function.Surjective B := by
    intro v
    obtain ⟨w, hw⟩ := hphysical ((eS p₀.2 hxU).symm v)
    refine ⟨(eW p₀.2 hxU).symm w, ?_⟩
    rw [hmodel, (eW p₀.2 hxU).apply_symm_apply, hw, (eS p₀.2 hxU).apply_symm_apply]
  refine ⟨hB, ?_⟩
  exact referenceNormalSprayGlobalFamily_exists_submersive_signedKernel_chart
    (I := I) (IY := IY) f π R χ A hΩs hΩn slow mark U (hw.inter hs) (hslow.mono hU)
    held row angle r (fun i ↦ (hr i).mono hU) eW τ (fun i ↦ (hτ i).mono inter_subset_left)
    (fun x hx i w ↦ hτw x hx.1 i w) eS (fun _ ↦ ν) contDiffOn_const hνs
    p₀ hxU P hP hpP r₁ (fun i ↦ (hr₁ i).mono hU)
    (fun x hx ↦ hdetect x (hU hx)) hB (fun q hq x hx ↦ hG q hq x (hU hx))

set_option maxHeartbeats 1600000 in
/-- The physical geometric charts of one marked host give a countable set of
anchors whose selected open domains cover that entire host. -/
theorem referenceNormalSprayGlobalFamily_exists_countable_geometric_submersive_signedKernel_charts
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N)
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ m, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f m))
    (hΩs : ContMDiff (𝓘(ℝ, Raw ι N).prod IY) 𝓘(ℝ, Raw ι N) ∞
      (fun p : Raw ι N × Y ↦ referenceNormalSprayGlobalFamily (I := I) f π R χ A p.1 p.2))
    (hΩn : ∀ q y i u, referenceNormalSprayGlobalFamily (I := I) f π R χ A q y i u ∈
      normalSpace (I := I) f (π y))
    (slow : Z → Y) (mark : X → Z) (O : Set X) (hO : IsOpen O)
    (hslow : ContMDiffOn 𝓘(ℝ, X) IY ∞ (slow ∘ mark) O)
    (ha : ContMDiffOn 𝓘(ℝ, X) I ∞ (fun x ↦ π (slow (mark x))) O)
    (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin k → ℝ))
    (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ)
    (s : ∀ x, x ∈ O → V (slow (mark x)) ≃L[ℝ] W)
    (Bm : X → W →L[ℝ] EuclideanSpace ℝ (Fin k)) (ρ : X → ι → W →L[ℝ] ℝ)
    (hBm : ContDiffOn ℝ ∞ Bm O) (hρ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ ρ x i) O)
    (hBh : ∀ x (hx : x ∈ O) v, Bm x (s x hx v) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm (held (mark x) v))
    (hρh : ∀ x (hx : x ∈ O) i v, ρ x i (s x hx v) = row (mark x) i v)
    (angle : Z → ι → Real.Angle) (r r₁ : ι → Real.Angle → D₄)
    (hr : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ r i (angle (mark x) i)) O)
    (hr₁ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ r₁ i (angle (mark x) i)) O)
    (hdetect : ∀ x ∈ O, ∀ w : (held (mark x)).ker,
      (∀ i, Phase1.restrictedRow slow held row (mark x) i w = 0) → w = 0)
    (P : Set (Raw ι N)) (hP : IsOpen P) :
    let Host := P ×ˢ O
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let familyAt := fun (q : Raw ι N) y i ↦
      ((Ω q y i).codRestrict (normalSpace (I := I) f (π y)) (hΩn q y i)).toLinearMap
    let S := fun x ↦ normalSpace (I := I) f (π (slow (mark x)))
    let d := fun x i ↦ ![r i (angle (mark x) i), r₁ i (angle (mark x) i)]
    let G := fun (x : X) (q : Raw ι N) (i : ι) (j : Fin 2) ↦
      (⟨Ω q (slow (mark x)) i (d x i j), hΩn q (slow (mark x)) i (d x i j)⟩ : S x)
    (∀ p ∈ Host, Function.Surjective (held (mark p.2))) →
    (∀ p ∈ Host, Function.Surjective
      (Phase1.compression slow held row (familyAt p.1) angle r (mark p.2))) →
    (∀ q ∈ P, ∀ x ∈ O, HasFDerivAt (G x) (fderiv ℝ (G x) q) q ∧
      Function.Surjective (fderiv ℝ (G x) q)) →
    let Good := fun (center : ↥Host) (D : Set (Raw ι N × X)) ↦
      let p₀ := center.val
      let ν := (S p₀.2).orthogonalProjectionOnto
      ∃ U : Set X, IsOpen U ∧ p₀.2 ∈ U ∧ ∃ hU : U ⊆ O,
        ∃ (J : X → (Bm p₀.2).ker →L[ℝ] W)
          (eW : ∀ x, x ∈ U → (Bm p₀.2).ker ≃L[ℝ] (held (mark x)).ker)
          (eS : ∀ x, x ∈ U → S x ≃L[ℝ] S p₀.2),
          ContDiffOn ℝ ∞ J U ∧
          (∀ x (hx : x ∈ U) w, s x (hU hx) (eW x hx w : V (slow (mark x))) = J x w) ∧
          (∀ x (hx : x ∈ U) (v : S x), ν (v : EuclideanSpace ℝ (Fin N)) = eS x hx v) ∧
          let τ := fun x i ↦ (ρ x i).comp (J x)
          let C := fun p : Raw ι N × X ↦ ∑ i, (τ p.2 i).smulRight
            (ν (Ω p.1 (slow (mark p.2)) i (r i (angle (mark p.2) i))))
          let B := C p₀
          ∃ hB : Function.Surjective B,
            let Ψ := fun p : Raw ι N × X ↦ (supportedRankKernelGraph B hB (C p),
              fun i ↦ ν (Ω p.1 (slow (mark p.2)) i (r₁ i (angle (mark p.2) i))))
            ContDiffOn ℝ ∞ C (univ ×ˢ U) ∧
              ∃ hDU : D ⊆ P ×ˢ U, IsOpen D ∧ p₀ ∈ D ∧
                (∀ p ∈ D, (supportedKernelRightBlock
                  (supportedRankKernelChartOperator B hB (C p))).IsInvertible) ∧
                ContDiffOn ℝ ∞ Ψ D ∧
                (∀ p ∈ D, let Fp := fun b : Raw ι N ↦ Ψ (b, p.2)
                  HasFDerivAt Fp (fderiv ℝ Fp p.1) p.1 ∧ Function.Surjective (fderiv ℝ Fp p.1)) ∧
                ∀ p (hp : p ∈ D), ((supportedKernelParametrization B hB (C p)).range).map
                  (eW p.2 (hDU hp).2).toLinearMap =
                  Phase1.signedKernel slow held row (familyAt p.1) angle r (mark p.2)
    ∃ c : Set (↥Host), c.Countable ∧ ∃ patch : c → Set (Raw ι N × X),
      (∀ i : c, Good i.val (patch i)) ∧ (⋃ i : c, patch i) = Host := by
  classical
  intro Host Ω familyAt S d G hheld hphysical hG Good
  have localChart (p : Host) :
      ∃ D : Set (Raw ι N × X), IsOpen D ∧ p.val ∈ D ∧ D ⊆ Host ∧ Good p D := by
    obtain ⟨U, hu, hx, hU, J, eW, eS, hJ, hjw, hν, hB, hC, D, hDU, hD, hpD, hrest⟩ :=
      referenceNormalSprayGlobalFamily_exists_geometric_submersive_signedKernel_chart
        (I := I) (IY := IY) f π R χ A hf hinj hΩs hΩn slow mark O hO hslow ha
        held row s Bm ρ hBm hρ hBh hρh angle r r₁ hr hr₁ hdetect
        p.val p.property.2 (hheld p.val p.property) P hP p.property.1
        (hphysical p.val p.property) hG
    refine ⟨D, hD, hpD, fun z hz ↦ ⟨(hDU hz).1, hU (hDU hz).2⟩, ?_⟩
    exact ⟨U, hu, hx, hU, J, eW, eS, hJ, hjw, hν, hB, hC, hDU, hD, hpD, hrest⟩
  choose patch hopen hmem hsub hgood using localChart
  obtain ⟨c, hc, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable patch hopen
  refine ⟨c, hc, fun i ↦ patch i.val, fun i ↦ hgood i.val, ?_⟩
  apply Set.Subset.antisymm
  · exact iUnion_subset (fun i ↦ hsub i.val)
  · intro z hz
    have h : z ∈ ⋃ p : Host, patch p := mem_iUnion.2 ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
    rw [← hcover] at h
    obtain ⟨p, hp⟩ := mem_iUnion.1 h
    obtain ⟨hpc, hz'⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨⟨p, hpc⟩, hz'⟩

end CriticalEmbedding.Stress
