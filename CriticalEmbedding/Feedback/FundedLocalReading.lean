import CriticalEmbedding.Feedback.FundedFrameRange
import CriticalEmbedding.Feedback.FundedOwnerPositions

noncomputable section
namespace CriticalEmbedding.Endpoint
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Convergence Convergence.Smoothing Installation
open Installation.PolarGap
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 180000

section CombineFields
variable {n q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "V" => CriticalEmbedding.E q
variable {F : M → Y} {e d : OpenPartialHomeomorph M X} {σ : ℝ}

/-- Only the frame is needed in the second chart. Zero forcing permits
transport even when the original chart was used for a different right hand side. -/
theorem NormalMeanChart.funded_observer_frame (N : NormalMeanChart S q F e σ)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) 2 F)
    {z : X} (hz : z ∈ d.target) (src : d.symm z ∈ e.source)
    (hit : e (d.symm z) ∈ N.domain) :
    ∃ C : NormalMeanChart S q F d σ, z ∈ C.domain := by
  let D₀ : NormalMeanChart S q F e σ := { N with
    forcing := fun _ ↦ 0
    forcingSmooth := contDiffOn_const
    vanishes := fun _ _ _ ↦ rfl }
  let P : QuarticMeanField n M := ⟨fun _ ↦ 0,contMDiff_const⟩
  have eq (y : X) (_ : y ∈ D₀.domain) :
      P.field ∘ (e.symm : X → M) =ᶠ[𝓝 y] D₀.position := by
    filter_upwards with u
    simp [P,D₀,NormalMeanChart.position,NormalMeanChart.coefficient,metricRowCoefficient]
  obtain ⟨C,O,_,mem,inside,_⟩ := D₀.exists_observer_active_reading he hd smooth P eq
    (fun _ _ _ _ ↦ rfl) z hz src hit
  exact ⟨C,inside mem⟩

/-- Solve for the coefficients of a smooth vector in a varying injective
frame. The inverse is taken only on the coefficient space. -/
private theorem funded_frame_coordinates {U : Set X}
    (A : X → V →L[ℝ] Y) (f : X → Y) (ha : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U)
    (inj : ∀ y ∈ U, Function.Injective (A y)) (span : ∀ y ∈ U, f y ∈ (A y).range) :
    ∃ b : X → V, ContDiffOn ℝ ∞ b U ∧ ∀ y ∈ U, A y (b y) = f y := by
  let G := fun y ↦ (A y).adjoint.comp (A y)
  let L := fun y ↦ (G y).inverse.comp (A y).adjoint
  have reg : ContDiffOn ℝ ∞ L U :=
    (smooth_frame_gram_coefficients A ha.contMDiffOn inj).contDiffOn
  refine ⟨fun y ↦ L y (f y),reg.clm_apply hf,?_⟩
  intro y hy
  obtain ⟨v,hv⟩ := span y hy
  change A y v = f y at hv
  change A y ((G y).inverse ((A y).adjoint (f y))) = f y
  rw [← hv]
  have good : (G y).IsInvertible := (frame_gram_positive_invertible (A y) (inj y hy)).2.2
  exact congrArg (A y) (good.inverse_apply_self v)

/-- A single smooth field normal on an open neighborhood has a genuine
active row reading there after shrinking. The coefficient recovered by
the row is exactly its coordinate vector in the transported frame. -/
theorem NormalMeanChart.funded_local_reading (N : NormalMeanChart S q F e σ)
    (dim : q+n = criticalDim n) (he : e ∈ maximalAtlas IM ∞ M)
    (imm : ∀ y ∈ e.target, Injective (fderiv ℝ (F ∘ (e.symm : X → M)) y))
    (P : QuarticMeanField n M) {U : Set X} (op : IsOpen U)
    (normal : ∀ y ∈ U, P.field (e.symm y) ∈ firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y))
    {z : X} (hz : z ∈ U) (hzN : z ∈ N.domain) :
    ∃ (O : Set X) (read : X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧ NormalMeanReading F e σ P O read := by
  let W := U ∩ N.domain
  have ow : IsOpen W := op.inter N.openDomain
  have center : z ∈ W := ⟨hz,hzN⟩
  have inside : W ⊆ N.domain := inter_subset_right
  have valid := inside.trans N.inside
  let f := P.field ∘ (e.symm : X → M)
  have hp : ContDiffOn ℝ ∞ f e.target :=
    (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have span (y : X) (hy : y ∈ W) : f y ∈ (N.frame y).range := by
    rw [N.funded_frame_range (inside hy) dim (imm y (valid hy))]
    exact normal y hy.1
  obtain ⟨b,reg,coords⟩ := funded_frame_coordinates (U:=W) N.frame f
    (N.frameSmooth.mono inside) (hp.mono valid) (fun _ h ↦ N.funded_frame_injective (inside h)) span
  obtain ⟨χ,V₀,hχ,compactχ,tsχ,_,openV,centerV,one⟩ :=
    Smoothing.exists_buffer_cutoff (inner:=({z} : Set X)) isCompact_singleton ow
      (Set.singleton_subset_iff.mpr center)
  let dual := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
  let B := fun y ↦ (dual (b y)).comp (N.row y)
  have smoothB : ContDiffOn ℝ ∞ B W :=
    (dual.contDiff.comp_contDiffOn reg).clm_comp (N.rowSmooth.mono inside)
  let C : NormalMeanChart S q F e σ := {
    domain := W, openDomain := ow, inside := valid
    support := tsupport χ, compact := compactχ, buffered := tsχ
    stress := N.stress, metric := N.metric, row := N.row, frame := N.frame
    forcing := fun y ↦ χ y • ((-2:ℝ) • B y)
    metricSmooth := N.metricSmooth.mono inside, rowSmooth := N.rowSmooth.mono inside
    frameSmooth := N.frameSmooth.mono inside
    forcingSmooth := hχ.contDiffOn.smul (smoothB.const_smul (-2:ℝ))
    positive := fun y hy ↦ N.positive y (inside hy)
    onto := fun y hy ↦ N.onto y (inside hy)
    vanishes := by
      intro y _ away
      rw [image_eq_zero_of_notMem_tsupport away,zero_smul]
    normal := fun y hy ↦ N.normal y (inside hy)
    shape := fun y hy ↦ N.shape y (inside hy) }
  let O := W ∩ V₀
  refine ⟨O,_,ow.inter openV,⟨center,centerV (Set.mem_singleton z)⟩,
    NormalMeanReading.active (P:=P) (O:=O) C Set.inter_subset_left ?_ ?_⟩
  · intro y hy
    have recovery : metricRowCoefficient (C.metric y) (C.row y) (C.forcing y) =
        (-2:ℝ) • dual (b y) := by
      apply ContinuousLinearMap.ext
      intro v
      have right := metricRowRightInverse_rightInverse (N.metric y) (N.positive y (inside hy.1))
        (N.row y) (N.onto y (inside hy.1)) v
      change χ y • ((-2:ℝ) • dual (b y) (N.row y
        (metricRowRightInverse (N.metric y) (N.row y) v))) = (-2:ℝ) • dual (b y) v
      rw [right,one hy.2,one_smul]
    change f y = C.frame y ((InnerProductSpace.toDual ℝ V).symm
      ((-1/2:ℝ) • metricRowCoefficient (C.metric y) (C.row y) (C.forcing y)))
    rw [recovery,smul_smul,show (-1/2:ℝ)*(-2) = 1 by norm_num,one_smul]
    change f y = N.frame y ((InnerProductSpace.toDual ℝ V).symm (InnerProductSpace.toDual ℝ V (b y)))
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact (coords y hy.1).symm
  · intro y _ v hv
    change N.row y v = 0 at hv
    change χ y • ((-2:ℝ) • dual (b y) (N.row y v)) = 0
    rw [hv,map_zero,smul_zero,smul_zero]

#print axioms NormalMeanChart.funded_observer_frame
#print axioms NormalMeanChart.funded_local_reading
end CombineFields
end CriticalEmbedding.Endpoint
end
