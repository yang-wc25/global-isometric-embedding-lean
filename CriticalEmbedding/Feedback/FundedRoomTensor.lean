import CriticalEmbedding.Feedback.FundedNormalHistory

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedTensorJets
open CriticalEmbedding.Phase1 Correction.IntegerCarriers Installation.FirstJetClass
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTensorJetFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTensorJetFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

variable {idx M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)

/-- On an observation chart, a tensor with smooth chart representatives
can be compared with the divided strain of any smooth mean field.
The fee bound is equivalent to the ordinary derivative bound on the
specified kernel remainder in the original reference coordinates. -/
theorem funded_tensor_kernel_jet_iff
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (smooth : ∀ e : OpenPartialHomeomorph M X, e ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target) :
    ∀ (P : QuarticMeanField n M) (a : idx) (z : X), z ∈ site.obs a → ∀ (u v : X) (K : X → ℝ),
      (∀ y ∈ (site.chart a).target,
        quarticPacketComponent (site.chart a) u v T.val y -
          quarticPacketComponent (site.chart a) u v
            (linearStrain (I:=IM) site.σ site.reference P.field) y = K y) →
      ∀ (k : ℕ) (fee : ℝ),
        Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart a) u v T.val y -
          quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G P.field) y)
            z k site.δ fee) ↔ site.δ^k * ‖iteratedFDeriv ℝ k K z‖ ≤ fee := by
  intro P a z hz u v K balance k fee
  let e := site.chart a
  have valid : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  have regular := smooth e valid
  let err := fun y ↦ quarticPacketComponent e u v T.val y -
    quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference P.field) y
  have reg : ContDiffOn ℝ ∞ err e.target := by
    have «D» : ContDiffOn ℝ ∞ (fun y ↦ chartTensorField e T.val y u v) e.target :=
      (regular.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have cross := metricCrossTerm_chart_contDiffOn e valid site.reference P.field site.smooth P.smooth u v
    exact «D».sub (cross.const_smul (site.σ⁻¹))
  have same : EqOn err K e.target := fun y hy ↦ balance y hy
  have cost : iteratedFDerivWithin ℝ k err e.target z = iteratedFDeriv ℝ k K z := by
    rw [same.iteratedFDerivWithin (𝕜:=ℝ) k target,iteratedFDerivWithin_of_isOpen k e.open_target target]
  rw [funded_divided_strain site P.field, ← cost]
  change Nonempty (QuarticComponentJet err z k site.δ fee) ↔ _
  constructor
  · rintro ⟨jet⟩
    exact jet.restrict_bound e.open_target target
  · intro pay
    exact ⟨⟨e.target,e.open_target,target,(reg z target).of_le (by simp),pay⟩⟩

#print axioms funded_tensor_kernel_jet_iff
end FundedTensorJets

section FundedNegativeGram
open CriticalEmbedding.Phase1 Installation.FirstJetClass
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedGramFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedGramFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)

/-- The exact target of the fourth solve for an empty primary. -/
def fundedNegativeGram (P : QuarticMeanField n M) : SymmetricTensorSection (I:=IM) (M:=M) := by
  refine ⟨-inducedMetric (I:=IM) P.field, fun x ↦ ⟨?_⟩⟩
  intro v w
  exact congrArg (fun a : ℝ ↦ -a) ((inducedMetric_isPosSemidef (I:=IM) P.field x).isSymm.eq v w)

theorem fundedNegativeGram_component (P : QuarticMeanField n M)
    {ob : OpenPartialHomeomorph M X} (he : ob ∈ maximalAtlas IM ∞ M)
    (u v z : X) (hz : z ∈ ob.target) :
    quarticPacketComponent ob u v (fundedNegativeGram P).val z =
      -inner ℝ (fderiv ℝ (P.field ∘ (ob.symm : X → M)) z u)
        (fderiv ℝ (P.field ∘ (ob.symm : X → M)) z v) := by
  rw [fderiv_chart_repr_apply P.field ob he hz
        (P.smooth.contMDiffAt.mdifferentiableAt (by simp)) u,
      fderiv_chart_repr_apply P.field ob he hz
        (P.smooth.contMDiffAt.mdifferentiableAt (by simp)) v] <;> rfl

theorem fundedNegativeGram_smooth (P : QuarticMeanField n M)
    {ob : OpenPartialHomeomorph M X} (he : ob ∈ maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField ob (fundedNegativeGram P).val) ob.target := by
  have same : chartTensorField ob (fundedNegativeGram P).val =
      -(chartTensorField ob (inducedMetric (I:=IM) P.field)) := by
    funext z
    ext u v
    rfl
  rw [same]
  exact (chartTensorField_inducedMetric_contDiffOn ob he P.field P.smooth).neg

#print axioms fundedNegativeGram_component
#print axioms fundedNegativeGram_smooth
end FundedNegativeGram

section FundedFourthMovement
open CriticalEmbedding.Phase1
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000

variable {idx M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

/-- A failure at a fixed observation is detected at this very point
by the position or one derivative of the actual sum. -/
theorem funded_observation_excess {f : X → Y} {z : X} {m : ℕ} {δ L : ℝ}
    (failed : L < meanObservationPrice f z m δ) :
    L < ‖f z‖ ∨ ∃ k ≤ m+2,
      L < ((m+3:ℕ):ℝ) * (δ^k * ‖iteratedFDeriv ℝ (k+1) f z‖) := by
  unfold meanObservationPrice at failed
  by_cases pos : L < ‖f z‖
  · exact Or.inl pos
  let g := fun i : Fin (m+3) ↦ δ^i.val * ‖iteratedFDeriv ℝ i.val (fderiv ℝ f) z‖
  have vel : L < ∑ i, g i := lt_of_not_ge fun small ↦
    (not_le_of_gt failed) (max_le (le_of_not_gt pos) small)
  obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ g ⟨0,Finset.mem_univ _⟩
  have high : (∑ t, g t) ≤ ((m+3:ℕ):ℝ) * g i := by
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun t ht ↦ best t ht)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine Or.inr ⟨i.val,Nat.le_of_lt_succ i.isLt,?_⟩
  rw [← norm_iteratedFDeriv_fderiv]
  exact vel.trans_le high

/-- The movement test in FundedFourthPlacement, with its original
amount, scale and grade. Q can be the newly returned finite normal mean. -/
theorem funded_fourth_movement_excess (site : Site) (r m : ℕ) (cost : NativeGridSeedCosts)
    (Q : QuarticMeanField n M) :
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    let L := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    (¬ ∀ a z, z ∈ site.obs a →
      meanObservationPrice (Q.field ∘ ((site.chart a).symm : X → M)) z d site.δ ≤ L) →
    ∃ a z, z ∈ site.obs a ∧
      (L < ‖Q.field ((site.chart a).symm z)‖ ∨ ∃ k ≤ d+2,
        L < ((d+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1)
          (Q.field ∘ ((site.chart a).symm : X → M)) z‖)) := by
  intro d L failed
  by_contra denied
  apply failed
  intro a z hz
  exact le_of_not_gt fun large ↦ denied ⟨a,z,hz,funded_observation_excess large⟩

#print axioms funded_observation_excess
#print axioms funded_fourth_movement_excess
end FundedFourthMovement

end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Convergence Convergence.Smoothing Installation
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {M idx : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

section FundedOrthogonal
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}

/-- The auxiliary metric used to split the stress space does not
enter the shape, frame, masks or normality equations of a chart. -/
def NormalMeanChart.fundedOrthogonal (N : NormalMeanChart S q F e σ) :
    NormalMeanChart S q F e σ :=
  { N with
    metric := fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    metricSmooth := contDiffOn_const
    positive := fun _ _ _ hn ↦ real_inner_self_pos.mpr hn }

/-- The split minimizes both the right inverse on each datum and the
residual against every choice of row covector. No lower bound on a
singular value enters the second estimate. -/
theorem NormalMeanChart.funded_optimal (N : NormalMeanChart S q F e σ)
    {z : X} (hz : z ∈ N.domain)
    (eq : N.metric z = (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) :
    let B := N.row z
    let R := metricRowRightInverse (N.metric z) B
    (∀ v : S, N.kernelPart z v = B.ker.starProjection v) ∧
    (∀ v : S, ‖R (B v)‖ ≤ ‖v‖) ∧
    (∀ (ψ : StrongDual ℝ S) (c : StrongDual ℝ (CriticalEmbedding.E q)),
      ‖ψ - (ψ.comp R).comp B‖ ≤ ‖ψ - c.comp B‖) ∧
    (∀ (ψ : StrongDual ℝ S) (C : ℝ), 0 ≤ C →
      (‖ψ - (ψ.comp R).comp B‖ ≤ C ↔ ∀ v ∈ B.ker, ‖ψ v‖ ≤ C*‖v‖)) := by
  intro B R
  let P := metricKernelProjection (N.metric z) B
  have star : P = B.ker.starProjection :=
    metricKernelProjection_eq_starProjection (N.metric z) (by rw [eq]; exact fun _ _ ↦ rfl)
      B (N.onto z hz)
  have proj (v : S) : N.kernelPart z v = B.ker.starProjection v :=
    DFunLike.congr_fun star v
  have short (v : S) : ‖N.kernelPart z v‖ ≤ ‖v‖ := by
    rw [proj]
    exact B.ker.norm_starProjection_apply_le v
  have killed (v : S) : B (N.kernelPart z v) = 0 := N.kernelPart_mem hz v
  have read (ψ : StrongDual ℝ S) (v : S) :
      (ψ - (ψ.comp R).comp B) v = ψ (N.kernelPart z v) := by
    change ψ v - ψ (R (B v)) = ψ (v - R (B v))
    rw [map_sub]
  refine ⟨proj,?_,?_,?_⟩
  · intro v
    have complement : B.kerᗮ.starProjection v = R (B v) := by
      rw [Submodule.starProjection_orthogonal_val, ← proj v]
      exact sub_sub_cancel v (R (B v))
    rw [← complement]
    exact B.kerᗮ.norm_starProjection_apply_le v
  · intro ψ c
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro v
    rw [read,show ψ (N.kernelPart z v) = (ψ - c.comp B) (N.kernelPart z v) by
      change _ = ψ (N.kernelPart z v) - c (B (N.kernelPart z v))
      rw [killed,map_zero,sub_zero]]
    exact ((ψ - c.comp B).le_opNorm _).trans (mul_le_mul_of_nonneg_left (short v) (norm_nonneg _))
  intro ψ C hC
  constructor
  · intro small v hv
    have same : N.kernelPart z v = v := (proj v).trans (Submodule.starProjection_eq_self_iff.mpr hv)
    have test := (ψ - (ψ.comp R).comp B).le_opNorm v
    rw [read,same] at test
    exact test.trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  · intro bound
    refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
    intro v
    rw [read]
    exact (bound _ (N.kernelPart_mem hz v)).trans (mul_le_mul_of_nonneg_left (short v) hC)

#print axioms NormalMeanChart.funded_optimal
end FundedOrthogonal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000

/-- Localize the active chart to the open set of the owner's reading.
A cutoff equal to one on the compact support keeps the very same
placed field, even when the active chart originally extended further. -/
private theorem funded_reobserve_active
    {F : M → Y} {σ : ℝ} {e d : OpenPartialHomeomorph M X}
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {k : ℕ}
    (hF : ContMDiff IM 𝓘(ℝ,Y) 2 F)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (P : QuarticMeanField n M) (model : NormalMeanChart T k F e σ)
    {O K : Set X} (op : IsOpen O) (compact : IsCompact K) (cover : K ⊆ O)
    (support : ∀ x ∈ tsupport P.field, x ∈ e.source ∧ e x ∈ K)
    (inside : O ⊆ model.domain)
    (same : EqOn (P.field ∘ (e.symm : X → M)) model.position O)
    (ann : ∀ y ∈ O, ∀ t ∈ (model.row y).ker, model.forcing y t = 0)
    (z : X) (hz : z ∈ d.target) (hit : d.symm z ∈ tsupport P.field) :
    ∃ (U : Set X) (read : X → X → X → ℝ), IsOpen U ∧ z ∈ U ∧
      ∀ W ⊆ U, NormalMeanReading F d σ P W read := by
  obtain ⟨χ,B,hχ,hcompact,hcut,_,_,near,one⟩ :=
    Smoothing.exists_buffer_cutoff (inner:=K) compact op cover
  let C : NormalMeanChart T k F e σ := {
    domain := O, openDomain := op, inside := inside.trans model.inside
    support := tsupport χ, compact := hcompact, buffered := hcut
    stress := model.stress, metric := model.metric, row := model.row, frame := model.frame
    forcing := fun y ↦ χ y • model.forcing y
    metricSmooth := model.metricSmooth.mono inside, rowSmooth := model.rowSmooth.mono inside
    frameSmooth := model.frameSmooth.mono inside
    forcingSmooth := hχ.contDiffOn.smul (model.forcingSmooth.mono inside)
    positive := fun y hy ↦ model.positive y (inside hy)
    onto := fun y hy ↦ model.onto y (inside hy)
    vanishes := by
      intro y _ away
      rw [image_eq_zero_of_notMem_tsupport away,zero_smul]
    normal := fun y hy ↦ model.normal y (inside hy)
    shape := fun y hy ↦ model.shape y (inside hy) }
  have germ (y : X) (hy : y ∈ C.domain) :
      P.field ∘ (e.symm : X → M) =ᶠ[𝓝 y] C.position := by
    filter_upwards [op.mem_nhds (show y ∈ O from hy)] with w hw
    have coeff : metricRowCoefficient (model.metric w) (model.row w) (χ w • model.forcing w) =
        χ w • metricRowCoefficient (model.metric w) (model.row w) (model.forcing w) := by
      ext b
      simp only [metricRowCoefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]
    change P.field (e.symm w) = model.frame w ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm
      ((-1/2:ℝ) • metricRowCoefficient (model.metric w) (model.row w) (χ w • model.forcing w)))
    rw [coeff,smul_comm (-1/2:ℝ) (χ w),map_smul,map_smul]
    change P.field (e.symm w) = χ w • model.position w
    rw [← same hw,Function.comp_apply]
    by_cases present : e.symm w ∈ tsupport P.field
    · have mem := (support _ present).2
      rw [e.right_inv (model.inside (inside hw))] at mem
      rw [one (near mem),one_smul]
    · rw [image_eq_zero_of_notMem_tsupport present,smul_zero]
  have kills (y : X) (hy : y ∈ C.domain) (t : T) (ht : t ∈ (C.row y).ker) :
      C.forcing y t = 0 := by
    change χ y • (model.forcing y t) = 0
    rw [ann y hy t ht,smul_zero]
  obtain ⟨observerModel,U,opened,mem,into,_,_,_,_,_,placed,zero,_,_⟩ :=
    C.exists_observer_active_reading he hd hF P germ kills z hz
      (support _ hit).1 (cover (support _ hit).2)
  refine ⟨U,fun u v y ↦ observerModel.forcing y (observerModel.stress.symm (symmetricSquareProduct X u v)),
    opened,mem,?_⟩
  intro W hW
  exact NormalMeanReading.active observerModel (hW.trans into) (fun _ hy ↦ placed (hW hy))
    (fun y hy ↦ zero y (hW hy))

theorem funded_reobserve_mean
    {F : M → Y} {σ : ℝ} {e d : OpenPartialHomeomorph M X}
    (hF : ContMDiff IM 𝓘(ℝ,Y) 2 F)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (P : QuarticMeanField n M) {O K : Set X} (op : IsOpen O) (compact : IsCompact K) (cover : K ⊆ O)
    (support : ∀ x ∈ tsupport P.field, x ∈ e.source ∧ e x ∈ K)
    {R : X → X → X → ℝ} (owner : NormalMeanReading F e σ P O R)
    (z : X) (hz : z ∈ d.target) :
    ∃ (U : Set X) (read : X → X → X → ℝ), IsOpen U ∧ z ∈ U ∧
      ∀ W ⊆ U, NormalMeanReading F d σ P W read := by
  by_cases present : d.symm z ∈ tsupport P.field
  · cases owner with
    | active model inside same ann =>
      exact funded_reobserve_active hF he hd P model op compact cover support inside same ann z hz present
    | inactive outside =>
      have absent := outside _ (cover (support _ present).2)
      rw [e.left_inv (support _ present).1] at absent
      exact False.elim (absent present)
  · let U := d.target ∩ (d.symm : X → M) ⁻¹' (tsupport P.field)ᶜ
    have openU : IsOpen U := d.isOpen_inter_preimage_symm (isClosed_tsupport P.field).isOpen_compl
    exact ⟨U,fun _ _ _ ↦ 0,openU,⟨hz,present⟩,fun _ hW ↦
      NormalMeanReading.inactive (fun _ hy ↦ (hW hy).2)⟩

section FundedOwnerTensor
open Installation.FirstJetClass
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
@[reducible] private local instance fundedRoomFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedRoomFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {Room : Type*} [Fintype Room]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)
variable (site : Site) (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (owner : Room → OpenPartialHomeomorph M X)
  (N : ∀ l, NormalMeanChart S q site.reference (owner l) site.σ)

/-- Exact remainder of the original row solves for the specified tensor. -/
def fundedRoomResidual (T : RoomTensor) (a : idx) (u v z : X) : ℝ :=
  let ob := site.chart a
  ∑ l,
    let back := (owner l : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
    part l (ob.symm z) * (N l).readGlobalMeanTensor T (back z) ((N l).kernelPart (back z) t)

/-- Identify every position and derivative in its owner chart. -/
def FundedOwnerFormula (T : RoomTensor) (means : Room → QuarticMeanField n M) : Prop :=
  ∀ l, tsupport (means l).field ⊆ tsupport (part l) ∧
    ∀ z ∈ (N l).domain, (means l).field ∘ ((owner l).symm : X → M) =ᶠ[𝓝 z] fun y ↦
      (N l).frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
        ((-1/2 : ℝ) • metricRowCoefficient ((N l).metric y) ((N l).row y)
          (part l ((owner l).symm y) • (N l).readGlobalMeanTensor T y)))

/-- Keep the reference, rooms, masks, and row operators fixed when the
forcing changes. There is no fresh choice of atlas or room estimate. -/
theorem funded_tensor_response
    (total : ∀ x : M, ∑ l, part l x = 1)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (maximal : ∀ l, owner l ∈ maximalAtlas IM ∞ M)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (T : RoomTensor)
    (smooth : ∀ e : OpenPartialHomeomorph M X, e ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target) :
    ∃ means : Room → QuarticMeanField n M, FundedOwnerFormula site part owner N T means ∧
    let cnt := Fintype.card Room
    let name : Fin cnt ≃ Room := (Fintype.equivFin Room).symm
    let summands := fun i : Fin cnt ↦ means (name i)
    (∀ a z, z ∈ site.obs a → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.G (site.chart a) site.slope (summands i) O (read i)) ∧
    (∀ a z, z ∈ (site.chart a).target → ∀ u v : X,
      quarticPacketComponent (site.chart a) u v T.val z -
        quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.σ site.reference
          (finiteNormalMean Finset.univ summands).field) z = fundedRoomResidual site part owner N T a u v z) ∧
    ∀ a z, z ∈ site.obs a → ∀ (u v : X) (k : ℕ) (fee : ℝ),
      Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart a) u v T.val y -
        quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G
          (finiteNormalMean Finset.univ summands).field) y) z k site.δ fee) ↔
        site.δ^k * ‖iteratedFDeriv ℝ k (fundedRoomResidual site part owner N T a u v) z‖ ≤ fee := by
  have ne : site.σ ≠ 0 := mul_ne_zero site.scale.2.ne' site.slope_ne
  have native (l : Room) : ContDiffOn ℝ ∞ ((N l).readGlobalMeanTensor T) (N l).domain := by
    rw [(N l).readGlobalMeanTensor_eq_fixedStressRead T]
    exact (integerFeedbackStressRead (N l).stress).contDiff.comp_contDiffOn
      ((smooth (owner l) (maximal l)).mono (N l).inside)
  have per (l : Room) := (N l).exists_funded_row_placement (maximal l) site.smooth ne
    (part l) (part l).contMDiff (src l) (mapped l) ((N l).readGlobalMeanTensor T) (native l)
  let means (l : Room) : QuarticMeanField n M := (per l).choose
  have info (l : Room) := (per l).choose_spec
  let σ := site.σ
  have validAt (a : idx) : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  refine ⟨means,fun l ↦ ⟨(info l).1,(info l).2.1⟩,?_⟩
  intro cnt name summands
  refine ⟨?_,?_⟩
  · intro a z hz
    let ob := site.chart a
    have valid := validAt a
    have hit : z ∈ ob.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
    have perMean (i : Fin cnt) :
        ∃ (U : Set X) (read : X → X → X → ℝ), IsOpen U ∧ z ∈ U ∧
          ∀ W ⊆ U, NormalMeanReading site.reference ob σ (summands i) W read := by
      let l := name i
      have supp : ∀ x ∈ tsupport (means l).field, x ∈ (owner l).source ∧ owner l x ∈ (N l).support := by
        intro x hx
        have hit : x ∈ tsupport (part l) := (info l).1 hx
        refine ⟨src l hit,?_⟩
        rw [show (N l).support = owner l '' tsupport (part l) from mapped l]
        exact ⟨x,hit,rfl⟩
      exact funded_reobserve_mean (site.smooth.of_le (by simp)) (maximal l) valid (means l)
        (N l).openDomain (N l).compact (N l).buffered supp (info l).2.2.1 z hit
    choose U read opened mem shrink using perMean
    refine ⟨⋂ i, U i,read,isOpen_iInter_of_finite opened,Set.mem_iInter.mpr mem,?_⟩
    intro i
    exact NormalMeanReading.funded_divide site a (shrink i (⋂ j, U j) (fun _ hy ↦ Set.mem_iInter.mp hy i))

  have raw (a : idx) (z : X) (hz : z ∈ (site.chart a).target) (u v : X) :
      quarticPacketComponent (site.chart a) u v T.val z -
        quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.σ site.reference
          (finiteNormalMean Finset.univ summands).field) z = fundedRoomResidual site part owner N T a u v z := by
    let ob := site.chart a
    have valid := validAt a
    have indexed : (finiteNormalMean Finset.univ summands).field = (finiteNormalMean Finset.univ means).field :=
      name.sum_comp (fun l : Room ↦ (means l).field)
    rw [indexed]
    let x := ob.symm z
    let strain := fun l ↦ linearStrain (I:=IM) σ site.reference (means l).field
    let kernel := fun l ↦
      let back := (owner l : M → X) ∘ (ob.symm : X → M)
      let J := fderiv ℝ back z
      let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
      (N l).readGlobalMeanTensor T (back z) ((N l).kernelPart (back z) t)
    have piece (l : Room) : quarticPacketComponent ob u v (strain l) z =
        part l x * (quarticPacketComponent ob u v T.val z - kernel l) := by
      by_cases hit : x ∈ tsupport (part l)
      · let e := owner l
        let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
        have active : e x ∈ (N l).domain :=
          (N l).buffered (by rw [show (N l).support = e '' tsupport (part l) from mapped l]; exact ⟨x,hit,rfl⟩)
        have demand : quarticPacketComponent e (J u) (J v) T.val (e x) =
            quarticPacketComponent ob u v T.val z :=
          (quarticPacketComponent_chart_transition e ob (maximal l) valid T.val z u v hz (src l hit)).symm
        have balance : quarticPacketComponent e (J u) (J v) (strain l) (e x) +
            part l (e.symm (e x))*kernel l =
            part l (e.symm (e x))*quarticPacketComponent e (J u) (J v) T.val (e x) :=
          by
            rw [← (N l).readGlobalMeanTensor_slot T (e x) (J u) (J v)]
            exact (info l).2.2.2 (e x) active (J u) (J v)
        rw [e.left_inv (src l hit),demand] at balance
        refine (quarticPacketComponent_chart_transition e ob (maximal l) valid (strain l) z u v hz (src l hit)).trans ?_
        rw [mul_sub]
        exact eq_sub_iff_add_eq.mpr balance
      · have off : x ∉ tsupport (means l).field := fun hx ↦ hit ((info l).1 hx)
        have curve := quarticMetricPath_off_support site.reference (means l).field x off
          (inverseChartTangent ob z u) (inverseChartTangent ob z v)
        rw [deriv_actual_metric_path site.reference (means l).field site.smooth (means l).smooth] at curve
        change σ⁻¹ * metricCrossTerm (I:=IM) site.reference (means l).field x
          (inverseChartTangent ob z u) (inverseChartTangent ob z v) = _
        rw [curve,mul_zero,image_eq_zero_of_notMem_tsupport hit,zero_mul]
    have sumAt : quarticPacketComponent ob u v
        (linearStrain (I:=IM) σ site.reference (finiteNormalMean Finset.univ means).field) z =
        ∑ l, quarticPacketComponent ob u v (strain l) z :=
      (finite_normal_mean_strain Finset.univ means site.reference σ).2 x
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)
    change quarticPacketComponent ob u v T.val z - quarticPacketComponent ob u v
      (linearStrain (I:=IM) σ site.reference (finiteNormalMean Finset.univ means).field) z =
      ∑ l, part l x * kernel l
    rw [sumAt]
    simp_rw [piece]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total x,one_mul,sub_sub_cancel]


  refine ⟨raw,?_⟩
  intro a z hz u v k fee
  exact funded_tensor_kernel_jet_iff site T smooth (finiteNormalMean Finset.univ summands)
    a z hz u v (fundedRoomResidual site part owner N T a u v) (fun y hy ↦ raw a y hy u v) k fee

#print axioms funded_tensor_response

/-- The test uses the derivative of the actual returned sum, and the
transported row-kernel part of the negative Gram of the first sum. -/
def FundedFourthRoomExcess (P : QuarticMeanField n M) (r m : ℕ) (cost : NativeGridSeedCosts)
    (means : Room → QuarticMeanField n M) : Prop :=
  let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
  let L := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
  let Q := finiteNormalMean Finset.univ means
  let K := fundedRoomResidual site part owner N (fundedNegativeGram P)
  (∃ a z, z ∈ site.obs a ∧
    (L < ‖Q.field ((site.chart a).symm z)‖ ∨ ∃ k ≤ d+2,
      L < ((d+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1)
        (Q.field ∘ ((site.chart a).symm : X → M)) z‖))) ∨
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
    ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖)

/-- Solve for the negative Gram again on the very same rows. If the
two numerical tests pass, these specific fields pay the fourth stage. -/
theorem funded_fourth_room_response [DecidableEq idx]
    (total : ∀ x : M, ∑ l, part l x = 1)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (maximal : ∀ l, owner l ∈ maximalAtlas IM ∞ M)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (P : QuarticMeanField n M) (r m : ℕ) (cost : NativeGridSeedCosts) :
    ∃ means : Room → QuarticMeanField n M,
      FundedOwnerFormula site part owner N (fundedNegativeGram P) means ∧
      (¬ FundedFourthRoomExcess site part owner N P r m cost means →
        ∃ last : FundedFourthPlacement site r m cost P.field,
          (finiteNormalMean Finset.univ last.means).field = (finiteNormalMean Finset.univ means).field) := by
  obtain ⟨means,formula,reading,_,jet⟩ := funded_tensor_response site part owner N total src maximal mapped
    (fundedNegativeGram P) (fun e valid ↦ fundedNegativeGram_smooth P (ob:=e) valid)
  refine ⟨means,formula,?_⟩
  intro quiet
  let cnt := Fintype.card Room
  let name : Fin cnt ≃ Room := (Fintype.equivFin Room).symm
  let summands := fun i : Fin cnt ↦ means (name i)
  let Q := finiteNormalMean Finset.univ means
  have indexed : (finiteNormalMean Finset.univ summands).field = Q.field :=
    name.sum_comp (fun l : Room ↦ (means l).field)
  refine ⟨{count := cnt, means := summands, reading := reading, movement := ?_, strainError := ?_},indexed⟩
  · rw [indexed]
    by_contra expensive
    exact quiet (Or.inl (funded_fourth_movement_excess site r m cost Q expensive))
  intro a z hz k hk u v
  have paid := (jet a z hz u v k
    (((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖))).mpr
    (le_of_not_gt fun ex ↦ quiet (Or.inr ⟨a,z,hz,k,hk,u,v,ex⟩))
  have valid : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have hit : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  refine funded_change_component (site.chart a).open_target hit ?_ paid
  intro y hy
  exact congrArg (fun t : ℝ ↦ t - quarticPacketComponent (site.chart a) u v
    (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ summands).field) y)
    (fundedNegativeGram_component P valid u v y hy).symm

#print axioms funded_fourth_room_response

/-- Both solves use exactly the same installed charts. The second is
forced by the actual field returned by the first. -/
theorem funded_room_pair [DecidableEq idx]
    (total : ∀ x : M, ∑ l, part l x = 1)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (maximal : ∀ l, owner l ∈ maximalAtlas IM ∞ M)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (smooth : ∀ e : OpenPartialHomeomorph M X, e ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField e site.demand.val) e.target)
    (r m : ℕ) (cost : NativeGridSeedCosts) :
    ∃ means : Room → QuarticMeanField n M,
      FundedOwnerFormula site part owner N site.demand means ∧
      let cnt := Fintype.card Room
      let name : Fin cnt ≃ Room := (Fintype.equivFin Room).symm
      let summands := fun i : Fin cnt ↦ means (name i)
      let P := finiteNormalMean Finset.univ summands
      FundedPlacementTest site summands (fundedRoomResidual site part owner N site.demand) ∧
      ∃ returned : Room → QuarticMeanField n M,
        FundedOwnerFormula site part owner N (fundedNegativeGram P) returned ∧
        (¬ FundedFourthRoomExcess site part owner N P r m cost returned →
          ∃ last : FundedFourthPlacement site r m cost P.field,
            (finiteNormalMean Finset.univ last.means).field = (finiteNormalMean Finset.univ returned).field) := by
  obtain ⟨means,formula,reading,raw,jet⟩ := funded_tensor_response site part owner N total src maximal mapped
    site.demand smooth
  refine ⟨means,formula,?_⟩
  intro cnt name summands P
  refine ⟨⟨reading,?_,jet⟩,funded_fourth_room_response site part owner N total src maximal mapped P r m cost⟩
  intro a z hz u v
  rw [funded_divided_strain site]
  exact raw a z hz u v

#print axioms funded_room_pair
end FundedOwnerTensor

end CriticalEmbedding.Endpoint
end
