import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice

/-! Bound the spatial jet of a measured affine frame and its adjoint. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section FrozenAffineFramePrice

open CriticalEmbedding.Installation CriticalEmbedding.Installation.PolarGap
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation.FirstJetClass GlobalEmbedding.NormalPolar

/-- A fixed continuous linear read of a priced spatial field preserves
the original observation set and costs its operator norm. -/
theorem weighted_jet_linear_image {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (L₀ : Y₀ →L[ℝ] Z₀) (field : X₀ → Y₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ field Ω) (inside : B ⊆ Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R K : ℝ}
    (linearPrice : ‖L₀‖ ≤ K) (price : WeightedJetBound J v B field R) :
    WeightedJetBound J v B (L₀ ∘ field) (K*R) := by
  have hK : 0≤K := (norm_nonneg _).trans linearPrice
  refine ⟨mul_nonneg hK price.1,?_⟩
  intro k hk x hx
  have jet := L₀.norm_iteratedFDeriv_comp_left
    (smooth.contDiffAt (opened.mem_nhds (inside hx))) (by simp : (k:ℕ∞ω)≤∞)
  calc
    _ ≤ (v:ℝ)^k*(‖L₀‖*‖iteratedFDeriv ℝ k field x‖) :=
      mul_le_mul_of_nonneg_left jet (pow_nonneg v.property.le _)
    _ ≤ (v:ℝ)^k*(K*‖iteratedFDeriv ℝ k field x‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right linearPrice (norm_nonneg _)) (pow_nonneg v.property.le _)
    _ = K*((v:ℝ)^k*‖iteratedFDeriv ℝ k field x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price.2 k hk x hx) hK

/-- Taking the actual Hilbert adjoint costs no additional spatial fee,
including in zero-dimensional source or target spaces. -/
theorem weighted_jet_adjoint {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    (field : X₀ → Y₀ →L[ℝ] Z₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ field Ω) (inside : B ⊆ Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R : ℝ}
    (price : WeightedJetBound J v B field R) :
    WeightedJetBound J v B (fun z => (field z).adjoint) R := by
  let adj : (Y₀→L[ℝ]Z₀)≃ₗᵢ[ℝ](Z₀→L[ℝ]Y₀) := ContinuousLinearMap.adjoint
  let read := adj.toContinuousLinearEquiv.toContinuousLinearMap
  have normRead : ‖read‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖adj T‖≤1*‖T‖
    simp only [LinearIsometryEquiv.norm_map,one_mul,le_refl]
  have paid := weighted_jet_linear_image read field opened smooth inside v J normRead price
  change WeightedJetBound J v B (read ∘ field) R
  simpa only [one_mul] using paid

/-- The adjoint of a first-order output calibration acts on the right of
the actual reference frame. Its spatial price is the same affine price
as the row calibration; no derivative of an unrelated moving frame is used. -/
theorem weighted_right_adjoint_affine_frame {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    (ref : X₀ → Y₀ →L[ℝ] Z₀) (y : X₀) (L₀ : X₀ →L[ℝ] Y₀ →L[ℝ] Y₀)
    {Ω B : Set X₀} (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ ref Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R Λ : ℝ}
    (inside : B ⊆ Ω) (ball : B ⊆ Metric.closedBall y (v:ℝ))
    (price : WeightedJetBound J v B ref R) (slope : (v:ℝ)*‖L₀‖≤Λ) :
    WeightedJetBound J v B
      (fun z => (ref z).comp (ContinuousLinearMap.id ℝ Y₀+L₀ (z-y)).adjoint)
      ((1+((J:ℝ)+1)*Λ)*R) := by
  let adj : (Y₀→L[ℝ]Z₀)≃ₗᵢ[ℝ](Z₀→L[ℝ]Y₀) := ContinuousLinearMap.adjoint
  let read := adj.toContinuousLinearEquiv.toContinuousLinearMap
  let adjRef := fun z => (ref z).adjoint
  have smoothAdj : ContDiffOn ℝ ∞ adjRef Ω := read.contDiff.comp_contDiffOn smooth
  have paidAdj := weighted_jet_adjoint ref opened smooth inside v J price
  let affine := fun z : X₀ => ContinuousLinearMap.id ℝ Y₀+L₀ (z-y)
  let output := fun z => (affine z).comp (adjRef z)
  have smoothAffine : ContDiff ℝ ∞ affine :=
    contDiff_const.add (L₀.contDiff.comp (contDiff_id.sub contDiff_const))
  have smoothOutput : ContDiffOn ℝ ∞ output Ω :=
    smoothAffine.contDiffOn.clm_comp smoothAdj
  have outputPrice := weighted_affine_output_row adjRef y L₀ opened smoothAdj v J
    inside ball paidAdj slope
  have final := weighted_jet_adjoint output opened smoothOutput inside v J outputPrice
  simpa only [output,affine,adjRef,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] using final

/-- Freeze only the purchased center frame. Projection and affine
calibration remain the actual spatial functions on the original domain. -/
theorem weighted_frozen_affine_normal_frame {n₁ p₁ q₁ : ℕ}
    (projector : CriticalEmbedding.E n₁ →
      CriticalEmbedding.E p₁ →L[ℝ] CriticalEmbedding.E p₁)
    (U : CriticalEmbedding.E q₁ →L[ℝ] CriticalEmbedding.E p₁)
    (y : CriticalEmbedding.E n₁)
    (L₀ : CriticalEmbedding.E n₁ →L[ℝ]
      CriticalEmbedding.E q₁ →L[ℝ] CriticalEmbedding.E q₁)
    {Ω B : Set (CriticalEmbedding.E n₁)} (opened : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ projector Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {C G Λ : ℝ}
    (inside : B ⊆ Ω) (ball : B ⊆ Metric.closedBall y (v:ℝ))
    (price : WeightedJetBound J v B projector C)
    (framePrice : ‖U‖≤G) (slope : (v:ℝ)*‖L₀‖≤Λ) :
    WeightedJetBound J v B
      (fun z => ((projector z).comp U).comp
        (ContinuousLinearMap.id ℝ (CriticalEmbedding.E q₁)+L₀ (z-y)).adjoint)
      ((1+((J:ℝ)+1)*Λ)*(G*C)) := by
  let read : (CriticalEmbedding.E p₁→L[ℝ]CriticalEmbedding.E p₁)→L[ℝ]
      (CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁) :=
    (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E q₁)
      (CriticalEmbedding.E p₁) (CriticalEmbedding.E p₁)).flip U
  have normRead : ‖read‖≤G := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans framePrice)
    intro P
    change ‖P.comp U‖≤G*‖P‖
    calc
      _≤‖P‖*‖U‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖P‖*G:=mul_le_mul_of_nonneg_left framePrice (norm_nonneg _)
      _=G*‖P‖:=mul_comm _ _
  have refPrice := weighted_jet_linear_image read projector opened smooth inside v J normRead price
  have refSmooth : ContDiffOn ℝ ∞ (fun z => (projector z).comp U) Ω :=
    smooth.clm_comp contDiffOn_const
  exact weighted_right_adjoint_affine_frame (fun z => (projector z).comp U)
    y L₀ opened refSmooth v J inside ball refPrice slope

/-- First-derivative coercivity buys the projector price before the
observation width, actual position, purchased center frame, and affine
calibration are supplied. The complete frame retains all native columns. -/
theorem exists_weighted_frozen_affine_frame_price (n₁ p₁ q₁ J : ℕ)
    (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    ∃ C>0,∀ (v : {s:ℝ // 0<s}) (Ω B : Set (CriticalEmbedding.E n₁))
      (opened : IsOpen Ω) (inside : B⊆Ω) (F₀ : CriticalEmbedding.E n₁→CriticalEmbedding.E p₁),
      ContDiffOn ℝ ∞ F₀ Ω → (∀ z∈Ω,Injective (fderiv ℝ F₀ z)) →
      (∀ z∈B,∀ t:CriticalEmbedding.E n₁,a*‖t‖≤‖fderiv ℝ F₀ z t‖) →
      WeightedJetBound J v B (fderiv ℝ F₀) P →
      ∀ (U : CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁) (G : ℝ), ‖U‖≤G →
      ∀ (y : CriticalEmbedding.E n₁), B⊆Metric.closedBall y (v:ℝ) →
      ∀ (L₀ : CriticalEmbedding.E n₁→L[ℝ]
        CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E q₁) (Λ : ℝ),
      (v:ℝ)*‖L₀‖≤Λ →
      WeightedJetBound J v B
        (fun z => ((firstJetNormal (fderiv ℝ F₀ z)).starProjection.comp U).comp
          (ContinuousLinearMap.id ℝ (CriticalEmbedding.E q₁)+L₀ (z-y)).adjoint)
        ((1+((J:ℝ)+1)*Λ)*(G*C)) := by
  obtain ⟨C,hC,buy⟩ := exists_weighted_frozen_projection_price n₁ p₁ J a P ha hP
  refine ⟨C,hC,?_⟩
  intro v Ω B opened inside F₀ smooth inject lower slopes U G framePrice y ball L₀ Λ slope
  have projectorPrice := buy v Ω B opened inside F₀ smooth inject lower slopes
  have smoothFirst := smooth.fderiv_of_isOpen opened (m:=∞) (by simp)
  have smoothProjector := smooth_normed_frame_normal_projection
    (fderiv ℝ F₀) smoothFirst inject
  exact weighted_frozen_affine_normal_frame
    (fun z => (firstJetNormal (fderiv ℝ F₀ z)).starProjection) U y L₀ opened
    smoothProjector v J inside ball ⟨projectorPrice.2.1,projectorPrice.2.2⟩ framePrice slope

#print axioms weighted_jet_linear_image
#print axioms weighted_jet_adjoint
#print axioms weighted_right_adjoint_affine_frame
#print axioms weighted_frozen_affine_normal_frame
#print axioms exists_weighted_frozen_affine_frame_price


/-- The affine frame slope is paid from the same measured row jet and
the same metric right inverse used to calibrate the row. -/
theorem weighted_affine_slope_from_measured_jet {X₀ S₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]
    (metric : S₀≃L[ℝ]StrongDual ℝ S₀) (ref measured : X₀→S₀→L[ℝ]Y₀)
    (y:X₀) (L₀:X₀→L[ℝ]Y₀→L[ℝ]Y₀)
    {Ω B:Set X₀} (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ ref Ω)
    (v:{s:ℝ // 0<s}) (J:ℕ) {K R M₀:ℝ} (hy:y∈B)
    (inside:B⊆Ω) (ball:B⊆Metric.closedBall y (v:ℝ))
    (price:WeightedJetBound (max 1 J) v B ref R)
    (early:FullMetricRowJetPrice metric J K (ref y))
    (first:(v:ℝ)*‖fderiv ℝ measured y‖≤M₀)
    (jets:fderiv ℝ (fun z=>(ContinuousLinearMap.id ℝ Y₀+L₀ (z-y)).comp (ref z)) y=
      fderiv ℝ measured y) :
    (v:ℝ)*‖L₀‖≤(M₀+R)*K := by
  let inv:=metricRowRightInverse metric (ref y)
  let difference:=fderiv ℝ measured y-fderiv ℝ ref y
  have exactSlope:∀ ξ,L₀ ξ=(difference ξ).comp inv :=
    (weighted_calibrated_row_of_measured_jet metric ref measured y L₀ opened smooth
      v J hy inside ball price early first jets).1
  have normSlope:‖L₀‖≤‖difference‖*‖inv‖:=by
    apply L₀.opNorm_le_bound (by positivity)
    intro ξ
    calc
      ‖L₀ ξ‖=‖(difference ξ).comp inv‖:=congrArg norm (exactSlope ξ)
      _≤‖difference ξ‖*‖inv‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _≤(‖difference‖*‖ξ‖)*‖inv‖:=
        mul_le_mul_of_nonneg_right (difference.le_opNorm ξ) (norm_nonneg _)
      _=(‖difference‖*‖inv‖)*‖ξ‖:=by ring
  have refFirst:(v:ℝ)*‖fderiv ℝ ref y‖≤R:=by
    simpa only [pow_one,norm_iteratedFDeriv_one] using
      price.2 1 (le_max_left 1 J) y hy
  have diffPrice:(v:ℝ)*‖difference‖≤M₀+R:=by
    calc
      _≤(v:ℝ)*(‖fderiv ℝ measured y‖+‖fderiv ℝ ref y‖):=
        mul_le_mul_of_nonneg_left (norm_sub_le (fderiv ℝ measured y) (fderiv ℝ ref y)) v.property.le
      _≤M₀+R:=by rw [mul_add]; exact add_le_add first refFirst
  calc
    (v:ℝ)*‖L₀‖≤(v:ℝ)*(‖difference‖*‖inv‖):=
      mul_le_mul_of_nonneg_left normSlope v.property.le
    _=((v:ℝ)*‖difference‖)*‖inv‖:=(mul_assoc _ _ _).symm
    _≤(M₀+R)*K:=mul_le_mul diffPrice early.2.2.1 (norm_nonneg _)
      ((mul_nonneg v.property.le (norm_nonneg difference)).trans diffPrice)

#print axioms weighted_affine_slope_from_measured_jet

end FrozenAffineFramePrice

#print axioms weighted_jet_linear_image
#print axioms weighted_jet_adjoint
#print axioms weighted_right_adjoint_affine_frame
#print axioms weighted_frozen_affine_normal_frame
#print axioms exists_weighted_frozen_affine_frame_price
#print axioms weighted_affine_slope_from_measured_jet

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
