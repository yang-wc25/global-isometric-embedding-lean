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

/-- The Hilbert adjoint preserves the weighted bound in both directions.
As a linear isometric equivalence it preserves every iterated derivative
norm, even without a smoothness assumption on the field. -/
theorem weighted_jet_adjoint_iff {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    (field : X₀ → Y₀ →L[ℝ] Z₀) {B : Set X₀}
    (v : {s : ℝ // 0<s}) (J : ℕ) {R : ℝ} :
    WeightedJetBound J v B (fun z => (field z).adjoint) R ↔
      WeightedJetBound J v B field R := by
  let adj : (Y₀→L[ℝ]Z₀)≃ₗᵢ[ℝ](Z₀→L[ℝ]Y₀) := ContinuousLinearMap.adjoint
  have same (k : ℕ) (x : X₀) :
      ‖iteratedFDeriv ℝ k (fun z => (field z).adjoint) x‖ =
        ‖iteratedFDeriv ℝ k field x‖ :=
    adj.norm_iteratedFDeriv_comp_left field x k
  constructor <;> intro paid <;> refine ⟨paid.1, ?_⟩ <;> intro k hk x hx
  · rw [← same k x]
    exact paid.2 k hk x hx
  · rw [same k x]
    exact paid.2 k hk x hx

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
  clear opened smooth inside
  exact (weighted_jet_adjoint_iff (B := B) (R := R) field v J).2 price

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
  let adjRef := fun z => (ref z).adjoint
  have smoothAdj : ContDiffOn ℝ ∞ adjRef Ω := adj.contDiff.comp_contDiffOn smooth
  have paidAdj := (weighted_jet_adjoint_iff (B := B) (R := R) ref v J).2 price
  let affine := fun z : X₀ => ContinuousLinearMap.id ℝ Y₀+L₀ (z-y)
  let output := fun z => (affine z).comp (adjRef z)
  have outputPrice := weighted_affine_output_row adjRef y L₀ opened smoothAdj v J
    inside ball paidAdj slope
  have final := (weighted_jet_adjoint_iff (B := B) (R := (1+((J:ℝ)+1)*Λ)*R)
    output v J).2 outputPrice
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
  let inv := metricRowRightInverse metric (ref y)
  have refJet := (smooth.contDiffAt (opened.mem_nhds (inside hy))).differentiableAt (by simp)
  have refFirst : (v:ℝ)*‖fderiv ℝ ref y‖ ≤ R := by
    simpa only [pow_one,norm_iteratedFDeriv_one] using price.2 1 (le_max_left 1 J) y hy
  have nonneg : 0 ≤ (v:ℝ) := dist_nonneg.trans (Metric.mem_closedBall.mp (ball hy))
  exact (affine_row_slope_of_right_inverse ref measured y L₀ inv
    early.2.1 early.2.2.1 refJet (v:ℝ) nonneg refFirst first jets).2

#print axioms weighted_affine_slope_from_measured_jet

end FrozenAffineFramePrice

#print axioms weighted_jet_linear_image
#print axioms weighted_jet_adjoint_iff
#print axioms weighted_jet_adjoint
#print axioms weighted_right_adjoint_affine_frame
#print axioms weighted_frozen_affine_normal_frame
#print axioms exists_weighted_frozen_affine_frame_price
#print axioms weighted_affine_slope_from_measured_jet

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
