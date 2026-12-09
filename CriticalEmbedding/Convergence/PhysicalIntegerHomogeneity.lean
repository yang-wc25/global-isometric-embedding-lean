import CriticalEmbedding.Convergence.PhysicalIntegerFeedback

/-!
# Unit-source prices for the same actual integer packet

An existential adjugate price chosen after the forcing size is not a
uniform price for all iterations. Fix the unit-source solve first, then
scale its actual covectors, normal coefficients and placed fields. The
reference, carrier, compact support and physical slope stay fixed.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Endpoint Smoothing

private theorem integerSource_norm_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (v : V) : ‖r • v‖ = |r| * ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs]

theorem integerModeNativePrice_source_smul (w δ : ℝ) (grade : ℕ) (value velocity r : ℝ) :
    integerModeNativePrice w δ grade (|r| * value) (|r| * velocity) =
      |r| * integerModeNativePrice w δ grade value velocity := by
  unfold integerModeNativePrice
  by_cases h : value ≤ integerModeWidthCost w δ grade * velocity
  · have hr : |r| * value ≤ integerModeWidthCost w δ grade * (|r| * velocity) :=
      (mul_le_mul_of_nonneg_left h (abs_nonneg r)).trans_eq (by ring)
    rw [max_eq_right h,max_eq_right hr]
    ring
  · have hr : integerModeWidthCost w δ grade * (|r| * velocity) ≤ |r| * value := by
      calc
        _ = |r| * (integerModeWidthCost w δ grade * velocity) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg r)
    rw [max_eq_left (le_of_not_ge h),max_eq_left hr]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))

/-- Values and every native velocity row scale by the same source
amplitude, including the unweighted first derivative. -/
theorem nativePacketBound_source_smul {e : OpenPartialHomeomorph M X}
    (he : e ∈ maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target)
    {F : M → Y} (smooth : ContMDiff IM IY ∞ F) {grade : ℕ} {δ P : ℝ}
    (bound : NativePacketBound e z grade δ F P) (r : ℝ) :
    NativePacketBound e z grade δ (r • F) (|r| * P) := by
  constructor
  · change ‖r • F (e.symm z)‖ ≤ _
    rw [integerSource_norm_smul]
    exact mul_le_mul_of_nonneg_left bound.1 (abs_nonneg r)
  · intro k hk
    have localSmooth : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) e.target :=
      (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    have reg : ContDiffAt ℝ (k+1 : ℕ) (F ∘ (e.symm : X → M)) z :=
      (localSmooth.contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
    have rep : (r • F) ∘ (e.symm : X → M) = r • (F ∘ (e.symm : X → M)) := rfl
    rw [iteratedFDerivWithin_of_isOpen (k+1) e.open_target hz,rep,
      iteratedFDeriv_const_smul_apply reg,integerSource_norm_smul]
    have row := bound.2 k hk
    rw [iteratedFDerivWithin_of_isOpen (k+1) e.open_target hz] at row
    calc
      _ = |r| * (δ^k*‖iteratedFDeriv ℝ (k+1) (F ∘ (e.symm : X → M)) z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left row (abs_nonneg r)

/-- The derivative of the metric path is linear in the actual
displacement while keeping the physical reference fixed. -/
theorem quartic_path_deriv_source_smul (G F : M → Y)
    (hG : ContMDiff IM IY ∞ G) (hF : ContMDiff IM IY ∞ F) (r : ℝ)
    (e : OpenPartialHomeomorph M X) (a b z : X) :
    deriv (fun t : ℝ ↦ quarticPacketComponent e a b
      (inducedMetric (I := IM) (fun x ↦ G x+t • (r • F) x)) z) 0 =
      r*deriv (fun t : ℝ ↦ quarticPacketComponent e a b
        (inducedMetric (I := IM) (fun x ↦ G x+t • F x)) z) 0 := by
  dsimp only [quarticPacketComponent,chartBilinCoefficient,materialTensorComponent]
  rw [deriv_actual_metric_path G (r • F) hG (contMDiff_const_rescale F hF r),
    deriv_actual_metric_path G F hG hF]
  let x := e.symm z
  let v := inverseChartTangent e z a
  let w := inverseChartTangent e z b
  change inner ℝ (actualVelocity (I := IM) G x v) (actualVelocity (I := IM) (r • F) x w) +
      inner ℝ (actualVelocity (I := IM) (r • F) x v) (actualVelocity (I := IM) G x w) =
      r * (inner ℝ (actualVelocity (I := IM) G x v) (actualVelocity (I := IM) F x w) +
        inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) G x w))
  have vel : actualVelocity (I := IM) (r • F) x = r • actualVelocity (I := IM) F x :=
    ambientDerivative_const_rescale F hF r x
  rw [vel]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem integerSource_transport_smul (carrier T : X → ℂ) (w r : ℝ) :
    (fun y ↦ w*(carrier y*((r : ℂ)*T y)).re) =
      r • (fun y ↦ w*(carrier y*T y).re) := by
  funext y
  change w*(carrier y*((r : ℂ)*T y)).re = r*(w*(carrier y*T y).re)
  rw [show carrier y*((r : ℂ)*T y) = (r : ℂ)*(carrier y*T y) by ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- Both members of the actual placed packet scale. The normal and
tangent reference remain untouched, and the charge is exactly |r|
times the fee already selected for the unit source. Zero is allowed. -/
def scaledPlacedIntegerMode {G : M → Y} (hG : ContMDiff IM IY ∞ G)
    {e : OpenPartialHomeomorph M X} (he : e ∈ maximalAtlas IM ∞ M)
    {Ω Z K : Set X} (openΩ : IsOpen Ω) (hZ : Z ⊆ Ω) (hΩ : Ω ⊆ e.target)
    {σ w : ℝ} {grade : ℕ} {value velocity errorFee : ℝ}
    {carrier : X → ℂ} {principal transport : X → X → X → ℂ} {UR UI : X → Y}
    (packet : PlacedIntegerMode G e Ω Z K σ w grade value velocity errorFee carrier principal transport UR UI)
    (r : ℝ) :
    PlacedIntegerMode G e Ω Z K σ w grade (|r| * value) (|r| * velocity) (|r| * errorFee)
      carrier (fun a b y ↦ (r : ℂ)*principal a b y) (fun a b y ↦ (r : ℂ)*transport a b y)
      (r • UR) (r • UI) := by
  classical
  let real := r • packet.mode.realField
  let imag := r • packet.mode.imagField
  have placement (F : M → Y) (U : X → Y)
      (placed : F = e.source.indicator (Ω.indicator U ∘ (e : M → X))) :
      r • F = e.source.indicator (Ω.indicator (r • U) ∘ (e : M → X)) := by
    rw [placed]
    funext x
    by_cases hx : x ∈ e.source <;> by_cases hy : e x ∈ Ω <;>
      simp [Set.indicator,hx,hy,Function.comp_apply,Pi.smul_apply]
  have support (F : M → Y) : tsupport (r • F) ⊆ tsupport F := by
    apply closure_mono
    intro x hx
    change F x ≠ 0
    intro zero
    apply hx
    change r • F x = 0
    rw [zero,smul_zero]
  refine ⟨⟨real,imag,contMDiff_const_rescale _ packet.mode.realSmooth r⟩,
    placement _ _ packet.realPlacement,placement _ _ packet.imagPlacement,
    contMDiff_const_rescale _ packet.imagSmooth r,
    (support _).trans packet.realSupport,(support _).trans packet.imagSupport,?_,?_,?_,?_⟩
  · intro δ hδ z hz
    rw [integerModeNativePrice_source_smul]
    have paid := packet.sampled δ hδ z hz
    exact ⟨nativePacketBound_source_smul he (hΩ (hZ hz)) packet.mode.realSmooth paid.1 r,
      nativePacketBound_source_smul he (hΩ (hZ hz)) packet.imagSmooth paid.2 r⟩
  · intro a b
    rw [integerSource_transport_smul]
    exact (packet.transportRegular a b).const_smul r
  · intro δ hδ a b k hk z hz
    have reg : ContDiffAt ℝ k (fun y ↦ w*(carrier y*transport a b y).re) z :=
      ((packet.transportRegular a b).contDiffAt (openΩ.mem_nhds (hZ hz))).of_le (by simp)
    rw [integerSource_transport_smul,iteratedFDeriv_const_smul_apply reg,integerSource_norm_smul]
    calc
      _ = |r| * (δ^k*‖iteratedFDeriv ℝ k (fun y ↦ w*(carrier y*transport a b y).re) z‖) := by ring
      _ ≤ |r| * ((integerModeWidthCost w δ grade*errorFee)*(‖a‖*‖b‖)) :=
        mul_le_mul_of_nonneg_left (packet.transportBound δ hδ a b k hk z hz) (abs_nonneg r)
      _ = _ := by ring
  · intro z hz a b
    refine ⟨(packet.metric z hz a b).1,?_⟩
    intro γ
    have original := (packet.metric z hz a b).2
    change (carrier z)⁻¹ *
      (Complex.ofReal (deriv (γ (r • packet.mode.realField)) (0 : ℝ)) +
        Complex.I * Complex.ofReal (deriv (γ (r • packet.mode.imagField)) (0 : ℝ))) = _
    have rescale (U : M → Y) (hU : ContMDiff IM IY ∞ U) :
        deriv (γ (r • U)) (0 : ℝ) = r * deriv (γ U) (0 : ℝ) :=
      quartic_path_deriv_source_smul G U hG hU r e a b z
    rw [rescale _ packet.mode.realSmooth,rescale _ packet.imagSmooth]
    push_cast
    calc
      _ = (r : ℂ)*((carrier z)⁻¹ *
        (Complex.ofReal (deriv (γ packet.mode.realField) (0 : ℝ)) +
          Complex.I * Complex.ofReal (deriv (γ packet.mode.imagField) (0 : ℝ)))) := by ring
      _ = _ := by rw [original]; ring

section ActualEnvelope
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {q : ℕ}

private theorem integerMixedStress_source_smul (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ b : StrongDual ℝ X) (r : ℝ) :
    mixedStressCovector j ξ (r • b) = r • mixedStressCovector j ξ b := by
  unfold mixedStressCovector
  rw [map_smul]
  ext v
  exact map_smul ξ r (((contractionKernelCovectorOperator j.toLinearMap) b) v)

private theorem integerMetricCoefficient_source_smul (H : S ≃L[ℝ] StrongDual ℝ S)
    (B : S →L[ℝ] E q) (T : StrongDual ℝ S) (r : ℝ) :
    metricRowCoefficient H B (r • T) = r • metricRowCoefficient H B T := by
  ext v
  rfl

/-- One real envelope of the actual physical inverse. The sign is -1
for the real normal coefficient and +1 for the imaginary coefficient. -/
def integerCarrierEnvelopeAt (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] E q)
    (frame : E q →L[ℝ] Y) (strength : E q →L[ℝ] E q) («D» : X →L[ℝ] Y)
    (μ w sign : ℝ) (tangent normal : X) (source : StrongDual ℝ S) : Y :=
  freeGramRightInverse «D» ((μ*w) • tangent) + frame (strength
    ((InnerProductSpace.toDual ℝ (E q)).symm (metricRowCoefficient H B
      (sign • mixedStressCovector j ξ ((InnerProductSpace.toDual ℝ X) normal) - (1/2 : ℝ) • source))))

/-- All parts of the position are homogeneous in the same source.
The physical Gram inverse and the chosen metric right inverse are fixed. -/
theorem integerCarrierEnvelopeAt_source_smul (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] E q)
    (frame : E q →L[ℝ] Y) (strength : E q →L[ℝ] E q) («D» : X →L[ℝ] Y)
    (μ w sign : ℝ) (tangent normal : X) (source : StrongDual ℝ S) (r : ℝ) :
    integerCarrierEnvelopeAt j ξ H B frame strength «D» μ w sign
      (r • tangent) (r • normal) (r • source) =
      r • integerCarrierEnvelopeAt j ξ H B frame strength «D» μ w sign tangent normal source := by
  have forcing (T : StrongDual ℝ S) :
      sign • (r • T) - (1/2 : ℝ) • (r • source) =
        r • (sign • T - (1/2 : ℝ) • source) := by
    ext v
    change sign * (r * T v) - (1/2 : ℝ) * (r * source v) =
      r * (sign * T v - (1/2 : ℝ) * source v)
    ring
  unfold integerCarrierEnvelopeAt
  rw [smul_comm (μ*w) r]
  simp only [map_smul,integerMixedStress_source_smul]
  rw [forcing,integerMetricCoefficient_source_smul]
  simp only [map_smul,smul_add]

/-- The two envelopes use the very covectors selected by Function.invFun
in the mixed-carrier producer, with its original actual metric H. -/
def integerCarrierEnvelopes (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : X → StrongDual ℝ X) (H : X → S ≃L[ℝ] StrongDual ℝ S)
    (B : X → S →L[ℝ] E q) (frame : X → E q →L[ℝ] Y)
    (strength : X → E q →L[ℝ] E q) (G : X → Y) (μ w : ℝ)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) : (X → Y) × (X → Y) :=
  let C := integerReturnCovectors B (fun y ↦ normedMixedStressPencil j (B y) (ξ y)) T
  (fun y ↦ integerCarrierEnvelopeAt j (ξ y) (H y) (B y) (frame y) (strength y) (fderiv ℝ G y)
      μ w (-1) (C.1 y) (C.2 y) (T.1 y),
   fun y ↦ integerCarrierEnvelopeAt j (ξ y) (H y) (B y) (frame y) (strength y) (fderiv ℝ G y)
      μ w 1 (C.2 y) (C.1 y) (T.2 y))

theorem integerCarrierEnvelopes_source_smul (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : X → StrongDual ℝ X) (H : X → S ≃L[ℝ] StrongDual ℝ S)
    (B : X → S →L[ℝ] E q) (frame : X → E q →L[ℝ] Y)
    (strength : X → E q →L[ℝ] E q) (G : X → Y) (μ w : ℝ)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) (r : ℝ) {z : X}
    (bij : Function.Bijective (normedMixedStressPencil j (B z) (ξ z))) :
    (integerCarrierEnvelopes j ξ H B frame strength G μ w (r • T)).1 z =
      r • (integerCarrierEnvelopes j ξ H B frame strength G μ w T).1 z ∧
    (integerCarrierEnvelopes j ξ H B frame strength G μ w (r • T)).2 z =
      r • (integerCarrierEnvelopes j ξ H B frame strength G μ w T).2 z := by
  have cov := integerReturnCovectors_smul B (fun y ↦ normedMixedStressPencil j (B y) (ξ y)) T r bij
  dsimp only [integerCarrierEnvelopes]
  rw [cov.1,cov.2]
  exact ⟨integerCarrierEnvelopeAt_source_smul j _ _ _ _ _ _ μ w (-1) _ _ _ r,
    integerCarrierEnvelopeAt_source_smul j _ _ _ _ _ _ μ w 1 _ _ _ r⟩

end ActualEnvelope

/-- Real and imaginary coordinates of the original complex modulation. -/
def integerModulatedPositions (carrier : X → ℂ) (P Q : X → Y) : (X → Y) × (X → Y) :=
  (fun y ↦ WithLp.toLp 2 (fun i : Fin (criticalDim n) ↦
      (carrier y*((P y i : ℂ)+Complex.I*(Q y i : ℂ))).re),
   fun y ↦ WithLp.toLp 2 (fun i : Fin (criticalDim n) ↦
      (carrier y*((P y i : ℂ)+Complex.I*(Q y i : ℂ))).im))

theorem integerModulatedPositions_source_smul (carrier : X → ℂ) (P Q : X → Y) (r : ℝ) :
    integerModulatedPositions carrier (r • P) (r • Q) = r • integerModulatedPositions carrier P Q := by
  apply Prod.ext
  · funext y
    ext i
    change (carrier y*((r*P y i : ℝ)+Complex.I*(r*Q y i : ℝ))).re =
      r*(carrier y*((P y i : ℂ)+Complex.I*(Q y i : ℂ))).re
    push_cast
    rw [show carrier y*((r : ℂ)*(P y i : ℂ)+Complex.I*((r : ℂ)*(Q y i : ℂ))) =
      (r : ℂ)*(carrier y*((P y i : ℂ)+Complex.I*(Q y i : ℂ))) by ring]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · funext y
    ext i
    change (carrier y*((r*P y i : ℝ)+Complex.I*(r*Q y i : ℝ))).im =
      r*(carrier y*((P y i : ℂ)+Complex.I*(Q y i : ℂ))).im
    push_cast
    rw [show carrier y*((r : ℂ)*(P y i : ℂ)+Complex.I*((r : ℂ)*(Q y i : ℂ))) =
      (r : ℂ)*(carrier y*((P y i : ℂ)+Complex.I*(Q y i : ℂ))) by ring]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

/-- Pointwise envelope agreement is enough on the open placement set;
the inverse need not be defined or homogeneous beyond its true guard. -/
theorem integerModulatedPositions_source_smul_at (carrier : X → ℂ)
    (P Q P' Q' : X → Y) (r : ℝ) {z : X} (hP : P' z = r • P z) (hQ : Q' z = r • Q z) :
    (integerModulatedPositions carrier P' Q').1 z = r • (integerModulatedPositions carrier P Q).1 z ∧
    (integerModulatedPositions carrier P' Q').2 z = r • (integerModulatedPositions carrier P Q).2 z := by
  have real := congrArg (fun F : (X → Y) × (X → Y) ↦ F.1 z)
    (integerModulatedPositions_source_smul carrier P Q r)
  have imag := congrArg (fun F : (X → Y) × (X → Y) ↦ F.2 z)
    (integerModulatedPositions_source_smul carrier P Q r)
  dsimp only [integerModulatedPositions] at real imag ⊢
  rw [hP,hQ]
  exact ⟨real,imag⟩

/-- Zero extension along the original chart commutes with this exact
pointwise scaling, including points outside the compact carrier body. -/
theorem integerPlacement_source_smul (e : OpenPartialHomeomorph M X) (Ω : Set X)
    (U V : X → Y) (r : ℝ) (same : EqOn V (r • U) Ω) :
    e.source.indicator (Ω.indicator V ∘ (e : M → X)) =
      r • e.source.indicator (Ω.indicator U ∘ (e : M → X)) := by
  classical
  funext x
  by_cases hx : x ∈ e.source
  · by_cases hy : e x ∈ Ω
    · simp only [Set.indicator_of_mem hx,Function.comp_apply,Set.indicator_of_mem hy,Pi.smul_apply]
      exact same hy
    · simp [Set.indicator_of_mem hx,Function.comp_apply,Set.indicator_of_notMem hy]
  · simp [Set.indicator_of_notMem hx]

/-- Normalize a positive majorant before invoking the existential
single-step price. The resulting global fields are precisely the fields
of the original source, not another pair with comparable norms. -/
theorem integerCarrier_normalized_placement {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : X → StrongDual ℝ X)
    (H : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] E q)
    (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q) (G : X → Y)
    (μ w : ℝ) (carrier : X → ℂ) (e : OpenPartialHomeomorph M X) (Ω : Set X)
    (invert : ∀ z ∈ Ω, Function.Bijective (normedMixedStressPencil j (B z) (ξ z)))
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) {u : ℝ} (hu : 0 < u) :
    let unit := integerCarrierEnvelopes j ξ H B frame strength G μ w (u⁻¹ • T)
    let actual := integerCarrierEnvelopes j ξ H B frame strength G μ w T
    let localUnit := integerModulatedPositions carrier unit.1 unit.2
    let localActual := integerModulatedPositions carrier actual.1 actual.2
    e.source.indicator (Ω.indicator localActual.1 ∘ (e : M → X)) =
      u • e.source.indicator (Ω.indicator localUnit.1 ∘ (e : M → X)) ∧
    e.source.indicator (Ω.indicator localActual.2 ∘ (e : M → X)) =
      u • e.source.indicator (Ω.indicator localUnit.2 ∘ (e : M → X)) := by
  intro unit actual localUnit localActual
  have restore : u • (u⁻¹ • T) = T := by rw [smul_smul,mul_inv_cancel₀ hu.ne',one_smul]
  have positions (z : X) (hz : z ∈ Ω) :
      localActual.1 z = u • localUnit.1 z ∧ localActual.2 z = u • localUnit.2 z := by
    have envelopes := integerCarrierEnvelopes_source_smul j ξ H B frame strength G μ w
      (u⁻¹ • T) u (invert z hz)
    rw [restore] at envelopes
    exact integerModulatedPositions_source_smul_at carrier unit.1 unit.2 actual.1 actual.2 u
      envelopes.1 envelopes.2
  exact ⟨integerPlacement_source_smul e Ω _ _ u (fun z hz ↦ (positions z hz).1),
    integerPlacement_source_smul e Ω _ _ u (fun z hz ↦ (positions z hz).2)⟩

/-- Change only the local representatives on their true guard. This keeps
the already constructed global pair and all of its native budgets. -/
def reexpressPlacedIntegerMode {G : M → Y} {e : OpenPartialHomeomorph M X}
    {Ω Z K : Set X} (openΩ : IsOpen Ω) (sample : Z ⊆ Ω)
    {σ w : ℝ} {grade : ℕ} {value velocity errorFee : ℝ}
    {carrier : X → ℂ} {principal transport principal' transport' : X → X → X → ℂ}
    {UR UI UR' UI' : X → Y}
    (packet : PlacedIntegerMode G e Ω Z K σ w grade value velocity errorFee carrier principal transport UR UI)
    (realEq : EqOn UR' UR Ω) (imagEq : EqOn UI' UI Ω)
    (principalEq : ∀ a b, EqOn (principal' a b) (principal a b) Ω)
    (transportEq : ∀ a b, EqOn (transport' a b) (transport a b) Ω) :
    PlacedIntegerMode G e Ω Z K σ w grade value velocity errorFee carrier principal' transport' UR' UI' := by
  have placed (U V : X → Y) (same : EqOn V U Ω) :
      e.source.indicator (Ω.indicator V ∘ (e : M → X)) =
        e.source.indicator (Ω.indicator U ∘ (e : M → X)) := by
    simpa only [one_smul] using integerPlacement_source_smul e Ω U V 1
      (by simpa only [one_smul] using same)
  have errorEq (a b : X) : EqOn (fun y ↦ w*(carrier y*transport' a b y).re)
      (fun y ↦ w*(carrier y*transport a b y).re) Ω := by
    intro y hy
    exact congrArg (fun t : ℂ ↦ w*(carrier y*t).re) (transportEq a b hy)
  refine ⟨packet.mode,packet.realPlacement.trans (placed _ _ realEq).symm,
    packet.imagPlacement.trans (placed _ _ imagEq).symm,packet.imagSmooth,
    packet.realSupport,packet.imagSupport,packet.sampled,?_,?_,?_⟩
  · intro a b
    exact (packet.transportRegular a b).congr (errorEq a b)
  · intro δ hδ a b k hk z hz
    rw [(((errorEq a b).eventuallyEq_of_mem (openΩ.mem_nhds (sample hz))).iteratedFDeriv ℝ k).eq_of_nhds]
    exact packet.transportBound δ hδ a b k hk z hz
  · intro z hz a b
    refine ⟨(packet.metric z hz a b).1,?_⟩
    rw [principalEq a b hz,transportEq a b hz]
    exact (packet.metric z hz a b).2

/-- Scaling the actual source scales its principal on every tensor slot. -/
theorem integerReturnPrincipal_source_smul {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) (r : ℝ) (a b z : X) :
    integerReturnPrincipal j (r • T) a b z = (r : ℂ)*integerReturnPrincipal j T a b z := by
  unfold integerReturnPrincipal
  change ((r*T.1 z _ : ℝ) : ℂ)+Complex.I*((r*T.2 z _ : ℝ) : ℂ) = _
  push_cast
  ring

/-- The LC transport reads the germ of both real covectors. No
homogeneity of the possibly singular inverse outside Ω is required. -/
theorem integerPacketLC_source_smul_germ (G : M → Y) (e : OpenPartialHomeomorph M X)
    (CR CI DR DI : X → X) (r : ℝ) {z : X}
    (real : DR =ᶠ[𝓝 z] r • CR) (imag : DI =ᶠ[𝓝 z] r • CI) (a b : X) :
    integerPacketLC G e DR DI a b z = (r : ℂ)*integerPacketLC G e CR CI a b z := by
  have form (C «D» : X → X) (germ : «D» =ᶠ[𝓝 z] r • C) :
      packetLeviCivitaForm (G ∘ (e.symm : X → M)) «D» z a b =
        r*packetLeviCivitaForm (G ∘ (e.symm : X → M)) C z a b := by
    have der : fderiv ℝ «D» z = r • fderiv ℝ C z := by
      rw [germ.fderiv_eq,fderiv_const_smul_field] <;> rfl
    have val : «D» z = r • C z := germ.eq_of_nhds
    change inner ℝ (fderiv ℝ «D» z a) b + inner ℝ (fderiv ℝ «D» z b) a - 2*inner ℝ _ («D» z) =
      r*(inner ℝ (fderiv ℝ C z a) b + inner ℝ (fderiv ℝ C z b) a - 2*inner ℝ _ (C z))
    rw [der,val]
    simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
    ring
  unfold integerPacketLC
  rw [form CR DR real,form CI DI imag]
  push_cast
  ring

/-- Restore the actual original source after selecting the unit-source
packet. Its declared principal, LC transport and local real/imaginary
positions are the explicit original-source formulas, with the same H. -/
def restoredIntegerUnitPacket {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : X → StrongDual ℝ X)
    (H : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] E q)
    (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    (G : M → Y) (smooth : ContMDiff IM IY ∞ G)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {Ω Z K : Set X} (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) (chart : Ω ⊆ e.target)
    (invert : ∀ z ∈ Ω, Function.Bijective (normedMixedStressPencil j (B z) (ξ z)))
    (μ w : ℝ) (grade : ℕ) (value velocity errorFee : ℝ) (carrier : X → ℂ)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) {u : ℝ} (hu : 0 < u) :
    let localG := G ∘ (e.symm : X → M)
    let mixed := fun z ↦ normedMixedStressPencil j (B z) (ξ z)
    let unitT := u⁻¹ • T
    let unitC := integerReturnCovectors B mixed unitT
    let actualC := integerReturnCovectors B mixed T
    let unitPQ := integerCarrierEnvelopes j ξ H B frame strength localG μ w unitT
    let actualPQ := integerCarrierEnvelopes j ξ H B frame strength localG μ w T
    let unitPosition := integerModulatedPositions carrier unitPQ.1 unitPQ.2
    let actualPosition := integerModulatedPositions carrier actualPQ.1 actualPQ.2
    PlacedIntegerMode G e Ω Z K μ w grade value velocity errorFee carrier
      (integerReturnPrincipal j unitT) (integerPacketLC G e unitC.1 unitC.2) unitPosition.1 unitPosition.2 →
    PlacedIntegerMode G e Ω Z K μ w grade (u*value) (u*velocity) (u*errorFee) carrier
      (integerReturnPrincipal j T) (integerPacketLC G e actualC.1 actualC.2)
      actualPosition.1 actualPosition.2 := by
  intro localG mixed unitT unitC actualC unitPQ actualPQ unitPosition actualPosition packet
  let scaled := scaledPlacedIntegerMode smooth he openΩ sample chart packet u
  have price : PlacedIntegerMode G e Ω Z K μ w grade (u*value) (u*velocity) (u*errorFee) carrier
      (fun a b z ↦ (u : ℂ)*integerReturnPrincipal j unitT a b z)
      (fun a b z ↦ (u : ℂ)*integerPacketLC G e unitC.1 unitC.2 a b z)
      (u • unitPosition.1) (u • unitPosition.2) := by
    simpa only [abs_of_pos hu] using scaled
  have restore : u • unitT = T := by
    dsimp only [unitT]
    rw [smul_smul,mul_inv_cancel₀ hu.ne',one_smul]
  have cov (z : X) (hz : z ∈ Ω) : actualC.1 z = u • unitC.1 z ∧ actualC.2 z = u • unitC.2 z := by
    have same := integerReturnCovectors_smul B mixed unitT u (invert z hz)
    rw [restore] at same
    exact same
  have pos (z : X) (hz : z ∈ Ω) :
      actualPosition.1 z = u • unitPosition.1 z ∧ actualPosition.2 z = u • unitPosition.2 z := by
    have envelopes := integerCarrierEnvelopes_source_smul j ξ H B frame strength localG μ w unitT u (invert z hz)
    rw [restore] at envelopes
    exact integerModulatedPositions_source_smul_at carrier unitPQ.1 unitPQ.2 actualPQ.1 actualPQ.2 u
      envelopes.1 envelopes.2
  refine reexpressPlacedIntegerMode openΩ sample price
    (fun z hz ↦ (pos z hz).1) (fun z hz ↦ (pos z hz).2) ?_ ?_
  · intro a b z hz
    have same := integerReturnPrincipal_source_smul j unitT u a b z
    rw [restore] at same
    exact same
  · intro a b z hz
    have real : actualC.1 =ᶠ[𝓝 z] u • unitC.1 := by
      filter_upwards [openΩ.mem_nhds hz] with y hy
      exact (cov y hy).1
    have imag : actualC.2 =ᶠ[𝓝 z] u • unitC.2 := by
      filter_upwards [openΩ.mem_nhds hz] with y hy
      exact (cov y hy).2
    exact integerPacketLC_source_smul_germ G e _ _ _ _ u real imag a b

#print axioms scaledPlacedIntegerMode
#print axioms integerCarrierEnvelopes_source_smul
#print axioms integerCarrier_normalized_placement
#print axioms restoredIntegerUnitPacket

end CriticalEmbedding.Convergence
end
