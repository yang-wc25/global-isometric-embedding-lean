import CriticalEmbedding.Convergence.PhysicalForcingSeedBudget

/-!
# Local prices of the mixed feedback

Keep the elected determinant, kernel, outer guard, full sampling set and
source chart. The source can have a better bound on a subset of the
samples. Every order of the inverse uses the same subset and the
same source. Only the bound changes with the observation annulus.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology InnerProductSpace NNReal
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1
open Installation.NativeAccelerationJets
open CriticalEmbedding.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {«ι» J S V : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Word" => MixedIntegerWord κ «ι» S V n q
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

/-- Apply the physical carrier estimate on the selected samples.
Its support hypothesis remains on the original domain and guard. -/
theorem purchased_annular_envelope
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (g : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V₀) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ Ct Cn : ℝ, 0 ≤ Ct ∧ 0 ≤ Cn ∧ ∀ («D» : Word) (e : OpenPartialHomeomorph M X),
      e ∈ maximalAtlas IM ∞ M → ∀ (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h : ℝ) (hh : 0 < h), 0 < «D».determinant → h^«D».exponent ≤ 1 →
      «D».Raw j β basis e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ (g+1) →
      ∀ (Z : Set X), Z ⊆ «D».samples → ∀ (T : Rows) (s : ℝ), 0 < s →
      let w := h^«D».exponent
      let ell : Pos := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh «D».exponent)⟩
      let geo := «D».geometry j e G μ h
      let pq := integerCarrierEnvelopes j («D».xi w) «D».H «D».B «D».frame «D».strength geo.reference μ w T
      let Epacket := |μ| *w*Ct+Cn
      let price := s*(Epacket/«D».determinant)
      IntegerReturnInput «D».domain Z «D».outerBody ell (g+1) s T →
      ForcingEnvelopePrices g ell «D».domain Z w pq.1 pq.2 (w⁻¹*price) ((ell:ℝ)⁻¹*price) := by
  classical
  obtain ⟨shape,_,select⟩ := mixed_integer_carrier_physical_packet_weighted_position_velocity
    («ι» := κ) (F := V) (J := J) (p := criticalDim n) (k := q) j
  obtain ⟨adj,_,_,book⟩ := select β basis g P₀ P₁ R₀ V₀ R_B 1 F₀ E₀ cG G₀
    hP₀ hP₁ hR₀ hV hR zero_le_one hF hE hcG hG₀
  let N := g+1
  let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
  let K₀ := 4*Kj*P₀
  let M₀ := 4*Kj*P₁+shape*R₀
  let W := ∑ l, ‖β l‖
  let L := W*(Fintype.card J : ℝ)*adj*V₀
  let b := max L (R_B*(K₀*L+1))
  let tan := (2:ℝ)^N*GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M₀) N*b*1
  let nor := (2:ℝ)^N*F₀*((2:ℝ)^N*E₀*tan)
  let gram := (2:ℝ)^N*G₀*GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let ct := (2:ℝ)^N*gram*tan
  refine ⟨|ct|,|nor|,abs_nonneg _,abs_nonneg _,?_⟩
  intro «D» e he G smoothG μ h hh hΔ w1 raw Z sub T s hs w ell geo pq Epacket price input
  have domain := sub.trans raw.sample
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have small : w ≤ (ell:ℝ) := by
    change w ≤ Real.sqrt w
    have sq := Real.sq_sqrt hw.le
    nlinarith [Real.sqrt_nonneg w,mul_nonneg hw.le (sub_nonneg.mpr w1)]
  let unitT := s⁻¹ • T
  let unitPQ := integerCarrierEnvelopes j («D».xi w) «D».H «D».B «D».frame «D».strength geo.reference μ w unitT
  have normalized := input.normalize raw.openDomain domain hs
  have actual := book (ell:ℝ) «D».determinant ell.property hΔ raw.determinant_le_one
    «D».domain Z raw.openDomain domain «D».label «D».phase «D».wavelength w hw small
    raw.fastest raw.mass raw.phaseSmooth
    (fun z hz => raw.phaseValue z (sub hz)) (fun i hi hn z hz => raw.phaseJet i hi hn z (sub hz))
    geo.reference μ «D».H «D».B
    unitT.1 unitT.2 «D».frame «D».strength
    (((smoothG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono raw.inChart)
    raw.immersion
    (fun z hz => raw.reserve z (sub hz)) (fun i hi z hz => raw.position i hi z (sub hz))
    raw.positive raw.surj raw.shape raw.rowSmooth (fun i hi hn z hz => raw.rowJet i hi hn z (sub hz))
    normalized.1 normalized.2.1 raw.frameSmooth raw.strengthSmooth «D».center «D».kernel raw.inKernel
    raw.det (fun z hz => raw.kernelValue z (sub hz)) (fun z hz => raw.inverseValue z (sub hz))
    (fun k hk z hz ↦ ⟨(normalized.2.2.2 k hk z hz).1,(normalized.2.2.2 k hk z hz).2,raw.frameJet k hk z (sub hz)⟩)
  have env (P : X → Y) (smooth : ContDiffOn ℝ ∞ P «D».domain)
      (hjet : ∀ k ≤ g+1, ∀ z ∈ Z, (ell:ℝ)^k*‖iteratedFDeriv ℝ k P z‖ ≤ (|μ| *w*ct+nor)/«D».determinant) :
      ForcingJet (g+1) ell «D».domain Z P (Epacket/«D».determinant) := by
    have fee0 : 0 ≤ Epacket := add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hw.le) (abs_nonneg _)) (abs_nonneg _)
    refine ⟨smooth,smooth.of_le (by simp),div_nonneg fee0 hΔ.le,?_⟩
    intro k hk z hz
    exact (hjet k hk z hz).trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (le_abs_self ct) (mul_nonneg (abs_nonneg _) hw.le)) (le_abs_self nor)) hΔ.le)
  have negativeRow (A : StrongDual ℝ S) : (-1 : ℝ) • A = -A := by
    ext x
    change (-1 : ℝ) * A x = -(A x)
    ring
  have core : ForcingJet (g+1) ell «D».domain Z unitPQ.1 (Epacket/«D».determinant) ∧
      ForcingJet (g+1) ell «D».domain Z unitPQ.2 (Epacket/«D».determinant) := by
    constructor
    · apply env
      · simpa only [unitPQ,integerCarrierEnvelopes,integerCarrierEnvelopeAt,integerReturnCovectors,
          MixedIntegerWord.xi,LinearIsometryEquiv.apply_symm_apply,negativeRow,one_smul] using actual.1
      · intro k hk z hz
        simpa only [unitPQ,integerCarrierEnvelopes,integerCarrierEnvelopeAt,integerReturnCovectors,
          MixedIntegerWord.xi,LinearIsometryEquiv.apply_symm_apply,negativeRow,one_smul] using (actual.2.2.2.2.1 k hk z hz).1
    · apply env
      · simpa only [unitPQ,integerCarrierEnvelopes,integerCarrierEnvelopeAt,integerReturnCovectors,
          MixedIntegerWord.xi,LinearIsometryEquiv.apply_symm_apply,negativeRow,one_smul] using actual.2.1
      · intro k hk z hz
        simpa only [unitPQ,integerCarrierEnvelopes,integerCarrierEnvelopeAt,integerReturnCovectors,
          MixedIntegerWord.xi,LinearIsometryEquiv.apply_symm_apply,negativeRow,one_smul] using (actual.2.2.2.2.1 k hk z hz).2.1
  have invert (z : X) (hz : z ∈ «D».domain) : Function.Bijective (geo.mixed z) := by
    apply integerFeedback_bijective_of_reading β basis («D».kernel.fiberEquiv z (raw.inKernel hz)) (geo.mixed z)
    have same : (fun i l ↦ geo.mixed z (β l) («D».kernel.fiberEquiv z (raw.inKernel hz) (basis i)) : Matrix J J ℝ) =
        fun i l ↦ coordinatePencilOperator j («D».xi w z) (ContinuousLinearMap.id ℝ S) (β l) («D».kernel.inclusion z (basis i)) := by
      funext i l
      change mixedStressCovector j («D».xi w z) (β l) («D».kernel.fiberEquiv z (raw.inKernel hz) (basis i) : S) =
        mixedStressCovector j («D».xi w z) (β l) («D».kernel.inclusion z (basis i))
      rw [«D».kernel.inclusion_eq z (raw.inKernel hz) (basis i)]
    have detEq := congrArg (fun A : Matrix J J ℝ ↦ A.det) same
    exact fun zero ↦ (abs_pos.mp (hΔ.trans_le (raw.det z hz))) (detEq.symm.trans zero)
  have restore : s • unitT = T := by
    dsimp only [unitT]; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have same (z : X) (hz : z ∈ «D».domain) : pq.1 z = s • unitPQ.1 z ∧ pq.2 z = s • unitPQ.2 z := by
    have h := integerCarrierEnvelopes_source_smul j («D».xi w) «D».H «D».B «D».frame «D».strength geo.reference μ w unitT s (invert z hz)
    rw [restore] at h
    exact h
  have re := ForcingJet.scale raw.openDomain domain s core.1
  have im := ForcingJet.scale raw.openDomain domain s core.2
  rw [abs_of_pos hs] at re im
  exact ForcingEnvelopePrices.of_slow_jets raw.openDomain domain hw
    (ForcingJet.congr raw.openDomain domain re (fun z hz ↦ (same z hz).1))
    (ForcingJet.congr raw.openDomain domain im (fun z hz ↦ (same z hz).2))

/-- Propagate the annular price through all descending derivative
orders. In particular the inverse is never repriced at a different
kernel, aperture or determinant. -/
theorem purchased_annular_feedback
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (m L : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V₀) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ gain Ct Cn : ℝ, 1 ≤ gain ∧ 0 ≤ Ct ∧ 0 ≤ Cn ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas IM ∞ M →
      ∀ (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h : ℝ) (hh : 0 < h),
      0 < «D».determinant → h^«D».exponent ≤ 1 →
      «D».Raw j β basis e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ (m+3+L) →
      let w := h^«D».exponent
      let ell : Pos := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh «D».exponent)⟩
      ∀ (Z : Set X), Z ⊆ «D».samples → ∀ (T : Rows) (seed : ℝ), 0 < seed →
      IntegerReturnInput «D».domain Z «D».outerBody ell (m+3+L) seed T →
      let geo := «D».geometry j e G μ h
      let ep := (|μ| *w*Ct+Cn)/«D».determinant
      ∀ d : Fin (L+1), let p := (gain*(w/((ell:ℝ)*«D».determinant)))^d.val*seed*ep
      ForcingEnvelopePrices (m+2) ell «D».domain Z w
        (geo.envelopes T d.val).1 (geo.envelopes T d.val).2 (w⁻¹*p) ((ell:ℝ)⁻¹*p) := by
  obtain ⟨gain,hgain,ledger⟩ := exists_integerReturn_geometry_budget («ι» := κ) (k := q) j β basis m L
    P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  obtain ⟨Ct,Cn,ht,hn,buy⟩ := purchased_annular_envelope (M := M) (κ := κ) («ι» := «ι») (q := q)
    j β basis (m+2) P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  refine ⟨gain,Ct,Cn,hgain,ht,hn,?_⟩
  intro «D» e he G smoothG μ h hh hΔ w1 raw w ell Z sub T seed hp input geo ep d p
  have domain := sub.trans raw.sample
  have reg : ContDiffOn ℝ ∞ geo.reference «D».domain :=
    (((smoothG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono raw.inChart)
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have small : w ≤ (ell:ℝ) := by
    change w ≤ Real.sqrt w
    have sq := Real.sq_sqrt hw.le
    nlinarith [Real.sqrt_nonneg w,mul_nonneg hw.le (sub_nonneg.mpr w1)]
  have source := ledger (ell:ℝ) «D».determinant ell.property hΔ raw.determinant_le_one
    «D».domain Z raw.openDomain domain «D».label «D».phase «D».wavelength w hw small
    raw.fastest raw.mass raw.phaseSmooth
    (fun z hz => raw.phaseValue z (sub hz)) (fun i hi hn z hz => raw.phaseJet i hi hn z (sub hz))
    geo.reference μ «D».H «D».B «D».frame
    «D».strength reg raw.immersion
    (fun z hz => raw.reserve z (sub hz)) (fun i hi z hz => raw.position i hi z (sub hz))
    raw.positive raw.surj raw.shape raw.rowSmooth
    (fun i hi hn z hz => raw.rowJet i hi hn z (sub hz))
    raw.frameSmooth raw.strengthSmooth «D».center «D».kernel raw.inKernel
    raw.det (fun z hz => raw.kernelValue z (sub hz))
    (fun z hz => raw.inverseValue z (sub hz)) (fun i hi z hz => raw.frameJet i hi z (sub hz))
    «D».outerBody raw.compact.isClosed T seed hp input
    d.val (Nat.le_of_lt_succ d.isLt)
  let s := (gain*(w/((ell:ℝ)*«D».determinant)))^d.val*seed
  have hs : 0 < s := mul_pos (pow_pos (mul_pos (zero_lt_one.trans_le hgain)
    (div_pos hw (mul_pos ell.property hΔ))) _) hp
  have incoming : IntegerReturnInput «D».domain Z «D».outerBody ell (m+2+1) s (geo.rows T d.val) :=
    ⟨source.1,source.2.1,source.2.2.1,fun k hk ↦ source.2.2.2 k (by omega)⟩
  exact buy «D» e he G smoothG μ h hh hΔ w1 (raw.forcingOrder (by omega))
    Z sub (geo.rows T d.val) s hs incoming

variable [Fintype «ι»] [T2Space M]

private theorem annular_fee_bound (N depth : ℕ) (phase Ct Cn det : ℝ≥0)
    {w δ μ Δ seed gain phaseSum : ℝ} (hδ : 0 < δ)
    (dw : δ ≤ w) (w1 : w ≤ 1) (hΔ : 0 < Δ) (floor : δ^(1/2:ℝ) ≤ (det:ℝ)*Δ)
    (hμ : |μ| ≤ 1) (phase0 : 0 ≤ phaseSum) (phasePaid : phaseSum ≤ 4*(phase:ℝ))
    (gain0 : 0 ≤ gain) (gain1 : gain ≤ 1) (seed0 : 0 ≤ seed) :
    let p := fun d : Fin (depth+1) ↦ gain^d.val*seed*((|μ| *w*(Ct:ℝ)+(Cn:ℝ))/Δ)
    let fee := (∑ d, (Real.sqrt w)⁻¹*p d)+(2:ℝ)^N*phaseSum*(∑ d, w⁻¹*p d)
    fee ≤ ((mixedVelocitySeedRate N depth phase Ct Cn det).coefficient:ℝ)*δ^(-3/2:ℝ)*seed := by
  intro p fee
  have base := forcingSeed_return_velocity_sum N depth hδ dw w1 hΔ det.2 floor Ct.2 Cn.2 hμ phase0
    seed0 gain gain0 gain1
  let step := mixedVelocitySeedRate N depth phase Ct Cn det
  have coeff : (1+(2:ℝ)^N*phaseSum)*((depth+1:ℕ):ℝ)*(((Ct:ℝ)+(Cn:ℝ))*(det:ℝ)) ≤ step.coefficient := by
    change _ ≤ (((1+(2:ℝ≥0)^N*(4*phase))*((depth+1:ℕ):ℝ≥0)*((Ct+Cn)*det):ℝ≥0):ℝ)
    push_cast
    gcongr <;> first | exact phasePaid | positivity
  exact base.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg hδ.le _)) seed0)

/-- Both demodulated velocities of every installed mode with the
given position germ inherit the annular price. The coefficient and
smallness test are fixed before the word and amplitude. -/
theorem purchased_annular_velocity
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ slot : ForcingSeedRate, 1 ≤ gain ∧ slot.loss = (m+2:ℕ) ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^«D».exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
      gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m+3+L),
      let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ∀ (Z : Set X), Z ⊆ «D».samples → ∀ (T : Rows) (seed : ℝ), 0 < seed →
      IntegerReturnInput «D».domain Z «D».outerBody ell (m+3+L) seed T →
      let geo := «D».geometry j e G μ h
      let A := fun d : Fin (L+1) ↦ (geo.envelopes T d.val).1
      let B := fun d : Fin (L+1) ↦ (geo.envelopes T d.val).2
      ∃ fee : ℝ, 0 ≤ fee ∧ fee ≤ (slot.coefficient:ℝ)*δ^(-3/2:ℝ)*seed ∧
        ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
        tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
        (∀ y ∈ «D».domain, ∀ c : Fin (criticalDim n),
          (fun z ↦ (W.realField i (e.symm z) c:ℂ)+Complex.I*(W.imagField i (e.symm z) c:ℂ))
            =ᶠ[𝓝 y] fun z ↦ tab.phase i z*integerComplexEnvelope (∑ d,A d) (∑ d,B d) c z) →
        ForcingJet (m+2) ell «D».domain Z (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
        ForcingJet (m+2) ell «D».domain Z (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee := by
  obtain ⟨gain,Ct,Cn,hgain,hCt,hCn,select⟩ := purchased_annular_feedback
    (κ := κ) (M := M) («ι» := «ι») (q := q) j basisX basis m L R.phase R.phaseJet R.shapeJet R.kernel
    R.rightInverse R.frame R.strength R.immersion R.position R.phase.2 R.phaseJet.2 R.shapeJet.2
    R.kernel.2 R.rightInverse.2 R.frame.2 R.strength.2 R.immersion.2 R.position.2
  let P := max R.phase R.phaseJet
  let t : ℝ≥0 := ⟨Ct,hCt⟩
  let c : ℝ≥0 := ⟨Cn,hCn⟩
  refine ⟨gain,mixedVelocitySeedRate (m+2) L P t c det,hgain,rfl,?_⟩
  intro «D» e he G smooth μ h δ hμ hh hδ w dw w1 floor small raw ell Z sub T seed hp input geo A B
  have domain := sub.trans raw.sample
  have hΔ : 0 < «D».determinant := by
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos det.2 bad))
      ((Real.rpow_pos_of_pos hδ (1/2:ℝ)).trans_le floor)
  let ratio := gain*(w/((ell:ℝ)*«D».determinant))
  let ep := (|μ| *w*Ct+Cn)/«D».determinant
  let p (d : Fin (L+1)) := ratio^d.val*seed*ep
  let amp (d : Fin (L+1)) := w⁻¹*p d
  let der (d : Fin (L+1)) := (ell:ℝ)⁻¹*p d
  let N := m+2
  have hw := hδ.trans_le dw
  have phase (l : κ) (hl : l ∈ «D».label.support) : ForcingJet N ell «D».domain Z (fderiv ℝ («D».phase l)) P := by
    apply ForcingJet.derivative raw.openDomain (raw.phaseSmooth l hl) P.2
    intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero, one_mul, zero_add, norm_iteratedFDeriv_one]
      exact (raw.phaseValue z (sub hz) l hl).trans (le_max_left _ _)
    | succ k =>
      have result := raw.phaseJet (k+1) (by omega) (by dsimp [N] at hk; omega) z (sub hz) l hl
      exact result.trans ((mul_le_of_le_one_right R.phaseJet.2 raw.determinant_le_one).trans (le_max_right _ _))
  have env := select «D» e he G smooth μ h hh hΔ w1 raw Z sub T seed hp input
  let phaseSum := ∑ l ∈ «D».label.support, |(«D».label l:ℝ)*(w/«D».wavelength l)| *(P:ℝ)
  let fee := (∑ d,der d)+(2:ℝ)^N*phaseSum*(∑ d,amp d)
  have zero : 0 ≤ phaseSum := Finset.sum_nonneg fun l _ ↦ mul_nonneg (abs_nonneg _) P.2
  have pBound := forcingSeed_phase_sum «D».label «D».wavelength hw P.2 raw.fastest raw.mass
  have gain0 : 0 ≤ ratio := mul_nonneg (zero_le_one.trans hgain) (div_nonneg hw.le (mul_nonneg ell.property.le hΔ.le))
  have summed : ForcingEnvelopePrices N ell «D».domain Z w (∑ d,A d) (∑ d,B d)
      (∑ d,amp d) (∑ d,der d) :=
    ForcingEnvelopePrices.sum raw.openDomain domain w Finset.univ A B amp der (fun d _ ↦ env d)
  have amp0 : 0 ≤ ∑ d, amp d := summed.amplitudeReal.budget.2.1
  refine ⟨fee,add_nonneg summed.derivative_nonneg (mul_nonneg (mul_nonneg (by positivity) zero) amp0),
    annular_fee_bound N L P t c det hδ dw w1 hΔ floor hμ zero pBound gain0 small hp.le,?_⟩
  intro W tab i same placed
  exact fullIntegerVelocityOperators_of_envelope_germ tab e he i «D».label «D».phase «D».wavelength w hw same
    raw.fastest N ell «D».domain Z raw.openDomain domain raw.inChart (∑ d,A d) (∑ d,B d)
    (fun _ ↦ (P:ℝ)) _ _ summed raw.phaseSmooth phase placed

/-- Read the installed mode itself, allowing the price of an annulus
to be smaller than the raw price on the entire sampling set. The order
stored in the placement can differ from the order charged above.
The depth, both physical fields and the actual source must agree. -/
theorem purchased_annular_piece
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ coefficient : ℝ≥0, 1 ≤ gain ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^«D».exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
      gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m+3+L),
      let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ∀ (Z : Set X), Z ⊆ «D».samples → ∀ (seed : ℝ), 0 < seed →
      IntegerReturnInput «D».domain Z «D».outerBody ell (m+3+L) seed «D».forcing →
      ∃ nativeFee : ℝ, 0 ≤ nativeFee ∧ nativeFee ≤ (coefficient:ℝ)*δ^(-3/2:ℝ)*seed ∧
        ∀ (stored : ℕ) (C K : ℝ) (paid : «D».sourcePlaced j e G stored L μ h C K),
        let piece := «D».purchasedPiece j e G stored L μ h C K raw.openDomain raw.inChart paid
        ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
        W.realField i = piece.paid.mode.realField → W.imagField i = piece.paid.mode.imagField →
        tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
        let re := fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1
        let im := fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2
        ForcingJet (m+2) ell «D».domain Z re nativeFee ∧
        ForcingJet (m+2) ell «D».domain Z im nativeFee ∧
        ∀ N ≤ m+2, ∀ a β η y : ℝ, h ≤ 1 → 0 ≤ β → 0 ≤ η →
          («D».exponent = a ∨ «D».exponent = a+2*β) → (y = a ∨ y = a+2*β) →
          let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (h^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
          let fee := (max 1 ((v:ℝ)/(ell:ℝ)))^N*nativeFee
          let slot : ForcingSeedRate := ⟨coefficient,N⟩
          ForcingJet N v «D».domain Z re fee ∧ ForcingJet N v «D».domain Z im fee ∧
          fee ≤ seed*slot.value h δ (β+η) 1 ∧
          ∀ (old : ForcingSeedRate) (degree : ℕ), old.Pays h δ (β+η) degree seed →
            (old.times slot).Pays h δ (β+η) (degree+1) fee := by
  obtain ⟨gain,original,hgain,_,buy⟩ := purchased_annular_velocity
    (κ := κ) (M := M) («ι» := «ι») (q := q) j basisX basis R m L det
  refine ⟨gain,original.coefficient,hgain,?_⟩
  intro «D» e he G smooth μ h δ hμ hh hδ w dw w1 floor small raw ell Z sub seed hp input
  obtain ⟨nativeFee,fee0,bound,read⟩ := buy «D» e he G smooth μ h δ hμ hh hδ dw w1 floor small raw
    Z sub «D».forcing seed hp input
  refine ⟨nativeFee,fee0,bound,?_⟩
  intro stored C K paid piece W tab i hr hi same re im
  have jets := read W tab i same (by
    intro z hz c
    rw [hr,hi,same]
    exact piece.position_germ z hz c)
  refine ⟨jets.1,jets.2,?_⟩
  intro N grade a β η y h1 hβ hη oldWidth nextWidth v fee slot
  have proportional : fee ≤ seed*slot.value h δ (β+η) 1 := by
    have width := forcingSeed_width_ratio hh h1 hβ hη oldWidth nextWidth N
    apply (mul_le_mul width bound fee0 (Real.rpow_nonneg hh.le _)).trans_eq
    simp only [slot,ForcingSeedRate.value,NNReal.coe_natCast,Nat.cast_one,mul_one]
    ring
  have jr : ForcingJet N v «D».domain Z re fee := jets.1.change_width grade Subset.rfl Subset.rfl
  exact ⟨jr,jets.2.change_width grade Subset.rfl Subset.rfl,proportional,
    fun _ _ seed ↦ seed.mul_slot hh hδ jr.budget.2.1 proportional⟩

#print axioms purchased_annular_piece
#print axioms purchased_annular_envelope
#print axioms purchased_annular_feedback
#print axioms purchased_annular_velocity

end CriticalEmbedding.Convergence
end
