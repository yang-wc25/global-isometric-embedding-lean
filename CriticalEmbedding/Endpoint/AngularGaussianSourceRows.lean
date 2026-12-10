import CriticalEmbedding.Endpoint.MaterialNormalPosition
import CriticalEmbedding.Endpoint.GaussianSourcePlacement
import CriticalEmbedding.Endpoint.UniformSpectralSampling
import CriticalEmbedding.Convergence.PhysicalPrimaryGrowingProfiles

/-!
# Original angular laws in the Gaussian material coefficients

A compact material menu pays derivatives of the uncut Hermitian
kernel jointly in its material and spatial variables. A finite angular
law then pays the derivatives of its *own* integral with its true mass.
Unbounded native offsets are integrated against a Gaussian, after the
polynomial costs of the signed center directions have been absorbed.
-/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary

section Pullback
variable {E₁ E₂ B : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The fixed translation has no effect on higher derivative costs.
The map can insert a width, a center or an angular coordinate. -/
theorem material_affine_slice_jet (f : E₂ → B) (reg : ContDiff ℝ ∞ f) (b : E₂)
    (L : E₁ →L[ℝ] E₂) (x : E₁) (j : ℕ) :
    iteratedFDeriv ℝ j (fun t ↦ f (b+L t)) x =
      (iteratedFDeriv ℝ j f (b+L x)).compContinuousLinearMap (fun _ ↦ L) := by
  let g := fun t : E₂ ↦ f (b+t)
  have hg : ContDiff ℝ ∞ g := reg.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ j (g ∘ L) x = _
  rw [L.iteratedFDeriv_comp_right hg x (by simp)]
  change (iteratedFDeriv ℝ j (fun t ↦ f (b+t)) (L x)).compContinuousLinearMap _ = _
  rw [iteratedFDeriv_comp_add_left] <;> rfl

theorem material_affine_slice_bound (f : E₂ → B) (reg : ContDiff ℝ ∞ f) (b : E₂)
    (L : E₁ →L[ℝ] E₂) (fee : ‖L‖ ≤ 1) (x : E₁) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun t ↦ f (b+L t)) x‖ ≤ ‖iteratedFDeriv ℝ j f (b+L x)‖ := by
  rw [material_affine_slice_jet f reg]
  apply ((iteratedFDeriv ℝ j f (b+L x)).norm_compContinuousLinearMap_le _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) fee)

end Pullback
end CriticalEmbedding.Endpoint

namespace CriticalEmbedding.Convergence.GrowingPrimaryMenu
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Phase1 GlobalEmbedding.Paper

section Kernel
variable {n : ℕ} {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype J]
local notation "X" => E n
local notation "V" => E (criticalDim n)


/-- The full two-slot physical kernel at the zero inverse window radius.
The carrier width and the anisotropy remain those of the material mark. -/
def fullSlot (A : GrowingPrimaryMenu J P n) (u v : X) (p : P × X) : ℝ :=
  (A.mark p.1).cutSlot A.cutoff A.coordinate A.grade A.powers 0 p.2 u v

theorem fullSlot_smooth (A : GrowingPrimaryMenu J P n) (u v : X) : ContDiff ℝ ∞ (A.fullSlot u v) :=
  PolynomialMark.cutSlot_joint A.mark A.smoothMark A.cutoff A.smoothCutoff A.coordinate A.grade A.powers
    (fun _ ↦ 0) contDiff_const u v

private theorem gram_change (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1) (u v : X) (p : P) (y : X) (ρ : ℝ) :
    (A.mark p).windowDifference A.cutoff A.coordinate A.grade A.powers u v ρ y =
      (A.mark p).cutSlot A.cutoff A.coordinate A.grade A.powers ρ y u v - A.fullSlot u v (p,y) := by
  unfold fullSlot PolynomialMark.cutSlot PolynomialMark.chartAmplitude
  simp [PolynomialMark.windowDifference,plateau 0 (by simp),mul_sub]

/-- Outside the compact cutoff support the cut field and all its
spatial derivatives vanish locally. This is a neighborhood statement
also in the inverse radius, so all mixed material derivatives of the
difference give the negative of the original kernel there. -/
private theorem change_off (A : GrowingPrimaryMenu J P n) (plateau : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1)
    (u v : X) (p : P) (y : X) (off : y ∉ tsupport A.cutoff) :
    (fun t : (ℝ × P) × X ↦ (A.mark t.1.2).windowDifference A.cutoff A.coordinate A.grade A.powers u v t.1.1 t.2) =ᶠ[𝓝 ((1,p),y)]
      fun t ↦ -A.fullSlot u v (t.1.2,t.2) := by
  have c : Continuous (fun t : (ℝ × P) × X ↦ t.1.1 • t.2) :=
    (continuous_fst.comp continuous_fst).smul continuous_snd
  have hit : (1:ℝ) • y ∈ (tsupport A.cutoff)ᶜ := by simpa using off
  filter_upwards [c.continuousAt.preimage_mem_nhds ((isClosed_tsupport A.cutoff).isOpen_compl.mem_nhds hit)] with t ht
  let r := t.1.1
  let m := A.mark t.1.2
  let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
  have «near» : ∀ᶠ w in 𝓝 t.2, r • w ∉ tsupport A.cutoff :=
    (show Continuous (fun w : X ↦ r • w) by fun_prop).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport A.cutoff).isOpen_compl.mem_nhds (show r • t.2 ∈ (tsupport A.cutoff)ᶜ from ht))
  have vanish (im : Bool) : c im r =ᶠ[𝓝 t.2] (fun _ ↦ 0) := by
    filter_upwards [«near»] with w hw
    simp only [c,PolynomialMark.chartAmplitude,if_true,image_eq_zero_of_notMem_tsupport hw,zero_smul,smul_zero]
  have zero : m.cutSlot A.cutoff A.coordinate A.grade A.powers r t.2 u v = 0 := by
    change m.weight * kernel m.frequency (c false r) (c true r) m.width t.2 u v = 0
    simp [kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜 := ℝ),(vanish true).fderiv_eq (𝕜 := ℝ),
      (vanish false).eq_of_nhds,(vanish true).eq_of_nhds]
  rw [A.gram_change plateau,zero,zero_sub]

/-- Global spatial decay for *joint* material and observation derivatives
of the uncut Hermitian reading. The compact part is paid on the original
support, and the exterior is identified with the true growing-window
difference at inverse radius one. The resulting price is independent of
the angular law and of every later center and width. -/
theorem fullSlot_mixed_price (A : GrowingPrimaryMenu J P n) (plateau : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1)
    (u v : X) (N : ℕ) :
    ∃ C > 0, ∀ p ∈ A.parameters, ∀ y : X, ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j (A.fullSlot u v) (p,y)‖ ≤ C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  classical
  let F := A.fullSlot u v
  let «π» := (ContinuousLinearMap.snd ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) X)
  let Y := ContinuousLinearMap.snd ℝ (ℝ × P) X
  let wide := fun t : (ℝ × P) × X ↦ F (t.1.2,t.2)
  have reg : ContDiff ℝ ∞ wide := (A.fullSlot_smooth u v).comp («π».contDiff.prodMk Y.contDiff)
  let lift : P × X →L[ℝ] (ℝ × P) × X :=
    ((0 : P × X →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ P X)).prod (ContinuousLinearMap.snd ℝ P X)
  let base : (ℝ × P) × X := ((1,0),0)
  have isometry : ‖lift‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    change ‖(((0:ℝ),t.1),t.2)‖ ≤ 1*‖t‖
    simp [Prod.norm_def]
  have translated (t : P × X) : base+lift t = ((1,t.1),t.2) := by simp [base,lift]
  have frozen : F = fun t ↦ wide (base+lift t) := by
    funext t
    rw [translated] <;> rfl
  obtain ⟨C,hC,_,_,_,tail⟩ := finite_polynomial_growing_tail A.mark A.smoothMark A.cutoff A.compactCutoff
    A.smoothCutoff plateau A.coordinate A.grade A.powers u v A.parameters A.compactParameters A.positive A.coercive N 0
  let outer := fun t : (ℝ × P) × X ↦ (A.mark t.1.2).windowDifference A.cutoff A.coordinate A.grade A.powers u v t.1.1 t.2
  have exterior (p : P) (hp : p ∈ A.parameters) (y : X) (hy : y ∉ tsupport A.cutoff) (j : ℕ) (hj : j ≤ N) :
      ‖iteratedFDeriv ℝ j F (p,y)‖ ≤ C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
    have estimate := tail (h := 1) (ν := 0) (show (1:ℝ) ∈ Ioc 0 1 from ⟨one_pos,le_rfl⟩) le_rfl p hp y j hj
    have raw : ‖iteratedFDeriv ℝ j outer ((1,p),y)‖ ≤ C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
      simpa [outer] using estimate
    have eq := ((A.change_off plateau u v p y hy).iteratedFDeriv ℝ j).eq_of_nhds
    change iteratedFDeriv ℝ j outer ((1,p),y) = iteratedFDeriv ℝ j (-wide) ((1,p),y) at eq
    rw [eq,iteratedFDeriv_neg_apply,norm_neg] at raw
    have pull := material_affine_slice_bound wide reg base lift isometry (p,y) j
    rw [← frozen,translated] at pull
    exact pull.trans raw
  let K := A.parameters ×ˢ tsupport A.cutoff
  have ck : IsCompact K := A.compactParameters.prod A.compactCutoff
  have inner (j : Fin (N+1)) : ∃ d : ℝ, ∀ t ∈ K,
      ‖iteratedFDeriv ℝ j.val F t‖*Real.exp ((A.dampingFloor/2)*‖t.2‖^2) ≤ d := by
    have c : Continuous (fun t : P × X ↦ ‖iteratedFDeriv ℝ j.val F t‖*Real.exp ((A.dampingFloor/2)*‖t.2‖^2)) :=
      ((A.fullSlot_smooth u v).iteratedFDeriv_right (m := ∞) (i := j.val) (by simp)).continuous.norm.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.norm.pow 2)))
    obtain ⟨d,bd⟩ := ck.exists_bound_of_continuousOn c.continuousOn
    exact ⟨d,fun t ht ↦ (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bd t ht)⟩
  choose d bd using inner
  let fee := C+∑ j, |d j|
  have baseFee : C ≤ fee := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
  refine ⟨fee,hC.trans_le baseFee,?_⟩
  intro p hp y j hj
  by_cases hy : y ∈ tsupport A.cutoff
  · let k : Fin (N+1) := ⟨j,by omega⟩
    have cap : d k ≤ fee := (le_abs_self _).trans ((Finset.single_le_sum
      (fun i _ ↦ abs_nonneg (d i)) (Finset.mem_univ k)).trans (by dsimp [fee]; linarith))
    have h := (bd k (p,y) ⟨hp,hy⟩).trans cap
    have cost := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(A.dampingFloor/2)*‖y‖^2)).le
    calc
      _ = (‖iteratedFDeriv ℝ j F (p,y)‖*Real.exp ((A.dampingFloor/2)*‖y‖^2))*
          Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
        rw [mul_assoc,← Real.exp_add,show A.dampingFloor/2*‖y‖^2 + -(A.dampingFloor/2)*‖y‖^2 = 0 by ring,
          Real.exp_zero,mul_one]
      _ ≤ _ := cost
  · exact (exterior p hp y hy j hj).trans (mul_le_mul_of_nonneg_right baseFee (Real.exp_pos _).le)

end Kernel
end CriticalEmbedding.Convergence.GrowingPrimaryMenu

namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary

section Angular
variable {n : ℕ} {P Z B Θ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "X" => E n
local notation "Pos" => {a : ℝ // 0 < a}
local notation "Domain" => (P × Z) × X

/-- The original finite angular measure need not have mass one. A
continuous key may record a matrix, a frequency, or the whole finite
tuple specifying a material mark. -/
def angularIntegral (μ : Measure Θ) (key : Θ → P) (F : Domain → B) (w : Z × X) : B :=
  ∫ θ, F ((key θ,w.1),w.2) ∂μ

private def angularInclusion : Z × X →L[ℝ] Domain :=
  ((0 : Z × X →L[ℝ] P).prod (ContinuousLinearMap.fst ℝ Z X)).prod (ContinuousLinearMap.snd ℝ Z X)

private theorem angularInclusion_le :
    ‖(angularInclusion (P := P) (Z := Z) (n := n))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  change ‖(((0:P),w.1),w.2)‖ ≤ 1*‖w‖
  simp [Prod.norm_def]

private theorem angular_section (F : Domain → B) (sf : ContDiff ℝ ∞ F) (p : P) (w : Z × X) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z : Z × X ↦ F ((p,z.1),z.2)) w =
      (iteratedFDeriv ℝ k F ((p,w.1),w.2)).compContinuousLinearMap (fun _ ↦ angularInclusion) := by
  let base : Domain := ((p,0),0)
  let L := angularInclusion (P := P) (Z := Z) (n := n)
  have translated (s : Z × X) : base+L s = ((p,s.1),s.2) := by simp [base,L,angularInclusion]
  simpa only [translated] using material_affine_slice_jet F sf base L w k

private def angularObservation (F : Domain → B) (sf : ContDiff ℝ ∞ F) (key : Θ → P) (ck : Continuous key)
    (N : ℕ) : NativeMeanObservation Θ (Z × X) B N where
  domain := univ
  openDomain := isOpen_univ
  window := ∅
  compact := isCompact_empty
  inside := empty_subset _
  field θ w := F ((key θ,w.1),w.2)
  regular θ := (sf.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).contDiffOn
  joint k _ := by
    let L := angularInclusion (P := P) (Z := Z) (n := n)
    let pull : (Domain [×k]→L[ℝ] B) →L[ℝ] ((Z × X) [×k]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ L)
    have c : Continuous (fun t : (Z × X) × Θ ↦ ((key t.2,t.1.1),t.1.2)) :=
      ((ck.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)
    apply (pull.continuous.comp ((sf.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).continuous.comp c)).continuousOn.congr
    intro t ht
    exact angular_section F sf (key t.2) t.1 k

theorem angularIntegral_smooth (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → P) (ck : Continuous key)
    (F : Domain → B) (sf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (angularIntegral μ key F) := by
  apply contDiff_infty.mpr
  intro k
  exact contDiffOn_univ.mp ((angularObservation F sf key ck k).mean_regular μ)

/-- The angular differentiation is at a common physical width and center.
Every angle is integrated against the original measure. Its total mass
has precisely one occurrence in the resulting spatial bound. -/
theorem angularIntegral_jet_price (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → P) (ck : Continuous key)
    (F : Domain → B) (sf : ContDiff ℝ ∞ F) (w : Z × X) (j : ℕ) {b : ℝ}
    (bd : ∀ᵐ θ ∂μ, ‖iteratedFDeriv ℝ j F ((key θ,w.1),w.2)‖ ≤ b) :
    ‖iteratedFDeriv ℝ j (angularIntegral μ key F) w‖ ≤ b*μ.real univ := by
  let A := angularObservation F sf key ck j
  change ‖iteratedFDeriv ℝ j (A.mean μ) w‖ ≤ _
  rw [A.mean_jet μ j (by omega) (mem_univ w)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [bd] with θ h
  change ‖iteratedFDeriv ℝ j (fun s : Z × X ↦ F ((key θ,s.1),s.2)) w‖ ≤ _
  rw [angular_section F sf]
  apply ((iteratedFDeriv ℝ j F ((key θ,w.1),w.2)).norm_compContinuousLinearMap_le _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) angularInclusion_le)).trans h

private theorem freeze_offset (F : Z × X → B) (sf : ContDiff ℝ ∞ F) (z : Z) (y : X) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x ↦ F (x,y)) z = (iteratedFDeriv ℝ j F (z,y)).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.inl ℝ Z X) := by
  let b : Z × X := (0,y)
  have translated (x : Z) : b+ContinuousLinearMap.inl ℝ Z X x = (x,y) := by simp [b]
  simpa only [translated] using material_affine_slice_jet F sf b (ContinuousLinearMap.inl ℝ Z X) z j

/-- Native Lebesgue integration after the angular expectation. Only a
uniform joint estimate for the explicit *unintegrated* field is used.
The envelope and its integral are now computed quantities. -/
def angularIntegral_gaussianRows (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → P) (ck : Continuous key)
    (F : Domain → B) (sf : ContDiff ℝ ∞ F) (K : Set (P × Z)) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (native : Measure X) (gaussian : Integrable (fun y : X ↦ Real.exp (-c*‖y‖^2)) native)
    (N : ℕ) (paid : ∀ p ∈ K, ∀ y : X, ∀ j ≤ N, ‖iteratedFDeriv ℝ j F (p,y)‖ ≤ C*Real.exp (-c*‖y‖^2))
    (v : Pos) (small : (v:ℝ) ≤ 1) (O : Set Z) (op : IsOpen O)
    (inside : ∀ z ∈ O, ∀ᵐ θ ∂μ, (key θ,z) ∈ K)
    (f : X → Z → B) (actual : ∀ z ∈ O, ∀ y, f y z = angularIntegral μ key F (z,y)) :
    MaterialIntegralRows N v O native f := by
  let H := angularIntegral μ key F
  have smooth := angularIntegral_smooth μ key ck F sf
  have «near» (z : Z) (hz : z ∈ O) (y : X) : f y =ᶠ[𝓝 z] (fun x ↦ H (x,y)) := by
    filter_upwards [op.mem_nhds hz] with x hx
    exact actual x hx y
  have exactJet (z : Z) (hz : z ∈ O) (y : X) (j : ℕ) :
      iteratedFDeriv ℝ j (f y) z = (iteratedFDeriv ℝ j H (z,y)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ Z X) :=
    (((«near» z hz y).iteratedFDeriv ℝ j).eq_of_nhds).trans (freeze_offset H smooth z y j)
  refine {
    openDomain := op
    regular := ae_of_all _ fun y ↦ ((smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffOn).congr
      (fun z hz ↦ actual z hz y)
    measurable := ?_
    envelope := fun _ y ↦ (C*μ.real univ)*Real.exp (-c*‖y‖^2)
    nonnegative := fun _ _ ↦ ae_of_all _ (fun _ ↦ mul_nonneg (mul_nonneg hC measureReal_nonneg) (Real.exp_pos _).le)
    integrable := fun _ _ ↦ gaussian.const_mul _
    bound := ?_ }
  · intro j hj z hz
    let pull : ((Z × X) [×j]→L[ℝ] B) →L[ℝ] (Z [×j]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ Z X)
    rw [show (fun y ↦ iteratedFDeriv ℝ j (f y) z) = (fun y ↦ pull (iteratedFDeriv ℝ j H (z,y))) from
      funext (fun y ↦ exactJet z hz y j)]
    exact (pull.continuous.comp ((smooth.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro j hj
    apply ae_of_all
    intro y z hz
    rw [exactJet z hz y j]
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le small)).trans
    apply ((iteratedFDeriv ℝ j H (z,y)).norm_compContinuousLinearMap_le _).trans
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Z X))).trans
    have integral := angularIntegral_jet_price μ key ck F sf (z,y) j
      ((inside z hz).mono fun θ h ↦ paid (key θ,z) h y j hj)
    simpa only [mul_right_comm] using integral

end Angular

section Tensor
variable {n : ℕ} {P J B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Fintype J] [NormedAddCommGroup B] [NormedSpace ℝ B]
local notation "X" => E n
local notation "Slots" => (Fin n × Fin n → ℝ)

/-- Insert the signed intensity, Jacobian and any angular density in the
one scalar that multiplies the full tensor. The damping matrix and the
coefficients of both physical positions retain their original values. -/
def weightedGaussianMark (w : ℝ) (m : PolynomialMark J n (criticalDim n)) :=
  { m with weight := w*m.weight }

theorem weightedGaussianMark_slot (w : ℝ) (m : PolynomialMark J n (criticalDim n))
    (χ : X → ℝ) (c : Fin n → X →L[ℝ] ℝ) (g : J → ℕ) (r : J → Fin n → ℕ)
    (a : ℝ) (y u v : X) :
    (weightedGaussianMark w m).cutSlot χ c g r a y u v = w*m.cutSlot χ c g r a y u v := by
  change (w*m.weight)*_ = w*(m.weight*_)
  exact mul_assoc _ _ _

theorem weightedGaussianMark_smooth (w : P → ℝ) (m : P → PolynomialMark J n (criticalDim n))
    (sw : ContDiff ℝ ∞ w) (sm : PolynomialMarkSmooth m) :
    PolynomialMarkSmooth (fun p ↦ weightedGaussianMark (w p) (m p)) :=
  ⟨sm.width,sw.mul sm.weight,sm.frequency,sm.damping,sm.chirp,sm.realCoeff,sm.imagCoeff⟩

/-- Native matrix slots, read by the actual fixed linear reconstruction
and inverse transport. No Euclidean tensor/operator norm identification
is needed. -/
def gaussianTensorRead (T : Slots →L[ℝ] B) (A : GrowingPrimaryMenu J P n) (s : P × X) : B :=
  T (fun i ↦ A.fullSlot (nativeSlotBasis n i.1) (nativeSlotBasis n i.2) s)

theorem gaussianTensorRead_smooth (T : Slots →L[ℝ] B) (A : GrowingPrimaryMenu J P n) :
    ContDiff ℝ ∞ (gaussianTensorRead T A) := T.contDiff.comp (contDiff_pi.mpr
      (fun i ↦ A.fullSlot_smooth (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)))

/-- Price the coordinate reconstruction as a finite operator applied to
its actual scalar columns, including in dimension zero. -/
theorem gaussianTensorRead_price (T : Slots →L[ℝ] B) (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1) (N : ℕ) :
    ∃ C ≥ 0, ∀ p ∈ A.parameters, ∀ y : X, ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j (gaussianTensorRead T A) (p,y)‖ ≤ C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  classical
  let φ := fun i : Fin n × Fin n ↦ A.fullSlot (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)
  let col := fun i : Fin n × Fin n ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (T (Pi.single i 1))
  have sφ (i) : ContDiff ℝ ∞ (φ i) := A.fullSlot_smooth _ _
  have expand : gaussianTensorRead T A = fun s ↦ ∑ i, ((col i) ∘ φ i) s := by
    funext s
    have eq := congrArg T (pi_eq_sum_univ' (fun i ↦ φ i s))
    simp only [map_sum,map_smul] at eq
    exact eq
  choose cost pos paid using fun i : Fin n × Fin n ↦ A.fullSlot_mixed_price plateau
    (nativeSlotBasis n i.1) (nativeSlotBasis n i.2) N
  refine ⟨∑ i, ‖col i‖*cost i,Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg _) (pos i).le),?_⟩
  intro p hp y j hj
  rw [expand,iteratedFDeriv_fun_sum_apply (fun i _ ↦ ((col i).contDiff.comp (sφ i)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [(col i).iteratedFDeriv_comp_left (sφ i).contDiffAt (by simp)]
  exact ((col i).norm_compContinuousMultilinearMap_le _).trans
    (by simpa only [mul_assoc,φ] using mul_le_mul_of_nonneg_left (paid i p hp y j hj) (norm_nonneg (col i)))

end Tensor

section Actual
variable {n : ℕ} {«ι» M Ω Θ P : Type*} {S : Type} [Fintype «ι»] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [MeasurableSpace Ω]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Cov" => StrongDual ℝ S
local notation "Pos" => {d : ℝ // 0 < d}
local notation "Phase" => ℝ × X
local notation "Mat" => P × Phase
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {k : ℕ} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → E (criticalDim n)}
  {«D» : NormalMeanChart S k F (site.chart i) σ} {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}
  {G : CenteredGaussianMenu Ω n} {K W : Set (E n)} {ρ : ℝ → ℝ}

namespace GaussianSourcePlan

/-- Geometric input on the compact material parameters. The kernel shape,
its cutoff, coordinate menu and physical width all come from the already
placed pair. Only the finite list of polynomial and matrix coefficients
must be extended jointly. The density is signed and may vary with center. -/
def angularMenu (G : CenteredGaussianMenu Ω n)
    (m : Mat → PolynomialMark (Fin G.size) n (criticalDim n)) (sm : PolynomialMarkSmooth m)
    (density : Mat → ℝ) (sd : ContDiff ℝ ∞ density) (menu : Set Mat) (compact : IsCompact menu)
    (c : ℝ) (pos : 0 < c) (floor : ∀ p ∈ menu, ∀ y : X, c*‖y‖^2 ≤ (m p).damping y y) :
    GrowingPrimaryMenu (Fin G.size) Mat n where
  mark p := weightedGaussianMark (density p) (m p)
  smoothMark := weightedGaussianMark_smooth density m sd sm
  cutoff := G.cutoff
  compactCutoff := G.compactCutoff
  smoothCutoff := G.regularCutoff
  coordinate := G.coordinate
  grade := G.grade
  powers := G.multi
  parameters := menu
  compactParameters := compact
  dampingFloor := c
  positive := pos
  coercive := floor

variable (plan : GaussianSourcePlan G site i K W ρ) (data : GaussianSourceMeasure A)
  (polar : EnergyAgreement plan data) (order : ℕ) (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0))

/-- The unbounded offset integrand at width d and native center x before
the signed center Taylor derivative is taken. The original inverse
transport is already present in the resolved covector. -/
def materialAngularIntegrand (t : MeanIntensityField A) (y : X) (z : Phase) : Cov :=
  let L := plan.materialFromEnergy data polar order vanish
  (L.siteIntensity t z.2 * L.centerJacobian z.2) •
    ∫ θ, L.resolved z.2 y θ z.1 ∂L.siteLaw z.2

/-- An angular law may depend on the physical center through both a
measurable change of parameters and a nonnegative density. These
identities concern raw measures and the finite polynomial marks rather
than any derivative, integrability bound, or resulting stress tensor. -/
structure AngularMaterialRealization (t : MeanIntensityField A) (ν : Measure Θ)
    (key : Θ → P) (m : Mat → PolynomialMark (Fin G.size) n (criticalDim n))
    (density : Mat → ℝ) (O : Set Phase) where
  angle : X → Θ → Ω
  weight : X → Θ → ℝ≥0
  measurableWeight : ∀ z ∈ O, AEMeasurable (weight z.2) ν
  measurableAngle : ∀ z ∈ O, AEMeasurable (angle z.2) (ν.withDensity (fun θ ↦ weight z.2 θ))
  originalLaw : ∀ z ∈ O, (plan.materialFromEnergy data polar order vanish).siteLaw z.2 =
    (ν.withDensity (fun θ ↦ weight z.2 θ)).map (angle z.2)
  measurableSlot : ∀ z ∈ O, ∀ y, AEStronglyMeasurable
    (fun θ ↦ (plan.materialFromEnergy data polar order vanish).resolved z.2 y θ z.1)
    ((plan.materialFromEnergy data polar order vanish).siteLaw z.2)
  center : ∀ z ∈ O, z.2 ∈ plan.tube.centerWindow
  mark : ∀ x, ∀ᵐ θ ∂ν, ∀ d : ℝ, (d,x) ∈ O → m (key θ,(d,x)) = G.mark (angle x θ) (d,x)
  factor : ∀ x, ∀ᵐ θ ∂ν, ∀ d : ℝ, (d,x) ∈ O → density (key θ,(d,x)) =
    ((plan.materialFromEnergy data polar order vanish).siteIntensity t x * data.jacobian x) * (weight x θ : ℝ)

variable {plan data polar order vanish}

/-- Recover the integral of the full physical tensor directly by
pushing forward the given weighted law. It is enough that the
underlying material coefficient identities hold almost everywhere. -/
theorem materialAngularIntegrand_eq
    {t : MeanIntensityField A} {ν : Measure Θ} {key : Θ → P}
    {m : Mat → PolynomialMark (Fin G.size) n (criticalDim n)} (sm : PolynomialMarkSmooth m)
    {density : Mat → ℝ} (sd : ContDiff ℝ ∞ density) (menu : Set Mat) (compact : IsCompact menu)
    (c : ℝ) (pos : 0 < c) (floor : ∀ p ∈ menu, ∀ y : X, c*‖y‖^2 ≤ (m p).damping y y)
    {O : Set Phase} (realized : AngularMaterialRealization plan data polar order vanish t ν key m density O)
    (z : Phase) (hz : z ∈ O) (y : X) :
    materialAngularIntegrand plan data polar order vanish t y z =
      angularIntegral ν key (gaussianTensorRead (data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots)
        (angularMenu G m sm density sd menu compact c pos floor)) (z,y) := by
  let L := plan.materialFromEnergy data polar order vanish
  let R := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let d := L.siteIntensity t z.2 * data.jacobian z.2
  let h := fun θ ↦ L.resolved z.2 y θ z.1
  have hm : AEStronglyMeasurable h ((ν.withDensity (fun θ ↦ realized.weight z.2 θ)).map (realized.angle z.2)) :=
    (realized.originalLaw z hz) ▸ realized.measurableSlot z hz y
  change d • (∫ θ, h θ ∂L.siteLaw z.2) = _
  rw [realized.originalLaw z hz, integral_map (realized.measurableAngle z hz) hm,
    integral_withDensity_eq_integral_smul₀ (realized.measurableWeight z hz), ← integral_smul]
  apply integral_congr_ae
  filter_upwards [realized.mark z.2,realized.factor z.2] with θ mark factor
  have hm := mark z.1 hz
  have hd := factor z.1 hz
  let mag := G.mark (realized.angle z.2 θ) z
  let a := fun i : Fin n × Fin n ↦ mag.cutSlot G.cutoff G.coordinate G.grade G.multi 0 y
    (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)
  have scalar : h (realized.angle z.2 θ) = R a := by
    change (if z.2 ∈ plan.tube.centerWindow then _ else _) = _
    rw [if_pos (realized.center z hz)] <;> rfl
  change d • (realized.weight z.2 θ • h (realized.angle z.2 θ)) =
    R (fun i ↦ (weightedGaussianMark (density (key θ,z)) (m (key θ,z))).cutSlot
      G.cutoff G.coordinate G.grade G.multi 0 y (nativeSlotBasis n i.1) (nativeSlotBasis n i.2))
  rw [scalar,hm,hd]
  simp only [weightedGaussianMark_slot,NNReal.smul_def,smul_smul]
  exact (R.map_smul (d*(realized.weight z.2 θ : ℝ)) a).symm

/-- The native observer measure can have any fixed finite density
bound with respect to the chart volume. Its original mass and the
actual integral used to compute the fee are retained. -/
theorem native_gaussian_integrable (μ : Measure X) (mass : ℝ≥0) (dom : μ ≤ mass • (volume : Measure X))
    {c : ℝ} (pos : 0 < c) : Integrable (fun y : X ↦ Real.exp (-c*‖y‖^2)) μ :=
  ((integrable_floor_gaussian n pos).smul_measure_nnreal (c := mass)).mono_measure dom

/-- A single physical, signed angular expectation supplies all the
observation rows of MaterialIntegralRows. The price is chosen before
the observation width, the choice of open subwindow and the point.
The outer integral is taken against precisely the source's native law. -/
theorem exists_materialAngular_rows {t : MeanIntensityField A} {ν : Measure Θ} [IsFiniteMeasure ν]
    {key : Θ → P} (ck : Continuous key) {m : Mat → PolynomialMark (Fin G.size) n (criticalDim n)}
    (sm : PolynomialMarkSmooth m) {density : Mat → ℝ} (sd : ContDiff ℝ ∞ density)
    (menu : Set Mat) (compact : IsCompact menu) (c : ℝ) (pos : 0 < c)
    (floor : ∀ p ∈ menu, ∀ y : X, c*‖y‖^2 ≤ (m p).damping y y)
    (mass : ℝ≥0) (native : data.measure ≤ mass • (volume : Measure X)) (N : ℕ) :
    ∃ fee ≥ 0, ∀ v : Pos, (v:ℝ) ≤ 1 → ∀ O : Set Phase, IsOpen O →
      (∀ z ∈ O, ∀ᵐ θ ∂ν, (key θ,z) ∈ menu) →
      AngularMaterialRealization plan data polar order vanish t ν key m density O →
      ∃ rows : MaterialIntegralRows N v O (plan.materialFromEnergy data polar order vanish).nativeMeasure
        (materialAngularIntegrand plan data polar order vanish t), rows.price = fee := by
  let U := angularMenu G m sm density sd menu compact c pos floor
  let T := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let H := gaussianTensorRead T U
  obtain ⟨C,hC,charge⟩ := gaussianTensorRead_price T U G.plateau N
  let E := fun y : X ↦ (C*ν.real univ)*Real.exp (-(c/2)*‖y‖^2)
  let fee := ∑ j ∈ Finset.range (N+1), ∫ y, E y ∂data.measure
  refine ⟨fee, Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦
    mul_nonneg (mul_nonneg hC measureReal_nonneg) (Real.exp_pos _).le)),?_⟩
  intro v small O op inside real
  let rows := angularIntegral_gaussianRows ν key ck H (gaussianTensorRead_smooth T U)
    menu (c := c/2) (half_pos pos) hC data.measure (native_gaussian_integrable _ mass native (half_pos pos))
    N charge v small O op inside (materialAngularIntegrand plan data polar order vanish t)
    (fun z hz y ↦ materialAngularIntegrand_eq sm sd menu compact c pos floor real z hz y)
  exact ⟨rows,rfl⟩

end GaussianSourcePlan
end Actual

section WidthJet
variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
local notation "X" => E n
local notation "Wide" => ((P × (ℝ × X)) × X)
local notation "Narrow" => ((P × X) × X)

private theorem jet_post_isometry {U A C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A ≃ₗᵢ[ℝ] C) (g : U → A) (x : U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (L ∘ g) x‖ = ‖iteratedFDeriv ℝ k g x‖ := by
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

set_option maxHeartbeats 10000000 in
/-- Currying preserves the entire operator norm when reading a second
list of derivatives of an already differentiated field. -/
theorem material_jet_tower_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → B) (x : E) (j k : ℕ) :
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (k+j) f x‖ := by
  induction j generalizing k with
  | zero => rw [iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,Nat.add_zero]
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    have step := jet_post_isometry (U := E)
      (A := E →L[ℝ] (E [×j]→L[ℝ] B)) (C := E [×j+1]→L[ℝ] B)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ E) B).symm
      (fderiv ℝ (iteratedFDeriv ℝ j f)) x k
    have eq : (k+1)+j = k+(j+1) := by omega
    rw [norm_iteratedFDeriv_fderiv, ih, eq] at step
    exact step

private def zeroWidthInsertion : Narrow →L[ℝ] Wide :=
  ((ContinuousLinearMap.fst ℝ P X ∘L ContinuousLinearMap.fst ℝ (P × X) X).prod
    ((0 : Narrow →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ P X ∘L ContinuousLinearMap.fst ℝ (P × X) X))).prod
      (ContinuousLinearMap.snd ℝ (P × X) X)

def widthCoefficientMap (j : ℕ) : (Wide [×j]→L[ℝ] B) →L[ℝ] B :=
  ((j.factorial:ℝ)⁻¹) • ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ Wide) B
    (fun _ ↦ (((0:P),((1:ℝ),(0:X))),(0:X)))

/-- The actual Taylor width coefficient with the material and native
offset held fixed during width differentiation. All later center
derivatives still act on the entire resulting field. -/
def materialWidthCoefficient (j : ℕ) (F : Wide → B) (s : Narrow) : B :=
  widthCoefficientMap j (iteratedFDeriv ℝ j F (zeroWidthInsertion s))

theorem materialWidthCoefficient_smooth (j : ℕ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (materialWidthCoefficient j F) :=
  (widthCoefficientMap (P := P) (n := n) (B := B) j).contDiff.comp
    ((sf.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).comp (zeroWidthInsertion (P := P) (n := n)).contDiff)

theorem materialWidthCoefficient_apply (j : ℕ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) (p : P) (x y : X) :
    materialWidthCoefficient j F ((p,x),y) =
      ((j.factorial:ℝ)⁻¹) • iteratedDeriv j (fun d : ℝ ↦ F ((p,(d,x)),y)) 0 := by
  let v : Wide := ((0,(1,0)),0)
  let b : Wide := ((p,(0,x)),y)
  let line := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have translated (d : ℝ) : b+line d = ((p,(d,x)),y) := by simp [b,line,v]
  have jets := material_affine_slice_jet F sf b line 0 j
  simp only [translated] at jets
  rw [iteratedDeriv_eq_iteratedFDeriv,jets]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,line,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,one_smul] <;> rfl

theorem materialWidthCoefficient_price (j k : ℕ) (F : Wide → B) (sf : ContDiff ℝ ∞ F) (s : Narrow) :
    ‖iteratedFDeriv ℝ k (materialWidthCoefficient j F) s‖ ≤
      ‖widthCoefficientMap (P := P) (n := n) (B := B) j‖ *
        ‖iteratedFDeriv ℝ (k+j) F (zeroWidthInsertion s)‖ := by
  let I := zeroWidthInsertion (P := P) (n := n)
  let T := widthCoefficientMap (P := P) (n := n) (B := B) j
  have hi : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    change ‖((a.1.1,((0:ℝ),a.1.2)),a.2)‖ ≤ 1*‖a‖
    simp [Prod.norm_def]
  have sh := sf.iteratedFDeriv_right (m := ∞) (i := j) (by simp)
  change ‖iteratedFDeriv ℝ k (T ∘ ((iteratedFDeriv ℝ j F) ∘ I)) s‖ ≤ _
  rw [T.iteratedFDeriv_comp_left (sh.comp I.contDiff).contDiffAt (by simp),I.iteratedFDeriv_comp_right sh s (by simp)]
  apply (T.norm_compContinuousMultilinearMap_le _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ((iteratedFDeriv ℝ k (iteratedFDeriv ℝ j F) (I s)).norm_compContinuousLinearMap_le _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,material_jet_tower_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hi)

end WidthJet

section TaylorRows
variable {n : ℕ} {«ι» M Ω Θ P : Type*} {S : Type} [Fintype «ι»] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [MeasurableSpace Ω]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Cov" => StrongDual ℝ S
local notation "Pos" => {d : ℝ // 0 < d}
local notation "Phase" => ℝ × X
local notation "Mat" => P × Phase
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {k : ℕ} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → E (criticalDim n)}
  {«D» : NormalMeanChart S k F (site.chart i) σ} {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}
  {G : CenteredGaussianMenu Ω n} {K W : Set (E n)} {ρ : ℝ → ℝ}
  {plan : GaussianSourcePlan G site i K W ρ} {data : GaussianSourceMeasure A}
  {polar : GaussianSourcePlan.EnergyAgreement plan data} {order : ℕ} {vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)}
  {t : MeanIntensityField A} {ν : Measure Θ} {key : Θ → P}
  {m : P × (ℝ × E n) → PolynomialMark (Fin G.size) n (criticalDim n)} {density : P × (ℝ × E n) → ℝ}

namespace GaussianSourcePlan

/-- Read the actual width coefficient against the original angular
law. A measurable embedding (in particular the inclusion of the compact
Haar source) allows every test covector. General measurable angular maps
use measurability of the single physical coefficient being read. -/
theorem material_centerAmplitude_eq (sm : PolynomialMarkSmooth m) (sd : ContDiff ℝ ∞ density)
    (menu : Set Mat) (compact : IsCompact menu) (c : ℝ) (pos : 0 < c)
    (floor : ∀ p ∈ menu, ∀ y : X, c*‖y‖^2 ≤ (m p).damping y y)
    {O : Set Phase} (op : IsOpen O) (R : AngularMaterialRealization plan data polar order vanish t ν key m density O)
    (j : ℕ) (x y : X) (hx : ((0:ℝ),x) ∈ O)
    (read : MeasurableEmbedding (R.angle x) ∨ AEStronglyMeasurable
      ((plan.materialFromEnergy data polar order vanish).kernelCoefficient j x y)
      ((plan.materialFromEnergy data polar order vanish).siteLaw x)) :
    (plan.materialFromEnergy data polar order vanish).toTaylor.centerAmplitude t j y x =
      angularIntegral ν key (materialWidthCoefficient j
        (gaussianTensorRead (data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots)
          (angularMenu G m sm density sd menu compact c pos floor))) (x,y) := by
  let L := plan.materialFromEnergy data polar order vanish
  let M := angularMenu G m sm density sd menu compact c pos floor
  let T := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let H := gaussianTensorRead T M
  let w := L.siteIntensity t x * data.jacobian x
  let f := L.kernelCoefficient j x y
  have law := R.originalLaw (0,x) hx
  have push : (∫ θ, f θ ∂L.siteLaw x) =
      ∫ θ, f (R.angle x θ) ∂ν.withDensity (fun θ ↦ R.weight x θ) := by
    rw [law]
    rcases read with emb | meas
    · exact emb.integral_map f
    · exact integral_map (R.measurableAngle (0,x) hx) (law ▸ meas)
  change w • (∫ θ, f θ ∂L.siteLaw x) = _
  rw [push,integral_withDensity_eq_integral_smul₀ (R.measurableWeight (0,x) hx),← integral_smul]
  apply integral_congr_ae
  filter_upwards [R.mark x,R.factor x] with θ mark factor
  let a := R.angle x θ
  let α := w*(R.weight x θ : ℝ)
  let h := L.resolved x y a
  have center := R.center (0,x) hx
  have original : h = fun d ↦ data.transport.symm (extended («D» := «D») (G := G) y a (d,x)) := by
    funext d
    exact if_pos center
  have smooth : ContDiff ℝ ∞ h := by
    rw [original]
    exact data.transport.symm.toContinuousLinearMap.contDiff.comp
      ((extended_smooth («D» := «D») (G := G) y a).comp (contDiff_id.prodMk contDiff_const))
  have tube : ∀ᶠ d in 𝓝 (0:ℝ), (d,x) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (op.mem_nhds hx)
  have germs : (fun d : ℝ ↦ H ((key θ,(d,x)),y)) =ᶠ[𝓝 (0:ℝ)] fun d ↦ α • h d := by
    filter_upwards [tube] with d hd
    let slots := fun q : Fin n × Fin n ↦ (G.mark a (d,x)).cutSlot G.cutoff G.coordinate G.grade G.multi 0 y
      (nativeSlotBasis n q.1) (nativeSlotBasis n q.2)
    change T (fun q ↦ (weightedGaussianMark (density (key θ,(d,x))) (m (key θ,(d,x)))).cutSlot
      G.cutoff G.coordinate G.grade G.multi 0 y (nativeSlotBasis n q.1) (nativeSlotBasis n q.2)) = α • h d
    rw [mark d hd,factor d hd,original]
    simp only [weightedGaussianMark_slot]
    exact T.map_smul α slots
  have jets := ((germs.iteratedFDeriv ℝ j).eq_of_nhds)
  rw [iteratedFDeriv_const_smul_apply' (smooth.contDiffAt.of_le (by simp))] at jets
  change w • (R.weight x θ • (((j.factorial:ℝ)⁻¹) • iteratedDeriv j h 0)) =
    materialWidthCoefficient j H ((key θ,x),y)
  rw [materialWidthCoefficient_apply j H (gaussianTensorRead_smooth T M),iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iteratedFDeriv,jets]
  simp only [NNReal.smul_def,ContinuousMultilinearMap.smul_apply,smul_smul,α]
  congr 1 <;> ring

/-- Produce all spatial rows for one actual Taylor coefficient, with
its angular law, signed intensity, Jacobian, factorial, full tensor,
inverse transport and outer law intact. The same material menu buys
only N+j derivatives. The final radius is selected after the price. -/
theorem exists_material_centerAmplitude_rows [IsFiniteMeasure ν] (ck : Continuous key)
    (sm : PolynomialMarkSmooth m) (sd : ContDiff ℝ ∞ density)
    (menu : Set Mat) (compact : IsCompact menu) (c : ℝ) (pos : 0 < c)
    (floor : ∀ p ∈ menu, ∀ y : X, c*‖y‖^2 ≤ (m p).damping y y)
    (mass : ℝ≥0) (native : data.measure ≤ mass • (volume : Measure X)) (j N : ℕ) :
    ∃ fee ≥ 0, ∃ bound ≥ 0, ∀ v : Pos, (v:ℝ) ≤ 1 → ∀ O : Set Phase, IsOpen O →
      ∀ R : AngularMaterialRealization plan data polar order vanish t ν key m density O,
      (∀ x, ((0:ℝ),x) ∈ O → ∀ᵐ θ ∂ν, (key θ,((0:ℝ),x)) ∈ menu) →
      (∀ x, ((0:ℝ),x) ∈ O → ∀ y, MeasurableEmbedding (R.angle x) ∨ AEStronglyMeasurable
        ((plan.materialFromEnergy data polar order vanish).kernelCoefficient j x y)
        ((plan.materialFromEnergy data polar order vanish).siteLaw x)) →
      let L := plan.materialFromEnergy data polar order vanish
      ∃ rows : MaterialIntegralRows N v {x : X | ((0:ℝ),x) ∈ O} L.nativeMeasure
        (L.toTaylor.centerAmplitude t j), rows.price = fee ∧
          ∀ r y, rows.envelope r y = bound*Real.exp (-(c/2)*‖y‖^2) := by
  let M := angularMenu G m sm density sd menu compact c pos floor
  let T := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let H := gaussianTensorRead T M
  obtain ⟨C,hC,price⟩ := gaussianTensorRead_price T M G.plateau (N+j)
  let opPrice := ‖widthCoefficientMap (P := P) (n := n) (B := Cov) j‖
  have opNonneg : 0 ≤ opPrice := norm_nonneg (widthCoefficientMap (P := P) (n := n) (B := Cov) j)
  let E := fun y : X ↦ ((opPrice*C)*ν.real univ)*Real.exp (-(c/2)*‖y‖^2)
  let fee := ∑ r ∈ Finset.range (N+1), ∫ y, E y ∂data.measure
  have hc : 0 ≤ opPrice*C := mul_nonneg opNonneg hC
  refine ⟨fee, Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦
    mul_nonneg (mul_nonneg hc measureReal_nonneg) (Real.exp_pos _).le)),
      (opPrice*C)*ν.real univ,mul_nonneg hc measureReal_nonneg,?_⟩
  intro v hv O op R reached read L
  let window := {x : X | ((0:ℝ),x) ∈ O}
  have openW : IsOpen window := op.preimage (continuous_const.prodMk continuous_id)
  let K₀ := {z : P × X | (z.1,((0:ℝ),z.2)) ∈ menu}
  have paid (p : P × X) (hp : p ∈ K₀) (y : X) (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDeriv ℝ k (materialWidthCoefficient j H) (p,y)‖ ≤ opPrice*C*Real.exp (-(c/2)*‖y‖^2) := by
    apply (materialWidthCoefficient_price j k H (gaussianTensorRead_smooth T M) (p,y)).trans
    have h := price (p.1,((0:ℝ),p.2)) hp y (k+j) (by omega)
    exact (mul_le_mul_of_nonneg_left h opNonneg).trans_eq (mul_assoc _ _ _).symm
  let rows := angularIntegral_gaussianRows ν key ck (materialWidthCoefficient j H)
    (materialWidthCoefficient_smooth j H (gaussianTensorRead_smooth T M)) K₀ (c := c/2) (half_pos pos) hc
    data.measure (native_gaussian_integrable _ mass native (half_pos pos)) N paid v hv window openW
    reached (L.toTaylor.centerAmplitude t j)
    (fun x hx y ↦ material_centerAmplitude_eq sm sd menu compact c pos floor op R j x y hx (read x hx y))
  exact ⟨rows,rfl,fun _ _ ↦ rfl⟩

end GaussianSourcePlan
end TaylorRows

section SignedOffset
variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Pos" => {d : ℝ // 0 < d}

/-- Contract a center derivative against r copies of the *actual*
negative native offset. The resulting polynomial factor is absorbed
by half of the purchased Gaussian decay. This is valid on the whole
native space at the early radius v, with no bound on the offsets. -/
theorem MaterialIntegralRows.signed_offset_integrable {N : ℕ} {v : Pos} {O : Set X}
    {μ : Measure X} {f : X → X → B} (rows : MaterialIntegralRows N v O μ f)
    (r : ℕ) (hr : r ≤ N) (x : X) (hx : x ∈ O) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (envelope : ∀ y, rows.envelope r y = a*Real.exp (-c*‖y‖^2))
    (mass : ℝ≥0) (native : μ ≤ mass • (volume : Measure X)) :
    Integrable (fun y ↦ iteratedFDeriv ℝ r (f y) x (fun _ ↦ -y)) μ := by
  let C := ((v:ℝ)^r)⁻¹*a
  let M := (r.factorial : ℝ)*Real.exp (1+1/(2*c))
  have cp : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (pow_nonneg v.property.le _)) ha
  have hnorm (y : X) : ‖y‖^r*Real.exp (-c*‖y‖^2) ≤ M*Real.exp (-(c/2)*‖y‖^2) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖y‖ ≤ 1+‖y‖) r)
      (Real.exp_pos _).le).trans (absorb_gaussian_power r hc ‖y‖ (norm_nonneg _))
  have integral := (GaussianSourcePlan.native_gaussian_integrable μ mass native (half_pos hc)).const_mul (C*M)
  have eva : Continuous (fun t : (X [×r]→L[ℝ] B) × (Fin r → X) ↦ t.1 t.2) := by fun_prop
  have dirs : Continuous (fun y : X ↦ (fun _ : Fin r ↦ -y)) := continuous_pi (fun _ ↦ continuous_neg)
  apply integral.mono' (eva.comp_aestronglyMeasurable ((rows.measurable r hr x hx).prodMk dirs.aestronglyMeasurable))
  filter_upwards [rows.bound r hr] with y bd
  have b := bd x hx
  rw [envelope] at b
  have divide := mul_le_mul_of_nonneg_left b (inv_nonneg.mpr (pow_nonneg v.property.le r))
  have jet : ‖iteratedFDeriv ℝ r (f y) x‖ ≤ C*Real.exp (-c*‖y‖^2) := by
    simpa only [C,← mul_assoc,inv_mul_cancel₀ (pow_pos v.property r).ne',one_mul] using divide
  apply ((iteratedFDeriv ℝ r (f y) x).le_opNorm _).trans
  simp only [norm_neg,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  calc
    _ ≤ (C*Real.exp (-c*‖y‖^2))*‖y‖^r := mul_le_mul_of_nonneg_right jet (pow_nonneg (norm_nonneg _) _)
    _ = C*(‖y‖^r*Real.exp (-c*‖y‖^2)) := by ring
    _ ≤ C*(M*Real.exp (-(c/2)*‖y‖^2)) := mul_le_mul_of_nonneg_left (hnorm y) cp
    _ = _ := (mul_assoc _ _ _).symm

end SignedOffset

section WeightedHaar
variable {n : ℕ} {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {J : Type*} [Fintype J]
local notation "X" => E n
local notation "Wide" => ((P × (ℝ × X)) × X)

/-- On an actual H32 material body the angular finite mass and compact
parameter support follow from the original weighted Haar law. Every
Taylor row here is formed before integration and the same original
density and measure appear in the result. No discrete approximation
enters the price. -/
theorem weightedHaar_material_jet_rows (A : GrowingPrimaryMenu J (P × (ℝ × X)) n)
    (plateau : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1) (T : (Fin n × Fin n → ℝ) →L[ℝ] B)
    (haar : Measure P) [haar.IsAddHaarMeasure] {K₀ K : Set P} (hK : IsCompact K₀)
    (meas : MeasurableSet K) (inside : K ⊆ K₀) (weight : P → ℝ≥0∞) («D» : ℝ≥0)
    (density : weight ≤ᵐ[haar.restrict K] fun _ ↦ («D» : ℝ≥0∞)) (j N : ℕ) :
    let law := (haar.restrict K).withDensity weight
    let H := materialWidthCoefficient j (gaussianTensorRead T A)
    ∃ fee ≥ 0, ∀ x : X, (∀ p ∈ K₀, (p,((0:ℝ),x)) ∈ A.parameters) → ∀ y : X, ∀ k ≤ N,
      ‖iteratedFDeriv ℝ k (fun s : X × X ↦ ∫ θ, H ((θ,s.1),s.2) ∂law) (x,y)‖ ≤
        fee*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  intro law H
  let ν := law.comap ((↑) : K₀ → P)
  letI : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK
  obtain ⟨_,finite,push⟩ := weightedHaar_compact_source haar hK meas inside weight «D» density
  letI : IsFiniteMeasure ν := finite
  have eq : (fun s : X × X ↦ ∫ θ, H ((θ,s.1),s.2) ∂law) = angularIntegral ν ((↑) : K₀ → P) H := by
    funext s
    change (∫ θ, H ((θ,s.1),s.2) ∂law) = _
    calc
      _ = ∫ θ, H ((θ,s.1),s.2) ∂ν.map ((↑) : K₀ → P) :=
        congrArg (fun μ : Measure P ↦ ∫ θ, H ((θ,s.1),s.2) ∂μ) push.symm
      _ = _ := (MeasurableEmbedding.subtype_coe hK.measurableSet).integral_map _
  have smooth := gaussianTensorRead_smooth T A
  obtain ⟨C,hC,paid⟩ := gaussianTensorRead_price T A plateau (N+j)
  let D₀ := ‖widthCoefficientMap (P := P) (n := n) (B := B) j‖
  have hd : 0 ≤ D₀ := norm_nonneg (widthCoefficientMap (P := P) (n := n) (B := B) j)
  refine ⟨(D₀*C)*ν.real univ,mul_nonneg (mul_nonneg hd hC) measureReal_nonneg,?_⟩
  intro x hx y k hk
  rw [eq]
  have point (θ : K₀) : ‖iteratedFDeriv ℝ k H ((θ.val,x),y)‖ ≤ (D₀*C)*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
    apply (materialWidthCoefficient_price j k _ smooth _).trans
    have h := paid (θ.val,((0:ℝ),x)) (hx θ.val θ.property) y (k+j) (by omega)
    exact (mul_le_mul_of_nonneg_left h hd).trans_eq (mul_assoc _ _ _).symm
  have result := angularIntegral_jet_price ν ((↑) : K₀ → P) continuous_subtype_val H
    (materialWidthCoefficient_smooth j _ smooth) (x,y) k (ae_of_all _ point)
  simpa only [mul_right_comm] using result

end WeightedHaar

section NativeMoment
variable {n : ℕ} {«ι» M Ω Θ P : Type*} {S : Type} [Fintype «ι»] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [MeasurableSpace Ω]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {k : ℕ} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → E (criticalDim n)}
  {«D» : NormalMeanChart S k F (site.chart i) σ} {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}
  {G : CenteredGaussianMenu Ω n} {K W : Set (E n)} {ρ : ℝ → ℝ}
  {plan : GaussianSourcePlan G site i K W ρ} {data : GaussianSourceMeasure A}
  {polar : GaussianSourcePlan.EnergyAgreement plan data} {order : ℕ} {vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)}
  {t : MeanIntensityField A} {ν : Measure Θ} [IsFiniteMeasure ν] {key : Θ → P}
  {m : P × (ℝ × E n) → PolynomialMark (Fin G.size) n (criticalDim n)} {density : P × (ℝ × E n) → ℝ}

/-- Every fixed source contributes an integrable native summand of the
actual material operator. Both factorials, the negative spatial
direction and the source transport are included. -/
theorem GaussianSourcePlan.nativeTerm_integrable_of_angular_material
    (ck : Continuous key) (sm : PolynomialMarkSmooth m) (sd : ContDiff ℝ ∞ density)
    (menu : Set (P × (ℝ × X))) (compact : IsCompact menu) (c : ℝ) (pos : 0 < c)
    (floor : ∀ p ∈ menu, ∀ y : X, c*‖y‖^2 ≤ (m p).damping y y)
    (mass : ℝ≥0) (native : data.measure ≤ mass • (volume : Measure X))
    (O : Set (ℝ × X)) (op : IsOpen O) (center : ((0:ℝ),data.center) ∈ O)
    (R : GaussianSourcePlan.AngularMaterialRealization plan data polar order vanish t ν key m density O)
    (reached : ∀ x, ((0:ℝ),x) ∈ O → ∀ᵐ θ ∂ν, (key θ,((0:ℝ),x)) ∈ menu)
    (j r : ℕ) (read : ∀ x, ((0:ℝ),x) ∈ O → ∀ y, MeasurableEmbedding (R.angle x) ∨ AEStronglyMeasurable
      ((plan.materialFromEnergy data polar order vanish).kernelCoefficient j x y)
      ((plan.materialFromEnergy data polar order vanish).siteLaw x)) :
    let L := plan.materialFromEnergy data polar order vanish
    Integrable (L.nativeTerm t j r) L.nativeMeasure := by
  intro L
  have bought := GaussianSourcePlan.exists_material_centerAmplitude_rows
    (plan := plan) (data := data) (polar := polar) (order := order) (vanish := vanish) (t := t) (ν := ν)
    (m := m) (density := density) (key := key) ck sm sd menu compact c pos floor mass native j r
  refine Exists.elim bought fun _ fees ↦ ?_
  refine Exists.elim fees.2 fun a pay ↦ ?_
  have ha := pay.1
  refine Exists.elim (pay.2 ⟨1,one_pos⟩ le_rfl O op R reached read) fun rows spec ↦ ?_
  have envelope := spec.2
  have result := rows.signed_offset_integrable r le_rfl data.center center (half_pos pos) ha (envelope r) mass native
  exact L.transport.toContinuousLinearMap.integrable_comp (result.smul ((r.factorial:ℝ)⁻¹))

end NativeMoment
end CriticalEmbedding.Endpoint
