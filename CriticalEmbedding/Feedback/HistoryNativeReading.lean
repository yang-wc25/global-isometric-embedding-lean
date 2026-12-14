import CriticalEmbedding.Endpoint.SpatialMaterialRows

/-! # Normalized signed coefficients on the native angular law

The Taylor width coefficient costs at most one, and the factorial of the
signed moment cancels the factorial from Gaussian absorption. This leaves
a single price independent of the split of the degree into width and
signed offset derivatives. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary

variable {n : ℕ} {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Wide" => ((P × (ℝ × X)) × X)
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_width_norm (j : ℕ) :
    ‖widthCoefficientMap (P:=P) (n:=n) (B:=V) j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  let u : Wide := ((0,(1,0)),0)
  have unit : ‖u‖ = 1 := by simp [u,Prod.norm_def]
  have h := f.le_opNorm (fun _ => u)
  simp only [unit,Finset.prod_const_one,mul_one] at h
  have one : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  change ‖((j.factorial:ℝ)⁻¹) • f (fun _ => u)‖ ≤ 1*‖f‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ)⁻¹)]
  exact mul_le_mul (inv_le_one_of_one_le₀ one) h (norm_nonneg _) zero_le_one

#print axioms history_width_norm

section Integration

variable [CompleteSpace V] {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- Transfer the scale before integrating. The key is the same
continuous angular coordinate in the physical realization. -/
theorem history_angular_coefficient (μ : Measure Θ) [IsFiniteMeasure μ]
    (key : Θ → P) (ck : Continuous key) (F : Wide → V) (sf : ContDiff ℝ ∞ F)
    (z y : X) (w : Pos) (ℓ j b : ℕ) {B L : ℝ} (nn : 0 ≤ B)
    (law : μ.real univ ≤ L)
    (paid : ∀ θ, ((w:ℝ)^ℓ*(w:ℝ)^(b+j)) *
      ‖iteratedFDeriv ℝ (b+j) F ((key θ,(0,z)),y)‖ ≤ B) :
    ((w:ℝ)^(ℓ+j)*(w:ℝ)^b) *
      ‖iteratedFDeriv ℝ b (angularIntegral μ key (materialWidthCoefficient j F)) (z,y)‖ ≤ B*L := by
  let scale := (w:ℝ)^(ℓ+j)*(w:ℝ)^b
  have sp : 0 < scale := mul_pos (pow_pos w.property _) (pow_pos w.property _)
  let J := materialWidthCoefficient j F
  have each (θ : Θ) : ‖iteratedFDeriv ℝ b J ((key θ,z),y)‖ ≤ scale⁻¹*B := by
    have upper : ‖iteratedFDeriv ℝ (b+j) F ((key θ,(0,z)),y)‖ ≤ scale⁻¹*B := by
      apply (le_inv_mul_iff₀ sp).mpr
      rw [show scale = (w:ℝ)^ℓ*(w:ℝ)^(b+j) by unfold scale; rw [pow_add,pow_add]; ring]
      exact paid θ
    apply (materialWidthCoefficient_price j b F sf ((key θ,z),y)).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (history_width_norm (P:=P) (n:=n) (V:=V) j)).trans upper
  have bound := angularIntegral_jet_price μ key ck J (materialWidthCoefficient_smooth j F sf)
    (z,y) b (ae_of_all _ each)
  apply (mul_le_mul_of_nonneg_left bound sp.le).trans
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ sp.ne',one_mul]
  exact mul_le_mul_of_nonneg_left law nn

#print axioms history_angular_coefficient

private theorem history_freeze (f : X × X → V) (sf : ContDiff ℝ ∞ f) (z y : X) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x => f (x,y)) z = (iteratedFDeriv ℝ j f (z,y)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inl ℝ X X) := by
  let b : X × X := (0,y)
  have grid (x : X) : b+ContinuousLinearMap.inl ℝ X X x = (x,y) := by simp [b]
  simpa only [grid] using material_affine_slice_jet f sf b (ContinuousLinearMap.inl ℝ X X) z j

/-- Every power of the actual offset is paid by half the same damping
exponent. Its factorial cancels the signed Taylor denominator exactly. -/
theorem history_signed_moment (T : V →L[ℝ] V) (H : X × X → V) (reg : ContDiff ℝ ∞ H)
    (z y : X) (w : Pos) (ℓ r b : ℕ) {B c K : ℝ} (nn : 0 ≤ B)
    (pos : 0 < c) (transport : ‖T‖ ≤ K)
    (paid : ((w:ℝ)^ℓ*(w:ℝ)^(b+r))*‖iteratedFDeriv ℝ (b+r) H (z,y)‖ ≤
      B*Real.exp (-c*‖y‖^2)) :
    ((w:ℝ)^(ℓ+r)*(w:ℝ)^b) *
      ‖iteratedFDeriv ℝ b (fun x => signedSpatialMoment T r H (x,y)) z‖ ≤
        K*B*Real.exp (1+1/(2*c))*Real.exp (-(c/2)*‖y‖^2) := by
  let factor := ‖T‖*|(r.factorial:ℝ)⁻¹|
  have fn : 0 ≤ factor := by unfold factor; positivity
  have absorb : ‖y‖^r * Real.exp (-c*‖y‖^2) ≤
      ((r.factorial:ℝ)*Real.exp (1+1/(2*c))) * Real.exp (-(c/2)*‖y‖^2) :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖y‖ ≤ 1+‖y‖) r)
      (Real.exp_pos _).le).trans (absorb_gaussian_power r pos ‖y‖ (norm_nonneg _))
  have fp : 0 < (r.factorial:ℝ) := by positivity
  have cancel : factor*(r.factorial:ℝ) = ‖T‖ := by
    unfold factor
    rw [abs_of_pos (inv_pos.mpr fp),mul_assoc,inv_mul_cancel₀ fp.ne',mul_one]
  apply (mul_le_mul_of_nonneg_left (signedSpatialMoment_price T r b H reg z y)
    (mul_nonneg (pow_nonneg w.property.le (ℓ+r)) (pow_nonneg w.property.le b))).trans
  calc
    _ = (factor*‖y‖^r)*(((w:ℝ)^ℓ*(w:ℝ)^(b+r))*‖iteratedFDeriv ℝ (b+r) H (z,y)‖) := by
      unfold factor
      rw [pow_add,pow_add]
      ring
    _ ≤ (factor*‖y‖^r)*(B*Real.exp (-c*‖y‖^2)) :=
      mul_le_mul_of_nonneg_left paid (mul_nonneg fn (pow_nonneg (norm_nonneg _) _))
    _ = (factor*B)*(‖y‖^r*Real.exp (-c*‖y‖^2)) := by ring
    _ ≤ (factor*B)*(((r.factorial:ℝ)*Real.exp (1+1/(2*c)))*Real.exp (-(c/2)*‖y‖^2)) :=
      mul_le_mul_of_nonneg_left absorb (mul_nonneg fn nn)
    _ = (factor*(r.factorial:ℝ))*B*Real.exp (1+1/(2*c))*Real.exp (-(c/2)*‖y‖^2) := by ring
    _ ≤ _ := by
      rw [cancel]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right transport nn) (Real.exp_pos _).le) (Real.exp_pos _).le

#print axioms history_signed_moment

end Integration

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {k : ℕ} {«ι» M I : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

/-- The floor and compact extension here are only used to identify the
physical coefficient. The price below uses a separately fixed exponent. -/
def Coefficients.historyTensor {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}
    (E : G.Coefficients a t) : Wide → StrongDual ℝ S :=
  gaussianTensorRead ((G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots)
    (GaussianSourcePlan.angularMenu (G.menu a) E.raw E.smooth E.density E.smoothDensity
      (Kθ ×ˢ ({(0:ℝ)} ×ˢ E.compactCenters))
      (G.compactAngle.prod (isCompact_singleton.prod E.compact))
      E.floor.choose E.floor.choose_spec.1 E.floor.choose_spec.2)

#print axioms Coefficients.historyTensor

/-- Price the actual observation derivatives, including the chosen
transport and exactly one original angular mass. No extremum over
realized marks or signed history coefficients is taken. -/
theorem native_history_price (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t) (v : Pos) (ℓ j r N : ℕ)
    {B c K L : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (ht : ‖(G.transport a).toContinuousLinearMap‖ ≤ K) (hl : G.law₀.real univ ≤ L)
    (raw : ∀ θ : Kθ, ∀ z ∈ «D».domain, ∀ y, ∀ k ≤ N+r+j,
      ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k E.historyTensor ((θ.val,(0,z)),y)‖ ≤
        B*Real.exp (-c*‖y‖^2)) :
    ∀ z ∈ «D».domain, ∀ y, ∀ b ≤ N,
      ((v:ℝ)^(ℓ+j+r)*(v:ℝ)^b)*‖iteratedFDeriv ℝ b (G.nativeReading pol a t j r y) z‖ ≤
        K*(B*L)*Real.exp (1+1/(2*c))*Real.exp (-(c/2)*‖y‖^2) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let D₀ := Kθ ×ˢ ({(0:ℝ)} ×ˢ E.compactCenters)
  have compact : IsCompact D₀ := G.compactAngle.prod (isCompact_singleton.prod E.compact)
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E.raw E.smooth E.density E.smoothDensity
    D₀ compact E.floor.choose E.floor.choose_spec.1 E.floor.choose_spec.2
  let R := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let J := materialWidthCoefficient j E.historyTensor
  let H := angularIntegral G.law₀ ((↑) : Kθ → P) J
  let T := (G.transport a).toContinuousLinearMap
  let source := G.mother pol a
  have smooth : ContDiff ℝ ∞ E.historyTensor := gaussianTensorRead_smooth R menu
  have smoothJ := materialWidthCoefficient_smooth j E.historyTensor smooth
  have smoothH : ContDiff ℝ ∞ H :=
    angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val J smoothJ
  have center (z : X) (hz : z ∈ «D».domain) (y : X) :
      source.toTaylor.centerAmplitude t j y z = H (z,y) :=
    GaussianSourcePlan.material_centerAmplitude_eq E.smooth E.smoothDensity D₀ compact
      E.floor.choose E.floor.choose_spec.1 E.floor.choose_spec.2 E.openBuffer
      (E.realization (pol:=pol)) j z y (E.centers z hz) (Or.inl MeasurableEmbedding.id)
  have reading (z : X) (hz : z ∈ «D».domain) (y : X) :
      G.nativeReading pol a t j r y z = signedSpatialMoment T r H (z,y) := by
    have «near» : source.toTaylor.centerAmplitude t j y =ᶠ[𝓝 z] fun x => H (x,y) := by
      filter_upwards [«D».openDomain.mem_nhds hz] with x hx
      exact center x hx y
    change (G.transport a) (((r.factorial:ℝ)⁻¹) •
      iteratedFDeriv ℝ r (source.toTaylor.centerAmplitude t j y) z (fun _ => -y)) = _
    rw [(«near».iteratedFDeriv ℝ r).eq_of_nhds,history_freeze H smoothH]
    rfl
  intro z hz y b hb
  have germ : G.nativeReading pol a t j r y =ᶠ[𝓝 z] fun x => signedSpatialMoment T r H (x,y) := by
    filter_upwards [«D».openDomain.mem_nhds hz] with x hx
    exact reading x hx y
  rw [(germ.iteratedFDeriv ℝ b).eq_of_nhds]
  apply history_signed_moment T H smoothH z y v (ℓ+j) r b
    (mul_nonneg hB (measureReal_nonneg.trans hl)) hc ht
  have bound := history_angular_coefficient G.law₀ ((↑) : Kθ → P) continuous_subtype_val
    E.historyTensor smooth z y v ℓ j (b+r) (mul_nonneg hB (Real.exp_pos _).le) hl
    (fun θ => raw θ z hz y (b+r+j) (by omega))
  exact bound.trans_eq (mul_right_comm _ _ _)

#print axioms native_history_price

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
