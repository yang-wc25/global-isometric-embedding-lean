import CriticalEmbedding.Feedback.FlightTaylor
import CriticalEmbedding.Feedback.HistoryNativeReading

/-! The two Taylor estimates needed for the continuous physical history.
The fixed signed weight is the power of the previous width. Each
derivative of the physical width and each derivative of the centre
consumes one more such power. The actual angular mass is used once. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Restriction to a fixed offset does not increase a joint jet. -/
theorem fixed_offset_jet {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Z × X → V) (sf : ContDiff ℝ ∞ f)
    (z : Z) (y : X) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun w => f (w,y)) z‖ ≤ ‖iteratedFDeriv ℝ k f (z,y)‖ := by
  let b : Z × X := (0,y)
  let L := ContinuousLinearMap.inl ℝ Z X
  have pt (w : Z) : b + L w = (w,y) := by simp [b,L]
  simpa only [pt] using material_affine_slice_bound f sf b L
    (ContinuousLinearMap.norm_inl_le_one ℝ Z X) z k

#print axioms fixed_offset_jet

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}
local notation "Cov" => StrongDual ℝ S
local notation "Phase" => (ℝ × X)

namespace Coefficients
variable (E₀ : G.Coefficients a t)

/-- All physical width derivatives before taking a coefficient.
The scale can include an arbitrary signed grade. -/
theorem prior_angular_jet (z : Phase) (y : X) (m : ℕ)
    {scale B mass : ℝ} (hs : 0 < scale) (nn : 0 ≤ B)
    (law : G.law₀.real univ ≤ mass)
    (raw : ∀ θ : Kθ,
      scale*‖iteratedFDeriv ℝ m E₀.historyTensor ((θ.val,z),y)‖ ≤ B) :
    scale*‖iteratedFDeriv ℝ m (fun p : Phase => E₀.cutAngularMean 0 (p,y)) z‖ ≤ B*mass := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  have sf : ContDiff ℝ ∞ E₀.historyTensor := by
    unfold Coefficients.historyTensor
    exact gaussianTensorRead_smooth _ _
  have sm : ContDiff ℝ ∞ (E₀.cutAngularMean 0) :=
    angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val E₀.historyTensor sf
  apply (mul_le_mul_of_nonneg_left (fixed_offset_jet _ sm z y m) hs.le).trans
  have bound := angularIntegral_jet_price G.law₀ ((↑) : Kθ → P) continuous_subtype_val
    E₀.historyTensor sf (z,y) m (ae_of_all _ fun θ => (le_inv_mul_iff₀ hs).mpr (raw θ))
  apply (mul_le_mul_of_nonneg_left bound hs.le).trans
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  exact mul_le_mul_of_nonneg_left law nn

/-- Smooth centre representative for a single width coefficient.
The integral uses the very same history tensor and original angle law. -/
def priorCentre (j : ℕ) (y z : X) : Cov :=
  angularIntegral G.law₀ ((↑) : Kθ → P) (materialWidthCoefficient j E₀.historyTensor) (z,y)

theorem prior_centre_smooth (j : ℕ) (y : X) : ContDiff ℝ ∞ (E₀.priorCentre j y) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  have sf : ContDiff ℝ ∞ E₀.historyTensor := by
    unfold Coefficients.historyTensor
    exact gaussianTensorRead_smooth _ _
  exact (angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val _
    (materialWidthCoefficient_smooth j _ sf)).comp (contDiff_id.prodMk contDiff_const)

theorem prior_centre_eq (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (j : ℕ) (y z : X) (hz : z ∈ «D».domain) :
    (G.mother pol a).toTaylor.centerAmplitude t j y z = E₀.priorCentre j y z := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  exact GaussianSourcePlan.material_centerAmplitude_eq E₀.smooth E₀.smoothDensity
    (Kθ ×ˢ ({(0:ℝ)} ×ˢ E₀.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod E₀.compact))
    E₀.floor.choose E₀.floor.choose_spec.1 E₀.floor.choose_spec.2 E₀.openBuffer
    (E₀.realization (pol:=pol)) j z y (E₀.centers z hz) (Or.inl MeasurableEmbedding.id)

/-- Transfer of the normalized joint derivative to the fixed offset.
This step does not spend an inverse angular radius. -/
theorem prior_centre_jet (v : Pos) (ℓ j b : ℕ) (z y : X)
    {B mass : ℝ} (nn : 0 ≤ B) (law : G.law₀.real univ ≤ mass)
    (raw : ∀ θ : Kθ, ((v:ℝ)^ℓ*(v:ℝ)^(b+j)) *
      ‖iteratedFDeriv ℝ (b+j) E₀.historyTensor ((θ.val,(0,z)),y)‖ ≤ B) :
    ((v:ℝ)^(ℓ+j)*(v:ℝ)^b) * ‖iteratedFDeriv ℝ b (E₀.priorCentre j y) z‖ ≤ B*mass := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  have sf : ContDiff ℝ ∞ E₀.historyTensor := by
    unfold Coefficients.historyTensor
    exact gaussianTensorRead_smooth _ _
  have sm := angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val _
    (materialWidthCoefficient_smooth j _ sf)
  exact (mul_le_mul_of_nonneg_left (fixed_offset_jet _ sm z y b)
    (mul_nonneg (pow_nonneg v.property.le _) (pow_nonneg v.property.le _))).trans
    (history_angular_coefficient G.law₀ ((↑) : Kθ → P) continuous_subtype_val
      E₀.historyTensor sf z y v ℓ j b nn law raw)

#print axioms prior_angular_jet
#print axioms prior_centre_smooth
#print axioms prior_centre_eq
#print axioms prior_centre_jet

/-- The physical width remainder with the centre held at the destination
of its flight. The top derivative is needed along the width segment. -/
theorem prior_width_remainder (v d : Pos) (ℓ q b : ℕ) (x y : X)
    {B mass : ℝ} (nn : 0 ≤ B) (law : G.law₀.real univ ≤ mass)
    (raw : ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ,
      ((v:ℝ)^ℓ*(v:ℝ)^(b+(q+1))) *
        ‖iteratedFDeriv ℝ (b+(q+1)) E₀.historyTensor ((θ.val,(s,x)),y)‖ ≤ B) :
    let f := fun p : Phase => E₀.cutAngularMean 0 (p,y)
    let rem := fun z : X => f ((d:ℝ),z) - frechetTaylor f q (0,z) ((d:ℝ),0)
    ContDiff ℝ ∞ rem ∧ ((v:ℝ)^ℓ*(v:ℝ)^b) * ‖iteratedFDeriv ℝ b rem x‖ ≤
      (B*mass)*((d:ℝ)/(v:ℝ))^(q+1) := by
  intro f rem
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  have sf : ContDiff ℝ ∞ f := by
    have st : ContDiff ℝ ∞ E₀.historyTensor := by
      unfold Coefficients.historyTensor
      exact gaussianTensorRead_smooth _ _
    exact (angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val _ st).comp
      (contDiff_id.prodMk contDiff_const)
  let w : Phase := ((d:ℝ),0)
  let J := ContinuousLinearMap.inr ℝ ℝ X
  let h := fun p : Phase => f (w+p) - frechetTaylor f q p w
  have sh : ContDiff ℝ ∞ h :=
    (sf.comp (contDiff_const.add contDiff_id)).sub (flight_taylor_smooth f sf w q)
  have eq : rem = h ∘ J := by
    funext z
    simp only [rem,h,J,w,Function.comp_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
      add_zero,zero_add]
  rw [eq]
  refine ⟨sh.comp J.contDiff,?_⟩
  have nj : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖((0:ℝ),p)‖ ≤ 1*‖p‖
    simp [Prod.norm_def]
  have sub := material_affine_slice_bound h sh 0 J nj x b
  simp only [zero_add] at sub
  apply (mul_le_mul_of_nonneg_left sub (mul_nonneg (pow_nonneg v.property.le ℓ)
    (pow_nonneg v.property.le b))).trans
  have length : ‖w‖ = (d:ℝ) := by
    simp [w,Prod.norm_def,Real.norm_eq_abs,abs_of_pos d.property,d.property.le]
  rw [← length]
  apply flight_previous_taylor f sf q b ((0:ℝ),x) w v.property (pow_pos v.property ℓ)
    (mul_nonneg nn (measureReal_nonneg.trans law))
  intro s hs
  have pt : ((0,x):Phase) + s • w = (s*(d:ℝ),x) := by simp [w]
  rw [pt]
  exact E₀.prior_angular_jet _ y _ (mul_pos (pow_pos v.property _) (pow_pos v.property _)) nn law
    (raw _ ⟨mul_nonneg hs.1 d.property.le,mul_le_of_le_one_left d.property.le hs.2⟩)

/-- Centre displacement for the same width coefficient. Its growth in
the frozen offset is kept explicit for one Gaussian absorption. -/
theorem prior_centre_remainder (v d : Pos) (ℓ j r b : ℕ) (z y : X)
    {B mass : ℝ} (nn : 0 ≤ B) (law : G.law₀.real univ ≤ mass)
    (raw : ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ,
      ((v:ℝ)^ℓ*(v:ℝ)^(b+(r+1)+j)) *
        ‖iteratedFDeriv ℝ (b+(r+1)+j) E₀.historyTensor ((θ.val,(0,z-s • y)),y)‖ ≤ B) :
    let g := E₀.priorCentre j y
    let rem := fun x : X => g (x-(d:ℝ) • y) - frechetTaylor g r x ((d:ℝ) • (-y))
    ContDiff ℝ ∞ rem ∧ ((v:ℝ)^(ℓ+j)*(v:ℝ)^b) * ‖iteratedFDeriv ℝ b rem z‖ ≤
      (B*mass)*(((d:ℝ)/(v:ℝ))*‖y‖)^(r+1) := by
  intro g rem
  have sg : ContDiff ℝ ∞ g := E₀.prior_centre_smooth j y
  let w := (d:ℝ) • (-y)
  have eq : rem = (fun x : X => g (w+x) - frechetTaylor g r x w) := by
    funext x
    change g (x-(d:ℝ) • y) - _ = _
    rw [show x-(d:ℝ) • y = w+x by rw [add_comm w]; simp [w,sub_eq_add_neg]]
  rw [eq]
  refine ⟨(sg.comp (contDiff_const.add contDiff_id)).sub (flight_taylor_smooth g sg w r),?_⟩
  have length : ‖w‖ / (v:ℝ) = ((d:ℝ)/(v:ℝ))*‖y‖ := by
    rw [show w = (d:ℝ) • (-y) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos d.property,norm_neg]
    ring
  rw [← length]
  apply flight_previous_taylor g sg r b z w v.property (pow_pos v.property (ℓ+j))
    (mul_nonneg nn (measureReal_nonneg.trans law))
  intro s hs
  have pt : z + s • w = z-(s*(d:ℝ)) • y := by simp [w,smul_smul,sub_eq_add_neg]
  rw [pt]
  exact E₀.prior_centre_jet v ℓ j (b+(r+1)) _ y nn law
    (raw _ ⟨mul_nonneg hs.1 d.property.le,mul_le_of_le_one_left d.property.le hs.2⟩)

#print axioms prior_width_remainder
#print axioms prior_centre_remainder

end Coefficients
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
