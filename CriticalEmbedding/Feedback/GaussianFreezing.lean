import CriticalEmbedding.Feedback.NormalizedFreezing

/-! The zeroth coefficient of the measured physical Gaussian family is
even. The density, transport and angular law remain the original ones. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal InnerProductSpace
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 260000

theorem floor_gaussian_second_moment (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : E n => Real.exp (-c*‖y‖^2) * ‖y‖^2) := by
  have p := half_pos hc
  apply ((integrable_floor_gaussian n p).const_mul (c/2)⁻¹).mono'
    (by fun_prop : Continuous (fun y : E n => Real.exp (-c*‖y‖^2) * ‖y‖^2)).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), le_inv_mul_iff₀ p]
  have pos := Real.add_one_le_exp (c/2 * ‖y‖^2)
  have le : c/2 * ‖y‖^2 ≤ Real.exp (c/2 * ‖y‖^2) := by linarith only [pos]
  calc
    _ = Real.exp (-c * ‖y‖^2) * (c/2 * ‖y‖^2) := by ring
    _ ≤ Real.exp (-c * ‖y‖^2) * Real.exp (c/2 * ‖y‖^2) :=
      mul_le_mul_of_nonneg_left le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable {n k : ℕ} {M «ι» P I : Type*} {S : Type}
  [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Pos" => {r:ℝ // 0<r}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))


theorem windowedOriginalTensor_zero_even (a : I) (t : MeanIntensityField A)
    (χ : X → ℝ) (z y : X) :
    G.windowedOriginalTensor pol a t 0 χ (z,-y) =
      G.windowedOriginalTensor pol a t 0 χ (z,y) := by
  let L := G.mother pol a
  change χ z • L.toTaylor.centerAmplitude t 0 (-y) z =
    χ z • L.toTaylor.centerAmplitude t 0 y z
  have profiles (θ : Kθ) : L.profile z (-y) θ = L.profile z y θ := by
    let Q := ((G.menu a).mark θ (0,z)).damping
    change nativeGaussianProfile (G.jacobian a z) Q (-y) =
      nativeGaussianProfile (G.jacobian a z) Q y
    simp only [nativeGaussianProfile, map_neg, neg_apply, neg_neg]
  change χ z • ((L.siteIntensity t z * L.centerJacobian z) •
      (∫ θ, L.kernelCoefficient 0 z (-y) θ ∂L.siteLaw z)) =
    χ z • ((L.siteIntensity t z * L.centerJacobian z) •
      (∫ θ, L.kernelCoefficient 0 z y θ ∂L.siteLaw z))
  cases eq : L.site z with
  | none => simp only [MaterialPrimarySource.siteIntensity,eq,zero_mul,zero_smul]
  | some key =>
    obtain ⟨u,b,l⟩ := key
    have agree : (fun θ => L.kernelCoefficient 0 z (-y) θ) =
        (fun θ => L.kernelCoefficient 0 z y θ) := by
      funext θ
      rw [L.kernelCoefficient_zero_of_limit z (-y) θ u b l _ (L.leading z u b l eq (-y) θ),
        L.kernelCoefficient_zero_of_limit z y θ u b l _ (L.leading z u b l eq y θ), profiles]
    rw [agree]

/-- The original angular reading at zero width pays the replacement of
a smooth spatial weight by its value at the physical grid node.
The price is chosen before the amplitude and uses the original covector
space, the original compact set and the same signed centre table. -/
theorem windowedOriginalTensor_freezing (a : I) (t : MeanIntensityField A)
    (coeff : G.Coefficients a t) (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (inside : tsupport χ ⊆ «D».domain)
    (weight : X → ℝ) (sw : ContDiff ℝ ∞ weight) (support : HasCompactSupport weight)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let H := G.windowedOriginalTensor pol a t 0 χ
    ∃ fee ≥ (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (r d v : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
      (d:ℝ) = Real.sqrt (h^(blockExponent stage + 2*par.β)) →
      (v:ℝ) = Real.sqrt (h^(blockExponent stage)) →
        let S₀ := physicalLatticeSites (tsupport χ) compact r
        ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • freezeDifference S₀ r d weight H) fee := by
  intro H
  let N := J+q+1
  let m := J+N+n+2
  obtain ⟨C,_,price⟩ := normalized_even_packet.{0} par J q high
  obtain ⟨sh,off,c,hc,F,nn,all⟩ :=
    G.exists_windowedOriginalTensor_mixed_rows pol a t coeff 0 m χ smooth compact inside
  let g := fun y : X => F*Real.exp (-c*‖y‖^2)
  have hg : Integrable g := (integrable_floor_gaussian n hc).const_mul F
  have moment : Integrable (fun y => g y * ‖y‖^2) := by
    simpa only [g,mul_assoc] using (floor_gaussian_second_moment n hc).const_mul F
  obtain ⟨P,rows⟩ := growingPrimary_cutoff_price weight support sw m
  have paid : WeightedJetBound m ⟨1,one_pos⟩ univ weight P := by
    refine ⟨P.2,?_⟩
    intro i hi x _
    have e := (rows 1 (by simp) univ).budget.2.2 i hi x (mem_univ _)
    simpa only [one_smul] using e
  let fee := (2:ℝ)^J * (P:ℝ) * normalizedPacketPrice n N C g +
    normalizedPacketPrice n N C (fun y => (2:ℝ)^m * (P:ℝ) * g y)
  refine ⟨max 0 fee, le_max_left _ _, ?_⟩
  intro h hp small r d v spacing physical coarse S₀
  exact (price g hg moment P h hp small r d v spacing physical coarse
    (tsupport χ) compact Cov H sh off (G.windowedOriginalTensor_zero_even pol a t χ)
    all weight sw paid).increase (le_max_right 0 fee)

#print axioms windowedOriginalTensor_freezing

/-- A single owner buffer for all sheets and all subsequent spacings. -/
def ownerPacketWindow {l : ℕ} (c : E l) (w : ℝ) (pos : 0 < w) : ContDiffBump c :=
  ⟨3*w/4,w,by linarith,by linarith⟩

/-- The original owner table uses the unmodified stencil of the closed
room. The centre window disappears from the frozen summand because the
spatial weight is supported on the inner half of that same room. -/
theorem windowedOriginalTensor_owner (a : I) (t : MeanIntensityField A)
    (coeff : G.Coefficients a t) (c : X) (w : ℝ) (pos : 0 < w)
    (inside : closedBall c w ⊆ «D».domain)
    (weight : X → ℝ) (sw : ContDiff ℝ ∞ weight)
    (support : tsupport weight ⊆ closedBall c (w/2))
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let χ := ownerPacketWindow c w pos
    let slow := G.windowedOriginalTensor pol a t 0 χ
    let frozen := G.windowedOriginalTensor pol a t 0 weight
    ∃ fee ≥ (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (r d v : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
      (d:ℝ) = Real.sqrt (h^(blockExponent stage + 2*par.β)) →
      (v:ℝ) = Real.sqrt (h^(blockExponent stage)) →
        let S₀ := physicalLatticeSites (closedBall c w) (isCompact_closedBall _ _) r
        ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • (fun z =>
          weight z • packetLattice S₀ r d slow z - packetLattice S₀ r d frozen z)) fee := by
  intro χ slow frozen
  have region : tsupport (χ : X → ℝ) = closedBall c w := χ.tsupport_eq
  have compact : HasCompactSupport weight :=
    (isCompact_closedBall c (w/2)).of_isClosed_subset (isClosed_tsupport weight) support
  have erase : centreWeighted weight slow = frozen := by
    funext p
    by_cases zero : weight p.1 = 0
    · simp only [centreWeighted,frozen,windowedOriginalTensor,zero,zero_smul]
    have member := support (subset_tsupport weight zero)
    have one : χ p.1 = 1 :=
      χ.one_of_mem_closedBall (closedBall_subset_closedBall
        (show w/2 ≤ 3*w/4 by linarith) member)
    simp only [centreWeighted,slow,frozen,windowedOriginalTensor,one,one_smul]
  obtain ⟨fee,nonneg,paid⟩ := G.windowedOriginalTensor_freezing pol a t coeff χ
    χ.contDiff χ.hasCompactSupport (region.subset.trans inside) weight sw compact par J q high
  refine ⟨fee,nonneg,?_⟩
  intro h hp small r d v spacing fd fv S₀
  have sites : physicalLatticeSites (tsupport (χ : X → ℝ)) χ.hasCompactSupport r = S₀ := by
    ext i
    simp only [S₀,mem_physicalLatticeSites,region]
  have estimate := paid h hp small r d v spacing fd fv
  change ForcingJet J v univ univ (((d:ℝ)^2)⁻¹ • freezeDifference
    (physicalLatticeSites (tsupport (χ : X → ℝ)) χ.hasCompactSupport r) r d weight slow) fee at estimate
  rw [sites] at estimate
  unfold freezeDifference at estimate
  rw [erase] at estimate
  exact estimate

#print axioms windowedOriginalTensor_owner

#print axioms windowedOriginalTensor_zero_even

end SpatialGaussianFamily
#print axioms floor_gaussian_second_moment
end CriticalEmbedding.Endpoint
