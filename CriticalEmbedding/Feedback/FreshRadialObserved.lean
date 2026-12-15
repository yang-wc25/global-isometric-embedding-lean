import CriticalEmbedding.Feedback.FreshRadialProfiles
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
  {Θ J : Type*}
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Pointwise transported bounds, in the same chart and with no second
loss of a wavelength, control every directional velocity jet. -/
theorem freshRadial_velocity {ob : OpenPartialHomeomorph M X}
    (atlas : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ ob.target) {m : ℕ} (ell : Pos)
    {F : M → Y} (smooth : ContMDiff IM IY ∞ F)
    {fee : ℝ} (paid : NativePacketBound ob z m ell F fee) (u : X) :
    ForcingJet m ell ob.target {z} (fun y => weightChartVelocity ob F y u) (‖u‖ * fee) := by
  have reg : ContDiffOn ℝ ∞ (F ∘ (ob.symm : X → M)) ob.target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn
  have deriv := ((contDiffOn_infty_iff_fderiv_of_isOpen ob.open_target).mp reg).2
  have fn : 0 ≤ fee := (norm_nonneg _).trans paid.1
  have j : ForcingJet m ell ob.target {z} (fderiv ℝ (F ∘ (ob.symm : X → M))) fee := by
    refine ⟨deriv,deriv.of_le (by simp),fn,?_⟩
    intro k hk x hx
    have eq : x = z := mem_singleton_iff.mp hx
    subst x
    rw [norm_iteratedFDeriv_fderiv]
    have h := paid.2 k hk
    rw [iteratedFDerivWithin_of_isOpen _ ob.open_target hz] at h
    exact h
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y u
  have en : ‖ev‖ ≤ ‖u‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    exact (f.le_opNorm u).trans_eq (mul_comm _ _)
  have sub : ({z} : Set X) ⊆ ob.target := singleton_subset_iff.mpr hz
  apply ForcingJet.congr ob.open_target sub ((ForcingJet.linear ob.open_target sub ev j).increase
    (mul_le_mul_of_nonneg_right en fn))
  intro x hx
  exact (fderiv_chart_repr_apply _ ob atlas hx
    (smooth.contMDiffAt.mdifferentiableAt (by simp)) u).symm

/-- Build the sampled material directly from the demodulated profiles.
No price is required on derivatives of the separate unweighted shapes. -/
def freshRadial_sampled (B : FixedGaussianMaterial site) (m : ℕ) (profile : ℝ≥0)
    (re : ForcingJet (m+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset B.center B.width '' B.body)
      (fun y => GaussianPrimary.envelope y • B.realShape y) profile)
    (im : ForcingJet (m+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset B.center B.width '' B.body)
      (fun y => GaussianPrimary.envelope y • B.imagShape y) profile) :
    SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal)
      (B.onManifold B.nativeImag) (B.extension.phase ∘ (B.chart.symm : X → M))
      ((B.width:ℝ)^2) m where
  center := B.center
  frequency := B.frequency
  spatial := B.width
  width := rfl
  realShape := B.realShape
  imagShape := B.imagShape
  native := B.extension.buffer
  normalized := univ
  openNative := B.extension.openBuffer
  openNormalized := isOpen_univ
  marked := B.extension.bodyIn
  target := B.extension.domainIn
  maps := fun _ _ => mem_univ _
  phase := B.extension.agrees
  realPosition := fun x hx => (B.real_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds
  imagPosition := fun x hx => (B.imag_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds
  profile := profile
  realJets := re
  imagJets := im

/-- The source is paid at the real site resolution δ, including zero charge
outside its native footprint. -/
theorem freshRadial_observed (B : FixedGaussianMaterial site) (m : ℕ) (profile : ℝ≥0)
    (re : ForcingJet (m+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset B.center B.width '' B.body)
      (fun y => GaussianPrimary.envelope y • B.realShape y) profile)
    (im : ForcingJet (m+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset B.center B.width '' B.body)
      (fun y => GaussianPrimary.envelope y • B.imagShape y) profile)
    (small : (B.width:ℝ) ≤ 1) (band : site.δ ≤ (B.width:ℝ)^2)
    (b : L) (z : X) (hz : z ∈ site.obs b) (u : X) :
    let ell : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let ob := site.chart b
    let cost := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
    let P := spatialPrimaryNativePrice m ‖B.frequency‖ profile
    let fee := if ob.symm z ∈ B.chart.symm '' B.body then packetTransitionPrice cost m * P else 0
    ForcingJet m ell ob.target {z}
      (fun y => weightChartVelocity ob (B.onManifold B.nativeReal) y u) (‖u‖ * fee) ∧
    ForcingJet m ell ob.target {z}
      (fun y => weightChartVelocity ob (B.onManifold B.nativeImag) y u) (‖u‖ * fee) := by
  intro ell ob cost P fee
  have paid := spatialPrimary_observed_native site B (freshRadial_sampled B m profile re im)
    small band b z hz
  have atlas : ob ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hit : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  exact ⟨freshRadial_velocity atlas hit ell B.real_spec.1 paid.1 u,
    freshRadial_velocity atlas hit ell B.imag_spec.1 paid.2 u⟩

/-- On the true observer chart and the physical resolution δ, the
untruncated comparison and the zero-body installation differ by the paid
high-order charge. The only profile input lies in normalized coordinates. -/
theorem freshRadialSelected_observed {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ap : 0 < a) (small : a ≤ 1) (thin : a^P.β ≤ 1/4)
    (mask : X → ℝ) (c : X) (A : ℝ) (Z : Θ → FixedGaussianMaterial site)
    (pick : J → Θ) (j : J) {jac : ℝ} (intensity : Θ → ℝ) (weight : J → ℝ)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ j, 0 ≤ weight j)
    (m : ℕ) (profile : ℝ≥0)
    (b : L) (z : X) (hz : z ∈ site.obs b) (u v : X) :
    let θ := pick j
    let B := Z θ
    let e := blockExponent stage
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)⟩
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt (a^P.β)
    let N := nativeGridFeedbackDepth n stage - 520 + 1
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let α := freshRadialCenter mask c (d*(2/ρ))
    let ell : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let ob := site.chart b
    let cost := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
    let base := spatialPrimaryNativePrice m ‖B.frequency‖ profile
    let fee := if ob.symm z ∈ B.chart.symm '' B.body then packetTransitionPrice cost m * base else 0
    let price := (2:ℝ)^m*(‖u‖ * fee)*(‖v‖ * fee)
    (∀ ν, (Z ν).body ⊆ Metric.closedBall c (d*(2/ρ))) →
    ForcingJet N w univ univ mask A →
    (B.width:ℝ) ≤ 1 → site.δ ≤ (B.width:ℝ)^2 →
    ForcingJet (m+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset B.center B.width '' B.body)
      (fun y => GaussianPrimary.envelope y • B.realShape y) profile →
    ForcingJet (m+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset B.center B.width '' B.body)
      (fun y => GaussianPrimary.envelope y • B.imagShape y) profile →
    let T := freshRadialPhysical Z α
    ((T θ).body ⊆ (Z θ).body ∩ tsupport mask ∧ (α = 0 → (T θ).body = ∅)) ∧
    ForcingJet m ell ob.target {z}
      (fun y => gain * ((freshRadialSelected Z jac (mask c) intensity pick weight).chartMean ob j y u v -
        (freshRadialSelected T jac α intensity pick weight).chartMean ob j y u v))
      (|weight j * (jac * intensity θ)| * (a^(1/8+1/40:ℝ) * A^2) * price) := by
  intro θ B e w d ρ N gain α ell ob cost base fee price body jets smallB band re im T
  have hit : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have wu := freshRadial_observed B m profile re im smallB band b z hz u
  have wv := freshRadial_observed B m profile re im smallB band b z hz v
  have paid := freshRadialPhysical_payment P ap small thin mask c A
    ob.open_target (singleton_subset_iff.mpr hit) Z ob pick j u v intensity weight hj hi hw
    body jets wu.1 wv.1 wu.2 wv.2
  refine ⟨paid.1,?_⟩
  have half : |(1/2:ℝ)| * (price + price) = price := by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    ring
  rw [← half]
  exact paid.2


/-- First buy the fixed aperture. Then choose a *single* preselection
carrier per actual mark, independent of the quadrature rule, weight,
angle costs, masks and observing chart. The input profile prices do not
pay for the carrier phase or for the aperture derivatives. -/
theorem freshRadialPacket_observed (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
      (B₀ : Θ → FixedGaussianMaterial site) (P Q : Θ → X → Y)
      (R : Θ → ℝ≥0) (c : X),
    let a := site.amplitude
    let e := blockExponent stage
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rad := a^par.β
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt rad
    let N := nativeGridFeedbackDepth n stage - 520 + 1
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let ell : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    rad ≤ 1/4 → site.δ = a^(e + 2*fourthExitSlope stage) →
    (∀ θ, (B₀ θ).center = c) → (∀ θ, ((B₀ θ).width:ℝ) = d) →
    (∀ θ, (B₀ θ).cutoff = (fun y => χ (rad • y))) →
    (∀ θ, ForcingJet (m+1) ⟨1,one_pos⟩ univ univ
      (fun y => GaussianPrimary.envelope y • P θ y) (R θ)) →
    (∀ θ, ForcingJet (m+1) ⟨1,one_pos⟩ univ univ
      (fun y => GaussianPrimary.envelope y • Q θ y) (R θ)) →
    ∃ Z : Θ → FixedGaussianMaterial site,
      (∀ θ, let B := Z θ
        B.source = (B₀ θ).source ∧ B.center = c ∧ (B.width:ℝ) = d ∧
        B.frequency = (B₀ θ).frequency ∧ B.body ⊆ (B₀ θ).body ∧
        B.body ⊆ Metric.closedBall c (d*(2/ρ)) ∧
        (∀ y ∈ B.body, ∀ j, |(y-c) j| ≤ d*(3/rad)) ∧
        ∀ y : X, B.realShape y = χ (ρ • y) • P θ y ∧ B.imagShape y = χ (ρ • y) • Q θ y) ∧
      ∀ (mask : X → ℝ) (A : ℝ), ForcingJet N w univ univ mask A →
      ∀ (pick : J → Θ) (j : J) {jac : ℝ} (intensity : Θ → ℝ) (weight : J → ℝ),
      0 ≤ jac → (∀ θ, 0 ≤ intensity θ) → (∀ i, 0 ≤ weight i) →
      ∀ (b : L) (z : X), z ∈ site.obs b → ∀ u v : X,
      let θ := pick j
      let B := Z θ
      let α := freshRadialCenter mask c (d*(2/ρ))
      let ob := site.chart b
      let cost := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
      let base := spatialPrimaryNativePrice m ‖B.frequency‖ ((2:ℝ≥0)^(m+1)*C*R θ)
      let fee := if ob.symm z ∈ B.chart.symm '' B.body then packetTransitionPrice cost m * base else 0
      let price := (2:ℝ)^m*(‖u‖ * fee)*(‖v‖ * fee)
      let T := freshRadialPhysical Z α
      ((T θ).body ⊆ (Z θ).body ∩ tsupport mask ∧ (α = 0 → (T θ).body = ∅)) ∧
      ForcingJet m ell ob.target {z}
        (fun y => gain * ((freshRadialSelected Z jac (mask c) intensity pick weight).chartMean ob j y u v -
          (freshRadialSelected T jac α intensity pick weight).chartMean ob j y u v))
        (|weight j * (jac * intensity θ)| * (a^(1/8+1/40:ℝ) * A^2) * price) := by
  obtain ⟨C,buy⟩ := freshRadial_profile_choice (M:=M) (L:=L) χ smooth unit supp m
  refine ⟨C,?_⟩
  intro site stage par B₀ P Q R c a e w rad d ρ N gain ell thin scale center width cut re im
  have pos : 0 < rad := Real.rpow_pos_of_pos site.positive _
  have gap := freshRadialCenter_fourth_scale par site.positive site.small thin
  choose Z plan using fun θ => buy (B₀ θ) (P θ) (Q θ) (R θ) (re θ) (im θ)
    rad ρ pos gap.1 gap.2.1 (cut θ)
  have bodies (θ : Θ) : (Z θ).body ⊆ Metric.closedBall c (d*(2/ρ)) := by
    rw [← center θ,← width θ]
    exact (plan θ).2.2.2.2.2.1
  have matching (θ : Θ) : ((Z θ).width:ℝ) = d := by
    rw [(plan θ).2.2.1,width θ]
  refine ⟨Z,?_,?_⟩
  · intro θ B
    obtain ⟨src,ct,wd,fq,body,_,box,_,_,same,_⟩ := plan θ
    refine ⟨src,ct.trans (center θ),matching θ,fq,body.trans inter_subset_left,
      bodies θ,?_,same⟩
    rw [← center θ,← width θ]
    exact box
  · intro mask A jets pick j jac intensity weight hj hi hw b z hz u v θ B α ob cost base fee price T
    have hd : d^2 = site.δ := (Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)).trans scale.symm
    have smallδ : site.δ ≤ 1 := by
      rw [scale]
      exact Real.rpow_le_one site.positive.le site.small
        (add_nonneg (blockExponent_pos stage).le
          (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le))
    have bs : ((Z θ).width:ℝ) ≤ 1 := by
      rw [matching θ]
      nlinarith only [hd,smallδ]
    have band : site.δ ≤ ((Z θ).width:ℝ)^2 := by rw [matching θ,hd]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,pr,pi⟩ := plan θ
    exact freshRadialSelected_observed par site.positive site.small thin mask c A Z pick j
      intensity weight hj hi hw m ((2:ℝ≥0)^(m+1)*C*R θ) b z hz u v bodies jets bs band pr pi

#print axioms freshRadial_velocity
#print axioms freshRadialSelected_observed
#print axioms freshRadialPacket_observed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
