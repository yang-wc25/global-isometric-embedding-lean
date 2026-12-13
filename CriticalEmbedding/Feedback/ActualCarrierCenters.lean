import CriticalEmbedding.Feedback.ActualSplitDeterminants

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredActualCarrierCentersRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section RegisteredTiltCarriers
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint CriticalEmbedding.Installation CriticalEmbedding.NewBatch01
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped Classical
set_option maxHeartbeats 44000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 450000

variable [DecidableEq L] {J F : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
local notation "CarrierRow" => (Letter →₀ ℤ)

/-- For the actual primary selection a purchased carrier on the native
cell gives a measured patch with the very same compact sample set. -/
theorem registered_cell_measured
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origins : L → X) (w : Pos) (U : Weight)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (collar : 2 * materialGridRadius n w ≤ site.atlas.radius)
    (o : L) (v : Fin n → ℤ) (l : CarrierRow) :
    let T := site.withMaterialPhases phase wave
    let O := physicalGridSourceBody site.atlas site.center site.scale origins w o v
    let Q := nativeGridPaletteWindow T origins w o v
    let params := nativeGridFeedbackParameters (κ:=Letter) («ι»:=L) (q:=q) (M:=M) j dual basis r m
      (fun i => (rates i).buffered)
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
      (nativeGridCountRate L n)
    (∀ Δ : ℝ, site.amplitude^params.detLoss ≤ (cost.det 0:ℝ)*Δ →
      materialGridRadius n w ≤ ((kernel 0).spectralFraction j dual basis (inverse 0):ℝ)*Δ) →
    RegisteredCellCarriers (q:=q) j dual basis site phase wave r m rates cost origins w
      U cover inverse kernel →
    l ∈ selectedReturnWordSet (fourierCellPrimaryPalette T U cover o Q) 2 O (T.forcing U U U 0 o) →
    ∃ (N : ℕ) (P : MaterialWordPatch T j o F q),
      P.Measured dual basis (MaterialGridKernelCosts.rates basis (inverse 0)) N l ∧ P.samples = O := by
  intro T O Q params size paid chosen
  have spec := selectedReturnWordSet_spec chosen
  have point := selected_word_common_primary_point T U U U 0 cover o
    (fourierCellPrimaryPalette T U cover o Q) O
    (physicalGridSourceBody_spec site.atlas site.center site.scale origins w o v site.smallScale).2.2
    (by simp) (by simp) l chosen
  obtain ⟨x,Δ,_,one,fee,buy⟩ := paid o v 0 l
    (Finset.mem_filter.mp (orientIntegerRows_subset _ chosen)).1 spec.1 point
  have pos : 0 < Δ := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos site.positive _).trans_le fee) (cost.det 0).2
  have active : O.Nonempty := ⟨point.choose,point.choose_spec.1⟩
  obtain ⟨source⟩ := buy (physicalGrid_closedBall_observed T origins w o v active collar)
  have mass : (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4 := spec.2.2.1.trans (by norm_num)
  obtain ⟨chart,_,_,read⟩ := materialGridCarrier_measured T origins w o v j dual basis
    (inverse 0) (kernel 0) _ l x Δ pos one mass (size Δ fee) source
  exact ⟨_,_,read,rfl⟩

#print axioms registered_cell_measured

/-- A true positive diagonal at a single point of the physical source
cell forbids a complete carrier purchase for the coincident phases. -/
theorem registered_tilt_no_cell_carriers [Nonempty J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (U : Weight) (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField i))
    (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (site : Site) (src : Fin U.weight.count → FixedGaussianMaterial site)
    (d : ℝ) (other : Letter → M → ℝ) (later : Letter → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origins : L → X) (w : Pos)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (collar : 2 * materialGridRadius n w ≤ site.atlas.radius)
    (o : L) (v : Fin n → ℤ) (z u : X)
    (hz : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins w o v) :
    let W := registeredTiltWeight U a b
    let key := registeredTiltKey U a b
    let B := site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)
    let phase := chargedPhaseRegister (site:=site) (src ∘ key) other
    let wave := chargedWaveRegister W.weight.count d later
    let T := site.withMaterialPhases phase wave
    let params := nativeGridFeedbackParameters (κ:=Letter) («ι»:=L) (q:=q) (M:=M) j dual basis r m
      (fun i => (rates i).buffered)
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
      (nativeGridCountRate L n)
    (∀ Δ : ℝ, site.amplitude^params.detLoss ≤ (cost.det 0:ℝ)*Δ →
      materialGridRadius n w ≤ ((kernel 0).spectralFraction j dual basis (inverse 0):ℝ)*Δ) →
    0 < U.observedGram U (B.phase o) (B.wavelength o) (site.chart o) z u u →
    ∀ cover : MixedPrimaryCover T W,
      ¬ RegisteredCellCarriers (q:=q) j dual basis site phase wave r m rates cost origins w
        W cover inverse kernel := by
  intro W key B phase wave T params size positive cover paid
  let O := physicalGridSourceBody site.atlas site.center site.scale origins w o v
  let Q := nativeGridPaletteWindow T origins w o v
  have seen : z ∈ Q := (nativeGridPaletteWindow_spec T origins w o v).2.2 hz
  obtain ⟨l,chosen,_,miss⟩ := registered_tilt_cell_singular (q:=q) j dual basis U zero named smooth
    a b unit low site src d other later o z u O hz positive cover Q seen
  obtain ⟨N,P,read,body⟩ := registered_cell_measured (q:=q) j dual basis site phase wave
    r m rates cost origins w W cover inverse kernel collar o v l size paid chosen
  have live : z ∈ P.samples := by rw [body]; exact hz
  rw [miss _ N P read] at live
  exact live

#print axioms registered_tilt_no_cell_carriers

end RegisteredTiltCarriers

section RegisteredCenterTests
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint CriticalEmbedding.Installation CriticalEmbedding.NewBatch01
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Phase1
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped Classical
set_option maxHeartbeats 48000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 450000

variable {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} {T : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {rates : MixedInverseRates} {book : MaterialGridKernelCosts} {N : ℕ} {o : L}
    {m : Letter →₀ ℤ} {z : X} {r x Δ : ℝ}

/-- At the center the reference inclusion is isometric, so the angular
part of the paid spectral fraction alone controls the true minor. -/
private theorem registered_anchor_minor
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (rates : MixedInverseRates) (book : MaterialGridKernelCosts)
    (B : S →L[ℝ] CriticalEmbedding.E q) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (ξ η : StrongDual ℝ X) (hd : 0 < Δ) (one : Δ ≤ 1)
    (angle : ‖Complex.ofRealCLM.comp η‖+1 ≤ book.angles)
    (center : dist (Complex.ofRealCLM.comp ξ) (Complex.ofRealCLM.comp η) ≤
      (book.spectralFraction j dual basis rates:ℝ)*Δ)
    (nominal : 2*Δ ≤ |(materialGridCenterMatrix j dual basis B frame η).det|) :
    Δ ≤ |(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  let γ := MaterialGridKernelCosts.joint rates
  let V := kernelColumnPrice basis γ
  let A := Complex.ofRealCLM.comp ξ
  let D := Complex.ofRealCLM.comp η
  let err := dist A D
  let inc := B.ker.subtypeL.comp frame.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have eps := book.spectralFraction_spec j dual basis rates hd one (le_refl (0:ℝ))
    (mul_pos (book.spectralFraction j dual basis rates).property hd).le center
  have small : err ≤ 1 := by simpa only [mul_zero,add_zero] using eps.2.1
  have price : (book.angleRate j dual basis rates:ℝ)*err ≤ Δ := by
    simpa only [mul_zero,zero_mul,zero_div,add_zero,zero_add] using eps.2.2
  have col (i : J) : ‖inc (basis i)‖ ≤ V := by
    change ‖frame.symm (basis i)‖ ≤ 2 * (∑ k, ‖basis k‖) / (γ:ℝ)
    rw [LinearIsometryEquiv.norm_map]
    have γ₁ : (γ:ℝ) ≤ 1 := div_le_self zero_le_one (le_max_left _ _)
    have total := Finset.single_le_sum (f:=fun k => ‖basis k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    apply (le_div_iff₀ γ.2).mpr
    exact (mul_le_of_le_one_right (norm_nonneg _) γ₁).trans
      (total.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)))
  have cap : ‖D‖ + max 0 err ≤ (book.angles:ℝ) :=
    (add_le_add le_rfl (max_le zero_le_one small)).trans angle
  have bought := (mixed_carrier_determinant_prices_of_kernel_columns j dual basis V V.2
    book.angles).choose_spec.2 0 (0:X) 1 (fun _ => inc) D err cap
    (fun _ _ i => col i) (fun _ _ i => by simp)
  have move := (bought.2 0 (Metric.mem_ball_self zero_lt_one)).dist_le_mul
    A (Metric.mem_closedBall.mpr (le_refl err)) D (Metric.mem_closedBall_self (show 0 ≤ err from dist_nonneg))
  rw [Real.dist_eq] at move
  let a := (materialGridCenterMatrix j dual basis B frame ξ).det
  let b := (materialGridCenterMatrix j dual basis B frame η).det
  have diff : |a - b| ≤ Δ := le_trans (show |a-b| ≤
    (book.angleRate j dual basis rates:ℝ)*err from move) price
  have gap : |b| ≤ |a-b| + |a| := by
    rw [abs_sub_comm]
    exact (le_of_eq (congrArg abs (sub_add_cancel b a).symm)).trans (abs_add_le _ _)
  change 2*Δ ≤ |b| at nominal
  change Δ ≤ |a|
  linarith only [nominal,diff,gap]

/-- Transfer the nominal margin to the actual frequency at the center
without needing a lower bound on the mask or an extra mesh condition. -/
theorem registered_carrier_center_minor
    (source : MaterialGridCarrierSource (q:=q) T j dual basis rates book N o m z r x Δ)
    (hd : 0 < Δ) (one : Δ ≤ 1) (rad : 0 ≤ r) :
    let B := physicalMaterialShapeRow j T.slope (T.G ∘ ((T.chart o).symm : X → M))
      source.frame source.strength z
    let ξ := forcingWordFrequency m (T.phase o) (T.wavelength o) (T.amplitude^x) z
    Δ ≤ |(materialGridCenterMatrix j dual basis B source.referenceBasis ξ).det| := by
  intro B ξ
  have hc := source.readingDomain (Metric.mem_closedBall_self rad)
  have side := materialGridCenterCarrier_eq T o m x z source.fastest
    (fun k hk => (contDiffOn_infty.mp (source.phaseSmooth k hk) 2).contDiffAt
      (source.openDomain.mem_nhds hc))
  refine registered_anchor_minor j dual basis rates book B source.referenceBasis ξ source.nominal
    hd one source.angleBound ?_ source.spectrum
  have bound := source.centerCost
  rw [side] at bound
  exact bound

#print axioms registered_carrier_center_minor

/-- If all letters of a word are on a single ray then every harmonic,
including any signed combination, remains on that ray. -/
theorem registered_word_on_ray (m : Letter →₀ ℤ) (φ : Letter → X → ℝ) (ω : Letter → ℝ)
    (w : ℝ) (z : X) (ξ : StrongDual ℝ X)
    (each : ∀ k ∈ m.support, ∃ c : ℝ, fderiv ℝ (φ k) z = c • ξ) :
    ∃ t : ℝ, forcingWordFrequency m φ ω w z = t • ξ := by
  classical
  have full (k : Letter) : ∃ t : ℝ, k ∈ m.support → fderiv ℝ (φ k) z = t • ξ := by
    by_cases hk : k ∈ m.support
    · obtain ⟨c,eq⟩ := each k hk
      exact ⟨c,fun _ => eq⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose t ht using full
  refine ⟨∑ k ∈ m.support, ((m k:ℝ)*(w/ω k))*t k,?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun k hk => by rw [ht k hk,smul_smul]

#print axioms registered_word_on_ray

/-- Every physically accepted word is injective on the real pencil at
its center. Injectivity descends to any ray containing that frequency. -/
theorem registered_carrier_center_ray
    (source : MaterialGridCarrierSource (q:=q) T j dual basis rates book N o m z r x Δ)
    (hd : 0 < Δ) (one : Δ ≤ 1) (rad : 0 ≤ r)
    (ξ : StrongDual ℝ X) (t : ℝ)
    (same : forcingWordFrequency m (T.phase o) (T.wavelength o) (T.amplitude^x) z = t • ξ) :
    let B := physicalMaterialShapeRow j T.slope (T.G ∘ ((T.chart o).symm : X → M))
      source.frame source.strength z
    Function.Injective (mixedStressPencil j B ξ) := by
  intro B
  have nonzero := abs_pos.mp (hd.trans_le (registered_carrier_center_minor source hd one rad))
  rw [same,materialGridCenterMatrix_eq_intrinsic] at nonzero
  have bij := integerFeedback_bijective_of_reading dual basis source.referenceBasis.symm.toContinuousLinearEquiv
    (normedMixedStressPencil j B (t • ξ)) nonzero
  rw [normedMixedStressPencil_eq_mixedStressPencil] at bij
  intro v u eq
  apply bij.1
  ext Q
  have value := DFunLike.congr_fun eq Q
  rw [mixedStressPencil_apply,mixedStressPencil_apply] at value
  rw [mixedStressPencil_apply,mixedStressPencil_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,value]

#print axioms registered_carrier_center_ray

/-- Every length and every sign are covered. On one ordinary ray a
purchased physical center cannot have even a one-dimensional right
kernel, regardless of its nominal direction. -/
theorem registered_carrier_pure_ray
    (source : MaterialGridCarrierSource (q:=q) T j dual basis rates book N o m z r x Δ)
    (hd : 0 < Δ) (one : Δ ≤ 1) (rad : 0 ≤ r) (ξ : StrongDual ℝ X)
    (each : ∀ k ∈ m.support, ∃ c : ℝ, fderiv ℝ (T.phase o k) z = c • ξ) :
    let B := physicalMaterialShapeRow j T.slope (T.G ∘ ((T.chart o).symm : X → M))
      source.frame source.strength z
    (mixedStressPencil j B ξ).ker = ⊥ := by
  intro B
  obtain ⟨t,eq⟩ := registered_word_on_ray m (T.phase o) (T.wavelength o) (T.amplitude^x) z ξ each
  exact LinearMap.ker_eq_bot.mpr (registered_carrier_center_ray source hd one rad ξ t eq)

#print axioms registered_carrier_pure_ray

theorem registered_carrier_nonzero_frequency [Nonempty J]
    (source : MaterialGridCarrierSource (q:=q) T j dual basis rates book N o m z r x Δ)
    (hd : 0 < Δ) (one : Δ ≤ 1) (rad : 0 ≤ r) :
    forcingWordFrequency m (T.phase o) (T.wavelength o) (T.amplitude^x) z ≠ 0 := by
  intro van
  have inj := registered_carrier_center_ray source hd one rad 0 1 (by rw [van,one_smul])
  obtain ⟨k⟩ := (inferInstance : Nonempty J)
  apply dual.ne_zero k
  apply inj
  ext Q
  rw [mixedStressPencil_apply,mixedStressPencil_apply] <;> rfl

#print axioms registered_carrier_nonzero_frequency

variable [DecidableEq L]

/-- A common point in the actual cover suffices, without a forcing
coefficient or a chosen orientation. The carrier request therefore
tests every nonzero word of the stated order on the intersection. -/
theorem registered_cell_support_carrier
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origins : L → X) (w : Pos) (U : Weight)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (collar : 2 * materialGridRadius n w ≤ site.atlas.radius)
    (o : L) (v : Fin n → ℤ) (z : X)
    (hz : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins w o v)
    (i : Fin 3) (l : Letter →₀ ℤ) {P : Finset Letter} (word : l ∈ integerPrimaryWords P (i.val+2))
    (nz : l ≠ 0)
    (common : ∀ k ∈ l.support, ∃ f, cover.primary f = k ∧
      (site.chart o).symm z ∈ (site.chart (cover.source f)).symm '' cover.body f)
    (paid : RegisteredCellCarriers (q:=q) j dual basis site phase wave r m rates cost origins w
      U cover inverse kernel) :
    let T := site.withMaterialPhases phase wave
    let center := nativeGridCenter (origins o) w v
    ∃ (x Δ : ℝ) (N : ℕ), 0 < Δ ∧ Δ ≤ 1 ∧
      Nonempty (MaterialGridCarrierSource (q:=q) T j dual basis (inverse i) (kernel i)
        N o l center (materialGridRadius n w) x Δ) := by
  intro T center
  let Q := nativeGridPaletteWindow T origins w o v
  have seen : z ∈ Q := (nativeGridPaletteWindow_spec T origins w o v).2.2 hz
  have contains : l.support ⊆ fourierCellPrimaryPalette T U cover o Q := by
    intro k hk
    obtain ⟨f,key,body⟩ := common k hk
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,seen,body⟩,key⟩
  obtain ⟨x,Δ,_,one,fee,buy⟩ := paid o v i l
    (integerPrimaryWords_of_label_support word contains) nz ⟨z,hz,common⟩
  have pos : 0 < Δ := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos site.positive _).trans_le fee) (cost.det i).2
  exact ⟨x,Δ,_,pos,one,buy (physicalGrid_closedBall_observed T origins w o v ⟨z,hz⟩ collar)⟩

#print axioms registered_cell_support_carrier

/-- A genuine overlap forces the two distinct letters to have different
normalized derivatives at the center, even when the folded source on
that pair vanishes. This uses the quantifier in RegisteredCellCarriers. -/
theorem registered_cell_overlap_separate [Nonempty J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origins : L → X) (w : Pos) (U : Weight)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (collar : 2 * materialGridRadius n w ≤ site.atlas.radius)
    (o : L) (v : Fin n → ℤ) (z : X)
    (hz : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins w o v)
    (a b : Fin U.weight.count) (apart : cover.primary a ≠ cover.primary b)
    (ha : (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a)
    (hb : (site.chart o).symm z ∈ (site.chart (cover.source b)).symm '' cover.body b)
    (paid : RegisteredCellCarriers (q:=q) j dual basis site phase wave r m rates cost origins w
      U cover inverse kernel) :
    let T := site.withMaterialPhases phase wave
    let c := nativeGridCenter (origins o) w v
    (T.wavelength o (cover.primary a))⁻¹ • fderiv ℝ (T.phase o (cover.primary a)) c ≠
      (T.wavelength o (cover.primary b))⁻¹ • fderiv ℝ (T.phase o (cover.primary b)) c := by
  intro T c same
  let A := cover.primary a
  let D := cover.primary b
  let unit := fun k : Letter => Finsupp.single k (1:ℤ)
  let l := unit A - unit D
  let P : Finset Letter := {A,D}
  have single (k) (hk : k ∈ P) : unit k ∈ integerPrimaryWords P 1 :=
    integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).mpr (Or.inr ⟨k,hk,Or.inl rfl⟩))
  have word : l ∈ integerPrimaryWords P 2 :=
    integerPrimaryWords_sub (single A (by simp [P])) (single D (by simp [P]))
  have ne : A ≠ D := apart
  have nz : l ≠ 0 := by
    intro zero
    have h : l A = 1 := by
      simp only [l,unit,Finsupp.sub_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne ne,sub_zero]
    rw [zero,Finsupp.zero_apply] at h
    exact zero_ne_one h
  have meet (k) (hk : k ∈ l.support) : ∃ f, cover.primary f = k ∧
      (site.chart o).symm z ∈ (site.chart (cover.source f)).symm '' cover.body f := by
    have mem := (integerPrimaryWords_support_mass word).1 hk
    rcases Finset.mem_insert.mp mem with h | h
    · exact ⟨a,h.symm,ha⟩
    exact ⟨b,(Finset.mem_singleton.mp h).symm,hb⟩
  obtain ⟨x,Δ,N,pos,one,⟨source⟩⟩ := registered_cell_support_carrier (q:=q) j dual basis site
    phase wave r m rates cost origins w U cover inverse kernel collar o v z hz 0 l word nz meet paid
  apply registered_carrier_nonzero_frequency source pos one (materialGridRadius_pos n w).le
  let u := T.amplitude^x
  let read : (Letter →₀ ℤ) →+ StrongDual ℝ X :=
    { toFun := fun row => row.sum fun k t =>
        ((t:ℝ)*(u/T.wavelength o k)) • fderiv ℝ (T.phase o k) c
      map_zero' := by simp
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [add_mul,add_smul]) }
  have letter (k) : read (unit k) = u • ((T.wavelength o k)⁻¹ • fderiv ℝ (T.phase o k) c) := by
    simp [read,unit,smul_smul,div_eq_mul_inv]
  change read (unit (cover.primary a) - unit (cover.primary b)) = 0
  rw [map_sub,letter,letter,same,sub_self]

#print axioms registered_cell_overlap_separate

/-- Coincident tilted copies cannot pay for the registered carriers.
The mesh is used only to enter the observation collar. The original
mean and one true Gram reading suffice, with arbitrary old labels. -/
theorem registered_tilt_no_center_carriers [Nonempty J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (U : Weight) (zero : U.weight.mean = 0)
    (a b : ℝ) (unit : a^2+b^2 = 1) (low : |a+b| < 1)
    (site : Site) (src : Fin U.weight.count → FixedGaussianMaterial site)
    (d : ℝ) (other : Letter → M → ℝ) (later : Letter → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origins : L → X) (w : Pos)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (collar : 2 * materialGridRadius n w ≤ site.atlas.radius)
    (o : L) (v : Fin n → ℤ) (z u : X)
    (hz : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins w o v) :
    let W := registeredTiltWeight U a b
    let key := registeredTiltKey U a b
    let B := site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)
    let phase := chargedPhaseRegister (site:=site) (src ∘ key) other
    let wave := chargedWaveRegister W.weight.count d later
    let T := site.withMaterialPhases phase wave
    0 < U.observedGram U (B.phase o) (B.wavelength o) (site.chart o) z u u →
    ∀ cover : MixedPrimaryCover T W,
      ¬ RegisteredCellCarriers (q:=q) j dual basis site phase wave r m rates cost origins w
        W cover inverse kernel := by
  intro W key B phase wave T positive cover paid
  obtain ⟨i,heat⟩ := registered_gram_positive_slot U zero (B.phase o) (B.wavelength o)
    (site.chart o) z u positive
  let k := fun t => registeredTiltSlot U a b t i
  have tag (t) : cover.primary (k t) = Sum.inl (k t).val := by
    by_contra otherKey
    have lab : W.label (k t) = Finsupp.single (Sum.inl (k t).val) 1 := rfl
    have read : W.label (k t) (Sum.inl (k t).val) = 1 := by rw [lab,Finsupp.single_eq_same]
    rcases cover.label (k t) with h | h <;>
      rw [h,Finsupp.single_eq_of_ne (Ne.symm otherKey)] at read <;> norm_num at read
  have body (t) : (site.chart o).symm z ∈ (site.chart (cover.source (k t))).symm '' cover.body (k t) :=
    (registered_tilt_slot_hit U a b unit low i T B o z u heat t).elim
      (fun h => cover.realBody _ h) (fun h => cover.imagBody _ h)
  have apart : cover.primary (k 0) ≠ cover.primary (k 1) := by
    rw [tag,tag]
    intro e
    exact registered_tilt_slot_ne U a b i (Fin.ext (Sum.inl.inj e))
  have same (t) : T.phase o (cover.primary (k t)) = B.phase o (Sum.inl i.val) ∧
      T.wavelength o (cover.primary (k t)) = B.wavelength o (Sum.inl i.val) := by
    rw [tag]
    have e : key (k t) = i := registered_tilt_slot_key U a b t i
    have eq : phase (Sum.inl (k t).val) = chargedPhaseRegister src other (Sum.inl i.val) := by
      simp [phase,chargedPhaseRegister,(k t).isLt,i.isLt,e]
    refine ⟨congrArg (fun f : M → ℝ => f ∘ ((site.chart o).symm : X → M)) eq,?_⟩
    change wave (Sum.inl (k t).val) = chargedWaveRegister U.weight.count d later (Sum.inl i.val)
    simp [wave,chargedWaveRegister,(k t).isLt,i.isLt]
  apply registered_cell_overlap_separate (q:=q) j dual basis site phase wave r m rates cost
    origins w W cover inverse kernel collar o v z hz (k 0) (k 1) apart (body 0) (body 1) paid
  rw [(same 0).1,(same 0).2,(same 1).1,(same 1).2]

#print axioms registered_tilt_no_center_carriers

end RegisteredCenterTests

section RegisteredOrdinaryCarrier
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint CriticalEmbedding.Installation CriticalEmbedding.NewBatch01
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Phase1 Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped Classical
set_option maxHeartbeats 48000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 450000
variable {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} {T : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {rates : MixedInverseRates} {book : MaterialGridKernelCosts} {N : ℕ} {o : L}
    {m : Letter →₀ ℤ} {z : X} {r x Δ : ℝ}

/-- The two priced bases force the correct codimension. A second
normal frame on that same chart has the identical shape kernel at
the carrier center, even with different strength and metric fields. -/
theorem registered_carrier_chart_kernel
    (source : MaterialGridCarrierSource (q:=q) T j dual basis rates book N o m z r x Δ)
    (rad : 0 ≤ r) (A : NormalMeanChart S q T.G (T.chart o) T.slope)
    (hz : z ∈ A.domain) (stress : A.stress = j) :
    let B := physicalMaterialShapeRow j T.slope (T.G ∘ ((T.chart o).symm : X → M))
      source.frame source.strength z
    (A.row z).ker = B.ker := by
  intro B
  let G := T.G ∘ ((T.chart o).symm : X → M)
  let D := fderiv ℝ G z
  let U := (LinearMap.range D.toLinearMap)ᗮ
  let H := (source.frame z).comp (source.strength z)
  have center := source.readingDomain (Metric.mem_closedBall_self rad)
  have imm : Injective D := source.material.immersion z center
  have rank (C : S →L[ℝ] CriticalEmbedding.E q) (onto : Surjective C) :
      Module.finrank ℝ C.ker + q = criticalDim n := by
    have total : Module.finrank ℝ S = criticalDim n := by
      refine j.finrank_eq.trans ?_
      simpa only [finrank_euclideanSpace_fin,criticalDim] using GlobalEmbedding.Paper.symmetricSquare_finrank X
    have sum := C.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ C.range + Module.finrank ℝ C.ker = Module.finrank ℝ S at sum
    rw [show C.range = ⊤ from LinearMap.range_eq_top.mpr onto,
      finrank_top,finrank_euclideanSpace_fin,total] at sum
    exact (Nat.add_comm _ _).trans sum
  have src := rank B (source.material.onto z center)
  have old := rank (A.row z) (A.onto z hz)
  have kerDim : Module.finrank ℝ B.ker = n := by
    calc
      _ = Module.finrank ℝ F := source.referenceBasis.toLinearEquiv.finrank_eq
      _ = Module.finrank ℝ (StrongDual ℝ X) := (basis.equivFun.trans dual.equivFun.symm).finrank_eq
      _ = Module.finrank ℝ X := (InnerProductSpace.toDual ℝ X).toLinearEquiv.finrank_eq.symm
      _ = n := finrank_euclideanSpace_fin
  have ranks : Module.finrank ℝ U = Module.finrank ℝ (CriticalEmbedding.E q) := by
    have add := D.range.finrank_add_finrank_orthogonal
    change Module.finrank ℝ (LinearMap.range D.toLinearMap) + Module.finrank ℝ U =
      Module.finrank ℝ PacketTarget at add
    rw [LinearMap.finrank_range_of_inj (f:=D.toLinearMap) imm] at add
    simp only [finrank_euclideanSpace_fin] at add ⊢
    omega
  have image : (A.frame z).range = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w,rfl⟩
      exact A.normal z hz w
    exact (ranks.trans (LinearMap.finrank_range_of_inj (f:=(A.frame z).toLinearMap)
      (physical_mean_frame_injective (N:=A) (hy:=hz))).symm).le
  refine Submodule.eq_of_le_of_finrank_le ?_ (by omega)
  intro p hp
  change A.row z p = 0 at hp
  change B p = 0
  apply ext_inner_left ℝ
  intro v
  have normal : H v ∈ (A.frame z).range := by
    rw [image]
    exact source.material.normal z center v
  obtain ⟨u,hu⟩ := normal
  change A.frame z u = H v at hu
  let l := InnerProductSpace.toDual ℝ (CriticalEmbedding.E q) v
  let k := InnerProductSpace.toDual ℝ (CriticalEmbedding.E q) u
  have eq : l.comp B = k.comp (A.row z) := by
    apply mean_stress_read_ext j
    intro a b
    let t := j.symm (symmetricSquareProduct X a b)
    have left : B t = T.slope⁻¹ • H.adjoint (nativeSecondFormArray G z a b) :=
      source.material.reading z center a b
    have right : A.row z t = T.slope⁻¹ • (A.frame z).adjoint (nativeSecondFormArray G z a b) := by
      have read := A.shape z hz a b
      rw [stress] at read
      exact read
    change inner ℝ v (B t) = inner ℝ u (A.row z t)
    rw [left,right,real_inner_smul_right,real_inner_smul_right,H.adjoint_inner_right,
      (A.frame z).adjoint_inner_right,hu]
  have pair := congrArg (fun f : StrongDual ℝ S => f p) eq
  change inner ℝ v (B p) = inner ℝ u (A.row z p) at pair
  simpa only [hp,inner_zero_right] using pair

#print axioms registered_carrier_chart_kernel

/-- An ordinary right kernel at the actual center excludes every signed
word on that one ray. The witnessing source may choose its own normal
frame, strength, center basis and nominal covector. -/
theorem registered_carrier_excludes_ordinary
    (source : MaterialGridCarrierSource (q:=q) T j dual basis rates book N o m z r x Δ)
    (hd : 0 < Δ) (one : Δ ≤ 1) (rad : 0 ≤ r)
    (A : NormalMeanChart S q T.G (T.chart o) T.slope) (hz : z ∈ A.domain) (stress : A.stress = j)
    (ξ : StrongDual ℝ X)
    (ordinary : Module.finrank ℝ (mixedStressPencil A.stress (A.row z) ξ).ker = 2)
    (each : ∀ k ∈ m.support, ∃ c : ℝ, fderiv ℝ (T.phase o k) z = c • ξ) : False := by
  let B := physicalMaterialShapeRow j T.slope (T.G ∘ ((T.chart o).symm : X → M))
    source.frame source.strength z
  have same : (A.row z).ker = B.ker := registered_carrier_chart_kernel source rad A hz stress
  have right : (mixedStressPencil A.stress (A.row z) ξ).ker = (mixedStressPencil j B ξ).ker := by
    ext b
    rw [mem_mixedStressPencil_ker_iff,mem_mixedStressPencil_ker_iff,stress,same]
  have bot : (mixedStressPencil j B ξ).ker = ⊥ := registered_carrier_pure_ray source hd one rad ξ each
  rw [right,bot] at ordinary
  simpa using ordinary

#print axioms registered_carrier_excludes_ordinary

/-- This exclusion applies to every supported word, including the
padded single letters. The old chart may be a divided room equation,
whose shape row and stress are unchanged. -/
theorem registered_ordinary_cell_no_carriers [DecidableEq L]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origins : L → X) (w : Pos) (U : Weight)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (collar : 2 * materialGridRadius n w ≤ site.atlas.radius)
    (o : L) (v : Fin n → ℤ) (z : X)
    (hz : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins w o v)
    (i : Fin 3) (l : Letter →₀ ℤ) {P : Finset Letter} (word : l ∈ integerPrimaryWords P (i.val+2))
    (nz : l ≠ 0)
    (common : ∀ k ∈ l.support, ∃ f, cover.primary f = k ∧
      (site.chart o).symm z ∈ (site.chart (cover.source f)).symm '' cover.body f)
    (A : NormalMeanChart S q site.G (site.chart o) site.slope)
    (stress : A.stress = j) (ξ : StrongDual ℝ X) :
    let center := nativeGridCenter (origins o) w v
    let T := site.withMaterialPhases phase wave
    center ∈ A.domain →
    Module.finrank ℝ (mixedStressPencil A.stress (A.row center) ξ).ker = 2 →
    (∀ k ∈ l.support, ∃ c : ℝ, fderiv ℝ (T.phase o k) center = c • ξ) →
    ¬ RegisteredCellCarriers (q:=q) j dual basis site phase wave r m rates cost origins w
        U cover inverse kernel := by
  intro center T domain ordinary each paid
  obtain ⟨x,Δ,N,pos,one,⟨source⟩⟩ := registered_cell_support_carrier (q:=q) j dual basis site
    phase wave r m rates cost origins w U cover inverse kernel collar o v z hz i l word nz common paid
  exact registered_carrier_excludes_ordinary source pos one (materialGridRadius_pos n w).le
    A domain stress ξ ordinary each

#print axioms registered_ordinary_cell_no_carriers

end RegisteredOrdinaryCarrier

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
