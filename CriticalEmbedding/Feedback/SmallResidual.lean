import CriticalEmbedding.Feedback.ScaledResidual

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
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section RegisteredIntegralDepth
open Metric Installation.NativeAccelerationJets
open Filter
section RegisteredCombinedReturn
open Metric Filter Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
variable (H₁ : ReachedGaussianTarget R E₀)
variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)
variable (Hᵣ : ReachedGaussianTarget Rᵣ Eᵣ)
open scoped NNReal

section RegisteredSmallError
open Metric Filter Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped NNReal

private theorem registered_small_sum {I : Type*} (S : Finset I) (f g : I → ℝ) (a : ℝ)
    (per : ∀ j ∈ S, |f j| ≤ a * g j) :
    |∑ j ∈ S, f j| ≤ a * ∑ j ∈ S, g j := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum per)

private theorem registered_small_grid_split {q grid : ℕ} {τ μ : ℝ}
    (fits : μ^grid ≤ τ^(q+1)) (pm : 0 ≤ μ)
    {mask factor ρ mass : ℝ} (tp : 0 ≤ τ) (one : τ ≤ 1) (fp : |factor| ≤ 1)
    (dp : 0 ≤ ρ) (dm : ρ ≤ mass) (density A B : ℝ) :
    |(|factor|) * (mask * (max 1 (ρ*density) * (τ^(q+4+1)*A + μ^grid*B)))| ≤
      τ^(q+1) * (|mask| * (max 1 (mass*|density|) * (|A| + |B|))) := by
  have gain : |max 1 (ρ*density)| ≤ max 1 (mass*|density|) := by
    rw [abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    exact max_le_max le_rfl ((mul_le_mul_of_nonneg_left (le_abs_self _) dp).trans
      (mul_le_mul_of_nonneg_right dm (abs_nonneg _)))
  have price : |τ^(q+4+1)*A + μ^grid*B| ≤ τ^(q+1)*(|A| + |B|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg tp _),abs_of_nonneg (pow_nonneg pm _),mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp one (by omega)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right fits (abs_nonneg _))
  rw [abs_mul,abs_abs,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (by positivity) fp).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul gain price (abs_nonneg _) (zero_le_one.trans (le_max_left _ _))) (abs_nonneg _)).trans_eq ?_
  ring

private theorem registered_small_grid {q grid : ℕ} (fits : q+1 ≤ grid)
    {τ mask factor ρ mass : ℝ} (tp : 0 ≤ τ) (one : τ ≤ 1) (fp : |factor| ≤ 1)
    (dp : 0 ≤ ρ) (dm : ρ ≤ mass) (density A B : ℝ) :
    |(|factor|) * (mask * (max 1 (ρ*density) * (τ^(q+4+1)*A + τ^grid*B)))| ≤
      τ^(q+1) * (|mask| * (max 1 (mass*|density|) * (|A| + |B|))) := by
  exact registered_small_grid_split (pow_le_pow_of_le_one tp one fits) tp tp one fp dp dm density A B

private theorem registered_small_taylor {q b : ℕ} (fits : q+1 ≤ b)
    {τ mask factor : ℝ} (tp : 0 ≤ τ) (one : τ ≤ 1) (fp : |factor| ≤ 1) (A : ℝ) :
    |factor * (mask * (τ^b * A))| ≤ τ^(q+1) * (|mask| * |A|) := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg tp _)]
  refine (mul_le_of_le_one_left (by positivity) fp).trans ?_
  rw [mul_left_comm |mask|]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp one fits) (by positivity)

def registeredSpatialLimit (N q Ngrid : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (rate cap : ℝ) (positive : 0 < rate) (test : Fin n) (u v : X)
    (mass density joint amp : ℝ) : ℝ :=
    let ν := 2*par.β/x
    let mask := (max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let fees := fun (s : Fin 4) (k : Fin (N+1)) =>
      originalFrozenGridFees n N (q+4) k.val Ngrid test (maskedMomentSlot u v s) rate cap ν mass joint
        positive (physical_band_radius par band).1
    let lattice := fun s : Fin 4 => max 1 (mass*|density|) *
      (|∑ k, (fees s k).1| + |∑ k, (fees s k).2|)
    let taylor := fun s : Fin 4 => physicalGroundTaylorFee mass density joint rate cap ν positive
      (physical_band_radius par band).1 test (maskedMomentSlot u v s) N (q+4-maskedMomentDegree s)
    (∑ s, |2^N * mask| * lattice s) + ∑ s, |2^N * mask| * |taylor s|

theorem ReachedGaussianPartition.registered_spatial_small_at
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (N q Ngrid : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (h₀ : ℝ) (rate cap : ℝ) (positive : 0 < rate) (test : Fin n) (u v : X) (w bump step : Pos)
    (mass density joint : ℝ)
    {d τ μ : ℝ} (fits : μ^Ngrid ≤ τ^(q+1)) (pm : 0 ≤ μ) (hd : Real.sqrt (h₀^x) = d)
    (dp : 0 ≤ d) (ds : d ≤ 1) (b : d ≤ bump) (tp : 0 ≤ τ) (one : τ ≤ 1)
    (dw : d/(w:ℝ) = τ) (sd : (step:ℝ)/d = μ) (dm : ((R i.val).packet.density a:ℝ) ≤ mass) :
    |E₀.registeredSpatialFeeAt R i a N q Ngrid par band h₀ rate cap positive test u v w bump step
      mass density joint| ≤ τ^(q+1) * registeredSpatialLimit N q Ngrid par band rate cap positive
        test u v mass density joint
        (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)) := by
  have factor (s : Fin 4) : |d^(maskedMomentDegree s-maskedCutDerivativeCount s) *
      (d/(bump:ℝ))^(maskedCutDerivativeCount s)| ≤ 1 := by
    have bp := bump.property
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_one₀ (pow_le_one₀ dp ds) (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one bp).mpr b))
  dsimp only [ReachedGaussianPartition.registeredSpatialFeeAt,registeredSpatialLimit]
  rw [hd,dw,sd,mul_add (τ^(q+1))]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · apply registered_small_sum
    intro s _
    exact registered_small_grid_split fits pm tp one (factor s) ((R i.val).packet.density a).property dm _ _ _
  · apply registered_small_sum
    intro s _
    have deg : maskedMomentDegree s ≤ 4 := by fin_cases s <;> decide
    exact registered_small_taylor (by omega : q+1 ≤ q+4-maskedMomentDegree s+1) tp one (factor s) _

theorem ReachedGaussianPartition.registered_spatial_small
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (N q Ngrid : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (rate cap : ℝ) (positive : 0 < rate) (test : Fin n) (u v : X) (w bump step : Pos)
    (mass density joint : ℝ)
    (fits : q+1 ≤ Ngrid) {d τ : ℝ} (hd : Real.sqrt (site.amplitude^x) = d)
    (dp : 0 ≤ d) (ds : d ≤ 1) (b : d ≤ bump) (tp : 0 ≤ τ) (one : τ ≤ 1)
    (dw : d/(w:ℝ) = τ) (sd : (step:ℝ)/d = τ) (dm : ((R i.val).packet.density a:ℝ) ≤ mass) :
    |E₀.registeredSpatialFee R i a N q Ngrid par band rate cap positive test u v w bump step
      mass density joint| ≤ τ^(q+1) * registeredSpatialLimit N q Ngrid par band rate cap positive
        test u v mass density joint
        (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)) := by
  exact E₀.registered_spatial_small_at R i a N q Ngrid par band site.amplitude rate cap positive test
    u v w bump step mass density joint (pow_le_pow_of_le_one tp one fits) tp hd dp ds b tp one dw sd dm

def registeredPaddingLimit (N q count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (p₀ p₁ : Fin n) (mass density joint amp : ℝ) : ℝ :=
    let u := nativeSlotBasis n p₀
    let v := nativeSlotBasis n p₁
    let mask := (max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let cost := fun k => (count:ℝ) * ∑ s : Fin 4, 2^N * mask *
      physicalWidthCoefficientFee mass density joint rate value positive p₀
        (maskedMomentSlot u v s) N (k-maskedMomentDegree s)
    ∑ k ∈ Finset.range 4, |cost (q+1+k)|

theorem registered_padding_small (N q count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (p₀ p₁ : Fin n) (w : Pos) (mass density joint d amp : ℝ) {τ : ℝ}
    (tp : 0 ≤ τ) (one : τ ≤ 1) (dw : d/(w:ℝ) = τ) :
    |registeredPaddingFee N q count rate value positive p₀ p₁ w mass density joint d amp| ≤
    τ^(q+1) * registeredPaddingLimit N q count rate value positive p₀ p₁ mass density joint amp := by
  dsimp only [registeredPaddingFee,registeredPaddingLimit]
  rw [dw]
  apply registered_small_sum
  intro k _
  rw [abs_mul,abs_abs,abs_of_nonneg (pow_nonneg tp _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp one (Nat.le_add_right _ k)) (abs_nonneg _)

private theorem registered_return_slot_mono (degree k:ℕ) (rate value ν μ gain mass cost coord:ℝ)
    (positive:0<rate) (hν:0<ν) (test:Fin n) (s:(X×X)⊕Option X)
    (μpos:0≤μ) (μle:μ≤mass) (gainPos:0≤gain) (gainLe:gain≤max 1 mass) :
    |groundAngularSlotFee rate value positive ν hν test s degree k μ gain cost coord|≤
    |groundAngularSlotFee rate value positive ν hν test s degree k mass (max 1 mass) cost coord| := by
  let base:=groundAngularSlotFee rate value positive ν hν test s degree k 1 1 cost coord
  have fact (a b:ℝ):groundAngularSlotFee rate value positive ν hν test s degree k a b cost coord=a*b*base:=by
    dsimp only [base,groundAngularSlotFee]
    ring
  rw [fact μ gain,fact mass (max 1 mass),abs_mul,abs_mul,
    abs_of_nonneg (mul_nonneg μpos gainPos),abs_of_nonneg (mul_nonneg (μpos.trans μle)
      (zero_le_one.trans (le_max_left _ _)))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul μle gainLe gainPos (μpos.trans μle)) (abs_nonneg _)


def registeredAngleLimit
    (rate value : ℝ) (positive : 0 < rate)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (test : Fin n) (u v : X) (degree N : ℕ) (cost coord mass amplitude : ℝ) : ℝ :=
    let ν:=2*par.β/x
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
    let per:=fun (s:Fin 4)(k:ℕ)=>groundAngularSlotFee rate value positive ν (physical_band_radius par band).1
      test (maskedMomentSlot u v s) degree k mass (max 1 mass) cost coord
    ∑s:Fin 4,|2^N*mask| * (∑k:Fin (N+1),|per s k.val|)

private theorem ReachedGaussianPartition.registered_angle_small
    (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count)
    (rate value : ℝ) (positive : 0 < rate)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (test : Fin n) (u v : X) (degree N : ℕ) (cost coord : ℝ)
    (order : ℕ) (selected : (Rᵣ i.val).packet.arity = fun j => arity j+1)
    {mass : ℝ} (law : (Eᵣ.gaussian Rᵣ order i).law₀.real univ ≤ mass)
    (dm : ((Rᵣ i.val).packet.density a:ℝ) ≤ mass) :
    |Eᵣ.registeredAngleFee Rᵣ i a rate value positive arity par band test u v degree N cost coord| ≤
      |registeredAngleLimit rate value positive par band test u v degree N cost coord mass
        (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1))| *
        |r|^(degree+1) := by
  have hm := (Eᵣ.registered_angular_layout_mass Rᵣ order i arity selected).le.trans law
  dsimp only [ReachedGaussianPartition.registeredAngleFee,registeredAngleLimit]
  rw [abs_mul,abs_abs,abs_pow,(Rᵣ i.val).sample_eq]
  refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum ?_).trans (le_abs_self _))) (by positivity)
  intro s _
  rw [abs_mul,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  exact registered_return_slot_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ (measureReal_nonneg) hm
    (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl dm)

private theorem registered_angle_power {h β loss r B : ℝ} {q degree : ℕ}
    (hp : 0 < h) (small : h ≤ 1) (rn : 0 ≤ r) (bn : 0 ≤ B)
    (fit : loss + β*((q:ℝ)+1) ≤ β*((degree:ℝ)+1)) :
    B*h^(-loss)*(r*h^β)^(degree+1) ≤ (h^β)^(q+1)*(B*r^(degree+1)) := by
  have power : h^(-loss)*(h^β)^(degree+1) ≤ (h^β)^(q+1) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    push_cast
    linarith only [fit]
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right power (mul_nonneg bn (pow_nonneg rn _)))
  exact le_of_eq (by ring)

def registeredOwnerLimit
    (N q Ngrid count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (degree : ℕ) (cost coord : ℝ) (p₀ p₁ : Fin n)
    (mass density joint amp radius : ℝ) : ℝ :=
  let u := nativeSlotBasis n p₀
  let v := nativeSlotBasis n p₁
  let B := |registeredAngleLimit rate value positive par band p₀ u v degree N cost coord mass amp|
  let G := |registeredSpatialLimit N q Ngrid par band rate value positive p₀ u v mass density joint amp|
  let «D» := |registeredPaddingLimit N q count rate value positive p₀ p₁ mass density joint amp|
  ((count:ℝ)*(2*16+3)^n*|density| * B)*radius^(degree+1) + ((count:ℝ)*G + «D»)

set_option maxHeartbeats 30000000 in
theorem ReachedGaussianPartition.registered_owner_small_at
    (i : ↥Eᵣ.labels) (N q Ngrid count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    {h₀ : ℝ} (hp : 0 < h₀) (small : h₀ ≤ 1) (degree : ℕ) (cost coord : ℝ) (p₀ p₁ : Fin n) (w bump step : Pos)
    (mass density joint : ℝ)
    (order : ℕ) (selected : (Rᵣ i.val).packet.arity = fun j => arity j+1)
    (law : (Eᵣ.gaussian Rᵣ order i).law₀.real univ ≤ mass)
    (dm : ∀ a, ((Rᵣ i.val).packet.density a:ℝ) ≤ mass)
    (counted : (Rᵣ i.val).packet.count ≤ count) (width : Eᵣ.width i.val ≤ 16)
    {σ : ℝ} (sp : 0 ≤ σ) (so : σ ≤ 1) (fits : (h₀^par.β)^Ngrid ≤ σ^(q+1)) (radius : ℝ) (rn : 0 ≤ radius) (sample : r = radius*h₀^par.β)
    (fit : h₀^(par.β*((degree:ℝ)+1) - (blockExponent stage/2+2*par.β)*(n:ℝ)) ≤ σ^(q+1))
    (ds : Real.sqrt (h₀^x) ≤ 1) (b : Real.sqrt (h₀^x) ≤ bump)
    (dw : Real.sqrt (h₀^x)/(w:ℝ) = σ)
    (mesh : (step:ℝ) = Real.sqrt (h₀^x)*h₀^par.β) :
    |Eᵣ.registeredOwnerFeeAt Rᵣ i N q Ngrid count rate value positive arity par band h₀ degree cost coord
      p₀ p₁ w bump step mass density joint| ≤ σ^(q+1) *
      registeredOwnerLimit N q Ngrid count rate value positive par band degree cost coord p₀ p₁
        mass density joint (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩
          (N+1)) radius := by
  classical
  let τ := h₀^par.β
  have tp : 0 ≤ τ := (Real.rpow_pos_of_pos hp _).le
  have one : τ ≤ 1 := Real.rpow_le_one hp.le small par.beta_pos.le
  let d := Real.sqrt (h₀^x)
  let u := nativeSlotBasis n p₀
  let v := nativeSlotBasis n p₁
  let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have sd : (step:ℝ)/d = τ := by rw [mesh,mul_div_cancel_left₀ _ dp.ne']
  let B := |registeredAngleLimit rate value positive par band p₀ u v degree N cost coord mass amp|
  let G := |registeredSpatialLimit N q Ngrid par band rate value positive p₀ u v mass density joint amp|
  let «D» := |registeredPaddingLimit N q count rate value positive p₀ p₁ mass density joint amp|
  let idx := (Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i step)).symm
  let ang := fun l => ((step:ℝ)/d)^n*density*
    Eᵣ.registeredAngleFee Rᵣ i (idx l).1 rate value positive arity par band p₀ u v degree N cost coord
  have bn : 0 ≤ B := abs_nonneg _
  have gn : 0 ≤ G := abs_nonneg _
  have angle : |∑ l, ang l| ≤ σ^(q+1)*(((count:ℝ)*(2*16+3)^n*|density| * B)*radius^(degree+1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _l : Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step)),
        |density| * (B * (radius*τ)^(degree+1))) (Finset.sum_le_sum ?_) ?_
    · intro l _
      dsimp only [ang]
      rw [sd,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg tp _)]
      have price := Eᵣ.registered_angle_small Rᵣ i (idx l).1 rate value positive arity par band
        p₀ u v degree N cost coord order selected law (dm _)
      rw [sample,abs_of_nonneg (mul_nonneg rn tp)] at price
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ tp one)) price
        (abs_nonneg _) (abs_nonneg _)
    have grid : (∑ _l : Eᵣ.chargedGridIndex Rᵣ i step, |density| * (B*(radius*τ)^(degree+1))) ≤
        ((count:ℝ)*(2*16+3)^n*|density| * B)*h₀^(-((blockExponent stage/2+2*par.β)*(n:ℝ)))*
          (radius*τ)^(degree+1) := by
      have eq : step = (⟨d*τ,mul_pos dp (Real.rpow_pos_of_pos hp _)⟩ : Pos) :=
        Subtype.ext mesh
      rw [eq]
      exact registered_angular_grid_total (degree:=degree) par hp small band
        counted (Eᵣ.buffer i.val).1.le width (abs_nonneg _) bn rn (Rᵣ i.val).center
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [Finset.sum_const,Finset.card_univ] at grid
    have power : h₀^(-((blockExponent stage/2+2*par.β)*(n:ℝ)))*τ^(degree+1) ≤ σ^(q+1) := by
      dsimp only [τ]
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
      push_cast
      rw [add_comm,← sub_eq_add_neg]
      exact fit
    refine grid.trans ?_
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right power
      (show 0 ≤ ((count:ℝ)*(2*16+3)^n*|density| * B)*radius^(degree+1) by positivity))
    exact le_of_eq (by ring)
  dsimp only [ReachedGaussianPartition.registeredOwnerFeeAt,registeredOwnerLimit]
  rw [mul_add (σ^(q+1)),mul_add (σ^(q+1))]
  refine (abs_add_le _ _).trans (add_le_add angle ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _a : Fin (Rᵣ i.val).packet.count, σ^(q+1)*G) (Finset.sum_le_sum ?_) ?_
    · intro a _
      exact (Eᵣ.registered_spatial_small_at Rᵣ i a N q Ngrid par band h₀ rate value positive p₀ u v w bump
        step mass density joint fits tp rfl dp.le ds b sp so dw sd (dm a)).trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg sp _))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr counted) gn)
      (pow_nonneg sp _)
  exact (registered_padding_small N q count rate value positive p₀ p₁ w mass density joint d amp sp so
    dw).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg sp _))

theorem ReachedGaussianPartition.registered_owner_small
    (i : ↥Eᵣ.labels) (N q Ngrid count : ℕ) (rate value : ℝ) (positive : 0 < rate)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (degree : ℕ) (cost coord : ℝ) (p₀ p₁ : Fin n) (w bump step : Pos)
    (mass density joint : ℝ)
    (order : ℕ) (selected : (Rᵣ i.val).packet.arity = fun j => arity j+1)
    (law : (Eᵣ.gaussian Rᵣ order i).law₀.real univ ≤ mass)
    (dm : ∀ a, ((Rᵣ i.val).packet.density a:ℝ) ≤ mass)
    (counted : (Rᵣ i.val).packet.count ≤ count) (width : Eᵣ.width i.val ≤ 16)
    (fits : q+1 ≤ Ngrid) (radius : ℝ) (rn : 0 ≤ radius) (sample : r = radius*site.amplitude^par.β)
    (fit : ((blockExponent stage/2+2*par.β)*(n:ℝ)) + par.β*((q:ℝ)+1) ≤ par.β*((degree:ℝ)+1))
    (ds : Real.sqrt (site.amplitude^x) ≤ 1) (b : Real.sqrt (site.amplitude^x) ≤ bump)
    (dw : Real.sqrt (site.amplitude^x)/(w:ℝ) = site.amplitude^par.β)
    (mesh : (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^par.β) :
    |Eᵣ.registeredOwnerFee Rᵣ i N q Ngrid count rate value positive arity par band degree cost coord
      p₀ p₁ w bump step mass density joint| ≤ (site.amplitude^par.β)^(q+1) *
      registeredOwnerLimit N q Ngrid count rate value positive par band degree cost coord p₀ p₁
        mass density joint (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩
          (N+1)) radius := by
  exact Eᵣ.registered_owner_small_at Rᵣ i N q Ngrid count rate value positive arity par band
    site.positive site.small degree cost coord p₀ p₁ w bump step mass density joint order selected law
    dm counted width (Real.rpow_nonneg site.positive.le _)
    (Real.rpow_le_one site.positive.le site.small par.beta_pos.le)
    (pow_le_pow_of_le_one (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_le_one site.positive.le site.small par.beta_pos.le) fits) radius rn sample (by
        rw [← Real.rpow_mul_natCast site.positive.le]
        apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        push_cast
        linarith only [fit]) ds b dw mesh


theorem ReachedGaussianTarget.registered_weighted_difference_at
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d : ℝ) (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (o : L) (z : X) (hz : z ∈ (site.chart o).target) (m : ℕ) (a : ℝ) :
    (H₁.registeredWeightedStage R E₀ order a m).registeredOwnerDifferenceAt R E₀ order p q C par
      band d step i atoms (site.chart o) z =
    a^m • (H₁.registeredSignedStage R E₀ order m).registeredOwnerDifferenceAt R E₀ order p q C par
      band d step i atoms (site.chart o) z := by
  dsimp only [ReachedGaussianTarget.registeredOwnerDifferenceAt]
  rw [smul_sub,Finset.smul_sum,Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    rw [H₁.registered_weighted_density R E₀ order a m, mul_div_assoc, mul_smul]
  · apply Finset.sum_congr rfl
    intro k _
    rw [smul_comm (a^m)]
    have same := E₀.registered_contribution_sum R
      (fun _ : Fin 1 => H₁.registeredSignedStage R E₀ order m) (fun _ => a^m)
      (H₁.registeredWeightedStage R E₀ order a m) order k i (fun _ _ => rfl) o z hz
    simp only [Fin.sum_univ_one] at same
    rw [same]

theorem ReachedGaussianTarget.registered_weighted_difference
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (o : L) (z : X) (hz : z ∈ (site.chart o).target) (m : ℕ) (a : ℝ) :
    (H₁.registeredWeightedStage R E₀ order a m).registeredOwnerDifference R E₀ order p q C par
      band step i atoms (site.chart o) z =
    a^m • (H₁.registeredSignedStage R E₀ order m).registeredOwnerDifference R E₀ order p q C par
      band step i atoms (site.chart o) z := by
  exact H₁.registered_weighted_difference_at R E₀ order p q C par band (Real.sqrt (site.amplitude^x))
    step i atoms o z hz m a

theorem registered_owner_cap_compare {I J : Type*} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) (idx : I → J) {u : ℝ} (un : 0 ≤ u)
    (paid : ∀ i, |f i| ≤ u*g (idx i)) :
    registeredOwnerCap f ≤ u * registeredOwnerCap g := by
  classical
  change (Finset.univ.sup fun i => (⟨|f i|,abs_nonneg _⟩:ℝ≥0)) ≤
    (⟨u * registeredOwnerCap g,mul_nonneg un (registered_owner_cap g).1⟩:ℝ≥0)
  apply Finset.sup_le
  intro i _
  exact (paid i).trans (mul_le_mul_of_nonneg_left ((registered_owner_cap g).2 _) un)

theorem registered_return_threshold {q : ℕ} {β : ℝ}
    (higher : 9/8 < β*((q:ℝ)+1)) (price : ℝ) :
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      (h^β)^(q+1)*price ≤ h^(9/8:ℝ) := by
  let gap := β*((q:ℝ)+1)-9/8
  have gp : 0 < gap := sub_pos.mpr higher
  have spend := fixedSourceThreshold_spec (abs_nonneg price) gp one_pos
  refine ⟨⟨_,spend.1⟩,?_⟩
  intro h hp under
  have small : h^gap*|price| ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      spend.2.2 h 1 hp under one_pos le_rfl 1 le_rfl |price| (abs_nonneg _) le_rfl
  have eq : (h^β)^(q+1) = h^(9/8:ℝ)*h^gap := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    push_cast
    dsimp only [gap]
    ring
  rw [eq,mul_assoc]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _)
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hp.le _)).trans small)

theorem registered_weighted_row_price {m q : ℕ} (le : m ≤ q)
    {τ actual limit : ℝ} (tn : 0 ≤ τ) (an : 0 ≤ actual)
    (paid : actual ≤ τ^(q-m+1)*limit) (A B «D» : ℝ) :
    |τ^m| * (A*(B*(«D»*actual))) ≤ τ^(q+1)*|A*(B*(«D»*limit))| := by
  rw [abs_of_nonneg (pow_nonneg tn m),← mul_assoc A B,← mul_assoc (A*B),
    ← mul_assoc A B,← mul_assoc (A*B),abs_mul]
  have bill : A*B*«D»*actual ≤ |A*B*«D»| * (τ^(q-m+1)*|limit|) :=
    mul_le_mul (le_abs_self _) (paid.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (pow_nonneg tn _))) an (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left bill (pow_nonneg tn m)).trans_eq ?_
  rw [show q+1=m+(q-m+1) by omega,pow_add]
  ring

end RegisteredSmallError

set_option maxHeartbeats 25000000 in
/-- The feedback polynomials are linear in the original columns on each open
room. In particular the aggregation uses the weights of the actual solution. -/
theorem ReachedGaussianPartition.registered_fourth_owner_sum
    (order p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d : ℝ) (step : Pos) (i : ↥E₀.labels)
    (atoms : Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {I : Type*} [Fintype I] (seed : I → ReachedGaussianTarget R E₀) (u : I → ℝ)
    (m : ℕ) (o : L) (z : X) (hz : z ∈ (site.chart o).target) :
    let row := fun j => (seed j).registeredSignedStage R E₀ order m
    let T := (E₀.registeredAggregateTarget R seed u).registeredSignedStage R E₀ order m
    let read := fun H₂ : ReachedGaussianTarget R E₀ =>
      H₂.registeredOwnerDifferenceAt R E₀ order p q C par band d step i atoms (site.chart o) z
    read T = ∑ j, u j • read (row j) := by
  classical
  intro row T read
  have agree (y : X) (hy : y ∈ (E₀.equation R i).domain) :
      T.chartRead i y = ∑ j, u j • (row j).chartRead i y :=
    E₀.registered_history_sum R seed u order m i y hy
  have density (a : Fin (R i.val).packet.count) (y : X) (hy : y ∈ (E₀.equation R i).domain) :
      T.densityRead R E₀ order 1 0 i a y =
        ∑ j, u j * (row j).densityRead R E₀ order 1 0 i a y := by
    simp [ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
      agree y hy,map_sum,map_smul,smul_eq_mul]
  dsimp only [read,ReachedGaussianTarget.registeredOwnerDifferenceAt]
  simp only [smul_sub,Finset.sum_sub_distrib,Finset.smul_sum]
  congr 1
  · rw [Finset.sum_comm (s:=(Finset.univ : Finset I))]
    apply Finset.sum_congr rfl
    intro l _
    let b := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let c := physicalLatticeSite (step:ℝ) b.2.val
    have hc : c ∈ (E₀.equation R i).domain :=
      (E₀.buffer i.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step _).mp b.2.property)
    rw [density b.1 c hc,Finset.sum_div,Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_div_assoc,mul_smul]
  · rw [Finset.sum_comm (s:=(Finset.univ : Finset I))]
    apply Finset.sum_congr rfl
    intro k _
    have same := E₀.registered_contribution_sum R row u T order k i agree o z hz
    rw [same,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

#print axioms ReachedGaussianPartition.registered_fourth_owner_sum

set_option maxHeartbeats 45000000 in
/-- One scalar jet price for each physical room, pair of coordinates and
degree pays for the signed residual. The actual packet width d is independent
of the regularity width v. The latter contributes only the factor (d/v)^m.
No alternative gains or normal fields enter this bound. -/
theorem ReachedGaussianPartition.registered_fourth_residual_price
    (order p q N : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (d : ℝ) (dd : 0 ≤ d) (step bump v : Pos) (bumps : E₀.PhysicalBumps R bump)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {I : Type*} [Fintype I] (seed : I → ReachedGaussianTarget R E₀) (u : I → ℝ)
    (fee : Fin (q+1) → ↥E₀.labels × Fin n × Fin n → ℝ) :
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let T := E₀.registeredAggregateTarget R seed u
    let W := fun m => T.registeredWeightedStage R E₀ order v m
    let field := fun (m : Fin (q+1)) i o =>
      (W m.val).registeredOwnerDifferenceAt R E₀ order p (q-m.val) C par band d step i
        (atoms i) (site.chart o)
    let Z := fun i : ↥E₀.labels => ball (R i.val).center (E₀.width i.val/2)
    let tr := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let price := fun m => (physicalMaterialOverlap (n:=n) M L:ℝ)*
      (materialTensorPullbackPrice N tr * (registeredRoomAssemblyPrice n * registeredOwnerCap (fee m)))
    (∀ m i a b, JetBudget N δ (Z i) (Z i)
      (fun z => field m i (owner i.val) z (nativeSlotBasis n a) (nativeSlotBasis n b))
      (fee m (i,a,b))) →
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let weight := fun j m (i : I₀) =>
      (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i) / B i
    ∀ o : L,
      let ob := site.chart o
      let signed := fun j m y => ∑ i : I₀, weight j m i • (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
      let poly := fun j m y => ∑ k ∈ Finset.range (q-m+1), d^k • ∑ i : ↥E₀.labels,
        chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 k 0 i).val y
      let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), d^m.val •
        (signed j m.val y - poly j m.val y)
      registeredWindowCost N δ (site.obs o) residual ≤
        ∑ m : Fin (q+1), |(d/(v:ℝ))^m.val| * price m := by
  classical
  intro δ T W field Z tr price paid frozen I₀ loc c B Hⱼ weight o ob signed poly residual
  have one : (δ:ℝ) ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have inside : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have compact : IsCompact (site.obs o) :=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) (site.center o) site.scale
  let part := fun j (m : Fin (q+1)) i z =>
    (Hⱼ j m.val).registeredOwnerDifferenceAt R E₀ order p (q-m.val) C par band d step i
      (atoms i) ob z
  have split (j : I) (m : Fin (q+1)) (z : X) :
      signed j m.val z - poly j m.val z = ∑ i, part j m i z := by
    dsimp only [signed,poly,part,ReachedGaussianTarget.registeredOwnerDifferenceAt]
    rw [Fintype.sum_sigma,Finset.sum_sub_distrib]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm (s:=Finset.range (q-m.val+1))]
  let ratio := fun m : Fin (q+1) => (d/(v:ℝ))^m.val
  have scale (m : Fin (q+1)) : ratio m * (v:ℝ)^m.val = d^m.val := by
    dsimp only [ratio]
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ v.property.ne')]
  have combine (m : Fin (q+1)) (i : ↥E₀.labels) (z : X) (hz : z ∈ ob.target) :
      (∑ j, u j • d^m.val • part j m i z) = ratio m • field m i o z := by
    have aggregateEq := E₀.registered_fourth_owner_sum R order p (q-m.val) C par band d step i
      (atoms i) seed u m.val o z hz
    have atWidth := T.registered_weighted_difference_at R E₀ order p (q-m.val) C par band
      d step i (atoms i) o z hz m.val v
    have eq : field m i o z = (v:ℝ)^m.val • ∑ j, u j • part j m i z :=
      atWidth.trans (congrArg ((v:ℝ)^m.val • ·) aggregateEq)
    rw [eq,smul_smul,scale,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  let sum := fun m z => ratio m • ∑ i, field m i o z
  have identity : EqOn residual (fun z => ∑ m, sum m z) ob.target := by
    intro z hz
    dsimp only [residual,sum]
    simp only [split,Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => combine m i z hz
  have jet (m : Fin (q+1)) :
      ForcingJet N δ ob.target (site.obs o) (sum m) (|ratio m| * price m) := by
    have row := (W m.val).registered_owner_transfer_at R E₀ order p (q-m.val) N C par band
      d dd step bump δ bumps one atoms (fee m) (paid m) o
    exact ForcingJet.scale ob.open_target inside (ratio m) row
  have all := ForcingJet.sum ob.open_target inside Finset.univ sum
    (fun m => |ratio m| * price m) (fun m _ => jet m)
  have bound := ForcingJet.congr ob.open_target inside all identity
  exact (registered_window_jet N δ _ _ residual compact ob.open_target inside bound.1).2 _ bound

#print axioms ReachedGaussianPartition.registered_fourth_residual_price

/-- The secondary flight chooses a genuine intermediate regularity width.
The spacing ratio is unchanged. -/
theorem registered_fourth_residual_width {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ha : 0 < a) (small : a ≤ 1) :
    let h₀ := secondaryAmplitude a
    let s := Real.sqrt (h₀^blockExponent stage)
    let w := Real.sqrt (a^blockExponent stage)
    let v : Pos := ⟨h₀^(blockExponent stage/2-par.secondary.β),
      Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha (4097/4096:ℝ)) _⟩
    s/(v:ℝ) = h₀^par.secondary.β ∧ h₀^par.secondary.β = a^par.β ∧
      s ≤ (v:ℝ) ∧ (v:ℝ) ≤ w := by
  intro h₀ s w v
  have hp : 0 < h₀ := Real.rpow_pos_of_pos ha _
  have ratio : s/(v:ℝ) = h₀^par.secondary.β := by
    apply (div_eq_iff v.property.ne').mpr
    change Real.sqrt (h₀^blockExponent stage) =
      h₀^par.secondary.β * h₀^(blockExponent stage/2-par.secondary.β)
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    congr 1
    ring
  have same : h₀^par.secondary.β = a^par.β := (secondaryAmplitude_angular ha par).1
  exact ⟨ratio,same,(div_le_one v.property).mp
    ((ratio.trans same).trans_le (Real.rpow_le_one ha.le small par.beta_pos.le)),
    registered_fourth_flight par ha small⟩

#print axioms registered_fourth_residual_width

set_option maxHeartbeats 100000000 in
/-- Radial angular and two-width spatial receipts for the same signed history.
Only the aggregate source jets are read at v. The lattice, physical polynomial
and strength use √(h₀^x), including when h₀ is the secondary amplitude. -/
theorem ReachedGaussianPartition.registered_fourth_residual_two_width
    (order p q N Ngrid count : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (hp : 0 < h₀) (small : h₀ ≤ 1) (width : h₀^x = site.δ)
    (step bump v : Pos) (within : (v:ℝ) ≤ bump)
    (bumps : Eᵣ.PhysicalBumps Rᵣ bump)
    (rate value mass joint : ℝ) (rp : 0 < rate) (mpos : 1 ≤ mass)
    (counted : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.count ≤ count)
    (cut : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).ground.cut = physicalGroundCutoff n)
    (early : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (law : ∀ i, (Eᵣ.gaussian Rᵣ order i).law₀.real univ ≤ mass)
    (masses : ∀ (i : ↥Eᵣ.labels) a, ((Rᵣ i.val).packet.density a:ℝ) ≤ mass)
    (raw : ∀ (i : ↥Eᵣ.labels) K, K ⊆ (Rᵣ i.val).packet.window →
      (Rᵣ i.val).packet.JointCoefficientPrice (N+q+5) bump K joint)
    (arity : ∀ i : ↥Eᵣ.labels, Fin (Rᵣ i.val).packet.count → ℕ)
    (selected : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.arity = fun j => arity i j+1)
    (admitted : ∀ i a, Eᵣ.admitsBand Rᵣ order par x h₀ i a)
    (degree slots : ℕ) (cost coord : ℝ)
    (paid : ∀ (i : ↥Eᵣ.labels) m, m ≤ N → (Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one : 1 ≤ coord)
    (forward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j+1)).toContinuousLinearMap‖ ≤ coord)
    (backward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord)
    (rules : ∀ i : ↥Eᵣ.labels, Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (wide : ∀ i : ↥Eᵣ.labels, Eᵣ.width i.val ≤ 16)
    {σ : ℝ} (sp : 0 ≤ σ) (so : σ ≤ 1)
    (gridFits : (h₀^par.β)^Ngrid ≤ σ^(q+1)) (radius : ℝ) (rn : 0 ≤ radius) (sample : r = radius*h₀^par.β)
    (angleFits : h₀^(par.β*((degree:ℝ)+1) - (blockExponent stage/2+2*par.β)*(n:ℝ)) ≤ σ^(q+1))
    {I : Type*} [Fintype I] (seed : I → ReachedGaussianTarget Rᵣ Eᵣ) (u : I → ℝ)
    (density : Fin (q+1) → ℝ) :
    let d := Real.sqrt (h₀^x)
    let τ := h₀^par.β
    let T := Eᵣ.registeredAggregateTarget Rᵣ seed u
    let stages := T.registeredSignedStage Rᵣ Eᵣ order
    let atoms := fun i l => Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (rules i l)
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let tr := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let uniform := fun (m : Fin (q+1)) (a : Fin n × Fin n) =>
      registeredOwnerLimit N (q-m.val) Ngrid count rate value rp par band degree cost coord
        a.1 a.2 mass (density m) joint amp radius
    let price := fun m => (physicalMaterialOverlap (n:=n) M L:ℝ)*
      (materialTensorPullbackPrice N tr * (registeredRoomAssemblyPrice n * registeredOwnerCap (uniform m)))
    d/(v:ℝ) = σ → (step:ℝ) = d*τ →
    (∀ i a (z : (Eᵣ.equation Rᵣ i).domain), 0 < Eᵣ.actualStrength Rᵣ order p C i a d z.val) →
    (∀ (m : Fin (q+1)) i a, WeightedJetBound (N+q+5-m.val) v (Eᵣ.equation Rᵣ i).domain
      (fun z => (v:ℝ)^m.val • (stages m.val).densityRead Rᵣ Eᵣ order 1 0 i a z) (density m)) →
    let frozen := fun i : ↥Eᵣ.labels => Eᵣ.chargedGridPrimary Rᵣ order p C par band i d step
    let I₀ := Eᵣ.registeredSheetIndex Rᵣ step
    let loc := fun i : I₀ => (Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => Eᵣ.actualStrength Rᵣ order p C i.1 (loc i).1 d (c i)
    let Hⱼ := fun j => (seed j).registeredSignedStage Rᵣ Eᵣ order
    let weight := fun j m (i : I₀) =>
      (Hⱼ j m).densityRead Rᵣ Eᵣ order 1 0 i.1 (loc i).1 (c i) / B i
    ∀ o : L,
      let ob := site.chart o
      let signed := fun j m y => ∑ i : I₀, weight j m i • (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
      let poly := fun j m y => ∑ k ∈ Finset.range (q-m+1), d^k • ∑ i : ↥Eᵣ.labels,
        chartTensorField ob ((Hⱼ j m).contribution Rᵣ Eᵣ order 1 k 0 i).val y
      let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), d^m.val •
        (signed j m.val y - poly j m.val y)
      registeredWindowCost N ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.obs o) residual ≤
        σ^(q+1) * ∑ m : Fin (q+1), |price m| := by
  classical
  intro d τ T stages atoms amp tr uniform price ratio mesh floor weights frozen I₀ loc c B Hⱼ weight
    o ob signed poly residual
  have oneV : (v:ℝ) ≤ 1 := by
    obtain ⟨_,oneB,_⟩ := bumps
    exact within.trans oneB
  have tn : 0 ≤ τ := (Real.rpow_pos_of_pos hp _).le
  have toOne : τ ≤ 1 := Real.rpow_le_one hp.le small par.beta_pos.le
  have dn : 0 ≤ d := Real.sqrt_nonneg _
  have narrow : d ≤ (v:ℝ) := (div_le_one v.property).mp (ratio.trans_le so)
  have fine : (step:ℝ) ≤ d := mesh.trans_le (mul_le_of_le_one_right dn toOne)
  let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  have same : (⟨d^2,pow_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp x)) 2⟩ : Pos) = δ :=
    Subtype.ext ((Real.sq_sqrt (Real.rpow_nonneg hp.le x)).trans width)
  let W := fun m => T.registeredWeightedStage Rᵣ Eᵣ order v m
  let fee := fun (m : Fin (q+1)) (b : ↥Eᵣ.labels × Fin n × Fin n) =>
    Eᵣ.registeredOwnerFeeAt Rᵣ b.1 N (q-m.val) Ngrid count rate value rp (arity b.1)
      par band h₀ degree cost coord b.2.1 b.2.2 v bump step mass (density m) joint
  have localPaid (m : Fin (q+1)) (i : ↥Eᵣ.labels) (p₀ p₁ : Fin n) :
      let Z := ball (Rᵣ i.val).center (Eᵣ.width i.val/2)
      let diff := (W m.val).registeredOwnerDifferenceAt Rᵣ Eᵣ order p (q-m.val) C par band d
        step i (atoms i) (site.chart (owner i.val))
      JetBudget N δ Z Z (fun z => diff z (nativeSlotBasis n p₀) (nativeSlotBasis n p₁))
        (fee m (i,p₀,p₁)) := by
    intro Z diff
    rw [← same]
    refine (W m.val).registered_owner_remainder_fourth Rᵣ Eᵣ order p (q-m.val) N Ngrid C i count
      (counted i) (cut i) rate value rp (early i) (arity i) (selected i) par band hp (admitted i)
      degree slots cost coord (paid i) one (forward i) (backward i) p₀ p₁ v bump step oneV
      within bumps mass (density m) joint mpos (rules i) (law i) (masses i) ?_ ?_
      narrow fine (fun a z hz => floor i a ⟨z,((Eᵣ.buffer i.val).2 hz).1⟩)
    · intro a
      have ord : N+(q-m.val)+5 = N+q+5-m.val := by omega
      rw [ord]
      simpa only [div_self v.property.ne',one_pow,one_mul] using
        T.registered_weighted_stage_price Rᵣ Eᵣ order m.val (N+q+5-m.val) i a v v le_rfl _
          (weights m i a)
    · intro U hu
      unfold MaterialHaarRoom.JointCoefficientPrice
      intro Θ Z₀ k l coeff germ b
      exact registered_integral_reduce (by omega : N+(q-m.val)+5 ≤ N+q+5) within
        (raw i U hu k l coeff germ b)
  have bound := Eᵣ.registered_fourth_residual_price Rᵣ order p q N C par band d dn
    step bump v bumps atoms seed u fee localPaid o
  refine le_trans bound ?_
  rw [Finset.mul_sum,ratio]
  apply Finset.sum_le_sum
  intro m _
  have fit : σ^(q+1) ≤ σ^(q-m.val+1) :=
    pow_le_pow_of_le_one sp so (by omega)
  have cap : registeredOwnerCap (fee m) ≤ σ^(q-m.val+1)*registeredOwnerCap (uniform m) := by
    refine registered_owner_cap_compare _ _ Prod.snd (pow_nonneg sp _) ?_
    intro b
    exact Eᵣ.registered_owner_small_at Rᵣ b.1 N (q-m.val) Ngrid count rate value rp (arity b.1)
      par band hp small degree cost coord b.2.1 b.2.2 v bump step mass (density m) joint order
      (selected b.1) (law b.1) (masses b.1) (counted b.1) (wide b.1) sp so (gridFits.trans fit)
      radius rn sample (angleFits.trans fit) (narrow.trans oneV) (narrow.trans within) ratio mesh
  exact registered_weighted_row_price (Nat.le_of_lt_succ m.isLt) sp
    (registered_owner_cap (fee m)).1 cap (physicalMaterialOverlap (n:=n) M L:ℝ)
    (materialTensorPullbackPrice N tr) (registeredRoomAssemblyPrice n)

#print axioms ReachedGaussianPartition.registered_fourth_residual_two_width

set_option maxHeartbeats 110000000 in
/-- The price of the single signed seed at v determines all the density fees.
The coefficient table and all ordinary bounds are only restricted in width.
No jets at the packet width are used to buy derivatives at v. -/
theorem ReachedGaussianPartition.registered_fourth_residual_buy
    (order p q N Ngrid count : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (hp : 0 < h₀) (small : h₀ ≤ 1) (width : h₀^x = site.δ)
    (step bump v : Pos) (within : (v:ℝ) ≤ bump)
    (bumps : Eᵣ.PhysicalBumps Rᵣ bump)
    (rate value mass joint : ℝ) (rp : 0 < rate) (mpos : 1 ≤ mass)
    (M₀ γ slow initial : ℝ) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥Eᵣ.labels → ℕ) (name : ∀ i, Fin (m₀ i) ≃ Fin (Rᵣ i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).ground.cut = physicalGroundCutoff n)
    (early : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (law : ∀ i, (Eᵣ.gaussian Rᵣ order i).law₀.real univ ≤ mass)
    (masses : ∀ (i : ↥Eᵣ.labels) a, ((Rᵣ i.val).packet.density a:ℝ) ≤ mass)
    (full : ∀ (i : ↥Eᵣ.labels) z, z ∈ (Eᵣ.equation Rᵣ i).domain →
      ‖(Rᵣ i.val).packet.templateRaw (name i) z‖ ≤ M₀)
    («hull» : ∀ (i : ↥Eᵣ.labels) z, z ∈ (Eᵣ.equation Rᵣ i).domain →
      ∀ a : Fin (m₀ i), ∀ y : X, ‖y‖ = 1 →
        let b := (Rᵣ i.val).packet.templateRaw (name i) z a
        ∃ k, γ ≤ inner ℝ (b.2.1 (b.1 k)) y)
    (ordinary : ∀ i : ↥Eᵣ.labels, WeightedJetBound (N+q+5) bump (Eᵣ.equation Rᵣ i).domain
      ((Rᵣ i.val).packet.templateRaw (name i)) slow)
    (raw : ∀ (i : ↥Eᵣ.labels) K, K ⊆ (Rᵣ i.val).packet.window →
      (Rᵣ i.val).packet.JointCoefficientPrice (N+q+5) bump K joint)
    (arity : ∀ i : ↥Eᵣ.labels, Fin (Rᵣ i.val).packet.count → ℕ)
    (selected : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.arity = fun j => arity i j+1)
    (admitted : ∀ i a, Eᵣ.admitsBand Rᵣ order par x h₀ i a)
    (degree slots : ℕ) (cost coord : ℝ)
    (paid : ∀ (i : ↥Eᵣ.labels) m, m ≤ N → (Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one : 1 ≤ coord)
    (forward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j+1)).toContinuousLinearMap‖ ≤ coord)
    (backward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord)
    (rules : ∀ i : ↥Eᵣ.labels, Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (wide : ∀ i : ↥Eᵣ.labels, Eᵣ.width i.val ≤ 16)
    {σ : ℝ} (sp : 0 ≤ σ) (so : σ ≤ 1)
    (gridFits : (h₀^par.β)^Ngrid ≤ σ^(q+1)) (radius : ℝ) (rn : 0 ≤ radius) (sample : r = radius*h₀^par.β)
    (angleFits : h₀^(par.β*((degree:ℝ)+1) - (blockExponent stage/2+2*par.β)*(n:ℝ)) ≤ σ^(q+1))
    {I : Type*} [Fintype I] (seed : I → ReachedGaussianTarget Rᵣ Eᵣ) (u : I → ℝ) :
    let J := N+q+5
    let O := fun i : ↥Eᵣ.labels => (Eᵣ.equation Rᵣ i).domain
    let A := fun k => (compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
      site.window (fun l => (site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee := fun k => materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value rp
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let hist := materialFeedbackPrice initial mass reader sheet tensorFee 0 J
    let density := fun m : Fin (q+1) => sheet (J-m.val)*max ‖(0:ℝ)‖ (hist m.val)
    let d := Real.sqrt (h₀^x)
    let τ := h₀^par.β
    let atoms := fun i l => Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (rules i l)
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let tr := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let uniform := fun (m : Fin (q+1)) (a : Fin n × Fin n) =>
      registeredOwnerLimit N (q-m.val) Ngrid count rate value rp par band degree cost coord
        a.1 a.2 mass (density m) joint amp radius
    let price := fun m => (physicalMaterialOverlap (n:=n) M L:ℝ)*
      (materialTensorPullbackPrice N tr * (registeredRoomAssemblyPrice n * registeredOwnerCap (uniform m)))
    d/(v:ℝ) = σ → (step:ℝ) = d*τ →
    (∀ i a (z : (Eᵣ.equation Rᵣ i).domain), 0 < Eᵣ.actualStrength Rᵣ order p C i a d z.val) →
    (∀ i, WeightedJetBound J v (O i) (fun z => ∑ j, u j • (seed j).chartRead i z) initial) →
    let frozen := fun i : ↥Eᵣ.labels => Eᵣ.chargedGridPrimary Rᵣ order p C par band i d step
    let I₀ := Eᵣ.registeredSheetIndex Rᵣ step
    let loc := fun i : I₀ => (Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => Eᵣ.actualStrength Rᵣ order p C i.1 (loc i).1 d (c i)
    let Hⱼ := fun j => (seed j).registeredSignedStage Rᵣ Eᵣ order
    let weight := fun j m (i : I₀) =>
      (Hⱼ j m).densityRead Rᵣ Eᵣ order 1 0 i.1 (loc i).1 (c i) / B i
    ∀ o : L,
      let ob := site.chart o
      let signed := fun j m y => ∑ i : I₀, weight j m i • (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
      let poly := fun j m y => ∑ k ∈ Finset.range (q-m+1), d^k • ∑ i : ↥Eᵣ.labels,
        chartTensorField ob ((Hⱼ j m).contribution Rᵣ Eᵣ order 1 k 0 i).val y
      let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), d^m.val •
        (signed j m.val y - poly j m.val y)
      registeredWindowCost N ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.obs o) residual ≤
        σ^(q+1) * ∑ m : Fin (q+1), |price m| := by
  classical
  intro J O A ampFee sheet tensorFee reader hist density d τ atoms amp tr uniform price
    ratio mesh floor start
  have oneV : (v:ℝ) ≤ 1 := by
    obtain ⟨_,oneB,_⟩ := bumps
    exact within.trans oneB
  have counted (i : ↥Eᵣ.labels) : (Rᵣ i.val).packet.count ≤ count := by
    have eq := Fintype.card_congr (name i)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number i)
  have narrow (i : ↥Eᵣ.labels) (K : Set X) (inside : K ⊆ (Rᵣ i.val).packet.window) :
      (Rᵣ i.val).packet.JointCoefficientPrice J v K joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ Z₀ k l coeff germ b
    exact registered_integral_reduce le_rfl within (raw i K inside k l coeff germ b)
  let T := Eᵣ.registeredAggregateTarget Rᵣ seed u
  have jets := T.registered_signed_source_jets Rᵣ Eᵣ order J initial bump v within oneV bumps
    site.smallScale count rate value mass joint M₀ γ slow rp mpos hγ oneSlow m₀ name number
    cut early law masses full «hull» (fun i => registered_integral_reduce le_rfl within (ordinary i))
    narrow (by
      intro i
      rw [T.registered_signed_zero Rᵣ Eᵣ order]
      exact start i)
  exact Eᵣ.registered_fourth_residual_two_width Rᵣ order p q N Ngrid count C par band hp small width
    step bump v within bumps rate value mass joint rp mpos counted cut early law masses raw
    arity selected admitted degree slots cost coord paid one forward backward rules wide sp so gridFits
    radius rn sample angleFits seed u density ratio mesh floor
    (fun m i a => (jets m.val (by dsimp only [J]; omega) i).2 a)

#print axioms ReachedGaussianPartition.registered_fourth_residual_buy

set_option maxHeartbeats 30000000 in
/-- Price the solved table itself. Only the off-support projection of the
packet-width result is used. The sum over the actual gains is taken before
the iterated derivatives and the supremum at v. -/
theorem ReachedGaussianPartition.registered_fourth_actual_initial
    (order J : ℕ) (step w v : Pos) (within : (v:ℝ) ≤ w) (bumps : E₀.PhysicalBumps R w)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    {J₀ : ℕ} {s : Pos} {C : ℝ}
    (start : E₀.RegisteredJointStart R order step atoms old fresh J₀ s C)
    (gain : ∀ i l, Fin (atoms i l).count → X → ChartForm X)
    (actual : ∀ (i : ↥E₀.labels) l j, ∀ y ∈ (site.chart (owner i.val)).target,
      ((atoms i l).positions (fresh i l)).chartMean (site.chart (owner i.val)) j y -
      ((atoms i l).positions (old i l)).chartMean (site.chart (owner i.val)) j y = gain i l j y)
    (u : E₀.registeredSheetIndex R step → ℝ) :
    let seed := fun j : E₀.registeredSheetIndex R step =>
      E₀.registeredSignedColumn R (atoms j.1 j.2) (old j.1 j.2) (fresh j.1 j.2)
    let Z := fun i : ↥E₀.labels => site.chart (owner i.val) '' tsupport (E₀.amplitude R i)
    let G := fun (i : ↥E₀.labels) (y : X) => ∑ l, (-u ⟨i,l⟩) • ∑ j, gain i l j y
    let fee := registeredOwnerCap (fun i => registeredWindowCost J v (Z i) (G i))
    let initial := ‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
      (materialTensorPullbackPrice J (registeredNodeTransition site J)*fee))
    ∀ i, WeightedJetBound J v (E₀.equation R i).domain
      (fun z => ∑ j, u j • (seed j).chartRead i z) initial := by
  classical
  intro seed Z G fee initial observer
  have one : (v:ℝ) ≤ 1 := by
    obtain ⟨_,small,_⟩ := bumps
    exact within.trans small
  let room := fun i : ↥E₀.labels => E₀.registeredAggregateTarget R
    (fun l : Fin (Fintype.card (E₀.chargedGridIndex R i step)) => seed ⟨i,l⟩) (fun l => u ⟨i,l⟩)
  have read (i : ↥E₀.labels) (o : L) :
      chartTensorField (site.chart o) (room i).tensorField.val = fun z =>
        ∑ l, u ⟨i,l⟩ • ((atoms i l).diagonal (old i l) (site.chart o) z -
          (atoms i l).diagonal (fresh i l) (site.chart o) z) := by
    funext z
    simp only [room,ReachedGaussianPartition.registeredAggregateTarget,gaugeTensorSumChart,
      Fin.sum_univ_one,one_smul,seed,E₀.registered_signed_column_read R,Pi.sub_apply]
  have gone (i : ↥E₀.labels) : (room i).registeredVanish R E₀ (tsupport (E₀.amplitude R i))ᶜ := by
    intro o z hz hx
    rw [read i o]
    apply Finset.sum_eq_zero
    intro l _
    rw [start.2.1 i l o z hz hx,smul_zero]
  obtain ⟨nn,bound⟩ := registered_owner_cap (fun i => registeredWindowCost J v (Z i) (G i))
  have paid (i : ↥E₀.labels) : WeightedJetBound J v (E₀.equation R i).domain
      (chartTensorField (site.chart (owner i.val)) (room i).tensorField.val) fee := by
    let e := site.chart (owner i.val)
    let field := chartTensorField e (room i).tensorField.val
    have atlas := signedObserverAtlas (site:=site) (owner i.val)
    have visible : tsupport (E₀.amplitude R i) ⊆ e.source := by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have compact : IsCompact (Z i) := (isClosed_tsupport (E₀.amplitude R i)).isCompact.image_of_continuousOn
      (e.continuousOn.mono visible)
    have into : Z i ⊆ e.target := by
      rintro _ ⟨x,hx,rfl⟩
      exact e.map_source (visible hx)
    have smooth : ContDiffOn ℝ ∞ field e.target := by
      dsimp only [field,e]
      rw [read i (owner i.val)]
      exact ContDiffOn.sum fun l _ => (((atoms i l).diagonal_smooth (old i l) e atlas).sub
        ((atoms i l).diagonal_smooth (fresh i l) e atlas)).const_smul _
    have eq : EqOn (G i) field e.target := by
      intro y hy
      dsimp only [field,e,G]
      rw [read i (owner i.val)]
      apply Finset.sum_congr rfl
      intro l _
      rw [neg_smul,← smul_neg]
      apply congrArg (u ⟨i,l⟩ • ·)
      simp only [OriginalAngularAtoms.diagonal,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← actual i l j y hy,neg_sub]
    have jet := (registered_window_jet J v (Z i) e.target (G i) compact e.open_target into
      (smooth.congr eq)).1
    have localJet := ForcingJet.congr e.open_target into (jet.increase (bound i)) eq.symm
    change WeightedJetBound J v (E₀.equation R i).domain field fee
    refine ⟨nn,?_⟩
    intro k hk x hx
    have tx := (E₀.equation R i).inside hx
    by_cases live : e.symm x ∈ tsupport (E₀.amplitude R i)
    · exact localJet.budget.2.2 k hk x ⟨e.symm x,live,e.right_inv tx⟩
    have away : ∀ᶠ y in 𝓝 x, e.symm y ∉ tsupport (E₀.amplitude R i) :=
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds tx)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds live)
    have dead : field =ᶠ[𝓝 x] (fun _ => (0 : ChartForm X)) := by
      filter_upwards [away,e.open_target.mem_nhds tx] with y hy ty
      exact gone i (owner i.val) y ty hy
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact nn
  simp only [Fintype.sum_sigma]
  exact E₀.registered_history_initial R room gone w v bumps one J fee nn paid observer

#print axioms ReachedGaussianPartition.registered_fourth_actual_initial

/-- A single demand, fixed before the primary exponent and any packets.
The spatial order may be the elected angular degree plus one. -/
def registeredFourthResidualDemand (n stage : ℕ) : ℝ :=
  let p := nativeGridFeedbackDepth n stage - 520
  let θ := fourthExitSlope stage
  max (9/8:ℝ) (((p+1:ℕ):ℝ)*θ + (blockExponent stage/2+3*θ)*(n:ℝ))

theorem registered_fourth_residual_orders {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (first : ℕ) (required : ℝ) :
    ∃ Ngrid degree : ℕ, first ≤ degree ∧ Ngrid = degree+1 ∧
      required < ((degree+1:ℕ):ℝ)*par.β ∧
      (9/8:ℝ) < (Ngrid:ℝ)*par.β ∧ (9/8:ℝ) < ((degree+1:ℕ):ℝ)*par.β ∧
      registeredFourthResidualDemand n stage < (Ngrid:ℝ)*par.β ∧
      registeredFourthResidualDemand n stage < ((degree+1:ℕ):ℝ)*par.β := by
  let ask := max required (registeredFourthResidualDemand n stage)
  obtain ⟨k,hk⟩ := exists_nat_gt (ask/par.β)
  let degree := max first k
  have step : (k:ℝ) < ((degree+1:ℕ):ℝ) := by
    exact_mod_cast (show k < degree+1 from Nat.lt_succ_of_le (le_max_right first k))
  have gap := (div_lt_iff₀ par.beta_pos).mp (hk.trans step)
  have fit : registeredFourthResidualDemand n stage < ((degree+1:ℕ):ℝ)*par.β :=
    (le_max_right _ _).trans_lt gap
  have old : (9/8:ℝ) < ((degree+1:ℕ):ℝ)*par.β := (le_max_left _ _).trans_lt fit
  exact ⟨degree+1,degree,le_max_left _ _,rfl,(le_max_left _ _).trans_lt gap,old,old,fit,fit⟩

/-- Keep the original angular nodes, sampling width and lattice spacing.
The common demand also permits two independently elected orders. -/
theorem registered_fourth_residual_exponents {stage Ngrid degree : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (grid : registeredFourthResidualDemand n stage < (Ngrid:ℝ)*par.β)
    (angle : registeredFourthResidualDemand n stage < ((degree+1:ℕ):ℝ)*par.β)
    {a : ℝ} (ha : 0 < a) (small : a ≤ 1) :
    let p := nativeGridFeedbackDepth n stage - 520
    let e := blockExponent stage
    let h₀ := secondaryAmplitude a
    let s := Real.sqrt (h₀^e)
    let w := Real.sqrt (a^e)
    let σ := s/w
    0 ≤ σ ∧ σ ≤ 1 ∧ h₀^par.secondary.β = a^par.β ∧
    (h₀^par.secondary.β)^Ngrid ≤ σ^(p+1) ∧
    h₀^(par.secondary.β*((degree:ℝ)+1) - (e/2+2*par.secondary.β)*(n:ℝ)) ≤ σ^(p+1) := by
  intro p e h₀ s w σ
  let θ := fourthExitSlope stage
  have hp : 0 < θ := (fourthExitSlope_spec stage).1
  have he : 0 < e := blockExponent_pos stage
  have low : par.β ≤ θ := by
    dsimp only [θ,fourthExitSlope]
    linarith only [par.fine_width]
  have ratio : σ = a^θ := by
    have width : h₀^e = a^(e+2*θ) := (secondaryAmplitude_angular ha par).2.2.2
    dsimp only [σ,s,w]
    rw [width,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ha.le,
      ← Real.rpow_mul ha.le,← Real.rpow_sub ha]
    congr 1
    ring
  have same : h₀^par.secondary.β = a^par.β := (secondaryAmplitude_angular ha par).1
  have fee : ((p+1:ℕ):ℝ)*θ + (e/2+3*θ)*(n:ℝ) ≤ registeredFourthResidualDemand n stage :=
    le_max_right _ _
  rw [ratio]
  refine ⟨Real.rpow_nonneg ha.le _,Real.rpow_le_one ha.le small hp.le,same,?_,?_⟩
  · rw [same,← Real.rpow_mul_natCast ha.le,← Real.rpow_mul_natCast ha.le]
    apply Real.rpow_le_rpow_of_exponent_ge ha small
    have extra : 0 ≤ (e/2+3*θ)*(n:ℝ) :=
      mul_nonneg (add_nonneg (half_pos he).le (mul_nonneg (by norm_num) hp.le)) (Nat.cast_nonneg n)
    simpa only [mul_comm] using ((le_add_of_nonneg_right extra).trans (fee.trans grid.le))
  · change (a^(4097/4096:ℝ))^(((4096/4097:ℝ)*par.β)*((degree:ℝ)+1) -
        (e/2+2*((4096/4097:ℝ)*par.β))*(n:ℝ)) ≤ (a^θ)^(p+1)
    rw [← Real.rpow_mul ha.le,← Real.rpow_mul_natCast ha.le]
    apply Real.rpow_le_rpow_of_exponent_ge ha small
    have paid := fee.trans angle.le
    have margin := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg n)
    have slope : θ = e/8192 := rfl
    rw [slope] at paid margin ⊢
    simp only [Nat.cast_add,Nat.cast_one] at paid ⊢
    ring_nf at paid margin ⊢
    linarith only [paid,margin]

/-- Spend the spare 1/40 power already present in the fourth flight. -/
theorem registered_fourth_residual_pay {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {a B : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (nn : 0 ≤ B) (cheap : B*a^(1/40:ℝ) ≤ 1) :
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage - 520
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let s := Real.sqrt (secondaryAmplitude a ^ e)
    let w := Real.sqrt (a^e)
    (s/w)^(p+1) * (gain*B) ≤ a^(1/8:ℝ) := by
  intro e p gain s w
  have step : gain*(s/w)^(p+1) ≤ a^(1/8+1/40:ℝ) := by
    have width : secondaryAmplitude a ^ e = a^(e+2*fourthExitSlope stage) :=
      (secondaryAmplitude_angular ha par).2.2.2
    dsimp only [s]
    rw [width]
    exact fourthExitSlope_zero_price n stage ha small
  calc
    _ = gain*(s/w)^(p+1)*B := by ring
    _ ≤ a^(1/8+1/40:ℝ)*B := mul_le_mul_of_nonneg_right step nn
    _ = a^(1/8:ℝ)*(B*a^(1/40:ℝ)) := by rw [Real.rpow_add ha]; ring
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg ha.le _) cheap

theorem registered_fourth_residual_threshold {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (B : ℝ) (nn : 0 ≤ B) :
    ∃ cap : Pos, ∀ a : ℝ, 0 < a → a ≤ (cap:ℝ) →
      let e := blockExponent stage
      let p := nativeGridFeedbackDepth n stage - 520
      let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
      let s := Real.sqrt (secondaryAmplitude a ^ e)
      let w := Real.sqrt (a^e)
      (s/w)^(p+1) * (gain*B) ≤ a^(1/8:ℝ) := by
  have spend := fixedSourceThreshold_spec nn (by norm_num : (0:ℝ)<1/40) one_pos
  refine ⟨⟨_,spend.1⟩,?_⟩
  intro a ha under
  refine registered_fourth_residual_pay par ha (under.trans spend.2.1.le) nn ?_
  simpa only [one_mul,mul_one,pow_one,mul_comm] using
    spend.2.2 a 1 ha under one_pos le_rfl 1 le_rfl B nn le_rfl

#print axioms registered_fourth_residual_orders
#print axioms registered_fourth_residual_exponents
#print axioms registered_fourth_residual_pay
#print axioms registered_fourth_residual_threshold


/-- Choose the coefficient of each density bound before the amplitude
is fixed. The same normalized feedback history works for every gain. -/
theorem registered_fourth_residual_stage_factor (J q : ℕ) (sheet : ℕ → ℝ)
    (tensorFee : ℕ → ℕ → ℝ) (reader mass C₀ : ℝ) (nn : 0 ≤ C₀) :
    ∀ m : Fin (q+1), ∃ C ≥ (0:ℝ), ∀ g ≥ (1:ℝ),
      |sheet (J-m.val) * max ‖(0:ℝ)‖
        (materialFeedbackPrice (g*C₀) mass reader sheet tensorFee 0 J m.val)| ≤ g*C := by
  intro m
  let unit := materialFeedbackPrice 1 |mass| |reader| (fun k => |sheet k|)
    (fun k b => |tensorFee k b|) 0 J
  let cap := |sheet (J-m.val)| * max ‖(0:ℝ)‖ (unit m.val)
  have hn : 0 ≤ cap := mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))
  refine ⟨max 1 C₀ * cap,mul_nonneg (zero_le_one.trans (le_max_left _ _)) hn,?_⟩
  intro g hg
  have gs := zero_le_one.trans hg
  have hs : 1 ≤ g * max 1 C₀ := one_le_mul_of_one_le_of_one_le hg (le_max_left _ _)
  have fit : g*C₀ ≤ g * max 1 C₀ := mul_le_mul_of_nonneg_left (le_max_right _ _) gs
  rw [← mul_assoc g (max 1 C₀)]
  exact (registered_joint_motion_history J mass reader sheet tensorFee hs
    (mul_nonneg gs nn) fit m.val).2

#print axioms registered_fourth_residual_stage_factor

theorem RegisteredFourthGrowth.owner {I : Type*} [Fintype I] {f : I → ℝ → ℝ}
    (hf : ∀ i, RegisteredFourthGrowth (f i)) :
    RegisteredFourthGrowth (fun g => registeredOwnerCap (fun i => f i g)) := by
  unfold RegisteredFourthGrowth at hf
  choose c nn bound using hf
  refine ⟨registeredOwnerCap c,(registered_owner_cap c).1,?_⟩
  intro g hg
  rw [abs_of_nonneg (registered_owner_cap _).1]
  exact registered_owner_cap_compare _ c id (zero_le_one.trans hg) (fun i => bound i g hg)

set_option maxHeartbeats 12000000 in
private theorem registered_residual_spatial_growth (N q Ngrid : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (rate value : ℝ) (positive : 0 < rate) (test : Fin n) (u v : X)
    (mass joint amp : ℝ) {density : ℝ → ℝ} (hd : RegisteredFourthGrowth density) :
    RegisteredFourthGrowth (fun g => registeredSpatialLimit N q Ngrid par band rate value
      positive test u v mass (density g) joint amp) := by
  unfold registeredSpatialLimit
  apply RegisteredFourthGrowth.add
  · apply RegisteredFourthGrowth.sum
    intro s
    apply RegisteredFourthGrowth.left
    apply RegisteredFourthGrowth.right
    exact RegisteredFourthGrowth.sup (RegisteredFourthGrowth.fixed 1)
      (RegisteredFourthGrowth.left mass (RegisteredFourthGrowth.absolute hd))
  · apply RegisteredFourthGrowth.sum
    intro s
    apply RegisteredFourthGrowth.left
    apply RegisteredFourthGrowth.absolute
    exact registered_fourth_ground_growth mass density joint rate value _ positive
      (physical_band_radius par band).1 test (maskedMomentSlot u v s) N (q+4-maskedMomentDegree s) hd

set_option maxHeartbeats 12000000 in
private theorem registered_residual_padding_growth (N q count : ℕ)
    (rate value : ℝ) (positive : 0 < rate) (p₀ p₁ : Fin n)
    (mass joint amp : ℝ) {density : ℝ → ℝ} (hd : RegisteredFourthGrowth density) :
    RegisteredFourthGrowth (fun g => registeredPaddingLimit N q count rate value positive p₀ p₁
      mass (density g) joint amp) := by
  unfold registeredPaddingLimit
  apply RegisteredFourthGrowth.range
  intro k
  apply RegisteredFourthGrowth.absolute
  apply RegisteredFourthGrowth.left
  apply RegisteredFourthGrowth.sum
  intro s
  apply RegisteredFourthGrowth.left
  exact registered_fourth_width_growth mass density joint rate value positive p₀
    (maskedMomentSlot (nativeSlotBasis n p₀) (nativeSlotBasis n p₁) s) N
    (q+1+k-maskedMomentDegree s) hd

set_option maxHeartbeats 15000000 in
/-- Keep the degree and every entered price fixed as the gain varies. The
finite supremum includes the empty coordinate set in dimension zero. -/
theorem registered_fourth_residual_growth
    (N q Ngrid count : ℕ) (rate value : ℝ) (rp : 0 < rate)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (degree : ℕ) (cost coord mass joint amp radius A B D₀ : ℝ)
    (density : Fin (q+1) → ℝ → ℝ) (hd : ∀ m, RegisteredFourthGrowth (density m)) :
    let uniform := fun g (m : Fin (q+1)) (a : Fin n × Fin n) =>
      registeredOwnerLimit N (q-m.val) Ngrid count rate value rp par band degree cost coord
        a.1 a.2 mass (density m g) joint amp radius
    RegisteredFourthGrowth (fun g => ∑ m, |A*(B*(D₀ * registeredOwnerCap (uniform g m)))|) := by
  intro uniform
  apply RegisteredFourthGrowth.sum
  intro m
  apply RegisteredFourthGrowth.absolute
  apply RegisteredFourthGrowth.left
  apply RegisteredFourthGrowth.left
  apply RegisteredFourthGrowth.left
  dsimp only [uniform]
  apply RegisteredFourthGrowth.owner
  intro a
  unfold registeredOwnerLimit
  apply RegisteredFourthGrowth.add
  · apply RegisteredFourthGrowth.right
    apply RegisteredFourthGrowth.right
    exact RegisteredFourthGrowth.left _ (RegisteredFourthGrowth.absolute (hd m))
  · apply RegisteredFourthGrowth.add
    · apply RegisteredFourthGrowth.left
      apply RegisteredFourthGrowth.absolute
      exact registered_residual_spatial_growth N (q-m.val) Ngrid par band rate value rp a.1
        (nativeSlotBasis n a.1) (nativeSlotBasis n a.2) mass joint amp (hd m)
    · apply RegisteredFourthGrowth.absolute
      exact registered_residual_padding_growth N (q-m.val) count rate value rp a.1 a.2
        mass joint amp (hd m)

#print axioms registered_fourth_residual_growth

set_option maxHeartbeats 16000000 in
/-- Choose the remainder threshold on the original atlas before an
amplitude, a partition, sampling nodes, or a solution of the finite system.
The input coefficient C₀ is for the single combined chart read. -/
theorem registered_fourth_residual_exit_threshold
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (N Ngrid count : ℕ) (rate value mass joint : ℝ) (rp : 0 < rate)
    (M₀ γ slow C₀ : ℝ) (hγ : 0 < γ) (nn : 0 ≤ C₀)
    (degree : ℕ) (cost coord radius : ℝ) :
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage - 520
    let J := N+p+5
    let transition := fun k => (compact_material_native_transition_price atlas.chart atlas.smoothChart
      geometry.window (fun l => (geometry.closed l).isCompact) geometry.inside (k+1)).choose
    let ampFee := fun k => materialNativeAmplitudePrice atlas geometry (k+1)
    let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee := fun k b => materialTensorPullbackPrice k (transition k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value rp
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let density := fun (m : Fin (p+1)) (g : ℝ) => sheet (J-m.val)*max ‖(0:ℝ)‖
      (materialFeedbackPrice (g*C₀) mass reader sheet tensorFee 0 J m.val)
    let amp := materialNativeAmplitudePrice atlas geometry (N+1)
    let tr := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside N
    let uniform := fun g (m : Fin (p+1)) (a : Fin n × Fin n) =>
      registeredOwnerLimit N (p-m.val) Ngrid count rate value rp par.secondary (x:=e)
        (Or.inl rfl) degree cost coord a.1 a.2 mass (density m g) joint amp radius
    let price := fun g m => (physicalMaterialOverlap (n:=n) M L:ℝ)*
      (materialTensorPullbackPrice N tr * (registeredRoomAssemblyPrice n * registeredOwnerCap (uniform g m)))
    ∃ t : Pos, ∀ a : ℝ, 0 < a → a ≤ (t:ℝ) →
      let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
      let s := Real.sqrt (secondaryAmplitude a ^ e)
      let w := Real.sqrt (a^e)
      (s/w)^(p+1) * (∑ m, |price gain m|) ≤ a^(1/8:ℝ) := by
  intro e p J transition ampFee sheet tensorFee reader density amp tr uniform price
  have hd : ∀ m, RegisteredFourthGrowth (density m) :=
    registered_fourth_residual_stage_factor J p sheet tensorFee reader mass C₀ nn
  have bound : RegisteredFourthGrowth (fun g => ∑ m, |price g m|) :=
    registered_fourth_residual_growth N p Ngrid count rate value rp par.secondary (x:=e)
      (Or.inl rfl) degree cost coord mass joint amp radius (physicalMaterialOverlap (n:=n) M L:ℝ)
      (materialTensorPullbackPrice N tr) (registeredRoomAssemblyPrice n) density hd
  obtain ⟨B,bn,all⟩ := bound
  obtain ⟨t,paid⟩ := registered_fourth_residual_threshold par B bn
  refine ⟨⟨min (t:ℝ) 1,lt_min t.property one_pos⟩,?_⟩
  intro a ha entry gain s w
  have small : a ≤ 1 := entry.trans (min_le_right _ _)
  have hg : 1 ≤ gain := by
    have he : 0 < e := blockExponent_pos stage
    dsimp only [gain]
    rw [← Real.rpow_mul ha.le,← Real.rpow_add ha]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge ha small
      (show e*(-3:ℝ) + -(e/32) ≤ 0 by linarith only [he])
  have fee : (∑ m, |price gain m|) ≤ gain*B := (le_abs_self _).trans (all gain hg)
  have sn : 0 ≤ s/w := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left fee (pow_nonneg sn _)).trans
    (paid a ha (entry.trans (min_le_left _ _)))

#print axioms registered_fourth_residual_exit_threshold

set_option maxHeartbeats 110000000 in
/-- The original fourth lattice with its purchased signed history.
Use the coarse regularity width throughout the aggregate estimate. -/
theorem ReachedGaussianPartition.registered_fourth_exit_window
    (order N Ngrid count : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (width : secondaryAmplitude site.amplitude ^ blockExponent stage = site.δ)
    (rate value mass joint : ℝ) (rp : 0 < rate) (mpos : 1 ≤ mass)
    (M₀ γ slow C₀ : ℝ) (hγ : 0 < γ) (oneSlow : 1 ≤ slow) (nn : 0 ≤ C₀)
    (degree slots : ℕ) (cost coord radius : ℝ) (rn : 0 ≤ radius)
    (sample : r = radius*site.amplitude^par.β)
    (grid : registeredFourthResidualDemand n stage < (Ngrid:ℝ)*par.β)
    (angle : registeredFourthResidualDemand n stage < ((degree+1:ℕ):ℝ)*par.β)
    (m₀ : ↥Eᵣ.labels → ℕ) (name : ∀ i, Fin (m₀ i) ≃ Fin (Rᵣ i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).ground.cut = physicalGroundCutoff n)
    (early : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (law : ∀ i, (Eᵣ.gaussian Rᵣ order i).law₀.real univ ≤ mass)
    (masses : ∀ (i : ↥Eᵣ.labels) a, ((Rᵣ i.val).packet.density a:ℝ) ≤ mass)
    (full : ∀ (i : ↥Eᵣ.labels) z, z ∈ (Eᵣ.equation Rᵣ i).domain →
      ‖(Rᵣ i.val).packet.templateRaw (name i) z‖ ≤ M₀)
    («hull» : ∀ (i : ↥Eᵣ.labels) z, z ∈ (Eᵣ.equation Rᵣ i).domain →
      ∀ a : Fin (m₀ i), ∀ y : X, ‖y‖ = 1 →
        let b := (Rᵣ i.val).packet.templateRaw (name i) z a
        ∃ k, γ ≤ inner ℝ (b.2.1 (b.1 k)) y)
    (arity : ∀ i : ↥Eᵣ.labels, Fin (Rᵣ i.val).packet.count → ℕ)
    (selected : ∀ i : ↥Eᵣ.labels, (Rᵣ i.val).packet.arity = fun j => arity i j+1)
    (paid : ∀ (i : ↥Eᵣ.labels) m, m ≤ N → (Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one : 1 ≤ coord)
    (forward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j+1)).toContinuousLinearMap‖ ≤ coord)
    (backward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord)
    (wide : ∀ i : ↥Eᵣ.labels, Eᵣ.width i.val ≤ 16) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage - 520
    let J := N+p+5
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let s := Real.sqrt (h₀^e)
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive e)⟩
    let step : Pos := ⟨s*a^par.β,mul_pos
      (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive e))
      (Real.rpow_pos_of_pos site.positive par.β)⟩
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    a ≤ ((registered_fourth_residual_exit_threshold tensor site.atlas geometry par N Ngrid count
      rate value mass joint rp M₀ γ slow C₀ hγ nn degree cost coord radius).choose:ℝ) →
    Eᵣ.PhysicalBumps Rᵣ w →
    (∀ i : ↥Eᵣ.labels, WeightedJetBound J w (Eᵣ.equation Rᵣ i).domain
      ((Rᵣ i.val).packet.templateRaw (name i)) slow) →
    (∀ (i : ↥Eᵣ.labels) K, K ⊆ (Rᵣ i.val).packet.window →
      (Rᵣ i.val).packet.JointCoefficientPrice J w K joint) →
    (∀ i b, Eᵣ.admitsBand Rᵣ order par.secondary e h₀ i b) →
    ∀ (rules : ∀ i : ↥Eᵣ.labels, Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step)) →
      RadialFixedMomentPacket (arity i) degree slots),
    let atoms := fun i l => Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (rules i l)
    let I₀ := Eᵣ.registeredSheetIndex Rᵣ step
    ∀ (seed : I₀ → ReachedGaussianTarget Rᵣ Eᵣ) (u : I₀ → ℝ),
    (∀ i b (z : (Eᵣ.equation Rᵣ i).domain), 0 < Eᵣ.actualStrength Rᵣ order p C i b s z.val) →
    (∀ i, WeightedJetBound J w (Eᵣ.equation Rᵣ i).domain
      (fun z => ∑ j, u j • (seed j).chartRead i z) (gain*C₀)) →
    let frozen := fun i : ↥Eᵣ.labels =>
      Eᵣ.chargedGridPrimary Rᵣ order p C par.secondary (x:=e) (Or.inl rfl) i s step
    let loc := fun i : I₀ => (Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => Eᵣ.actualStrength Rᵣ order p C i.1 (loc i).1 s (c i)
    let Hⱼ := fun j => (seed j).registeredSignedStage Rᵣ Eᵣ order
    let weight := fun j m (i : I₀) =>
      (Hⱼ j m).densityRead Rᵣ Eᵣ order 1 0 i.1 (loc i).1 (c i) / B i
    ∀ o : L,
      let ob := site.chart o
      let signed := fun j m y => ∑ i : I₀, weight j m i • (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
      let poly := fun j m y => ∑ k ∈ Finset.range (p-m+1), s^k • ∑ i : ↥Eᵣ.labels,
        chartTensorField ob ((Hⱼ j m).contribution Rᵣ Eᵣ order 1 k 0 i).val y
      let residual := fun y => ∑ j, u j • ∑ m : Fin (p+1), s^m.val •
        (signed j m.val y - poly j m.val y)
      registeredWindowCost N ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.obs o) residual ≤
        a^(1/8:ℝ) := by
  classical
  intro a e p J gain h₀ s w step geometry entry bumps ordinary raw admitted rules atoms I₀
    seed u floor start frozen loc c B Hⱼ weight o ob signed poly residual
  obtain ⟨sp,so,same,gridFits,angleFits⟩ :=
    registered_fourth_residual_exponents par grid angle site.positive site.small
  have sample' : r = radius*h₀^par.secondary.β :=
    sample.trans (congrArg (radius * ·) same.symm)
  have mesh : (step:ℝ) = s*h₀^par.secondary.β := congrArg (s * ·) same.symm
  have bound := Eᵣ.registered_fourth_residual_buy Rᵣ order p p N Ngrid count C par.secondary
    (x:=e) (h₀:=h₀) (Or.inl rfl) (site.secondary stage).positive (site.secondary stage).small
    width step w w le_rfl bumps rate value mass joint rp mpos M₀ γ slow (gain*C₀) hγ oneSlow
    m₀ name number cut early law masses full «hull» ordinary raw arity selected admitted degree slots
    cost coord paid one forward backward rules wide (σ:=s/(w:ℝ)) sp so gridFits radius rn sample'
    angleFits seed u rfl mesh floor start o
  exact bound.trans ((registered_fourth_residual_exit_threshold tensor site.atlas geometry par
    N Ngrid count rate value mass joint rp M₀ γ slow C₀ hγ nn degree cost coord radius).choose_spec
    a site.positive entry)

#print axioms ReachedGaussianPartition.registered_fourth_exit_window

end RegisteredCombinedReturn
end RegisteredIntegralDepth
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
