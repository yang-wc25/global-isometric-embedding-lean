import CriticalEmbedding.Feedback.FourthGridPrices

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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
    (E₀ : ReachedGaussianPartition R)

/-- The old angular slots pay directly for the same triangular solution
at the new spacing. Every admissible choice of the old radial packets
obeys the comparison, so frequency selection can be performed later. -/
theorem ReachedGaussianPartition.registered_fourth_paid_angle {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (order N deg count : ℕ)
    (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (radius_eq : r = radius*site.amplitude^par.β)
    (oneCoord : 1 ≤ coord)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geometry p N (deg+1) count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor site.atlas geometry p N deg count par
      mass joint rate value cap γ slow radius cost coord hr hγ).choose →
    E₀.PhysicalBumps R w → d ≤ w → (∀ i a', E₀.admitsBand R order par.secondary e h₀ i a') →
    (∀ x : M, (R x).packet.count ≤ count) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ x : M, (R x).active ⊆ site.obs (owner x) ∧
      ∃ m : ℕ, ∃ f : Fin m ≃ Fin (R x).packet.count, m ≤ count ∧
        (∀ z ∈ (R x).active, ‖(R x).packet.templateRaw f z‖ ≤ cap) ∧
        (∀ z ∈ (R x).active, ∀ l : Fin m, ∀ u : X, ‖u‖ = 1 →
          let q := (R x).packet.templateRaw f z l
          ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u) ∧
        WeightedJetBound J w (R x).active ((R x).packet.templateRaw f) slow) →
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob site.demand.val) ob.target) →
    ∀ (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i : ↥E₀.labels, ∀ k ≤ N, (R i.val).packet.FrozenAngularJets (deg+1+k) cost) →
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ (slots : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      RadialFixedMomentPacket (arity i) deg slots),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary R order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    ∀ o : L, let ob := site.chart o
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let grid := fun z ↦ ∑ i : ↥E₀.labels, E₀.chargedGridObserverMean R order p scalar par.secondary
        (x:=e) (Or.inl rfl) i d step ob z
      ∀ z ∈ site.obs o, ∀ k ≤ N, (h₀^e)^k * ‖iteratedFDeriv ℝ k (sampled-grid) z‖ ≤
        (1/2:ℝ)*a^(1/8:ℝ) := by
  intro a e p J w gain h₀ d geometry prices scalar step entry early bumps within admitted counts rooms
    raw bill cheap paid smooth arity layout frozen coordinates slots packets prim atoms o ob sampled grid z hz k hk
  have charge := registered_fourth_charges par site.positive site.small degree
  obtain ⟨tail,_⟩ := (exists_registered_fourth_threshold h tensor site.atlas geometry
    p N (deg+1) count par mass joint rate value cap γ slow hr hγ B K).choose_spec.2 a site.positive entry
  have fresh (o : L) (z : X) (hz : z ∈ site.obs o) :
      ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
        ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
          (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) 1 := by
    obtain ⟨O,op,hit,sub,jet⟩ := paid o z hz
    exact ⟨O,op,hit,sub,jet.increase cheap⟩
  choose m keys data using fun i : ↥E₀.labels ↦ (raw i.val).2
  have plen : p ≤ J := by dsimp only [J]; omega
  have jets := E₀.registered_fourth_shared_jets R order p J _ count plen
    (fourthExitSlope_order n stage N).1 w bumps rate value mass joint cap (γ/2) slow gain 1 hr
    mpos (half_pos hγ) oneSlow charge.1 zero_le_one m keys (fun i ↦ (data i).1)
    (fun i ↦ (raw i.val).1) fresh smooth rooms (fun i ↦ (data i).2.1)
    (fun i ↦ (data i).2.2.1) (fun i ↦ (data i).2.2.2)
  have tail' : d/(w:ℝ)*(∑ s : Fin p, |prices.2.2 (s.val+1)|) ≤ 1/2 := by
    have eq : d/(w:ℝ) = a^(fourthExitSlope stage) := charge.2.1
    rw [eq]
    exact tail
  let fee := fun k ↦ (gain*prices.2.1 k,gain*prices.2.2 k)
  have floor := jets.2 d (Real.sqrt_nonneg _) within tail'
  have one : (w:ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)
  have estimate := E₀.radial_site_moment_observer_error R order p N J deg slots count plen scalar
    par.secondary (x:=e) (Or.inl rfl) (site.secondary stage).positive rate value mass cost coord hr nn
    (fun i ↦ counts i.val) (fun i ↦ (rooms i.val).1) (fun i ↦ (rooms i.val).2.1)
    (fun i ↦ (rooms i.val).2.2.1.1) (fun i ↦ (rooms i.val).2.2.1.2)
    arity layout frozen oneCoord (fun i ↦ (coordinates i).1) (fun i ↦ (coordinates i).2)
    w bumps site.smallScale step within one charge.2.2.2.1 admitted fee
    (fun i l j hj ↦ (jets.1 j (hj.trans plen) i).2 l)
    (fun i l q ↦ by rw [E₀.actualStrength_eq R order p scalar i l _ q]; exact floor i l q) packets
  have pay := (exists_registered_fourth_angular_threshold tensor site.atlas geometry p N deg count par
    mass joint rate value cap γ slow radius cost coord hr hγ).choose_spec.2 a
      site.positive site.small early degree
  refine ((estimate o).2 k hk z (inside o hz)).trans ?_
  rw [radius_eq]
  exact pay

#print axioms ReachedGaussianPartition.registered_fourth_paid_angle
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

section FourthAngularWindow
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {r : ℝ}
variable {Hh : Type*} {i : L} {x : M}
    {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)}
    (A : OriginalSpatialSiteRoom (h:=h) site i tensor metric laws bodies r x)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)

/-- Frozen Gaussian derivatives involve no differentiation of the
replacement demand. Their domain of centers can only decrease. -/
theorem OriginalSpatialSiteRoom.fourth_frozen (stage : ℕ) (w : Pos)
    (fit : 32*(w:ℝ) ≤ A.radius) {J : ℕ} {cost : ℝ}
    (paid : A.packet.FrozenAngularJets J cost) :
    (A.fourthCell stage T reg w fit).packet.FrozenAngularJets J cost := by
  intro j c hc
  exact paid j c ((A.fourthExitRoom stage).retarget_window T reg hc)

end FourthAngularWindow

section FourthOriginalPartition
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (stage : ℕ) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)
    (w : Pos) (fit : ∀ x, 32*(w:ℝ) ≤ (R x).radius)
local notation "freshRooms" => (fun x ↦ (R x).fourthCell stage T reg w (fit x))
local notation "oldRooms" => (fun x ↦ (R x).shortFlight w (fit x))
variable (F₄ : ReachedGaussianPartition (fun x ↦ (R x).fourthCell stage T reg w (fit x)))

/-- The same short partition reads the old frequency trace on the old
window. Its registered sheets and compact ranges can therefore be used
for the actual election on the fourth cells. -/
def ReachedGaussianPartition.shortOriginal : ReachedGaussianPartition oldRooms :=
  ⟨F₄.labels,F₄.width,F₄.gap,F₄.positiveGap,F₄.buffer,F₄.gap_le,F₄.covers,F₄.part,
    F₄.subordinate,F₄.sum,F₄.charts,F₄.prices,F₄.amplitudeBase,F₄.squares⟩

theorem ReachedGaussianPartition.short_original_bumps
    (bumps : F₄.PhysicalBumps freshRooms w)
    (kept : F₄.width = (fun x ↦ (freshRooms x).radius/2)) :
    let E₀ := F₄.shortOriginal R stage T reg w fit
    E₀.PhysicalBumps oldRooms w ∧ ∀ x : M, E₀.width x ≤ 16*(w:ℝ) := by
  intro E₀
  refine ⟨bumps,?_⟩
  intro x
  change F₄.width x ≤ 16*(w:ℝ)
  rw [congrFun kept x]
  change 32*(w:ℝ)/2 ≤ 16*(w:ℝ)
  exact le_of_eq (by ring)

theorem ReachedGaussianPartition.short_original_phase
    (order : ℕ) (step : Pos) (d : ℝ)
    (atoms : ∀ i : ↥F₄.labels, Fin (Fintype.card (F₄.chargedGridIndex freshRooms i step)) →
      OriginalAngularAtoms (F₄.gaussian freshRooms order i).law₀) :
    let E₀ := F₄.shortOriginal R stage T reg w fit
    F₄.chargedGridPhaseData freshRooms order step d atoms =
      E₀.chargedGridPhaseData oldRooms order step d atoms ∧
    F₄.chargedGridRoom freshRooms order step atoms = E₀.chargedGridRoom oldRooms order step atoms :=
  ⟨rfl,rfl⟩

#print axioms OriginalSpatialSiteRoom.fourth_frozen
#print axioms ReachedGaussianPartition.short_original_bumps
#print axioms ReachedGaussianPartition.short_original_phase
end FourthOriginalPartition
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)

/-- A single election on the original short rooms suffices. The angular
rule, node wavelengths and the cubic mixed return remain selectable until
after the entire fourth grid has been built and priced. -/
theorem registered_fourth_from_radial_cells [DecidableEq L] {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (N deg count J₀ : ℕ)
    (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β)
    (enough : N+(nativeGridFeedbackDepth n stage-520)+5 ≤ J₀)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (radius_eq : r = radius*site.amplitude^par.β)
    (oneCoord : 1 ≤ coord)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o)
    (t : ℝ) (ht : 0 < t/128)
    (thin : Real.sqrt (site.amplitude^blockExponent stage) ≤ t/128)
    (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window t B K)
    (raw : ∀ x : M, (R x).FourthReceipt J₀ count ⟨t/128,ht⟩ t cap γ slow)
    (rooms : ∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ Z joint)
    (frozen : ∀ x : M, ∀ k ≤ N, (R x).packet.FrozenAngularJets (deg+1+k) cost)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) = 3)
    (mov : (seed.meanMovement 2:ℝ) = 3)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
    (uLabel : U.label = sampledPrimaryLabel) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geometry p N (deg+1) count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor site.atlas geometry p N deg count par
      mass joint rate value cap γ slow radius cost coord hr hγ).choose →
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) T.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    ∀ (order : ℕ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ (slots : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slots),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    ∀ (waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))),
        Fin (atoms j.1 j.2).count) → ℝ),
    let W := secondarySiteLatticeWeight atoms prim waves
    ∀ (B : Weight), B.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      B.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    Nonempty (CommonGridFourthNormalMeans seed base phase wave stage N U (V.appendModes W) (Z.appendModes B)) := by
  intro a e p J w gain h₀ d geometry prices scalar step entry early base live T bill cheap paid smooth prior
  have charge := registered_fourth_charges par site.positive site.small degree
  have gp : 0 < gain := one_pos.trans_le charge.1
  have reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target :=
    fun ob ho ↦ fourth_unscale_smooth (inv_ne_zero gp.ne') (smooth ob ho)
  have le : 128*(w:ℝ) ≤ t := by
    have length : (w:ℝ) ≤ t/128 := thin
    linarith only [length]
  have fit (x : M) : 32*(w:ℝ) ≤ (R x).radius := (R x).fourth_receipt_fit (raw x) le
  obtain ⟨E₀,kept,bumps,within,admitted⟩ := exists_fourth_flight_partition R par T reg
    (fun x ↦ (raw x).2.1) fit
  let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
  refine ⟨reg,fit,E₀,kept,bumps,?_⟩
  intro order arity layout coordinates slots packets prim atoms waves W H₁ zero mixed
  let v : Pos := ⟨t/128,ht⟩
  have pricesAt (x : M) := (R x).fourth_cell_restrict T reg stage enough
    (w:=w) (v:=v) thin (fit x) le (rows x) (rooms x)
  have template (x : M) := (R x).fourth_cell_template T reg stage enough
    (w:=w) (v:=v) thin (raw x) (fit x)
  have width : h₀^e = base.δ := (secondaryAmplitude_angular site.positive par).2.2.2
  let angular := (1/2:ℝ)*a^(1/8:ℝ)
  have angle := E₀.registered_fourth_paid_angle F par order N deg count degree mass joint rate
    value cap γ slow hr hγ B K mpos oneSlow radius cost coord nn radius_eq oneCoord inside
    entry early bumps within (admitted order) counts (fun x ↦ (pricesAt x).2)
    template bill cheap paid smooth arity layout
    (fun i k hk ↦ (R i.val).fourth_frozen T reg stage w (fit i.val) (frozen i.val k hk))
    coordinates slots packets
  have small : angular ≤ (3/2:ℝ)*a^(1/8:ℝ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg site.positive.le _)
  obtain ⟨left,right,total,grid,travel⟩ := E₀.registered_fourth_paid_grid F par order N (deg+1) count
    degree mass joint rate value cap γ slow hr hγ B K mpos oneSlow width inside entry
    bumps within (admitted order) counts (fun x ↦ (pricesAt x).1) (fun x ↦ (pricesAt x).2)
    template bill cheap paid smooth angular small
  have pay : left+right ≤ (seed.meanError 2:ℝ)*base.amplitude^(1/8:ℝ) := by
    rw [err]
    exact total
  have solve := ReachedGaussianPartition.registered_secondary_fourth_mean base phase wave U V Z F E₀
    stage N order p seed scalar par.secondary (x:=e) (h₀:=h₀) (Or.inl rfl)
    width step angular left right pay uLabel
  dsimp only at solve
  rw [(quarticFeedbackBase_values N (nativeGridFeedbackDepth n stage)).2.2,mov] at solve
  exact solve grid travel prior atoms waves angle H₁ zero mixed

#print axioms registered_fourth_from_radial_cells

/-- A nonnegative price, with the width kept inside the supremum and
with a zero entry even when the sampling set is empty. -/
def registeredWindowCost {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (δ : Pos) (Z : Set X) (f : X → V) : ℝ :=
  sSup (insert 0 {t : ℝ | ∃ k ≤ m, ∃ z ∈ Z, t = (δ:ℝ)^k*‖iteratedFDeriv ℝ k f z‖})

theorem registered_window_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (δ : Pos) (Z O : Set X) (f : X → V) (compact : IsCompact Z)
    (op : IsOpen O) (inside : Z ⊆ O) (sm : ContDiffOn ℝ ∞ f O) :
    ForcingJet m δ O Z f (registeredWindowCost m δ Z f) ∧
    ∀ K : ℝ, ForcingJet m δ O Z f K → registeredWindowCost m δ Z f ≤ K := by
  let S := insert 0 {t : ℝ | ∃ k ≤ m, ∃ z ∈ Z, t = (δ:ℝ)^k*‖iteratedFDeriv ℝ k f z‖}
  obtain ⟨P,hP,cap⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => Z)
    (fun _ => compact) (fun _ => f) (fun _ z hz => sm.contDiffAt (op.mem_nhds (inside hz))) 0 m
  have top : BddAbove S := by
    refine ⟨(max 1 (δ:ℝ))^m*P,?_⟩
    intro t ht
    rcases ht with rfl | ⟨k,hk,z,hz,rfl⟩
    · positivity
    · exact mul_le_mul ((pow_le_pow_left₀ δ.property.le (le_max_right 1 _) k).trans
        (pow_le_pow_right₀ (le_max_left 1 _) hk)) (cap () k hk z hz) (norm_nonneg _) (by positivity)
  have zero : (0:ℝ) ∈ S := Set.mem_insert _ _
  refine ⟨⟨sm,sm.of_le (by simp),le_csSup top zero,?_⟩,?_⟩
  · intro k hk z hz
    exact le_csSup top (Or.inr ⟨k,hk,z,hz,rfl⟩)
  intro K paid
  change sSup S ≤ K
  apply csSup_le ⟨0,zero⟩
  intro t ht
  rcases ht with rfl | ⟨k,hk,z,hz,rfl⟩
  · exact paid.budget.2.1
  · exact paid.budget.2.2 k hk z hz


/-- The comparison is a single tensor on each actual observation set,
formed after summing the counted angles and the lattice sites. -/
theorem registered_changed_component {site : Site} (o : L) (m : ℕ)
    («D» : X → ChartForm X) (sm : ContDiffOn ℝ ∞ «D» (site.chart o).target)
    (K : ℝ) (bound : registeredWindowCost m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
      (site.obs o) «D» ≤ K) :
    ∀ z ∈ site.obs o, ∀ k ≤ m, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y => «D» y u v) z k site.δ (K*(‖u‖*‖v‖))) := by
  intro z hz k hk u v
  have cp : IsCompact (site.obs o) :=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) (site.center o) site.scale
  have sub : site.obs o ⊆ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale
  have op := (site.chart o).open_target
  have jet := ((registered_window_jet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ _ _
    «D» cp op sub sm).1).increase bound
  have component := ForcingJet.bilinear_component op sub jet u v
  refine ⟨⟨_,op,sub hz,(component.smooth _ (sub hz)).of_le (by simp),?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op (sub hz)]
  exact component.budget.2.2 k hk z hz

set_option maxHeartbeats 9500000 in
/-- At the registered radial thresholds the original half-unit angular
purchase leaves one full unit for replacing the positions. The movement
and fourth strain caps are both unchanged. -/
theorem registered_fourth_from_radial_cells_changed [DecidableEq L] {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (N deg count J₀ : ℕ)
    (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β)
    (enough : N+(nativeGridFeedbackDepth n stage-520)+5 ≤ J₀)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (radius_eq : r = radius*site.amplitude^par.β)
    (oneCoord : 1 ≤ coord)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o)
    (t : ℝ) (ht : 0 < t/128)
    (thin : Real.sqrt (site.amplitude^blockExponent stage) ≤ t/128)
    (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window t B K)
    (raw : ∀ x : M, (R x).FourthReceipt J₀ count ⟨t/128,ht⟩ t cap γ slow)
    (rooms : ∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ Z joint)
    (frozen : ∀ x : M, ∀ k ≤ N, (R x).packet.FrozenAngularJets (deg+1+k) cost)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) = 3)
    (mov : (seed.meanMovement 2:ℝ) = 3)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
    (uLabel : U.label = sampledPrimaryLabel) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geometry p N (deg+1) count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor site.atlas geometry p N deg count par
      mass joint rate value cap γ slow radius cost coord hr hγ).choose →
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) T.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    ∀ (order : ℕ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ (slots : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slots),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    ∀ (waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))),
        Fin (atoms j.1 j.2).count) → ℝ),
    ∀ fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    let W := secondarySiteLatticeWeight atoms fresh waves
    (∀ o, registeredWindowCost N ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩ (base.obs o)
      (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (base.chart o) y) -
        (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (fresh i l) (base.chart o) y)) ≤ a^(1/8:ℝ)) →
    ∀ (B : Weight), B.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      B.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    Nonempty (CommonGridFourthNormalMeans seed base phase wave stage N U (V.appendModes W) (Z.appendModes B)) := by
  intro a e p J w gain h₀ d geometry prices scalar step entry early base live T bill cheap paid smooth prior
  have charge := registered_fourth_charges par site.positive site.small degree
  have gp : 0 < gain := one_pos.trans_le charge.1
  have reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target :=
    fun ob ho ↦ fourth_unscale_smooth (inv_ne_zero gp.ne') (smooth ob ho)
  have le : 128*(w:ℝ) ≤ t := by
    have length : (w:ℝ) ≤ t/128 := thin
    linarith only [length]
  have fit (x : M) : 32*(w:ℝ) ≤ (R x).radius := (R x).fourth_receipt_fit (raw x) le
  obtain ⟨E₀,kept,bumps,within,admitted⟩ := exists_fourth_flight_partition R par T reg
    (fun x ↦ (raw x).2.1) fit
  let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
  refine ⟨reg,fit,E₀,kept,bumps,?_⟩
  intro order arity layout coordinates slots packets prim atoms waves fresh W changePrice H₁ zero mixed
  let v : Pos := ⟨t/128,ht⟩
  have pricesAt (x : M) := (R x).fourth_cell_restrict T reg stage enough
    (w:=w) (v:=v) thin (fit x) le (rows x) (rooms x)
  have template (x : M) := (R x).fourth_cell_template T reg stage enough
    (w:=w) (v:=v) thin (raw x) (fit x)
  have width : h₀^e = base.δ := (secondaryAmplitude_angular site.positive par).2.2.2
  let angular := (1/2:ℝ)*a^(1/8:ℝ)
  have angle := E₀.registered_fourth_paid_angle F par order N deg count degree mass joint rate
    value cap γ slow hr hγ B K mpos oneSlow radius cost coord nn radius_eq oneCoord inside
    entry early bumps within (admitted order) counts (fun x ↦ (pricesAt x).2)
    template bill cheap paid smooth arity layout
    (fun i k hk ↦ (R i.val).fourth_frozen T reg stage w (fit i.val) (frozen i.val k hk))
    coordinates slots packets
  have small : angular+a^(1/8:ℝ) ≤ (3/2:ℝ)*a^(1/8:ℝ) := by
    unfold angular
    exact le_of_eq (by ring)
  obtain ⟨left,right,total,grid,travel⟩ := E₀.registered_fourth_paid_grid_reserve F par order N (deg+1) count
    degree mass joint rate value cap γ slow hr hγ B K mpos oneSlow width inside entry
    bumps within (admitted order) counts (fun x ↦ (pricesAt x).1) (fun x ↦ (pricesAt x).2)
    template bill cheap paid smooth angular (a^(1/8:ℝ)) small
  have pay : left+a^(1/8:ℝ)+right ≤ (seed.meanError 2:ℝ)*base.amplitude^(1/8:ℝ) := by
    rw [err]
    exact total
  have solve := ReachedGaussianPartition.registered_secondary_fourth_mean_changed base phase wave U V Z F E₀
    stage N order p seed scalar par.secondary (x:=e) (h₀:=h₀) (Or.inl rfl)
    width step angular left right (a^(1/8:ℝ)) pay uLabel
  dsimp only at solve
  rw [(quarticFeedbackBase_values N (nativeGridFeedbackDepth n stage)).2.2,mov] at solve
  refine solve grid travel prior atoms waves fresh angle ?_ H₁ zero mixed
  intro o z hz k hk u v
  let ob := base.chart o
  have atlas : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (base.atlas.smoothChart o) (base.center o) base.scale
  let diff := fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob y) -
    (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (fresh i l) ob y)
  have sd : ContDiffOn ℝ ∞ diff ob.target := by
    apply ContDiffOn.sub
    · apply ContDiffOn.sum (s:=Finset.univ)
      intro i _
      apply ContDiffOn.sum (s:=Finset.univ)
      intro l _
      exact (atoms i l).diagonal_smooth (prim i l) ob atlas
    · apply ContDiffOn.sum (s:=Finset.univ)
      intro i _
      apply ContDiffOn.sum (s:=Finset.univ)
      intro l _
      exact (atoms i l).diagonal_smooth (fresh i l) ob atlas
  simpa only [diff,ob,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply] using
    registered_changed_component (site:=base) o N diff sd _ (changePrice o) z hz k hk u v

#print axioms registered_fourth_from_radial_cells_changed
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
