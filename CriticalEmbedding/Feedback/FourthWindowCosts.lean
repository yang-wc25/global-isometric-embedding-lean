import CriticalEmbedding.Feedback.FourthCellSampling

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

/-- Two nested smooth plateaus. The outer one localizes the new forcing.
The inner one extends the angular data without moving the active ball. -/
private structure FourthDemandWindow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K O : Set V) where
  mask : V → ℝ
  regular : ContDiff ℝ ∞ mask
  compact : HasCompactSupport mask
  support : tsupport mask ⊆ O
  window : Set V
  opened : IsOpen window
  contains : K ⊆ window
  inside : window ⊆ O
  one : EqOn mask (fun _ ↦ 1) window
  gate : V → ℝ
  smooth : ContDiff ℝ ∞ gate
  buffered : tsupport gate ⊆ window
  plateau : ∀ z ∈ K, gate =ᶠ[𝓝 z] (fun _ ↦ 1)

private theorem exists_fourth_demand_window {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K O : Set V} (compact : IsCompact K) (opened : IsOpen O)
    (inside : K ⊆ O) : Nonempty (FourthDemandWindow K O) := by
  obtain ⟨mask,W,regular,cc,supp,_,op,sub,one⟩ :=
    Smoothing.exists_buffer_cutoff compact opened inside
  let U := W ∩ O
  have openU : IsOpen U := op.inter opened
  have ku : K ⊆ U := subset_inter sub inside
  obtain ⟨gate,T,smooth,_,buffer,_,openT,kt,flat⟩ :=
    Smoothing.exists_buffer_cutoff compact openU ku
  exact ⟨⟨mask,regular,cc,supp,U,openU,ku,inter_subset_right,
    (fun _ h ↦ one h.1),gate,smooth,buffer,
    fun _ hz ↦ flat.eventuallyEq_of_mem (openT.mem_nhds (kt hz))⟩⟩

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers Installation.PolarGap

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

section Retarget
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  {σ : ℝ} {K O : Set (CriticalEmbedding.E n)}
  (N : NormalMeanChart S h F e σ) (W : FourthDemandWindow K O) (sub : O ⊆ N.domain)
  (f : CriticalEmbedding.E n → StrongDual ℝ S) (smooth : ContDiffOn ℝ ∞ f N.domain)

private def fourthDemandNormal : NormalMeanChart S h F e σ :=
  { N with
    support := tsupport W.mask
    compact := W.compact
    buffered := W.support.trans sub
    forcing := fun z ↦ W.mask z • f z
    forcingSmooth := W.regular.contDiffOn.smul smooth
    vanishes := by
      intro z _ off
      rw [image_eq_zero_of_notMem_tsupport off,zero_smul] }

local notation "changed" => fourthDemandNormal N W sub f smooth

private def fourthDemandField {b : Module.Basis (Fin n) ℝ X} {k : ℕ}
    {body : Set (NativeMarkSource 96 k)} {U : Set X} {r : ℝ}
    {mark : X → body → MeanAngularMark n} (inU : O ⊆ U)
    (A : MaterialHaarField N b k body U r mark) :
    MaterialHaarField changed b k body W.window r mark where
  anchor := A.anchor
  frequency := A.frequency
  angular := {
    guard := A.angular.guard
    isOpen_guard := A.angular.isOpen_guard
    anchor := A.angular.anchor
    inDomain := A.angular.inDomain
    right := A.angular.right
    left := A.angular.left
    hessian := A.angular.hessian
    face := A.angular.face
    smoothRight := A.angular.smoothRight
    smoothLeft := A.angular.smoothLeft
    smoothHessian := A.angular.smoothHessian
    physical := A.angular.physical }
  offset := A.offset
  offsetSmooth := A.offsetSmooth.mono (W.inside.trans inU)
  inside := fun z hz ↦ A.inside z (inU (W.inside hz))
  realizes := fun z hz ↦ A.realizes z (inU (W.inside hz))

private def fourthDemandPacket {Hh : Type*} {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)} {y : X}
    (P : MaterialHaarRoom laws bodies N y) (hit : y ∈ K) (inP : O ⊆ P.window) :
    MaterialHaarRoom laws bodies changed y where
  count := P.count
  positiveCount := P.positiveCount
  sheet := P.sheet
  arity := P.arity
  mark := P.mark
  graph := P.graph
  coordinates := P.coordinates
  window := W.window
  openWindow := W.opened
  atCenter := W.contains hit
  basis := P.basis
  samplingRadius := P.samplingRadius
  radius_pos := P.radius_pos
  original := fun j ↦ fourthDemandField N W sub f smooth inP (P.original j)
  inGraph := (W.inside.trans inP).trans P.inGraph
  inDomain := W.inside.trans sub
  mass := P.mass
  integrable := fun z hz ↦ P.integrable z (inP (W.inside hz))
  regular := fun j ↦ (P.regular j).mono (W.inside.trans inP)
end Retarget

section RetargetRooms
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {r : ℝ}

theorem fourth_unscale_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set X} {f : X → V} {gain : ℝ} (nz : gain ≠ 0)
    (scaled : ContDiffOn ℝ ∞ (gain • f) U) : ContDiffOn ℝ ∞ f U := by
  have constant : ContDiffOn ℝ ∞ (fun _ : X ↦ gain⁻¹) U := contDiffOn_const
  have back : ContDiffOn ℝ ∞ (gain⁻¹ • (gain • f)) U := constant.smul scaled
  rwa [smul_smul,inv_mul_cancel₀ nz,one_smul] at back

/-- A new smooth demand on exactly the old active ball. The open Haar
window is narrowed inside the original signed domain. The row, metric,
frame, Haar laws, Gaussian data and sampling radius are unchanged. -/
def OriginalSpatialSiteRoom.retarget {Hh : Type*} {i : L} {x : M}
    {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)}
    (A : OriginalSpatialSiteRoom (h:=h) site i tensor metric laws bodies r x)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target) :
    OriginalSpatialSiteRoom (h:=h) {site with demand := T} i tensor metric laws bodies r x := by
  let K := closure (Metric.ball A.center A.radius)
  have inner : K ⊆ A.ground.signedDomain := by
    intro z hz
    apply A.ground.gateInside
    exact subset_tsupport _ (ne_of_eq_of_ne (A.ground.plateau z hz).eq_of_nhds one_ne_zero)
  let W := Classical.choice (exists_fourth_demand_window A.ground.compactCenter
    A.ground.openSignedDomain inner)
  have sub := A.ground.domainInside.trans A.packet.inDomain
  let f := integerFeedbackStressRead tensor ∘ chartTensorField (site.chart i) T.val
  have smooth : ContDiffOn ℝ ∞ f A.normal.domain :=
    (integerFeedbackStressRead tensor).contDiff.comp_contDiffOn
      ((reg _ (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale)).mono
        A.normal.inside)
  let N := fourthDemandNormal A.normal W sub f smooth
  have here : A.center ∈ K := subset_closure (Metric.mem_ball_self A.positive)
  let P := fourthDemandPacket A.normal W sub f smooth A.packet here A.ground.domainInside
  have inside : Metric.ball A.center A.radius ⊆ P.window :=
    fun _ hz ↦ W.contains (subset_closure hz)
  have signs : ∀ z, ∀ hz : z ∈ P.window, (P.menu z hz).Signed :=
    fun z hz ↦ A.ground.signed z (W.inside hz)
  have agree : EqOn N.forcing f P.window := by
    intro z hz
    change W.mask z • f z = f z
    rw [show W.mask z = 1 from W.one hz,one_smul]
  exact ⟨A.center,N,A.material,A.inside,A.tensor_eq,A.metric_eq,P,A.sample_eq,
    agree,A.radius,A.positive,inside,(fun z hz ↦ signs z (inside hz)),A.source,A.haar,A.compact,
    ⟨W.gate,W.smooth,W.buffered,W.window,W.opened,W.buffered,subset_rfl,signs,
      W.plateau,A.ground.cut,A.ground.smoothCut,A.ground.compactCut,
      A.ground.cutSupport,A.ground.unitCut,A.ground.compactCenter⟩⟩

variable {owner : M → L} {H : L → Type*}
  {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

def ReachedGaussianPartition.retarget (T : SymmetricTensorSection (I:=IM) (M:=M))
    (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target) :
    ReachedGaussianPartition (fun x ↦ (R x).retarget T reg) :=
  ⟨E₀.labels,E₀.width,E₀.gap,E₀.positiveGap,E₀.buffer,E₀.gap_le,E₀.covers,E₀.part,
    E₀.subordinate,E₀.sum,E₀.charts,E₀.prices,E₀.amplitudeBase,E₀.squares⟩

variable [DecidableEq L] (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)

/-- The paid fourth tensor supplies the new rooms and the original
partition at the same physical width, with the same overlap bound. -/
theorem ReachedGaussianPartition.fourth_sampling_partition {gain w : ℝ} (nz : gain ≠ 0)
    (bumps : E₀.PhysicalBumps R w)
    (smooth : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain • chartTensorField ob
        (mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z).val) ob.target) :
    ∃ (R₄ : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x))
        (fourthSamplingSite site phase wave U V Z) (owner x) tensor metric
        (law (owner x)) (body (owner x)) r x)
      (E₄ : ReachedGaussianPartition R₄),
      E₄.labels = E₀.labels ∧ E₄.width = E₀.width ∧ E₄.PhysicalBumps R₄ w ∧
      ∀ x, (R₄ x).center = (R x).center ∧ (R₄ x).radius = (R x).radius ∧
        (R₄ x).normal.row = (R x).normal.row ∧ (R₄ x).normal.frame = (R x).normal.frame ∧
        (R₄ x).packet.count = (R x).packet.count := by
  let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
  have reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target :=
    fun ob ho ↦ fourth_unscale_smooth nz (smooth ob ho)
  exact ⟨(fun x ↦ (R x).retarget T reg),E₀.retarget R T reg,rfl,rfl,bumps,
    fun _ ↦ ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

#print axioms OriginalSpatialSiteRoom.retarget
#print axioms ReachedGaussianPartition.retarget
#print axioms ReachedGaussianPartition.fourth_sampling_partition
end RetargetRooms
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

section FourthRoomBounds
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

/-- The new signed window still lies in the old joint coefficient domain. -/
theorem OriginalSpatialSiteRoom.retarget_window :
    (A.retarget T reg).packet.window ⊆ A.packet.window := by
  let K := closure (Metric.ball A.center A.radius)
  have inner : K ⊆ A.ground.signedDomain := by
    intro z hz
    apply A.ground.gateInside
    exact subset_tsupport _ (ne_of_eq_of_ne (A.ground.plateau z hz).eq_of_nhds one_ne_zero)
  let W := Classical.choice (exists_fourth_demand_window A.ground.compactCenter
    A.ground.openSignedDomain inner)
  exact W.inside.trans A.ground.domainInside

/-- No purchase of new matrix inverses, frames, sheet polynomials or
angular laws is necessary. Only the domain of the old estimates shrinks. -/
theorem OriginalSpatialSiteRoom.retarget_payments (J : ℕ) (v : Pos)
    (t B K rate value mass joint : ℝ)
    (rows : PurchasedNormalRowBounds A.normal metric J A.packet.window t B K)
    (paid : A.ground.cut = physicalGroundCutoff n ∧
      A.packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar A.packet.commonBody A.packet.commonHaar).real univ ≤ mass ∧
        ∀ a, (A.packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ A.packet.window, A.packet.JointCoefficientPrice J v Z joint) :
    let R := A.retarget T reg
    PurchasedNormalRowBounds R.normal metric J R.packet.window t B K ∧
    R.ground.cut = physicalGroundCutoff n ∧
      R.packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ ≤ mass ∧
        ∀ a, (R.packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ R.packet.window, R.packet.JointCoefficientPrice J v Z joint := by
  intro R
  have sub : R.packet.window ⊆ A.packet.window := A.retarget_window T reg
  exact ⟨⟨fun z hz ↦ rows.1 z (sub hz),fun w hw Z hZ ↦ rows.2 w hw Z (hZ.trans sub)⟩,
    paid.1,(fun z hz ↦ paid.2.1 z (sub hz)),paid.2.2.1,fun Z hZ ↦ paid.2.2.2 Z (hZ.trans sub)⟩

#print axioms OriginalSpatialSiteRoom.retarget_payments
end FourthRoomBounds

section FourthGridBounds
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

/-- The new frequency may have its own amplitude and loss exponent.
Only the size of its longest physical flight enters the room test. -/
theorem ReachedGaussianPartition.registered_band_from_flight (order : ℕ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x h₀ w : ℝ}
    (hh : 0 < h₀) (small : h₀ ≤ 1) (one : w ≤ 1)
    (kept : E₀.width = (fun z ↦ (R z).radius/2))
    (collars : ∀ i : ↥E₀.labels, Metric.closedBall (R i.val).center (2*(R i.val).radius)
      ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val))
    (roomFloor : ∀ i : ↥E₀.labels, 8*w ≤ (R i.val).radius)
    (flight : h₀^(x/2-par.β) ≤ w) :
    Real.sqrt (h₀^x) ≤ w ∧ ∀ i a, E₀.admitsBand R order par x h₀ i a := by
  have ds : Real.sqrt (h₀^x) ≤ h₀^(x/2-par.β) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    apply Real.rpow_le_rpow_of_exponent_ge hh small
    linarith only [par.beta_pos]
  refine ⟨ds.trans flight,?_⟩
  intro i a
  obtain ⟨tube,cut,_⟩ := E₀.band_geometry_on_original_balls R order kept collars i a
  have fit : h₀^(x/2-par.β) ≤ ((E₀.gaussian R order i).plan a).tube.cap := by
    rw [tube]
    linarith only [flight,roomFloor i]
  refine ⟨ds.trans (flight.trans one),ds.trans fit,fit,?_⟩
  rw [congrFun kept i.val]
  have offset := mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg hh.le (x/2-par.β))
  linarith only [offset,flight,roomFloor i]

/-- The physical and angular comparisons use the absolute prices of
the two remainders, at the actual amplitude of the second sampler.
The movement estimate uses the same triangular mean and the exit width. -/
theorem ReachedGaussianPartition.registered_fourth_grid_estimates
    (order p N J Ngrid : ℕ) (enough : N+p+5 ≤ J)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β) (hh : 0 < h₀)
    (width : h₀^x = site.δ) (step : Pos) (angular : ℝ)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) :
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstMeanPrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    let G := E₀.gaussian R order
    let H₀ := E₀.sharedTargets R order scalar
    let d := Real.sqrt (h₀^x)
    let prices := fun j ↦ (fee j).2
    let gridFee := physicalFrozenGridPairFee site.atlas ⟨site.window,site.closed,site.inside⟩
      p N Ngrid count par mass joint rate value positive prices
    let contFee := physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count par mass joint rate value positive prices
    let left := ((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*gridFee+angular
    let right := contFee*(d/(w:ℝ))^(p+1)
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    (∀ i : ↥E₀.labels, ∀ a, E₀.admitsBand R order par x h₀ i a) → d ≤ w → (step:ℝ) ≤ d →
    (∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain), (1/2:ℝ) ≤
      ∑ j : Fin (p+1), d^j.val * (H₀ j.val).intensities R E₀ j.val scalar i z
        ((G i).labels z a).1 ((G i).labels z a).2) →
    E₀.SitewisePrimaryReturn R order p N scalar par band h₀ d step angular left right ∧
    ∀ a z, z ∈ site.obs a →
      meanObservationPrice ((E₀.triangleMean R order p scalar d).field ∘
        ((site.chart a).symm : CriticalEmbedding.E n → M)) z N site.δ ≤ C / (w:ℝ) := by
  intro w C G H₀ d prices gridFee contFee left right rooms targets admitted within mesh positiveSum
  have ij : p ≤ J := by omega
  have pay (a : ℝ) : a/h₀^(9/8:ℝ)*h₀^(9/8:ℝ) = a :=
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hh _).ne'
  refine ⟨?_,E₀.registered_first_mean_bound R order p N J enough scalar t hw bumps count counts
    rate value mass joint positive mpos B K fee rows rooms targets
    (by rw [←width]; exact within) d (Real.sqrt_nonneg _) within⟩
  intro G' prim atoms angle o ob physical sampled leading z hz k hk u v
  have est := E₀.charged_grid_component_jets_of_site_atoms R order p N J Ngrid enough scalar
    count (fun i ↦ counts i.val) (fun i ↦ (rooms i.val).1) par band hh rate value positive
    (fun i ↦ (rooms i.val).2.1) w bumps.choose_spec.1 bumps site.smallScale mass joint mpos
    prices step (left/h₀^(9/8:ℝ)) (right/h₀^(9/8:ℝ)) angular (pay left).symm.le (pay right).symm.le
    (fun i ↦ (rooms i.val).2.2.1.1) (fun i ↦ (rooms i.val).2.2.1.2)
    (fun i ↦ (rooms i.val).2.2.2) (fun i j hj ↦ (targets j (hj.trans ij) i).2)
    admitted within mesh positiveSum atoms angle o z hz (inside o hz) k hk u v
  rw [pay left,pay right] at est
  exact est

#print axioms ReachedGaussianPartition.registered_band_from_flight
#print axioms ReachedGaussianPartition.registered_fourth_grid_estimates
end FourthGridBounds
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

namespace CriticalEmbedding.Convergence
open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff

/-- The exit width changes only the observer. The material amplitude is
still the one at which the first two corrections were bought. -/
def MixedPhysicalSite.fourthExit {n : ℕ} {κ «ι» M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (site : MixedPhysicalSite κ «ι» n M)
    (stage : ℕ) : MixedPhysicalSite κ «ι» n M :=
  { site with
    exponent := blockExponent stage + 2*fourthExitSlope stage
    exponent_nonneg := by linarith only [blockExponent_pos stage,(fourthExitSlope_spec stage).1]
    exponent_small := by linarith only [blockExponent_le stage,(fourthExitSlope_spec stage).2] }

theorem MixedPhysicalSite.fourthExit_width {n stage : ℕ} {κ «ι» M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (site : MixedPhysicalSite κ «ι» n M)
    (par : PhysicalFeedbackParameters n stage)
    (width : site.exponent = blockExponent stage + 2*par.β) :
    secondaryAmplitude site.amplitude ^ blockExponent stage = (site.fourthExit stage).δ ∧
    (site.fourthExit stage).δ ≤ site.δ := by
  refine ⟨(secondaryAmplitude_angular site.positive par).2.2.2,?_⟩
  change site.amplitude ^ (blockExponent stage + 2*fourthExitSlope stage) ≤ site.amplitude^site.exponent
  rw [width]
  exact fourthExitSlope_width par site.positive site.small

#print axioms MixedPhysicalSite.fourthExit_width

open scoped BigOperators

/-- Transport the very same filtered list to the last observation.
At derivative order zero the error sum is unchanged. At positive orders
scale the entire inequality, so no sign assumption on individual fees
or on their sum is needed. -/
theorem quarticModeBill.radial_exit {n stage m g N : ℕ} {κ idx M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    {site : MixedPhysicalSite κ idx n M} {i : Fin 4}
    {data : QuarticComponentData n idx N} {keep : Fin N → Prop} [DecidablePred keep]
    (paid : quarticModeBill site i g data keep)
    (fit : (site.fourthExit stage).δ ≤ site.δ) (grade : m ≤ g) :
    quarticModeBill (site.fourthExit stage) i m
      (data.exitPrices site.δ (site.fourthExit stage).δ) keep := by
  let w := (site.fourthExit stage).δ
  have hw : 0 < w := Real.rpow_pos_of_pos site.positive _
  have hd : 0 < site.δ := hw.trans_le fit
  have move : site.δ ^ (-3*(i.val:ℝ)/2) ≤ w ^ (-3*(i.val:ℝ)/2) := by
    rw [neg_mul,neg_div,Real.rpow_neg hw.le,Real.rpow_neg hd.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fit (by positivity))
  intro b z hz
  obtain ⟨value,errors⟩ := paid b z hz
  refine ⟨value.trans (mul_le_mul_of_nonneg_left move (Real.rpow_nonneg site.positive.le _)),?_⟩
  intro k hk
  have ratio : 0 ≤ w / site.δ := div_nonneg hw.le hd.le
  have small : (w / site.δ)^k ≤ 1 :=
    pow_le_one₀ ratio ((div_le_one hd).mpr fit)
  change (Real.sqrt site.amplitude)^(i.val+1) *
    (∑ a with keep a, (w/site.δ)^k * data.packetError b z k a) ≤ site.amplitude^(2+1/8:ℝ)
  rw [← Finset.mul_sum,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (errors k (hk.trans grade)) (pow_nonneg ratio k)).trans
    (mul_le_of_le_one_left (Real.rpow_nonneg site.positive.le _) small)

#print axioms quarticModeBill.radial_exit

end CriticalEmbedding.Convergence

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

theorem fourth_shorten_weight {«D» V : Type*}
    [NormedAddCommGroup «D»] [NormedSpace ℝ «D»] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : «D» → V} {U : Set «D»} {J : ℕ} {w v : Pos} {B : ℝ} (wv : (w:ℝ) ≤ v)
    (price : WeightedJetBound J v U f B) : WeightedJetBound J w U f B := by
  refine ⟨price.1,?_⟩
  intro k hk z hz
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.property.le wv k)
    (norm_nonneg _)).trans (price.2 k hk z hz)

/-- The second flight, including its cutoff, fits in one old coarse
square root cell. This comparison costs no power depending on the jet order. -/
theorem registered_fourth_flight {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {a : ℝ} (pos : 0 < a) (small : a ≤ 1) :
    secondaryAmplitude a ^ (blockExponent stage/2-par.secondary.β) ≤
      Real.sqrt (a^blockExponent stage) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul pos.le]
  unfold secondaryAmplitude
  rw [←Real.rpow_mul pos.le]
  apply Real.rpow_le_rpow_of_exponent_ge pos small
  change _ ≤ 4097/4096 * (blockExponent stage/2-4096/4097*par.β)
  linarith only [par.fine_width]

section FourthShortRooms
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {r : ℝ}
variable {Hh : Type*} {i : L} {x : M}
    {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)}
    (A : OriginalSpatialSiteRoom (h:=h) site i tensor metric laws bodies r x)

/-- Reduce just the active ball. The packet window and its angular
labels remain fixed, so its numerical quotes need no extension. -/
def OriginalSpatialSiteRoom.shortFlight (w : Pos) (fit : 32*(w:ℝ) ≤ A.radius) :
    OriginalSpatialSiteRoom (h:=h) site i tensor metric laws bodies r x := by
  have sub : Metric.ball A.center (32*(w:ℝ)) ⊆ Metric.ball A.center A.radius := Metric.ball_subset_ball fit
  have cl := closure_mono sub
  exact ⟨A.center,A.normal,A.material,A.inside,A.tensor_eq,A.metric_eq,A.packet,A.sample_eq,
    A.forcing,32*(w:ℝ),mul_pos (by norm_num) w.property,sub.trans A.subset,
    (fun z hz ↦ A.signed z (sub hz)),cl.trans A.source,A.haar,A.compact,
    ⟨A.ground.gate,A.ground.smoothGate,A.ground.gateSupport,A.ground.signedDomain,
      A.ground.openSignedDomain,A.ground.gateInside,A.ground.domainInside,A.ground.signed,
      (fun z hz ↦ A.ground.plateau z (cl hz)),A.ground.cut,A.ground.smoothCut,A.ground.compactCut,
      A.ground.cutSupport,A.ground.unitCut,A.ground.compactCenter.of_isClosed_subset isClosed_closure cl⟩⟩

theorem OriginalSpatialSiteRoom.short_payments (J : ℕ) (v w : Pos)
    (fit : 32*(w:ℝ) ≤ A.radius) (wv : (w:ℝ) ≤ v)
    (t B K rate value mass joint : ℝ) (le : 128*(w:ℝ) ≤ t)
    (rows : PurchasedNormalRowBounds A.normal metric J A.packet.window t B K)
    (paid : A.ground.cut = physicalGroundCutoff n ∧
      A.packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar A.packet.commonBody A.packet.commonHaar).real univ ≤ mass ∧
        ∀ a, (A.packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ A.packet.window, A.packet.JointCoefficientPrice J v Z joint) :
    let R := A.shortFlight w fit
    PurchasedNormalRowBounds R.normal metric J R.packet.window (128*(w:ℝ)) B K ∧
    R.ground.cut = physicalGroundCutoff n ∧
      R.packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ ≤ mass ∧
        ∀ a, (R.packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ R.packet.window, R.packet.JointCoefficientPrice J w Z joint := by
  intro R
  refine ⟨⟨rows.1,fun u hu ↦ rows.2 u (hu.trans (mul_le_mul_of_nonneg_left le (by norm_num)))⟩,
    paid.1,paid.2.1,paid.2.2.1,?_⟩
  intro Z hZ
  unfold MaterialHaarRoom.JointCoefficientPrice
  intro Θ body j count field agrees l
  exact fourth_shorten_weight wv (paid.2.2.2 Z hZ j count field agrees l)

#print axioms OriginalSpatialSiteRoom.short_payments
end FourthShortRooms

section FourthCell
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {r : ℝ}
variable {Hh : Type*} {i : L} {x : M}
    {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)}
    (A : OriginalSpatialSiteRoom (h:=h) site i tensor metric laws bodies r x)

def OriginalSpatialSiteRoom.fourthExitRoom (stage : ℕ) :
    OriginalSpatialSiteRoom (h:=h) (site.fourthExit stage) i tensor metric laws bodies r x :=
  ⟨A.center,A.normal,A.material,A.inside,A.tensor_eq,A.metric_eq,A.packet,A.sample_eq,A.forcing,
    A.radius,A.positive,A.subset,A.signed,A.source,A.haar,A.compact,A.ground⟩

def OriginalSpatialSiteRoom.fourthCell (stage : ℕ)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)
    (w : Pos) (fit : 32*(w:ℝ) ≤ A.radius) :
    OriginalSpatialSiteRoom (h:=h) {(site.fourthExit stage) with demand := T} i tensor metric laws bodies r x :=
  ((A.fourthExitRoom stage).retarget T reg).shortFlight w fit

theorem OriginalSpatialSiteRoom.fourthCell_payments (stage : ℕ)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)
    (J : ℕ) (v w : Pos)
    (fit : 32*(w:ℝ) ≤ A.radius) (wv : (w:ℝ) ≤ v)
    (t B K rate value mass joint : ℝ) (le : 128*(w:ℝ) ≤ t)
    (rows : PurchasedNormalRowBounds A.normal metric J A.packet.window t B K)
    (paid : A.ground.cut = physicalGroundCutoff n ∧
      A.packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar A.packet.commonBody A.packet.commonHaar).real univ ≤ mass ∧
        ∀ a, (A.packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ A.packet.window, A.packet.JointCoefficientPrice J v Z joint) :
    let R := A.fourthCell stage T reg w fit
    PurchasedNormalRowBounds R.normal metric J R.packet.window (128*(w:ℝ)) B K ∧
    R.ground.cut = physicalGroundCutoff n ∧
      R.packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ ≤ mass ∧
        ∀ a, (R.packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ R.packet.window, R.packet.JointCoefficientPrice J w Z joint := by
  have keep := (A.fourthExitRoom stage).retarget_payments T reg J v t B K rate value mass joint rows paid
  exact ((A.fourthExitRoom stage).retarget T reg).short_payments J v w fit wv t B K rate value mass joint
    le keep.1 keep.2

#print axioms OriginalSpatialSiteRoom.fourthCell_payments
end FourthCell

section FourthPartition
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)

/-- Rebuild the partition at the coarse square root scale. No new
angular labels are inserted in any individual material room. -/
theorem exists_fourth_flight_partition {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)
    (collars : ∀ z, Metric.closedBall (R z).center (2*(R z).radius)
      ⊆ CenteredGaussianMenu.sourceInterior site (owner z)) :
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ fit : ∀ z, 32*(w:ℝ) ≤ (R z).radius,
    let R₀ := fun z ↦ (R z).fourthCell stage T reg w (fit z)
    ∃ E₀ : ReachedGaussianPartition R₀, E₀.width = (fun z ↦ (R₀ z).radius/2) ∧
      E₀.PhysicalBumps R₀ w ∧
      Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage) ≤ w ∧
      ∀ order i a, E₀.admitsBand R₀ order par.secondary (blockExponent stage)
        (secondaryAmplitude site.amplitude) i a := by
  intro w fit R₀
  have one : (w:ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)
  obtain ⟨E₀,kept,bumps⟩ := exists_reached_gaussian_partition_on_flight R₀ w w.property one (fun _ ↦ rfl)
  have smaller (z : M) : Metric.closedBall (R₀ z).center (2*(R₀ z).radius) ⊆
      CenteredGaussianMenu.sourceInterior site (owner z) :=
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (fit z) (by norm_num : (0:ℝ) ≤ 2))).trans
      (collars z)
  have room (z : M) : 8*(w:ℝ) ≤ (R₀ z).radius := by
    change 8*(w:ℝ) ≤ 32*(w:ℝ)
    linarith only [w.property]
  have bands (order : ℕ) := E₀.registered_band_from_flight R₀ order par.secondary
    (site.secondary stage).positive (site.secondary stage).small one kept
    (fun i ↦ smaller i.val) (fun i ↦ room i.val)
    (registered_fourth_flight par site.positive site.small)
  exact ⟨E₀,kept,bumps,(bands 0).1,fun order ↦ (bands order).2⟩

#print axioms exists_fourth_flight_partition
end FourthPartition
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

open Metric
open scoped InnerProductSpace

private theorem fourth_primitive_margin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {price gain bound weight : ℝ} (hg : 0 < gain) (hb : 0 ≤ bound)
    (hw : 0 < weight) (response : V →L[ℝ] ℝ)
    (reserve : (1+‖response‖)/weight ≤ price)
    (H : V) (fee : ‖H‖ ≤ gain*bound) :
    gain ≤ weight*(gain*(price*(1+bound))) + response H := by
  have paid := (div_le_iff₀ hw).mp reserve
  have leading : gain*(1+‖response‖)*(1+bound) ≤ weight*(gain*(price*(1+bound))) := by
    calc
      _ ≤ gain*(price*weight)*(1+bound) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left paid hg.le) (by positivity)
      _ = _ := by ring
  have tail : |response H| ≤ ‖response‖*(gain*bound) := by
    rw [←Real.norm_eq_abs]
    exact (response.le_opNorm H).trans (mul_le_mul_of_nonneg_left fee (norm_nonneg _))
  linarith only [leading,tail,neg_abs_le (response H),
    mul_nonneg hg.le hb,mul_nonneg hg.le (norm_nonneg response)]

section FourthReader
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n m : ℕ}
local notation "Cell" => MaterialSelectorHost V n m
local notation "D₀" => CriticalEmbedding.E n

private def fourthColumn (a : Fin m) (p : Cell) (j : Fin m) : D₀ := (p a).2.1 ((p a).1 j)

private theorem fourthColumn_smooth (a j : Fin m) :
    ContDiff ℝ ∞ (fun p : Cell ↦ fourthColumn a p j) := by
  have read : ContDiff ℝ ∞ (fun p : Cell ↦ (p a).2.1) := by fun_prop
  have col : ContDiff ℝ ∞ (fun p : Cell ↦ (p a).1 j) := by fun_prop
  exact read.clm_apply col

private theorem fourthColumn_window (a : Fin m) (cap γ : ℝ) (hγ : 0 < γ) :
    let K : Set Cell := {p | ‖p‖ ≤ cap ∧ ∀ u : D₀, ‖u‖ = 1 →
      ∃ j, γ ≤ inner ℝ (fourthColumn a p j) u}
    let U : Set Cell := {p | ∀ u : D₀, u ≠ 0 → ∃ j, 0 < inner ℝ (fourthColumn a p j) u}
    IsCompact K ∧ IsOpen U ∧ K ⊆ U := by
  intro K U
  letI : Nonempty (Fin m) := ⟨a⟩
  let margins : Set Cell := ⋂ u : {w : D₀ // ‖w‖=1}, ⋃ j : Fin m,
    {p | γ ≤ inner ℝ (fourthColumn a p j) u.val}
  have closed : IsClosed margins := isClosed_iInter fun u ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_le continuous_const ((fourthColumn_smooth (n:=n) (V:=V) a j).continuous.inner continuous_const)
  refine ⟨?_,?_,?_⟩
  · have same : K = closedBall (0 : Cell) cap ∩ margins := by
      ext p
      simp only [K,margins,mem_setOf_eq,mem_inter_iff,mem_closedBall,dist_zero_right,
        mem_iInter,mem_iUnion,Subtype.forall]
    rw [same]
    exact (isCompact_closedBall _ _).inter_right closed
  · apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨W,op,here,_,_,_,_,_,signed⟩ := exists_nativeMean_signed_window univ isOpen_univ
      (fourthColumn (n:=n) (V:=V) a) (fun j ↦ (fourthColumn_smooth a j).contDiffOn)
      p (mem_univ p) hp
    exact Filter.mem_of_superset (op.mem_nhds here) (fun z hz ↦ signed z hz)
  · intro p hp u hu
    have pos := norm_pos_iff.mpr hu
    have unit : ‖‖u‖⁻¹ • u‖ = 1 := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),pos.ne']
    obtain ⟨j,hj⟩ := hp.2 _ unit
    refine ⟨j,?_⟩
    rw [real_inner_smul_right] at hj
    exact pos_of_mul_pos_right (hγ.trans_le hj) (inv_pos.mpr pos).le

private theorem fourthColumn_reserve (a : Fin m) (cap γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, ∀ price ≥ C, ∀ p : Cell, ‖p‖ ≤ cap →
      (∀ u : D₀, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (fourthColumn a p j) u) →
      (p a).2.2.2 = 1 → ∀ gain bound : ℝ, 0 < gain → 0 ≤ bound →
      ∀ H : V, ‖H‖ ≤ gain*bound →
        gain ≤ materialSheetReader a p (gain*(price*(1+bound)),H) := by
  letI : Nonempty (Fin m) := ⟨a⟩
  let col := fourthColumn (V:=V) (n:=n) a
  let K : Set Cell := {p | ‖p‖ ≤ cap ∧ ∀ u : D₀, ‖u‖ = 1 →
    ∃ j, γ ≤ inner ℝ (col p j) u}
  let U : Set Cell := {p | ∀ u : D₀, u ≠ 0 → ∃ j, 0 < inner ℝ (col p j) u}
  obtain ⟨cK,op,sub⟩ : IsCompact K ∧ IsOpen U ∧ K ⊆ U :=
    fourthColumn_window (V:=V) (n:=n) a cap γ hγ
  have signed : ∀ p ∈ U, ∀ u : D₀, u ≠ 0 → ∃ j, 0 < inner ℝ (col p j) u := fun _ hp ↦ hp
  have smooth (j : Fin m) : ContDiffOn ℝ ∞ (fun p ↦ col p j) U := (fourthColumn_smooth a j).contDiffOn
  let off := nativeMeanOffset col (fun _ ↦ 1) a
  let resp := nativeMeanResponse col (fun p ↦ (p a).2.2.1) (fun p ↦ (p a).2.1) a
  have weight (p : Cell) : 0 < off p := mul_pos (by norm_num : (0:ℝ) < 1^2) (Real.exp_pos _)
  have co : ContinuousOn off K :=
    (nativeMeanOffset_smoothOn _ op col (fun _ ↦ 1) smooth contDiffOn_const signed a).continuousOn.mono sub
  have cr : ContinuousOn resp K :=
    (nativeMeanResponse_smoothOn _ op col (fun p ↦ (p a).2.2.1) (fun p ↦ (p a).2.1)
      smooth (by fun_prop) (by fun_prop) signed a).continuousOn.mono sub
  have priceBound : ContinuousOn (fun p ↦ (1+‖resp p‖)/off p) K :=
    (continuousOn_const.add cr.norm).div co (fun p _ ↦ (weight p).ne')
  obtain ⟨C,paid⟩ := cK.exists_bound_of_continuousOn priceBound
  refine ⟨C,?_⟩
  intro price hc p bounded «hull» plateau gain bound hg hb H cost
  have above : (1+‖resp p‖)/off p ≤ price := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (paid p ⟨bounded,«hull»⟩).trans hc)
  refine (fourth_primitive_margin hg hb (weight p) (resp p) above H cost).trans_eq ?_
  let base := gain*(price*(1+bound))
  change off p*base + resp p H =
    ((p a).2.2.2^2 * Real.exp (inner ℝ (col p a) (matrixExponentialMomentInverse (col p) 0)))*base +
      resp p H
  rw [plateau]
  <;> rfl

/-- This reserve depends on the original hull and template size
bounds. The scalar used after solving may grow in direct proportion
to the fourth normalization, while the floor grows at the same rate. -/
theorem exists_registered_fourth_reserve (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (n count : ℕ) (cap γ : ℝ) (hγ : 0 < γ) :
    ∃ price : ℝ, 0 < price ∧ ∀ m ≤ count, ∀ (a : Fin m) (p : MaterialSelectorHost V n m),
      ‖p‖ ≤ cap →
      (∀ u : CriticalEmbedding.E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ ((p a).2.1 ((p a).1 j)) u) →
      (p a).2.2.2 = 1 → ∀ gain bound : ℝ, 0 < gain → 0 ≤ bound →
      ∀ H : V, ‖H‖ ≤ gain*bound →
        gain ≤ materialSheetReader a p (gain*(price*(1+bound)),H) := by
  let I := Σ j : Fin (count+1), Fin j.val
  choose C paid using fun z : I ↦ fourthColumn_reserve (n:=n) (V:=V) z.2 cap γ hγ
  obtain ⟨B,upper⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 B,one_pos.trans_le (le_max_left _ _),?_⟩
  intro m hm a
  let z : I := ⟨⟨m,Nat.lt_succ_of_le hm⟩,a⟩
  exact paid z _ ((upper ⟨z,rfl⟩).trans (le_max_right _ _))

#print axioms exists_registered_fourth_reserve
end FourthReader

private theorem fourth_source_budget {n J K : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {gain fee : ℝ}
    {f : CriticalEmbedding.E n → V} {U Z : Set (CriticalEmbedding.E n)}
    {w : {t : ℝ // 0 < t}} (positive : 0 < gain) (nonneg : 0 ≤ fee)
    (enough : J ≤ K) (smooth : ContDiffOn ℝ ∞ (gain⁻¹ • f) U)
    (paid : ∀ z ∈ Z, ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧
      ForcingJet K w O {z} (gain⁻¹ • f) fee) :
    ForcingJet J w U Z f (gain*fee) := by
  have full : ContDiffOn ℝ ∞ f U := by
    have reg : ContDiffOn ℝ ∞ (gain • (gain⁻¹ • f)) U := smooth.const_smul gain
    rwa [smul_smul,mul_inv_cancel₀ positive.ne',one_smul] at reg
  refine ⟨full,full.of_le (by simp),mul_nonneg positive.le nonneg,?_⟩
  intro k hk z hz
  obtain ⟨O,op,here,_,source⟩ := paid z hz
  have jet := ForcingJet.scale op (singleton_subset_iff.mpr here) gain source
  change ForcingJet K w O {z} (gain • (gain⁻¹ • f)) (|gain| * fee) at jet
  rw [smul_smul,mul_inv_cancel₀ positive.ne',one_smul,abs_of_pos positive] at jet
  exact jet.budget.2.2 k (hk.trans enough) z (mem_singleton z)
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
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

/-- The fourth input needs only the local normalized jets already
returned by the first two stages. The actual global demand is
unscaled before applying the common material stress reader. -/
theorem ReachedGaussianPartition.registered_fourth_initial (order J K : ℕ)
    (C gain fee : ℝ) (positive : 0 < gain) (nonneg : 0 ≤ fee) (enough : J ≤ K)
    (w : Pos) (observed : ∀ i : ↥E₀.labels, (E₀.equation R i).domain ⊆ site.obs (owner i.val))
    (paid : ∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet K w O {z} (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) fee)
    (smooth : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob site.demand.val) ob.target) :
    ∀ i : ↥E₀.labels, WeightedJetBound J w (E₀.equation R i).domain
      ((E₀.sharedTargets R order C 0).chartRead i) (gain*(‖integerFeedbackStressRead tensor‖*fee)) := by
  rw [mul_left_comm gain]
  exact E₀.initial_from_physical_demand R order J C w (gain*fee) observed
    (fun o ↦ fourth_source_budget positive nonneg enough
      (smooth _ (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale))
      (paid o))

/-- Uniform leading intensity at all labels, including repeated labels.
The same normalization factor multiplies the target and the scalar. -/
theorem ReachedGaussianPartition.registered_fourth_initial_floor (order J count : ℕ)
    (w : Pos) (cap γ gain bound : ℝ) (hγ : 0 < γ) (hg : 0 < gain) (hb : 0 ≤ bound)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (size : ∀ i, m₀ i ≤ count) :
    let price := (exists_registered_fourth_reserve (StrongDual ℝ S) n count cap γ hγ).choose
    let C := gain*(price*(1+bound))
    let G := E₀.gaussian R order
    let H₀ := E₀.sharedTargets R order C 0
    let O := fun i : ↥E₀.labels ↦ (E₀.equation R i).domain
    (∀ i z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ cap) →
    (∀ i z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖ = 1 →
      let p := (R i.val).packet.templateRaw (slots i) z a
      ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u) →
    (∀ i, WeightedJetBound J w (O i) (H₀.chartRead i) (gain*bound)) →
    ∀ i a (z : (E₀.equation R i).domain), gain ≤ H₀.intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro price C G H₀ O full «hull» initial i a z
  obtain ⟨j,rfl⟩ := (slots i).surjective a
  rw [←(H₀.densityRead_spec R E₀ order 0 C i (slots i j)).2 z,
    H₀.densityRead_template R E₀ order 0 C i (slots i) j z.property]
  have fee : ‖H₀.chartRead i z.val‖ ≤ gain*bound := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (initial i).2 0 (Nat.zero_le _) z.val z.property
  exact (exists_registered_fourth_reserve (StrongDual ℝ S) n count cap γ hγ).choose_spec.2
    (m₀ i) (size i) j _ (full i z.val z.property) («hull» i z.val z.property j)
    rfl gain bound hg hb _ fee

#print axioms ReachedGaussianPartition.registered_fourth_initial
#print axioms ReachedGaussianPartition.registered_fourth_initial_floor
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

private theorem fourth_price_max {gain cost price bill : ℝ} (hg : 1 ≤ gain)
    (paid : |price| ≤ gain*bill) :
    max ‖gain*cost‖ price ≤ gain*max ‖cost‖ bill := by
  have nn := zero_le_one.trans hg
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg nn,Real.norm_eq_abs,mul_max_of_nonneg _ _ nn]
  exact max_le_max le_rfl ((le_abs_self _).trans paid)

private theorem fourth_price_factor (mass sheet slot C : ℝ)
    {gain price bound : ℝ} (hg : 1 ≤ gain) (paid : |price| ≤ gain*bound) :
    |slot*(1+mass*(sheet*max ‖gain*C‖ price))| ≤
      gain*(|slot| * (1+|mass| * (|sheet| * max ‖C‖ bound))) := by
  have coeff : 0 ≤ max ‖gain*C‖ price := (norm_nonneg _).trans (le_max_left _ _)
  have cap := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (fourth_price_max (cost:=C) hg paid) (abs_nonneg sheet))
    (abs_nonneg mass)
  have total : |1+mass*(sheet*max ‖gain*C‖ price)| ≤
      gain*(1+|mass| * (|sheet| * max ‖C‖ bound)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_mul,abs_of_nonneg coeff]
    linarith only [cap,hg]
  rw [abs_mul,mul_left_comm gain]
  exact mul_le_mul_of_nonneg_left total (abs_nonneg slot)

private theorem fourth_price_succ (initial mass reader : ℝ) (sheet : ℕ → ℝ)
    (slot : ℕ → ℕ → ℝ) (C : ℝ) (depth j : ℕ) :
    let price := materialFeedbackPrice initial mass reader sheet slot C depth
    price (j+1) = reader * ∑ b : Fin (j+1),
      let l := (j+1)-(b.val+1)
      slot (depth-(j+1)) (b.val+1)*(1+mass*(sheet (depth-l)*max ‖C‖ (price l))) := by
  intro price
  rw [show price (j+1) = materialFeedbackPrice initial mass reader sheet slot C depth (j+1) from rfl,
    materialFeedbackPrice,Nat.strongRecOn_eq] <;> rfl

/-- A single multiplicative normalization suffices through the whole
feedback recurrence. The right hand table is fixed before the amplitude. -/
theorem registered_fourth_price_growth (initial mass reader : ℝ) (sheet : ℕ → ℝ)
    (slot : ℕ → ℕ → ℝ) (C : ℝ) (depth : ℕ) {gain : ℝ} (hg : 1 ≤ gain) :
    let actual := materialFeedbackPrice (gain*initial) mass reader sheet slot (gain*C) depth
    let early := materialFeedbackPrice |initial| |mass| |reader| (fun j ↦ |sheet j|)
      (fun j k ↦ |slot j k|) C depth
    ∀ k, |actual k| ≤ gain*early k ∧
      |sheet (depth-k)*max ‖gain*C‖ (actual k)| ≤ gain*(|sheet (depth-k)| * max ‖C‖ (early k)) := by
  intro actual early
  have paid (k : ℕ) : |actual k| ≤ gain*early k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        have zero (x y z : ℝ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (a : ℝ) :
            materialFeedbackPrice x y z f g a depth 0 = x := by
          rw [materialFeedbackPrice,Nat.strongRecOn_eq] <;> rfl
        dsimp only [actual,early]
        rw [zero,zero,abs_mul,abs_of_nonneg (zero_le_one.trans hg)]
      | succ j =>
        dsimp only [actual,early]
        rw [fourth_price_succ,fourth_price_succ,abs_mul,mul_left_comm gain]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg reader)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro b _
        have lower : j+1-(b.val+1) < j+1 := by omega
        exact fourth_price_factor mass (sheet (depth-(j+1-(b.val+1))))
          (slot (depth-(j+1)) (b.val+1)) C hg (ih _ lower)
  intro k
  refine ⟨paid k,?_⟩
  have nn : 0 ≤ max ‖gain*C‖ (actual k) := (norm_nonneg _).trans (le_max_left _ _)
  rw [abs_mul,abs_of_nonneg nn,mul_left_comm gain]
  exact mul_le_mul_of_nonneg_left (fourth_price_max hg (paid k)) (abs_nonneg _)

#print axioms registered_fourth_price_growth

private theorem fourth_polynomial_floor {p : ℕ} {gain w d : ℝ}
    (hg : 1 ≤ gain) (hw : 0 < w) (hd : 0 ≤ d) (within : d ≤ w)
    (early : Fin p → ℝ) (cost : d/w*(∑ s, |early s|) ≤ 1/2)
    (q : ℕ → ℝ) (head : gain ≤ q 0)
    (rows : ∀ s : Fin p, w^(s.val+1)*|q (s.val+1)| ≤ gain*early s) :
    (1/2 : ℝ) ≤ ∑ j : Fin (p+1), d^j.val * q j.val := by
  let ratio := d/w
  have one : ratio ≤ 1 := (div_le_one hw).mpr within
  have nn : 0 ≤ ratio := div_nonneg hd hw.le
  have gn := zero_le_one.trans hg
  have bound (s : Fin p) : |d^(s.val+1)*q (s.val+1)| ≤ ratio*(gain*|early s|) := by
    have power : ratio^(s.val+1) ≤ ratio := by
      rw [pow_succ]
      exact mul_le_of_le_one_left nn (pow_le_one₀ nn one)
    calc
      _ = ratio^(s.val+1)*(w^(s.val+1)*|q (s.val+1)|) := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hd _)]
        dsimp only [ratio]
        rw [div_pow]
        field_simp [pow_ne_zero _ hw.ne']
      _ ≤ _ := mul_le_mul power ((rows s).trans (mul_le_mul_of_nonneg_left (le_abs_self _) gn))
        (by positivity) nn
  have total : |∑ s : Fin p, d^(s.val+1)*q (s.val+1)| ≤ gain/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun s _ ↦ bound s)).trans ?_
    rw [←Finset.mul_sum,←Finset.mul_sum,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left cost gn).trans_eq (by ring)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  linarith only [hg,head,(abs_le.mp total).1]

private theorem fourth_raise_price {«D» V : Type*}
    [NormedAddCommGroup «D»] [NormedSpace ℝ «D»] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : «D» → V} {U : Set «D»} {J : ℕ} {w : {s : ℝ // 0 < s}} {B C : ℝ}
    (quote : WeightedJetBound J w U f B) (larger : |B| ≤ C) : WeightedJetBound J w U f C := by
  have le := (le_abs_self _).trans larger
  exact ⟨quote.1.trans le,fun k hk z hz ↦ (quote.2 k hk z hz).trans le⟩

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
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

/-- The floor of the full positive polynomial follows from the actual
density jets with only the normalized, amplitude-independent tail cost. -/
theorem ReachedGaussianPartition.registered_fourth_density_sum (order p J : ℕ)
    (plen : p ≤ J) (gain C : ℝ) (hg : 1 ≤ gain) (w : Pos) (early : ℕ → ℝ) :
    let G := E₀.gaussian R order
    let steps := E₀.sharedTargets R order C
    (∀ i a (z : (E₀.equation R i).domain), gain ≤ (steps 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, ∀ a, WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z ↦ (w:ℝ)^k • (steps k).densityRead R E₀ order k C i a z) (gain*early k)) →
    ∀ d : ℝ, 0 ≤ d → d ≤ w →
      d/(w:ℝ)*(∑ s : Fin p, |early (s.val+1)|) ≤ 1/2 →
    ∀ i a (z : (E₀.equation R i).domain), (1/2:ℝ) ≤
      ∑ k : Fin (p+1), d^k.val*(steps k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro G steps head rows d hd within tail i a z
  let q := fun k ↦ (steps k).intensities R E₀ k C i z ((G i).labels z a).1 ((G i).labels z a).2
  refine fourth_polynomial_floor hg w.property hd within (fun s : Fin p ↦ early (s.val+1))
    tail q (head i a z) ?_
  intro s
  have val := ((steps (s.val+1)).densityRead_spec R E₀ order (s.val+1) C i a).2 z
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (pow_nonneg w.property.le _),val,q] using
    (rows (s.val+1) ((Nat.succ_le_of_lt s.isLt).trans plen) i a).2 0 (Nat.zero_le _) z.val z.property

/-- Solve the new intensity table once, using ordinary room estimates
and the local normalized forcing returned with the two old stages. -/
theorem ReachedGaussianPartition.registered_fourth_shared_jets
    (order p J K count : ℕ) (plen : p ≤ J) (enough : J ≤ K)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (rate value mass joint cap γ slow gain cost : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (hg : 1 ≤ gain) (hc : 0 ≤ cost)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (size : ∀ i, m₀ i ≤ count)
    (observed : ∀ i : ↥E₀.labels, (E₀.equation R i).domain ⊆ site.obs (owner i.val))
    (paid : ∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet K w O {z} (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) cost)
    (smooth : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob site.demand.val) ob.target) :
    let initial := ‖integerFeedbackStressRead tensor‖*cost
    let reserve := (exists_registered_fourth_reserve (StrongDual ℝ S) n count cap γ hγ).choose
    let base := reserve*(1+initial)
    let C := gain*base
    let O := fun i : ↥E₀.labels ↦ (E₀.equation R i).domain
    let G := E₀.gaussian R order
    let stages := E₀.sharedTargets R order C
    let A := fun k ↦ (compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
      site.window (fun l ↦ (site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee := fun k ↦ materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet := fun k : ℕ ↦ (2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice
      (StrongDual ℝ S) n count cap γ hγ k*slow^k)
    let tensorFee := fun k b ↦ materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let early := materialFeedbackPrice |initial| |mass| |reader| (fun j ↦ |sheet j|)
      (fun j k ↦ |tensorFee j k|) base J
    let density := fun k ↦ |sheet (J-k)| * max ‖base‖ (early k)
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ i z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ cap) →
    (∀ i z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖ = 1 →
      let p := (R i.val).packet.templateRaw (slots i) z a
      ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u) →
    (∀ i, WeightedJetBound J w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels,
      WeightedJetBound (J-k) w (O i) (fun z ↦ (w:ℝ)^k • (stages k).chartRead i z) (gain*early k) ∧
      ∀ a, WeightedJetBound (J-k) w (O i) (fun z ↦ (w:ℝ)^k •
        (stages k).densityRead R E₀ order k C i a z) (gain*density k)) ∧
    ∀ d : ℝ, 0 ≤ d → d ≤ w → d/(w:ℝ)*(∑ s : Fin p, |density (s.val+1)|) ≤ 1/2 →
    ∀ i a (z : (E₀.equation R i).domain), (1/2:ℝ) ≤
      ∑ k : Fin (p+1), d^k.val*(stages k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro initial reserve base C O G stages A ampFee sheet tensorFee reader early density rooms full «hull» ordinary
  have hp := one_pos.trans_le hg
  have first := E₀.registered_fourth_initial R order J K C gain cost hp hc enough w observed paid smooth
  have leading := E₀.registered_fourth_initial_floor R order J count w cap γ gain initial hγ hp
    (mul_nonneg (norm_nonneg _) hc) m₀ slots size full «hull» first
  have all := E₀.paid_shared_source_jets R order J C (gain*initial) w w le_rfl bumps.choose_spec.1
    bumps site.smallScale count rate value mass joint cap γ slow positive mpos hγ oneSlow m₀ slots size
    (fun i ↦ (rooms i.val).1) (fun i ↦ (rooms i.val).2.1)
    (fun i ↦ (rooms i.val).2.2.1.1) (fun i ↦ (rooms i.val).2.2.1.2)
    full «hull» ordinary (fun i ↦ (rooms i.val).2.2.2) first
  have compare := registered_fourth_price_growth initial mass reader sheet tensorFee base J hg
  have row (k : ℕ) (hk : k ≤ J) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) :=
    fourth_raise_price ((all k hk i).2 a) (compare k).2
  exact ⟨(fun k hk i ↦ ⟨fourth_raise_price (all k hk i).1 (compare k).1,row k hk i⟩),
    E₀.registered_fourth_density_sum R order p J plen gain C hg w density leading row⟩

#print axioms ReachedGaussianPartition.registered_fourth_density_sum
#print axioms ReachedGaussianPartition.registered_fourth_shared_jets
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
