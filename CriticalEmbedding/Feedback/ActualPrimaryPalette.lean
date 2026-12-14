import CriticalEmbedding.Feedback.ActualUnionPalette
import CriticalEmbedding.Feedback.ActualPrimaryReturn
import CriticalEmbedding.Feedback.ActualPrimaryPalettePrice

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredUnionPalette
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped Classical NNReal MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Letter" => (ℕ⊕ℕ)

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 110000000 in
/-- The fourth pullback counts the same old primary modes at the spatial
exponent. Its larger finite inventory is charged to the original count. -/
theorem ReachedGaussianPartition.registered_actual_four_count [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (nPos : 0<n)
    (same : x = site.exponent)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*par.β)
    (chart : L → M)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    {phase : Letter → M → ℝ} {wave : Letter → ℝ} :
    let C₃ := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let C₄ := 4 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let tags := registeredCoarseCount n C₃ M L sheets*angles
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms prim (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
      (o : L → X) (idx : Cut → Fin n → ℤ),
      (∀ c, (G.partition c : M → ℝ) =
        physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c)) →
      let room := fun c => tsupport (G.partition c)
      let window := fun c => (site.chart (G.origin c)).symm ''
        (nativeGridPaletteWindow site o b (G.origin c) (idx c) ∪
          Metric.closedBall (nativeGridCenter (o (G.origin c)) b (idx c)) (materialGridRadius n b))
      ∀ z : M,
      let B := returnSourceRegion room room {z}
      let A := returnSourceRegion room window
        (returnSourceRegion room window (returnSourceRegion room window B))
      ((U.occupiedModes A).card:ℝ) ≤
        (registeredActualPaletteFactor n (Fintype.card L) C₄:ℝ)*((tags:ℝ)*9^n)*
          site.amplitude^(-((n:ℝ)*2*par.β)) := by
  classical
  intro C₃ C₄ tags d prim U b G o idx masks room window z B A
  obtain ⟨twelve,coarse,_⟩ := registered_paid_palette_scale site par nPos funded w hw
  have spacing₀ : (step:ℝ) = Real.sqrt site.δ*site.amplitude^par.β := by
    rw [same] at spacing
    exact spacing
  have carry (a : L) : tsupport (site.atlas.part a) ⊆ site.window a :=
    (registered_part_carried site.atlas chart charted a).trans ((covering a).trans interior_subset)
  have sub (c : Cut) : room c ⊆ window c := by
    intro p hp
    have mem : p ∈ (site.chart (G.origin c)).symm ''
        physicalGridSourceBody site.atlas site.center site.scale o b (G.origin c) (idx c) := by
      rw [physicalGridSourceBody_inverse_image site o b (G.origin c) (idx c),← masks c]
      exact hp
    obtain ⟨y,hy,rfl⟩ := mem
    exact ⟨y,Or.inl ((nativeGridPaletteWindow_spec site o b (G.origin c) (idx c)).2.2 hy),rfl⟩
  let rad := (2*((n:ℝ)+1))*(b:ℝ)
  have leg : ∀ c, ∀ p ∈ room c, ∀ y ∈ window c, RegisteredMeshLeg site rad p y := by
    intro c p hp
    have active : (tsupport
        (physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c))).Nonempty := by
      rw [← masks c]
      exact ⟨p,hp⟩
    exact registered_harmonic_grid_leg site carry o b (G.origin c) (idx c)
      funded.2.2.2.1 active p (sub c hp)
  have anchor : ∀ p ∈ ({z} : Set M), RegisteredMeshPath site rad 0 p z := by
    intro p hp
    exact Set.mem_singleton_iff.mp hp
  have direct : ∀ p ∈ B, RegisteredMeshPath site rad 1 p z :=
    registered_mesh_path_pullback (room:=room) (window:=room)
      (fun c p hp y hy => leg c p hp y (sub c hy)) anchor
  have reach : ∀ p ∈ A, RegisteredMeshPath site rad 4 p z :=
    registered_mesh_path_pullback leg
      (registered_mesh_path_pullback leg (registered_mesh_path_pullback leg direct))
  have spread := E₀.registered_mesh_spread_four R par funded w bumps hw wide fine step spacing₀ reach
  have tight (i : ↥E₀.labels) (p : M) (hp : p ∈ A) (hit : p ∈ tsupport (E₀.amplitude R i)) :=
    (spread i p hp hit).2.2.trans_eq
      (registered_site_step_mul_scaled_return par site fine step spacing₀ (C₄:ℝ))
  have boxPositive : 1 ≤ C₄ := by
    change 12 ≤ 3*registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩ at twelve
    unfold C₄
    omega
  obtain ⟨N,cost,modes,_⟩ := E₀.registered_actual_lattice_price_spatial R order p sheets angles C
    par band small step spacing w within bumps siteSmall sheetBound cut rate value positive early
    admitted atoms raw F grid gain ha right floor angleBound nPos C₄ boxPositive
    A (fun a => site.chart a z) (fun i p hp hit => (spread i p hp hit).2.2)
    (fun i p hp hit => (tight i p hp hit).trans
      (mul_le_mul_of_nonneg_left coarse (Nat.cast_nonneg _)))
  have tagsBound : registeredCoarseCount n C₄ M L sheets*angles ≤
      registeredActualPaletteFactor n (Fintype.card L) C₄*tags := by
    simpa only [tags,Nat.mul_assoc] using Nat.mul_le_mul_right angles
      (registered_actual_coarse_dominate n M L C₃ C₄ sheets)
  have priceBound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tagsBound :
      ((registeredCoarseCount n C₄ M L sheets*angles:ℕ):ℝ) ≤
        ((registeredActualPaletteFactor n (Fintype.card L) C₄*tags:ℕ):ℝ))
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 9) n))
    (Real.rpow_nonneg site.positive.le (-((n:ℝ)*2*par.β)))
  have modeBound : ((U.occupiedModes A).card:ℝ) ≤ (N:ℝ) := by exact_mod_cast modes
  refine (modeBound.trans cost).trans ?_
  simpa only [Nat.cast_mul,mul_assoc] using priceBound

#print axioms ReachedGaussianPartition.registered_actual_four_count

end RegisteredUnionPalette
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
