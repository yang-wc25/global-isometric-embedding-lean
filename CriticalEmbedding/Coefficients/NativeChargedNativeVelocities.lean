import CriticalEmbedding.Coefficients.NativeChargedVelocityCore

/-!
# Charged Sitewise Native Velocities & Observed Velocity Windows

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option profiler true
set_option profiler.threshold 500
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open scoped NativeRadialOperators
open IsManifold

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- The same support register and both native velocity operators of each elected
physical letter. Each price retains its original positive angular weight and
spatial density. The phases outside the registered primary letters are free. -/
theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_center_radius [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      (∀a:Fin U.weight.count,cover.body a⊆closedBall (center a)
        (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have hPick : ∀ a : Fin U.weight.count,
      pick a = (Fintype.equivFin (E₀.chargedGridIndex R (enum a).1.1 step)).symm (enum a).1.2 := fun _ => rfl
  have hPrim : ∀ a : Fin U.weight.count,
      prim (enum a).1.1 (enum a).1.2 = E₀.chargedBandPrimary R order p C par band (enum a).1.1 (pick a).1
        (Real.sqrt (site.amplitude ^ x)) (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
        (physicalLatticeSite (step : ℝ) (pick a).2.val) :=
    fun a => E₀.chargedGridPrimary_eq R order p C par band (enum a).1.1 (d : ℝ) step (enum a).1.2 (pick a) (hPick a)
  have hRoomData : ∀ a : Fin U.weight.count, E₀.chargedGridRoom R order step atoms a = (enum a).1.1 := fun a => by
    unfold ReachedGaussianPartition.chargedGridRoom
    refine congrArg (fun nd : layout => nd.1.1) ?_
    rfl
  have hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1 := fun _ => rfl
  have hReal : ∀ a : Fin U.weight.count, U.weight.realField a = siteRealAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_realField_eq_siteRealAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteRealAt atoms prim) ?_)
    rfl
  have hImag : ∀ a : Fin U.weight.count, U.weight.imagField a = siteImagAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_imagField_eq_siteImagAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteImagAt atoms prim) ?_)
    rfl
  have hPhase : ∀ a : Fin U.weight.count,
      E₀.chargedGridPhaseData R order step (d : ℝ) atoms a =
        E₀.chargedGridPhaseAt R order step (d : ℝ) atoms (enum a) := fun a => by
    unfold ReachedGaussianPartition.chargedGridPhaseData
    refine congrArg (E₀.chargedGridPhaseAt R order step (d : ℝ) atoms) ?_
    rfl
  have hwReg : ∀ a : Fin U.weight.count,
      chargedWaveRegister U.weight.count d later (.inl a.val) = (Real.sqrt (site.amplitude ^ x)) ^ 2 :=
    fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte]; rfl
  exact E₀.charged_sitewise_native_velocities_of_node R order p N sheets angles C par band
    small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
    angleBound other (chargedWaveRegister U.weight.count d later) prim U enum pick hPick hPrim
    (E₀.chargedGridPhaseData R order step d atoms)
    (E₀.chargedGridRoom R order step atoms) hRoomData inj hLabel hReal hImag hPhase hwReg

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_on_buffer [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have hPick : ∀ a : Fin U.weight.count,
      pick a = (Fintype.equivFin (E₀.chargedGridIndex R (enum a).1.1 step)).symm (enum a).1.2 := fun _ => rfl
  have hPrim : ∀ a : Fin U.weight.count,
      prim (enum a).1.1 (enum a).1.2 = E₀.chargedBandPrimary R order p C par band (enum a).1.1 (pick a).1
        (Real.sqrt (site.amplitude ^ x)) (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
        (physicalLatticeSite (step : ℝ) (pick a).2.val) :=
    fun a => E₀.chargedGridPrimary_eq R order p C par band (enum a).1.1 (d : ℝ) step (enum a).1.2 (pick a) (hPick a)
  have hRoomData : ∀ a : Fin U.weight.count, E₀.chargedGridRoom R order step atoms a = (enum a).1.1 := fun a => by
    unfold ReachedGaussianPartition.chargedGridRoom
    refine congrArg (fun nd : layout => nd.1.1) ?_
    rfl
  have hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1 := fun _ => rfl
  have hReal : ∀ a : Fin U.weight.count, U.weight.realField a = siteRealAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_realField_eq_siteRealAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteRealAt atoms prim) ?_)
    rfl
  have hImag : ∀ a : Fin U.weight.count, U.weight.imagField a = siteImagAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_imagField_eq_siteImagAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteImagAt atoms prim) ?_)
    rfl
  have hPhase : ∀ a : Fin U.weight.count,
      E₀.chargedGridPhaseData R order step (d : ℝ) atoms a =
        E₀.chargedGridPhaseAt R order step (d : ℝ) atoms (enum a) := fun a => by
    unfold ReachedGaussianPartition.chargedGridPhaseData
    refine congrArg (E₀.chargedGridPhaseAt R order step (d : ℝ) atoms) ?_
    rfl
  have hwReg : ∀ a : Fin U.weight.count,
      chargedWaveRegister U.weight.count d later (.inl a.val) = (Real.sqrt (site.amplitude ^ x)) ^ 2 :=
    fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte]; rfl
  obtain ⟨cover, countEq, lossEq, src, hBuf, _, rows⟩ :=
    E₀.charged_sitewise_native_velocities_of_node R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (chargedWaveRegister U.weight.count d later) prim U enum pick hPick hPrim
      (E₀.chargedGridPhaseData R order step d atoms)
      (E₀.chargedGridRoom R order step atoms) hRoomData inj hLabel hReal hImag hPhase hwReg
  exact ⟨cover, countEq, lossEq, src, hBuf, rows⟩

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_mark [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have hPick : ∀ a : Fin U.weight.count,
      pick a = (Fintype.equivFin (E₀.chargedGridIndex R (enum a).1.1 step)).symm (enum a).1.2 := fun _ => rfl
  have hPrim : ∀ a : Fin U.weight.count,
      prim (enum a).1.1 (enum a).1.2 = E₀.chargedBandPrimary R order p C par band (enum a).1.1 (pick a).1
        (Real.sqrt (site.amplitude ^ x)) (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
        (physicalLatticeSite (step : ℝ) (pick a).2.val) :=
    fun a => E₀.chargedGridPrimary_eq R order p C par band (enum a).1.1 (d : ℝ) step (enum a).1.2 (pick a) (hPick a)
  have hRoomData : ∀ a : Fin U.weight.count, E₀.chargedGridRoom R order step atoms a = (enum a).1.1 := fun a => by
    unfold ReachedGaussianPartition.chargedGridRoom
    refine congrArg (fun nd : layout => nd.1.1) ?_
    rfl
  have hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1 := fun _ => rfl
  have hReal : ∀ a : Fin U.weight.count, U.weight.realField a = siteRealAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_realField_eq_siteRealAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteRealAt atoms prim) ?_)
    rfl
  have hImag : ∀ a : Fin U.weight.count, U.weight.imagField a = siteImagAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_imagField_eq_siteImagAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteImagAt atoms prim) ?_)
    rfl
  have hPhase : ∀ a : Fin U.weight.count,
      E₀.chargedGridPhaseData R order step (d : ℝ) atoms a =
        E₀.chargedGridPhaseAt R order step (d : ℝ) atoms (enum a) := fun a => by
    unfold ReachedGaussianPartition.chargedGridPhaseData
    refine congrArg (E₀.chargedGridPhaseAt R order step (d : ℝ) atoms) ?_
    rfl
  have hwReg : ∀ a : Fin U.weight.count,
      chargedWaveRegister U.weight.count d later (.inl a.val) = (Real.sqrt (site.amplitude ^ x)) ^ 2 :=
    fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte]; rfl
  obtain ⟨cover, hc, hl, src, geometry, _, prices⟩ :=
    E₀.charged_sitewise_native_velocities_of_node R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (chargedWaveRegister U.weight.count d later) prim U enum pick hPick hPrim
      (E₀.chargedGridPhaseData R order step d atoms)
      (E₀.chargedGridRoom R order step atoms) hRoomData inj hLabel hReal hImag hPhase hwReg
  exact ⟨cover, hc, hl, src, geometry.1, prices⟩

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_waves [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have hPick : ∀ a : Fin U.weight.count,
      pick a = (Fintype.equivFin (E₀.chargedGridIndex R (enum a).1.1 step)).symm (enum a).1.2 := fun _ => rfl
  have hPrim : ∀ a : Fin U.weight.count,
      prim (enum a).1.1 (enum a).1.2 = E₀.chargedBandPrimary R order p C par band (enum a).1.1 (pick a).1
        (Real.sqrt (site.amplitude ^ x)) (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
        (physicalLatticeSite (step : ℝ) (pick a).2.val) :=
    fun a => E₀.chargedGridPrimary_eq R order p C par band (enum a).1.1 (d : ℝ) step (enum a).1.2 (pick a) (hPick a)
  have hRoomData : ∀ a : Fin U.weight.count, E₀.chargedGridRoom R order step atoms a = (enum a).1.1 := fun a => by
    unfold ReachedGaussianPartition.chargedGridRoom
    refine congrArg (fun nd : layout => nd.1.1) ?_
    rfl
  have hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1 := fun _ => rfl
  have hReal : ∀ a : Fin U.weight.count, U.weight.realField a = siteRealAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_realField_eq_siteRealAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteRealAt atoms prim) ?_)
    rfl
  have hImag : ∀ a : Fin U.weight.count, U.weight.imagField a = siteImagAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_imagField_eq_siteImagAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteImagAt atoms prim) ?_)
    rfl
  have hPhase : ∀ a : Fin U.weight.count,
      E₀.chargedGridPhaseData R order step (d : ℝ) atoms a =
        E₀.chargedGridPhaseAt R order step (d : ℝ) atoms (enum a) := fun a => by
    unfold ReachedGaussianPartition.chargedGridPhaseData
    refine congrArg (E₀.chargedGridPhaseAt R order step (d : ℝ) atoms) ?_
    rfl
  have hwReg : ∀ a : Fin U.weight.count,
      chargedWaveRegister U.weight.count d later (.inl a.val) = (Real.sqrt (site.amplitude ^ x)) ^ 2 :=
    fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte]; rfl
  obtain ⟨cover, hc, hl, src, _, _, vel⟩ :=
    E₀.charged_sitewise_native_velocities_of_node R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (chargedWaveRegister U.weight.count d later) prim U enum pick hPick hPrim
      (E₀.chargedGridPhaseData R order step d atoms)
      (E₀.chargedGridRoom R order step atoms) hRoomData inj hLabel hReal hImag hPhase hwReg
  exact ⟨cover, hc, hl, src, vel⟩

/-- The same support register and both native velocity operators of each elected
physical letter. Each price retains its original positive angular weight and
spatial density. The phases outside the registered primary letters are free. -/
theorem ReachedGaussianPartition.charged_sitewise_native_velocities [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (fun _=>(d:ℝ)^2)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have hPick : ∀ a : Fin U.weight.count,
      pick a = (Fintype.equivFin (E₀.chargedGridIndex R (enum a).1.1 step)).symm (enum a).1.2 := fun _ => rfl
  have hPrim : ∀ a : Fin U.weight.count,
      prim (enum a).1.1 (enum a).1.2 = E₀.chargedBandPrimary R order p C par band (enum a).1.1 (pick a).1
        (Real.sqrt (site.amplitude ^ x)) (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
        (physicalLatticeSite (step : ℝ) (pick a).2.val) :=
    fun a => E₀.chargedGridPrimary_eq R order p C par band (enum a).1.1 (d : ℝ) step (enum a).1.2 (pick a) (hPick a)
  have hRoomData : ∀ a : Fin U.weight.count, E₀.chargedGridRoom R order step atoms a = (enum a).1.1 := fun a => by
    unfold ReachedGaussianPartition.chargedGridRoom
    refine congrArg (fun nd : layout => nd.1.1) ?_
    rfl
  have hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1 := fun _ => rfl
  have hReal : ∀ a : Fin U.weight.count, U.weight.realField a = siteRealAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_realField_eq_siteRealAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteRealAt atoms prim) ?_)
    rfl
  have hImag : ∀ a : Fin U.weight.count, U.weight.imagField a = siteImagAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_imagField_eq_siteImagAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    refine h1.trans (congrArg (siteImagAt atoms prim) ?_)
    rfl
  have hPhase : ∀ a : Fin U.weight.count,
      E₀.chargedGridPhaseData R order step (d : ℝ) atoms a =
        E₀.chargedGridPhaseAt R order step (d : ℝ) atoms (enum a) := fun a => by
    unfold ReachedGaussianPartition.chargedGridPhaseData
    refine congrArg (E₀.chargedGridPhaseAt R order step (d : ℝ) atoms) ?_
    rfl
  obtain ⟨cover, hc, hl, src, _, _, vel⟩ :=
    E₀.charged_sitewise_native_velocities_of_node R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (fun _ => (d : ℝ) ^ 2) prim U enum pick hPick hPrim
      (E₀.chargedGridPhaseData R order step d atoms)
      (E₀.chargedGridRoom R order step atoms) hRoomData inj hLabel hReal hImag hPhase (fun _ => rfl)
  exact ⟨cover, hc, hl, src, vel⟩

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
