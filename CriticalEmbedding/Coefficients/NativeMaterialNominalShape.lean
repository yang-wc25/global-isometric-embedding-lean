import CriticalEmbedding.Coefficients.NativeMaterialNominalPacket

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  SpectralRoomShared.relClosed SpectralRoomShared.sqNorm SpectralRoomShared.compactAngle
  SpectralRoomShared.oldNorm SpectralRoomShared.oldSpace SpectralRoomShared.oldFinite
  NewBatch05.realAngleChartedSpace SpectralRoomShared.sprayTorusChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

section ReachedTime

open _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing SliceCoordinates NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open Installation.FiniteInstallationFamily hiding Scale
open CriticalEmbedding.ThirdBatch06
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype SpectralRoomShared.formAddGroup

variable (weight : Fin 4 → M → ℝ)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

section OriginalNominalPacket

open Installation.FiniteInstallationFamily hiding Scale

local notation "Vel" => (Fin (n/20)→ℝ)

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)
local notation "time₀" t:arg => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation "cols₀" t:arg x:arg => (fun l => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)

theorem electedSliceColumn_congr_pulse {ord : lo≤hi} (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray₀ : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Raw) (p₁ p₂ : M → Pulse) (l : OldLine n) (x : M) (hp : p₁ x = p₂ x) :
    SliceCoordinates.electedSliceColumn (f := f) «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray₀ q p₁ l x =
      SliceCoordinates.electedSliceColumn (f := f) «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray₀ q p₂ l x := by
  apply ContinuousLinearMap.ext
  intro h
  apply Subtype.ext
  exact congrArg (fun s : Pulse =>
    referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
      (fun (i : Label) (y : UnitSlow) => radius (sprayLabel n i) (y.1, (sprayPulse lo hi ord y.2).val))
      (fun _ _ => (1:ℝ))
      (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (y.1, (sprayPulse lo hi ord y.2).val) (sprayLabel n i)))
      q (x, s) ((sprayLabel n).symm l) h) hp

theorem nominalPacketCols_eq (mark : UnitMark) (t : ℝ)
    (pulse : sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ mark.1.2 = pulseMark mark.1.1 t) :
    cols₀ t mark.1.1 = materialMarkColumn (f := f) ord₄ materialRad baseField mark parameter := by
  have hpt : (time₀ t) mark.1.1 = physicalPulseCoordinate (materialPulseInterval 4).2.1
      (sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ mark.1.2) :=
    congrArg (physicalPulseCoordinate (materialPulseInterval 4).2.1) pulse.symm
  exact funext fun l =>
    (electedSliceColumn_congr_pulse «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField spray
      decode₀ (time₀ t) (fun _ => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ mark.1.2)) l mark.1.1 hpt).trans
    (materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      materialRad baseField spray mark parameter l).symm

theorem gaussianValuePacket_apply_eq
    (mark : UnitMark) {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm mark.1.1) (A : Old mark.1.1) :
    gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord₄)
      materialRad baseField mark labels basis parameter A =
      packetStratumRows labels basis (Hold (sprayMark ord₄ mark)).toLinearMap
        (originalFourierResidual «D» raw z sf ds mark.1.1
          (fun l => (materialMarkColumn (f := f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2) A := by
  have hcol : (fun l => (gaussianValueColumn (f := f) ord₄ materialRad baseField mark parameter l).toLinearMap) =
      (fun l => (materialMarkColumn (f := f) ord₄ materialRad baseField mark parameter l).toLinearMap) :=
    funext fun l => congrArg (fun T : FourEnergy →L[ℝ] Amb => ((Nrm mark.1.1).orthogonalProjectionOnto.comp T).toLinearMap)
      (materialSpray_pullback (f := f) ord₄ materialRad baseField (materialRawDecode (n := n) parameter) mark.1 ((sprayLabel n).symm l))
  change packetStratumRows labels basis (Hold (sprayMark ord₄ mark)).toLinearMap
      (originalFourierResidual «D» raw z sf ds mark.1.1
        (fun l => (gaussianValueColumn (f := f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2) A = _
  rw [hcol]

theorem nominalPacketShape_eq_chartNamedShape
    (mark : UnitMark) (hx : mark.1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=mark.2)
    (pulse : sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ mark.1.2=pulseMark mark.1.1 t)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm mark.1.1) :
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
      materialRad baseField mark labels basis parameter
    fr.comp (C₀ z₀) = chartNamedShape j hx packet.toLinearMap := by
  intro x z₀ fr packet
  let T := originalChartTensorEquiv j hx
  have cols : cols₀ t x=materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter :=
    nominalPacketCols_eq «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded mark t pulse
  apply ContinuousLinearMap.ext
  intro Q
  ext i
  have h1 : (fr.comp (C₀ z₀) Q) i =
      packetStratumRows labels basis (Hold (sprayMark ord₄ mark)).toLinearMap
        (originalFourierResidual «D» raw z sf ds x
          (fun l => (materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2)
        (T.symm Q) i := by
    have step1 : completeObservationMap labels (Nrm x) basis (C₀ z₀ Q) =
        (EuclideanSpace.equiv (Fin h) ℝ).symm
          (packetStratumRows labels basis (Hold (sprayMark ord₄ mark)).toLinearMap
            (originalFourierResidual «D» raw z sf ds x
              (fun l => (materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2)
            (T.symm Q)) := by
      rw [nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
        parameter bounded c j x hx hf solved a t Q, angular, ←pulse, cols]
      exact completeObservationMap_on_packet labels (Nrm x) basis
        (Hold (sprayMark ord₄ mark)).toLinearMap
        (originalFourierResidual «D» raw z sf ds x
          (fun l => (materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2)
        (T.symm Q)
    exact congrArg (fun v : CriticalEmbedding.E h => v i) step1
  have h2 : (chartNamedShape j hx packet.toLinearMap Q) i = packet (T.symm Q) i :=
    (congrArg (fun R : Fibre => chartNamedShape j hx packet.toLinearMap R i) (T.apply_symm_apply Q).symm).trans
      (chartNamedShape_apply j hx packet.toLinearMap (T.symm Q) i)
  exact h1.trans ((congrFun (gaussianValuePacket_apply_eq «D» raw z m ρ sf θ d ds ε δ C code
    Radii baseField parameter mark labels basis (T.symm Q)) i).symm.trans h2.symm)

end OriginalNominalPacket
end ReachedTime

#print axioms nominalPacketCols_eq
#print axioms gaussianValuePacket_apply_eq
#print axioms nominalPacketShape_eq_chartNamedShape

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
