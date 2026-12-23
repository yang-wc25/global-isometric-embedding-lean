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
local notation "ChartSpace" => (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (CriticalEmbedding.E n →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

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
local notation "Par" => Parameter

section OriginalNominalPacket

open Installation.FiniteInstallationFamily hiding Scale

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)
local notation "Paid₀" => EuclideanSpace ℝ (Fin («D».beforePulse+1))
local notation "Obs₀" => (Paid₀×Amb)

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "D₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)
local notation "time₀" t:arg => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation "cols₀" t:arg x:arg => (fun l => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)

private theorem electedSliceColumn_congr_pulse {ord : lo≤hi} (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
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

private theorem nominalPacketCols_eq (mark : UnitMark) (t : ℝ)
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

private theorem gaussianValuePacket_apply_eq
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

private theorem nominalPacketShape_eq_chartNamedShape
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

section Core

variable {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField μ}
  {old : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a₀ : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha₀ : (old,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
local notation "site₀" p₀:arg u₀:arg => (u₀,(P.rawRead (p₀,u₀)).2)
local notation "cmp₀" => P.cubicCompression b old (site₀ old a₀)
  (P.within_support (materialRawDecode old,a₀) ha₀) imm
variable {onto₀ : Surjective (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm)}
  {stress₀ : (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm).ker} {sign : ℝ}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a₀,(P.rawRead (old,a₀)).2)))
    (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm) onto₀ stress₀ sign
    plane (Submodule.span ℝ (range (P.cubicBeta (a₀,(P.rawRead (old,a₀)).2)))) (originalMaterialPivot pivot)
    (P.cubicBeta (a₀,(P.rawRead (old,a₀)).2)) (P.cubicMask (a₀,(P.rawRead (old,a₀)).2)) n}
local notation "w₀" a:arg ξ:arg => ((parameter,a),ξ)
local notation "width₄" => (materialPulseInterval 4).2.1
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

/-- The signed point on the nominal full jet is purchased on the original
Gaussian core. All four contraction matrices are literally the elected
ones; neither a slow-jet error nor a cell-guard hypothesis enters here. -/
theorem MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledWeakCubicSuccess labels j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  intro mark x z₀ fr des σ₀
  let w := w₀ u ξ
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
    materialRad baseField mark labels basis parameter
  let shape := chartNamedShape j hx packet.toLinearMap
  let hs := P.within_support (materialRawDecode parameter,u) hp
  let cot := P.cotangentReindex (site₀ parameter u) hs
  let move := cot.trans (originalChartCotangentEquiv hx)
  let Y := fun i => P.gaussianLeftTensor b old a₀ ha₀ imm parameter u hp (L.left group w i)
  let T := originalChartTensorEquiv j hx
  let table := fun row => fullShapeJetTableFor j metric coords (shape,des) (move (L.u group w))
    (move (L.right group w row)) (fun i => T (Y i))
  let original := L.gaussianMatrices b P (completeOutputOrder «D».beforePulse (n-1))
    (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1) w group
  have cols : cols₀ t x=materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter :=
    nominalPacketCols_eq «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded mark t pulse
  have named : fr.comp (C₀ z₀)=shape :=
    nominalPacketShape_eq_chartNamedShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j mark hx a t angular pulse hf solved labels basis
  have matchEntry (ν row : Fin 2) (i k : Fin 96) :
      ((table ν).1.transpose*(table row).2) i k=((original.1 ν).transpose*original.2 row) i k := by
    let e := P.gaussianNormalRead parameter u hp labels basis (L.u group w) (L.right group w row)
    let tangent := originalStressTangent x (Y i) (cot (L.right group w ν))
    let chartV := (chart_tangent_equiv hx).choose tangent
    have left := L.terminal_contraction_apply w (sub hw) hp group ν row i k width₄ spray gonto
      labels basis j metric positive coords hx des
    have right := L.product_fast_read w (sub hw) hp group ν row i k width₄ spray hf gonto labels basis
    have equal := nominalPacketDerivative_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx smooth hf hd hsf hds solved a t labels basis e (T (Y k)) chartV
    change chartOutputCovector e (fr (D₀ z₀ chartV (T (Y k))))=physicalFastCovector «D» raw z sf d ds δ C code x
      (T.symm (T (Y k))) (fun i => (a i:Real.Angle)) (cols₀ t x) labels basis e
      ((chart_tangent_equiv hx).choose.symm chartV) at equal
    rw [LinearEquiv.symm_apply_apply,angular,cols] at equal
    have vv : (chart_tangent_equiv hx).choose.symm chartV=tangent :=
      (chart_tangent_equiv hx).choose.symm_apply_apply tangent
    rw [vv] at equal
    exact left.trans (equal.trans right.symm)
  have horg : original = P.movingGaussianMatrices b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
      (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
      parameter u hp (L.u group w) (L.right group w) (L.left group w) := dite_eq_left hp
  have sameOriginal : P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
      (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
      L.u L.right L.left w group=pairStructuredReading original :=
    (dite_eq_left hp).trans (congrArg pairStructuredReading horg.symm)
  have same : L.terminalGroupTarget w hp group labels basis j metric coords hx des=pairStructuredReading original :=
    (pairStructuredReading_prod (fun i => (table i).1) (fun i => (table i).2)).trans
      ((congrArg cubicStructuredReading (funext fun ν => funext fun row => Matrix.ext (matchEntry ν row))).trans
        (pairStructuredReading_prod original.1 original.2).symm)
  have eqTarget := same.trans sameOriginal.symm
  refine ⟨eqTarget,?_,?_⟩
  · have hdist : dist (L.terminalGroupTarget w hp group labels basis j metric coords hx des)
        (P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
          (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
          L.u L.right L.left w group) ≤ low :=
      (congrArg (fun z => dist z _) eqTarget).trans_le ((dist_self _).trans_le hlow)
    have stored := L.installed_rows_at_core_of_jet_distance (g:=g) width₄ spray group v K low core sub w hw hp gonto
      labels basis j metric coords hx des hdist
    have weak := L.high_named_weak_independent w (sub hw) hp group width₄ spray gonto labels basis j metric positive hx
    have hinst : InstalledWeakCubicSuccess labels j metric coords shape des (T σ₀) sign :=
      ⟨move (L.u group w),fun i => move (L.right group w i),fun i => T (Y i),stored,weak⟩
    exact Eq.subst (motive := fun S => InstalledWeakCubicSuccess labels j metric coords S des (T σ₀) sign) named.symm hinst
  · let X := P.cubicCompression b parameter (site₀ parameter u) hs imm
    let moved := P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ)
    let N := P.nativeStressAtMark b parameter u hp imm
    have hphys := L.physical w (sub hw)
    have onto := hphys.choose_spec.2.2.2.2.choose
    have hpen := P.gaussian_full_shape_pencil b width₄ spray parameter u hp imm onto gonto labels basis j hx
    refine Exists.elim hpen.2 fun lift hlift => ?_
    have mat := hphys.choose_spec.1
    have rep : (N moved).val=P.heldTensor b (site₀ parameter u) hs moved.val := by
      apply original_polar_ext j hx
      intro l
      refine Exists.elim (cot.surjective l) fun k hk => ?_
      rw [←hk]
      exact (mat.2.1 moved k k).symm.trans (P.heldTensor_read b (site₀ parameter u) hs moved.val k k)
    have eqv : (lift moved).val=originalChartTensorEquiv j hx σ₀ :=
      (hlift.1 moved).trans (congrArg (originalChartTensorEquiv j hx) rep.symm)
    exact ((ContinuousLinearMap.congr_fun named (T σ₀)).trans (congrArg shape eqv.symm)).trans (lift moved).property

theorem MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledCubicSuccess j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  have ans := MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε)
    (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    L g group v K low core hlow sub u ξ hw hp gonto hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords
  exact ⟨ans.1,ans.2.1.forget,ans.2.2⟩

theorem MaterialKernelPatch.RawSignedProgram.nominal_core_installed
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledCubicSuccess j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign := by
  let h := MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε)
    (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    L g group v K low core hlow sub u ξ hw hp gonto hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords
  exact ⟨h.1,h.2.1⟩

end Core

end OriginalNominalPacket
end ReachedTime

#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_installed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
