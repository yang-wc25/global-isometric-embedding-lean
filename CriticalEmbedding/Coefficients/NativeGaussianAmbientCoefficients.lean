import CriticalEmbedding.Coefficients.NativeReachedPacketObservation
import CriticalEmbedding.Coefficients.NativeBufferedGaussianHistory
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import CriticalEmbedding.Coefficients.NativeGaussianGroupRegularity
import CriticalEmbedding.Coefficients.NativeMovingGaussianPrices
import CriticalEmbedding.Coefficients.NativeNormalCoefficientVariation
import CriticalEmbedding.Coefficients.NativePaidCubicMinors
import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection

/-! The full physical normal covector, extended to the fixed ambient packet by the actual normal projection. Arbitrary normal coordinates cancel before differentiating. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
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

/-- Differentiate a bilinear reading on a fixed test vector. Each
evaluation is differentiated in its original normed space. -/
private theorem ambientPolarDerivative {X V W U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (read : X → W →L[ℝ] ℝ) (joint : X → V →L[ℝ] W) (B : U →L[ℝ] U →L[ℝ] ℝ)
    (u v : X → U) (y ξ : X) (Q : V)
    (sr : DifferentiableAt ℝ read y) (sj : DifferentiableAt ℝ joint y)
    (su : DifferentiableAt ℝ u y) (sv : DifferentiableAt ℝ v y)
    (agree : (fun w => read w (joint w Q)) =ᶠ[𝓝 y] (fun w => B (u w) (v w))) :
    (fderiv ℝ read y ξ) (joint y Q) + read y ((fderiv ℝ joint y ξ) Q) =
      B (fderiv ℝ u y ξ) (v y) + B (u y) (fderiv ℝ v y ξ) := by
  have evaluated : HasFDerivAt (fun w => joint w Q) ((fderiv ℝ joint y).flip Q) y := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using
      sj.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) Q y)
  have left := sr.hasFDerivAt.clm_apply evaluated
  have first : HasFDerivAt (fun w => B (u w)) (B.comp (fderiv ℝ u y)) y :=
    B.hasFDerivAt.comp y su.hasFDerivAt
  have right := first.clm_apply sv.hasFDerivAt
  have point := DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq agree)) ξ
  change read y (fderiv ℝ joint y ξ Q) + fderiv ℝ read y ξ (joint y Q) =
    B (u y) (fderiv ℝ v y ξ) + B (fderiv ℝ u y ξ) (v y) at point
  exact (add_comm _ _).trans (point.trans (add_comm _ _))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)



open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06

private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section GaussianPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "Paid" => Fin («D».beforePulse+1) → ℝ
local notation "Obs" => (Paid × Amb)
local notation "MarkAt" p:arg x:arg => (x,Prod.snd (P.rawRead (p,x)))
local notation "AtCompression" p:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b p (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx) imm
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

/-- Both components come from the original full transpose solution.
The weak part is extended by the actual orthogonal normal projection. -/
def MaterialKernelPatch.gaussianAmbientReader (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov) : Obs →L[ℝ] ℝ :=
  let e := P.gaussianNormalRead p.1 p.2 hp names basis u v
  (paidNormalCovector names e).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Paid Amb) +
    ((weakNormalCovector names basis e).toContinuousLinearMap.comp
      (Nrm (μ p.2).1.1).orthogonalProjectionOnto).comp (ContinuousLinearMap.snd ℝ Paid Amb)

/-- Normal projection changes neither the paid reading nor the
physical weak reading of this fixed packet covector. -/
theorem MaterialKernelPatch.gaussianAmbientReader_projected
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov) (value : Obs) :
    P.gaussianAmbientReader p hp names basis u v
      (value.1,(Nrm (μ p.2).1.1).starProjection value.2)=
      P.gaussianAmbientReader p hp names basis u v value := by
  let e := P.gaussianNormalRead p.1 p.2 hp names basis u v
  let N := Nrm (μ p.2).1.1
  change paidNormalCovector names e value.1+
      weakNormalCovector names basis e (N.orthogonalProjectionOnto (N.orthogonalProjectionOnto value.2 : Amb))=
    paidNormalCovector names e value.1+weakNormalCovector names basis e (N.orthogonalProjectionOnto value.2)
  rw [N.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The extended ambient covector pulls back to the same polar row
on every original stress, including the paid coordinates. -/
theorem MaterialKernelPatch.gaussianAmbientReader_lift
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (Q : Primitives) :
    P.gaussianAmbientReader p hp names basis u v (P.gaussianJointPacket b p Q)=materialPencilRead b Q u v := by
  let mark := μ p.2
  let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  let s := MarkAt p.1 p.2
  let k := sprayMark ord mark
  let cot := P.cotangentReindex s hs
  let col := materialMarkColumn (f := f) ord radius B mark p.1
  let R := originalFourierResidual «D» raw z sf ds mark.1.1 (fun j => (col j).toLinearMap) mark.2
  let e := P.gaussianNormalRead p.1 p.2 hp names basis u v
  obtain ⟨e',⟨rep,_⟩,_⟩ := P.signed_weak_vector b width p.1 s hs imm onto gonto spray names basis u ⟨v,right⟩
  have exactRow (T : Old mark.1.1) :
      ∑ i,e' i*packetStratumRows names basis (Hold k).toLinearMap R T i=
        packetPolarRow mark.1.1 (cot u) (cot v) T := by
    simpa only [R,col,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using! rep T
  have same : e=e' := P.gaussianNormalRead_unique b width spray p.1 p.2 hp imm onto gonto names basis u v e' exactRow
  have packet : P.gaussianJointPacket b p Q=(Hold k (co.symm Q),(R (co.symm Q)).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs] <;> rfl
  change paidNormalCovector names e (P.gaussianJointPacket b p Q).1+
    weakNormalCovector names basis e
      ((Nrm mark.1.1).orthogonalProjectionOnto (P.gaussianJointPacket b p Q).2)=_
  rw [packet,same]
  change paidNormalCovector names e' (Hold k (co.symm Q)) +
      weakNormalCovector names basis e'
        ((Nrm mark.1.1).orthogonalProjectionOnto (R (co.symm Q)).val) = _
  rw [(Nrm mark.1.1).orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (completeNormalCoefficient_split names basis (Hold k).toLinearMap R e' (co.symm Q)).symm.trans
    ((exactRow (co.symm Q)).trans (P.gaussianPrimitivePolar b p.2 hs Q u v).symm)


/-- The same coefficient reads the original stress tensor itself.
The paid coordinates and weak normal component come from the full
original packet, before any coordinate basis is used to test it. -/
theorem MaterialKernelPatch.gaussianAmbientReader_original_stress
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (T : Old (μ p.2).1.1) :
    let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
    let e := (chart_tangent_equiv (P.material_source p.2 hs)).choose
    let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
    let R := originalFourierResidual «D» raw z sf ds (μ p.2).1.1
      (fun j => (col j).toLinearMap) (μ p.2).2
    P.gaussianAmbientReader p hp names basis u v (Hold (sprayMark ord (μ p.2)) T,(R T).val)=
      packetPolarRow (μ p.2).1.1 (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) T := by
  intro hs e col R
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  have packet : P.gaussianJointPacket b p (co T)=
      (Hold (sprayMark ord (μ p.2)) T,(R T).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs]
    change (Hold (sprayMark ord (μ p.2)) (co.symm (co T)),(R (co.symm (co T))).val)=_
    rw [co.symm_apply_apply]
  have read := P.gaussianAmbientReader_lift b width spray p hp imm onto gonto names basis u v right (co T)
  rw [packet,P.gaussianPrimitivePolar b p.2 hs (co T) u v] at read
  simpa only [co,LinearEquiv.symm_apply_apply] using! read

/-- A physical full-transpose coefficient with the canonical normal
extension is unique.  This identifies a later stress construction
directly with the already priced ambient covector. -/
theorem MaterialKernelPatch.gaussianAmbientReader_unique_original
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (candidate : Obs →L[ℝ] ℝ)
    (normal : ∀ value : Obs, candidate (value.1,(Nrm (μ p.2).1.1).starProjection value.2)=candidate value)
    (read :
      let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
      let e := (chart_tangent_equiv (P.material_source p.2 hs)).choose
      let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
      let R := originalFourierResidual «D» raw z sf ds (μ p.2).1.1
        (fun j => (col j).toLinearMap) (μ p.2).2
      ∀ T : Old (μ p.2).1.1,
        candidate (Hold (sprayMark ord (μ p.2)) T,(R T).val)=
          packetPolarRow (μ p.2).1.1 (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) T) :
    candidate=P.gaussianAmbientReader p hp names basis u v := by
  apply ContinuousLinearMap.ext
  intro value
  let projected : Obs := (value.1,(Nrm (μ p.2).1.1).starProjection value.2)
  obtain ⟨Q,hQ⟩ := (P.gaussianJointPacket_image b width spray p hp imm onto gonto projected).mpr
    ((Nrm (μ p.2).1.1).orthogonalProjectionOnto value.2).property
  let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  let T := co.symm Q
  let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
  let R := originalFourierResidual «D» raw z sf ds (μ p.2).1.1
    (fun j => (col j).toLinearMap) (μ p.2).2
  have packet : P.gaussianJointPacket b p Q=
      (Hold (sprayMark ord (μ p.2)) T,(R T).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs] <;> rfl
  calc
    candidate value=candidate projected := (normal value).symm
    _=candidate (P.gaussianJointPacket b p Q) := congrArg candidate hQ.symm
    _=P.gaussianAmbientReader p hp names basis u v (P.gaussianJointPacket b p Q) := by
      rw [packet]
      exact (read T).trans
        (P.gaussianAmbientReader_original_stress b width spray p hp imm onto gonto names basis u v right T).symm
    _=P.gaussianAmbientReader p hp names basis u v projected :=
      congrArg (P.gaussianAmbientReader p hp names basis u v) hQ
    _=P.gaussianAmbientReader p hp names basis u v value :=
      P.gaussianAmbientReader_projected p hp names basis u v value

/-- Changing the entire normal coordinate frame and output enumeration
does not change the physical ambient covector. -/
theorem MaterialKernelPatch.gaussianAmbientReader_independent
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r h' r' : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1)
    (names' : Fin h' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
    (basis' : CriticalEmbedding.E r' ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u) :
    P.gaussianAmbientReader p hp names basis u v=P.gaussianAmbientReader p hp names' basis' u v := by
  apply ContinuousLinearMap.ext
  intro value
  let projected : Obs := (value.1,(Nrm (μ p.2).1.1).starProjection value.2)
  have normal : projected.2∈Nrm (μ p.2).1.1 :=
    ((Nrm (μ p.2).1.1).orthogonalProjectionOnto value.2).property
  obtain ⟨Q,hQ⟩ := (P.gaussianJointPacket_image b width spray p hp imm onto gonto projected).mpr normal
  calc
    P.gaussianAmbientReader p hp names basis u v value=
        P.gaussianAmbientReader p hp names basis u v projected :=
      (P.gaussianAmbientReader_projected p hp names basis u v value).symm
    _=P.gaussianAmbientReader p hp names basis u v (P.gaussianJointPacket b p Q) := congrArg _ hQ.symm
    _=materialPencilRead b Q u v := P.gaussianAmbientReader_lift b width spray p hp imm onto gonto names basis u v right Q
    _=P.gaussianAmbientReader p hp names' basis' u v (P.gaussianJointPacket b p Q) :=
      (P.gaussianAmbientReader_lift b width spray p hp imm onto gonto names' basis' u v right Q).symm
    _=P.gaussianAmbientReader p hp names' basis' u v projected := congrArg _ hQ
    _=P.gaussianAmbientReader p hp names' basis' u v value :=
      P.gaussianAmbientReader_projected p hp names' basis' u v value

section SmoothFamily
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The original full-transpose reader along an arbitrary parameter
family. Normal coordinates may be chosen independently at every point. -/
def MaterialKernelPatch.gaussianAmbientFamily
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov) (w : X) : Obs →L[ℝ] ℝ :=
  if hp : «π» w∈P.rawSource then
    P.gaussianAmbientReader («π» w) hp names (basis w) (u w) (v w)
  else 0


/-- The transported reader solves the original full transpose equation
as an equality of continuous linear maps on all primitive stresses. -/
theorem MaterialKernelPatch.gaussianAmbientFamily_lift
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (w : X) (hp : «π» w∈P.rawSource) (onto : Surjective (AtCompression («π» w).1 («π» w).2 hp imm))
    (gonto : Surjective (Hold (sprayMark ord (μ («π» w).2))))
    (right : v w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
      (AtCompression («π» w).1 («π» w).2 hp imm) (u w)) :
    (P.gaussianAmbientFamily «π» names basis u v w).comp (P.gaussianJointPacket b («π» w))=
      ((materialPencilRead b).flip (u w)).flip (v w) := by
  apply ContinuousLinearMap.ext
  intro Q
  change P.gaussianAmbientFamily «π» names basis u v w (P.gaussianJointPacket b («π» w) Q)=
    materialPencilRead b Q (u w) (v w)
  simp only [MaterialKernelPatch.gaussianAmbientFamily,dif_pos hp]
  exact P.gaussianAmbientReader_lift b width spray («π» w) hp imm onto gonto names (basis w) (u w) (v w) right Q

/-- Joint smoothness follows from the true joint image and its constant
rank. Only the parameter and the two actual covectors are differentiated;
no regularity of the normal bases is required. -/
theorem MaterialKernelPatch.gaussianAmbientFamily_smoothAt
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (y : X) (hπ : ContDiffAt ℝ ∞ «π» y) (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y)
    (physical : ∀ᶠ w in 𝓝 y,∃ hp : «π» w∈P.rawSource,
      Surjective (AtCompression («π» w).1 («π» w).2 hp imm) ∧
        v w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
          (AtCompression («π» w).1 («π» w).2 hp imm) (u w)) :
    ContDiffAt ℝ ∞ (P.gaussianAmbientFamily «π» names basis u v) y := by
  let joint (w : X) := P.gaussianJointPacket b («π» w)
  let polar (w : X) := ((materialPencilRead b).flip (u w)).flip (v w)
  let read (w : X) := P.gaussianAmbientFamily «π» names basis u v w
  obtain ⟨hy,ontoY,_⟩ := physical.self_of_nhds
  have smoothF := P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol
  have base : ContMDiffOn 𝓘(ℝ,ChartSpace) IM ∞ (fun x => (μ x).1.1) P.support :=
    contMDiff_fst.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn P.mark_smooth)
  have normal : ContDiffOn ℝ ∞ (fun p : Parameter×ChartSpace =>
      (Nrm (μ p.2).1.1).starProjection) P.rawSource :=
    ((smooth_immersion_normal_projection (I := IM) f href imm).comp_contMDiffOn base).contDiffOn.comp
      contDiffOn_snd (fun p hp => P.within_support (materialRawDecode (n := n) p.1,p.2) hp)
  have sj : ContDiffAt ℝ ∞ joint y :=
    (smoothF.contDiffAt (P.raw_submersion.1.mem_nhds hy)).comp y hπ
  have sl : ContDiffAt ℝ ∞ polar y := by
    apply smoothAt_of_basis_evaluation
    intro Q
    have hc : ContDiffAt ℝ ∞ (fun _ : X => materialPencilRead b Q) y := contDiffAt_const
    exact (hc.clm_apply hu).clm_apply hv
  apply smoothAt_of_basis_evaluation
  intro value
  let target (w : X) : Obs := (value.1,(Nrm (μ («π» w).2).1.1).starProjection value.2)
  have st : ContDiffAt ℝ ∞ target y := contDiffAt_const.prodMk
    (((normal.contDiffAt (P.raw_submersion.1.mem_nhds hy)).comp y hπ).clm_apply contDiffAt_const)
  apply smooth_image_polar_reading joint polar target (fun w => read w value) y sj sl st
  · filter_upwards [physical] with w hw
    obtain ⟨hp,ontoW,_⟩ := hw
    have dim (t : X) : finrank ℝ (Nrm (μ («π» t).2).1.1)=finrank ℝ (CriticalEmbedding.E r) :=
      (basis t).toLinearEquiv.finrank_eq.symm
    simp only [joint,P.gaussianJointPacket_rank b width spray («π» w) hp imm ontoW (gonto _),
      P.gaussianJointPacket_rank b width spray («π» y) hy imm ontoY (gonto _),dim,le_refl]
  · filter_upwards [physical] with w hw
    obtain ⟨hp,ontoW,_⟩ := hw
    exact (P.gaussianJointPacket_image b width spray («π» w) hp imm ontoW (gonto _) (target w)).mpr
      ((Nrm (μ («π» w).2).1.1).orthogonalProjectionOnto value.2).property
  · filter_upwards [physical] with w hw
    intro Q eq
    obtain ⟨hp,ontoW,right⟩ := hw
    let reader := P.gaussianAmbientReader («π» w) hp names (basis w) (u w) (v w)
    calc
      read w value=reader value := by
        simp only [read,reader,MaterialKernelPatch.gaussianAmbientFamily,dif_pos hp]
      _=reader (target w) :=
        (P.gaussianAmbientReader_projected («π» w) hp names (basis w) (u w) (v w) value).symm
      _=reader (joint w Q) := congrArg reader eq.symm
      _=polar w Q :=
        P.gaussianAmbientReader_lift b width spray («π» w) hp imm ontoW (gonto _) names (basis w) (u w) (v w) right Q


/-- Differentiate the actual full-transpose identity. The derivative
of the moving joint packet is retained, so this includes the paid,
normal, raw and material changes on the same family. -/
theorem MaterialKernelPatch.gaussianAmbientFamily_derivative
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (y : X) (hπ : ContDiffAt ℝ ∞ «π» y) (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y)
    (physical : ∀ᶠ w in 𝓝 y,∃ hp : «π» w∈P.rawSource,
      Surjective (AtCompression («π» w).1 («π» w).2 hp imm) ∧
        v w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
          (AtCompression («π» w).1 («π» w).2 hp imm) (u w)) :
    let read := P.gaussianAmbientFamily «π» names basis u v
    let joint := fun w => P.gaussianJointPacket b («π» w)
    ∀ (ξ : X) (Q : Primitives),
      (fderiv ℝ read y ξ) (joint y Q)+read y ((fderiv ℝ joint y ξ) Q)=
        materialPencilRead b Q (fderiv ℝ u y ξ) (v y)+
          materialPencilRead b Q (u y) (fderiv ℝ v y ξ) := by
  intro read joint ξ Q
  have sr : ContDiffAt ℝ ∞ read y :=
    P.gaussianAmbientFamily_smoothAt b «π» names basis u v href width spray imm
      hf hflag hsite hinner hsol gonto y hπ hu hv physical
  obtain ⟨hy,_,_⟩ := physical.self_of_nhds
  have sj : ContDiffAt ℝ ∞ joint y :=
    ((P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol).contDiffAt
      (P.raw_submersion.1.mem_nhds hy)).comp y hπ
  refine ambientPolarDerivative read joint (materialPencilRead b Q) u v y ξ Q
    (sr.differentiableAt (by simp)) (sj.differentiableAt (by simp))
    (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp)) ?_
  filter_upwards [physical] with w hw
  obtain ⟨hp,onto,right⟩ := hw
  exact DFunLike.congr_fun
    (P.gaussianAmbientFamily_lift b «π» names basis u v width spray imm w hp onto (gonto _) right) Q

/-- The local image argument applies on any open parameter region,
including a Schur chart whose raw and material coordinates both move. -/
theorem MaterialKernelPatch.gaussianAmbientFamily_smoothOn
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : X → Cov)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (U : Set X) (opened : IsOpen U)
    (hπ : ContDiffOn ℝ ∞ «π» U) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (physical : ∀ w∈U,∃ hp : «π» w∈P.rawSource,
      Surjective (AtCompression («π» w).1 («π» w).2 hp imm) ∧
        v w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
          (AtCompression («π» w).1 («π» w).2 hp imm) (u w)) :
    ContDiffOn ℝ ∞ (P.gaussianAmbientFamily «π» names basis u v) U := by
  intro y hy
  have «near» := opened.mem_nhds hy
  apply ContDiffAt.contDiffWithinAt
  apply P.gaussianAmbientFamily_smoothAt b «π» names basis u v href width spray imm hf hflag hsite hinner hsol gonto
    y (hπ.contDiffAt «near») (hu.contDiffAt «near») (hv.contDiffAt «near»)
  filter_upwards [«near»] with w hw
  exact physical w hw

/-- A finite collection of transported original covector pairs has one
finite-order price on a compact joint raw and material parameter set. -/
theorem MaterialKernelPatch.compact_ambient_family_jets
    {J : Type*} [Fintype J]
    («π» : X → Parameter×ChartSpace)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (w : X) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ («π» w).2).1.1)
    (u v : J → X → Cov)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (order : ℕ) (K U : Set X) (compact : IsCompact K) (opened : IsOpen U) (sub : K⊆U)
    (hπ : ContDiffOn ℝ ∞ «π» U) (hu : ∀ i,ContDiffOn ℝ ∞ (u i) U) (hv : ∀ i,ContDiffOn ℝ ∞ (v i) U)
    (physical : ∀ i w,w∈U → ∃ hp : «π» w∈P.rawSource,
      Surjective (AtCompression («π» w).1 («π» w).2 hp imm) ∧
        v i w∈rightAt (Forms (MarkAt («π» w).1 («π» w).2))
          (AtCompression («π» w).1 («π» w).2 hp imm) (u i w)) :
    ∃ price : ℝ,0<price ∧ ∀ i j,j≤order → ∀ w∈K,
      ‖iteratedFDeriv ℝ j (P.gaussianAmbientFamily «π» names basis (u i) (v i)) w‖≤price :=
  compactChartFiniteOrders order (fun i => P.gaussianAmbientFamily «π» names basis (u i) (v i))
    (fun _ => K) (fun _ => U) (fun _ => compact) (fun _ => opened) (fun _ => sub)
    (fun i => (P.gaussianAmbientFamily_smoothOn b «π» names basis (u i) (v i) href width spray imm
      hf hflag hsite hinner hsol gonto U opened hπ (hu i) (hv i) (physical i)).of_le (by simp))

end SmoothFamily

section Program
variable {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha : (q,a) ∈ P.rawSource}
  {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)}
  {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot
    (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
  (prog : P.RawSignedProgram b q a ha imm F)
  {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)

local notation "Gamma" => Fin (n/(17*96))
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm)))
local notation "Index" => Gamma×Fin 2
variable {b P}

/-- The two original right readings for every continued high group. -/
def MaterialKernelPatch.RawSignedProgram.ambientReaders (w : Z) (i : Index) : Obs →L[ℝ] ℝ :=
  if hx : w.1∈P.rawSource then
    P.gaussianAmbientReader w.1 hx names (basis w.1.2) (prog.u i.1 w) (prog.right i.1 w i.2)
  else 0

/-- Smoothness is proved after extending the physical normal covector
by the smooth normal projection. No continuity of the appointed normal
bases is assumed or used. -/
theorem MaterialKernelPatch.RawSignedProgram.ambientReaders_smooth
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (i : Index) : ContDiffOn ℝ ∞ (fun w => prog.ambientReaders names basis w i) prog.region := by
  change ContDiffOn ℝ ∞
    (P.gaussianAmbientFamily (fun w : Z => w.1) names (fun w => basis w.1.2)
      (prog.u i.1) (fun w => prog.right i.1 w i.2)) prog.region
  apply P.gaussianAmbientFamily_smoothOn b (fun w : Z => w.1) names (fun w => basis w.1.2)
    (prog.u i.1) (fun w => prog.right i.1 w i.2) href width spray imm hf hflag hsite hinner hsol gonto
    prog.region prog.opened contDiffOn_fst (prog.smooth i.1).1 ((prog.smooth i.1).2.1 i.2)
  intro w hw
  obtain ⟨hx,_,_,_,_,onto',right,_⟩ := prog.physical w hw
  exact ⟨hx,onto',right i.1 i.2⟩

/-- One compact bound controls every paid and ambient-normal coefficient
operator and every joint derivative through the requested order. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_ambient_coefficient_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (order : ℕ) (K : Set Z) (compact : IsCompact K) (sub : K⊆prog.region) :
    ∃ price : ℝ,0<price ∧ ∀ i : Index,∀ j≤order,∀ w∈K,
      ‖iteratedFDeriv ℝ j (fun z => prog.ambientReaders names basis z i) w‖≤price :=
  compactChartFiniteOrders order (fun i w => prog.ambientReaders names basis w i)
    (fun _ => K) (fun _ => prog.region) (fun _ => compact) (fun _ => prog.opened) (fun _ => sub)
    (fun i => (prog.ambientReaders_smooth names basis href width spray hf hflag hsite hinner hsol gonto i).of_le (by simp))


/-- One bound is chosen on the original marked core before choosing a terminal normal
frame or a terminal scale. The paid observation at the terminal point carries the
Euclidean norm, so its fixed coordinate change is included in the price. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_polar_reader_price
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (K : Set Z) (compact : IsCompact K) (sub : K⊆prog.region) :
    let J := ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).toContinuousLinearMap).prodMap
      (ContinuousLinearMap.id ℝ Amb)
    ∃ M₀ : ℝ,0<M₀ ∧ ∀ w∈K,∀ i : Index,∃ hp : w.1∈P.rawSource,
      ∀ {t k : ℕ} (later : Fin t ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin k))
        (frame : CriticalEmbedding.E k ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1),
        let e := P.gaussianNormalRead w.1.1 w.1.2 hp later frame (prog.u i.1 w) (prog.right i.1 w i.2)
        ∀ R : (CriticalEmbedding.E («D».beforePulse+1) × Amb) →L[ℝ] ℝ,
          (∀ z, R z = paidNormalCovector later e ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ) z.1) +
            weakNormalCovector later frame e ((Nrm (μ w.1.2).1.1).orthogonalProjectionOnto z.2)) →
          R=(prog.ambientReaders names basis w i).comp J ∧ ‖R‖≤M₀ := by
  intro J
  obtain ⟨B₀,posB,price⟩ := prog.compact_ambient_coefficient_jets names basis href width spray hf hflag hsite
    hinner hsol gonto 0 K compact sub
  refine ⟨B₀*(‖J‖+1),mul_pos posB (by positivity),?_⟩
  intro w hw i
  obtain ⟨hp,_,_,_,_,onto',right,_⟩ := prog.physical w (sub hw)
  refine ⟨hp,?_⟩
  intro t k later frame e R onPacket
  let actual := P.gaussianAmbientReader w.1 hp later frame (prog.u i.1 w) (prog.right i.1 w i.2)
  have exactRow : R=actual.comp J := by
    apply ContinuousLinearMap.ext
    intro z
    exact onPacket z
  have same : actual=prog.ambientReaders names basis w i := by
    unfold MaterialKernelPatch.RawSignedProgram.ambientReaders
    rw [dif_pos hp]
    exact P.gaussianAmbientReader_independent b width spray w.1 hp imm onto' (gonto _) later frame
      names (basis w.1.2) (prog.u i.1 w) (prog.right i.1 w i.2) (right i.1 i.2)
  have eq := exactRow.trans (congrArg (fun a : Obs →L[ℝ] ℝ => a.comp J) same)
  have bound : ‖prog.ambientReaders names basis w i‖≤B₀ := by
    simpa only [norm_iteratedFDeriv_zero] using price i 0 (le_refl 0) w hw
  refine ⟨eq,?_⟩
  rw [eq]
  calc
    _ ≤ ‖prog.ambientReaders names basis w i‖*‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B₀*‖J‖ := mul_le_mul_of_nonneg_right bound (norm_nonneg _)
    _ ≤ B₀*(‖J‖+1) := mul_le_mul_of_nonneg_left (by linarith) posB.le

/-- Arbitrary smooth changes of material, raw and stress coordinates
are applied to the actual ambient covector before taking derivatives. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_ambient_pullback_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (order : ℕ) (chart : X → Z) (K U : Set X) (compact : IsCompact K) (opened : IsOpen U)
    (sub : K⊆U) (smooth : ContDiffOn ℝ order chart U) (inside : MapsTo chart U prog.region) :
    ∃ price : ℝ,0<price ∧ ∀ i : Index,∀ j≤order,∀ x∈K,
      ‖iteratedFDeriv ℝ j ((fun w => prog.ambientReaders names basis w i) ∘ chart) x‖≤price :=
  compactChartPullbackFiniteOrders order (fun i w => prog.ambientReaders names basis w i)
    (fun _ => chart) (fun _ => K) (fun _ => U) (fun _ => prog.region) (fun _ => compact)
    (fun _ => opened) (fun _ => sub) (fun _ => smooth) (fun _ => inside)
    (fun i => (prog.ambientReaders_smooth names basis href width spray hf hflag hsite hinner hsol gonto i).of_le (by simp))

/-- Spatial and stress jets at a fixed raw parameter are bounded on
a compact product before any particular raw parameter is selected. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_ambient_fixed_parameter_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (order : ℕ) (A : Set Parameter)
    (K : Set (ChartSpace×CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm))))
    (compactA : IsCompact A) (compactK : IsCompact K)
    (inside : ∀ p∈A,∀ x∈K,((p,x.1),x.2)∈prog.region) :
    ∃ price : ℝ,0<price ∧ ∀ i : Index,∀ j≤order,∀ p∈A,∀ x∈K,
      ‖iteratedFDeriv ℝ j (fun y : ChartSpace×CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm)) =>
        prog.ambientReaders names basis ((p,y.1),y.2) i) x‖≤price := by
  let join : Parameter×(ChartSpace×CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm))) → Z :=
    fun t => ((t.1,t.2.1),t.2.2)
  have smooth : ContDiff ℝ ∞ join :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  let U := join ⁻¹' prog.region
  have opened : IsOpen U := prog.opened.preimage smooth.continuous
  have mapped : MapsTo join U prog.region := fun _ h => h
  have sub : A ×ˢ K⊆U := fun t ht => inside t.1 ht.1 t.2 ht.2
  exact compactSmoothParameterFiniteOrdersOn order
    (fun i t => prog.ambientReaders names basis (join t) i) (fun _ => U) (fun _ => opened)
    (fun i => ((prog.ambientReaders_smooth names basis href width spray hf hflag hsite hinner hsol gonto i).comp
      smooth.contDiffOn mapped).of_le (by simp)) A K compactA compactK (fun _ => sub)


/-- One core supplies the original four lower bounds, the complete
Gaussian tensor jets, and the full physical coefficient jets together. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_ambient_gaussian_prices
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (order : ℕ) (K : Set Z) (compact : IsCompact K) (sub : K⊆prog.region) :
    ∃ κ price : ℝ,0<κ ∧ 0<price ∧
      (∀ w∈K,∃ hx : w.1∈P.rawSource,prog.floorAt w hx κ) ∧
      prog.gaussianJetBounds names basis coords order K price ∧
      ∀ i : Index,∀ j≤order,∀ w∈K,
        ‖iteratedFDeriv ℝ j (fun z => prog.ambientReaders names basis z i) w‖≤price := by
  obtain ⟨κ,A,hκ,hA,low,products⟩ := prog.compact_gaussian_prices_and_floors names basis coords
    width spray hf hflag hsite hinner hsol gonto order K compact sub
  obtain ⟨B,hB,coefficients⟩ := prog.compact_ambient_coefficient_jets names basis href width spray
    hf hflag hsite hinner hsol gonto order K compact sub
  refine ⟨κ,max A B,hκ,hA.trans_le (le_max_left _ _),low,?_,?_⟩
  · exact ⟨fun i j hj w hw => (products.1 i j hj w hw).trans (le_max_left _ _),
      fun j hj w hw => (products.2 j hj w hw).trans (le_max_left _ _)⟩
  · exact fun i j hj w hw => (coefficients i j hj w hw).trans (le_max_right _ _)

/-- Bound on both original covectors of a selected group at one lifted mark,
uniform over later orthonormal normal coordinates and funded-row orders. -/
def MaterialKernelPatch.RawSignedProgram.originalReaderBoundAt
    (w : Z) (j : Gamma) (cap : ℝ) : Prop :=
  ∃ hp : w.1∈P.rawSource,∀ i : Fin 2,
    ∀ {t k : ℕ} (later : Fin t ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin k))
      (frame : CriticalEmbedding.E k ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1),
      let e := P.gaussianNormalRead w.1.1 w.1.2 hp later frame (prog.u j w) (prog.right j w i)
      let J := ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).toContinuousLinearMap).prodMap
        (ContinuousLinearMap.id ℝ Amb)
      let actual := (P.gaussianAmbientReader w.1 hp later frame (prog.u j w) (prog.right j w i)).comp J
      ‖actual‖≤cap ∧ ∀ R : (CriticalEmbedding.E («D».beforePulse+1) × Amb) →L[ℝ] ℝ,
        (∀ z, R z = paidNormalCovector later e ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ) z.1) +
          weakNormalCovector later frame e ((Nrm (μ w.1.2).1.1).orthogonalProjectionOnto z.2)) →
        R=actual ∧ ‖R‖≤cap

end Program
end GaussianPatchProofs


section BufferedPrice

open scoped Matrix.Norms.Elementwise

local notation "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (Prod.fst (Prod.fst (μ x))))
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (Prod.fst (Prod.fst (μ x))))

def PaidGaussianReaderRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign : ℝ)
    (order : ℕ) (O : Set (Moving radius B)) (κ price bound : ℝ) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := (a,(P.rawRead (q,a)).2)
    let cmp := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,a) ha) imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b s)) cmp onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot (X := Cov) pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm F) (j : Fin (n/(17*96)))
        (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace)×CubicKernelCoordinates cmp.ker)),
        IsCompact K ∧ K⊆prog.region ∧ prog.gaussianCoreReadings g j v K κ ∧
          prog.gaussianJetBounds Names (NB imm μ) (TC μ) order K price ∧
          (∀ w∈K,prog.originalReaderBoundAt w j bound) ∧
          ∀ y∈O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
            P.movingStressMarkMap b q a ha imm w=y

def FiniteGaussianReaderRooms (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (order : ℕ) (r κ price bound : ℝ) : Prop :=
  ∃ count : ℕ,∃ O : Fin count → Set (Moving radius B),
    (∀ i,IsOpen (O i) ∧ ∃ low cap cost : ℝ,κ≤low ∧ cap≤price ∧ cost≤bound ∧
      PaidGaussianReaderRoom b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign order (O i) low cap cost) ∧
    ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ i,y∈O i

local notation "Room" ord:arg radius:arg B:arg imm:arg q:arg sign:arg order:arg O:arg κ:arg price:arg => PaidGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q sign order O κ price
local notation "Priced" ord:arg radius:arg B:arg imm:arg q:arg sign:arg order:arg O:arg κ:arg price:arg bound:arg => PaidGaussianReaderRoom b «D» raw z m
  ρ sf θ d ds ε δ C code g ord radius B imm q sign order O κ price bound
local notation "Atlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sign:arg order:arg r:arg κ:arg price:arg => FiniteGaussianRooms b «D» raw z m
  ρ sf θ d ds ε δ C code g ord radius B imm q p sign order r κ price
local notation "ReaderAtlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sign:arg order:arg r:arg κ:arg price:arg bound:arg => FiniteGaussianReaderRooms b «D» raw z m
  ρ sf θ d ds ε δ C code g ord radius B imm q p sign order r κ price bound

variable {«D» raw z m ρ sf θ d ds ε δ C code b g}
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)} {q p : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ} {order : ℕ} {sign r κ price : ℝ}

/-- The core and winning index are those of the given funded room. -/
theorem PaidGaussianRoom.with_original_reader_bound
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    {O : Set (Moving radius B)} (room : Room ord radius B imm q sign order O κ price) :
    ∃ bound>0,Priced ord radius B imm q sign order O κ price bound := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,jets,hit⟩ := room
  obtain ⟨bound,positive,pay⟩ := L.compact_original_polar_reader_price Names (NB imm μ) href
    width spray hf hflag hsite hinner hsol gonto K compact sub
  refine ⟨bound,positive,μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,jets,?_,hit⟩
  intro w hw
  obtain ⟨hp,_⟩ := pay w hw (j,0)
  refine ⟨hp,?_⟩
  intro i t k later frame e J actual
  obtain ⟨hp',bound'⟩ := pay w hw (j,i)
  have original := bound' later frame actual (fun _ => rfl)
  refine ⟨original.2,?_⟩
  intro R hR
  have other := bound' later frame R hR
  exact ⟨other.1.trans original.1.symm,other.2⟩

/-- The sum runs over the elected finite cover. Its members and their
stress lifts are the ones furnishing the spectral tests and jet prices. -/
theorem FiniteGaussianRooms.with_original_reader_bound
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (atlas : Atlas ord radius B imm q p sign order r κ price) :
    ∃ total>0,∀ bound≥total,ReaderAtlas ord radius B imm q p sign order r κ price bound := by
  classical
  obtain ⟨count,O,paid,cover⟩ := atlas
  have localPrice (i : Fin count) : ∃ low high cost : ℝ,
      κ≤low ∧ high≤price ∧ 0<cost ∧ Priced ord radius B imm q sign order (O i) low high cost := by
    obtain ⟨_,low,high,hl,hh,room⟩ := paid i
    obtain ⟨cost,hc,data⟩ := room.with_original_reader_bound href width spray hf hflag hsite hinner hsol gonto
    exact ⟨low,high,cost,hl,hh,hc,data⟩
  choose low high cost hl hh hc data using localPrice
  let total := 1+∑ i,cost i
  have nonneg : 0≤∑ i,cost i := Finset.sum_nonneg fun i _ => (hc i).le
  refine ⟨total,by dsimp [total]; linarith,?_⟩
  intro bound hbound
  refine ⟨count,O,?_,cover⟩
  intro i
  have le : cost i ≤ ∑ j,cost j :=
    Finset.single_le_sum (f := cost) (fun j _ => (hc j).le) (Finset.mem_univ i)
  have le' : cost i≤total := by dsimp [total]; linarith
  exact ⟨(paid i).1,low i,high i,cost i,hl i,hh i,le'.trans hbound,data i⟩

end BufferedPrice


section OriginalHistory

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i


open Endpoint CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (χ : RetainedSite n («D».beforePulse+1) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation "Reads" spray:arg q:arg => OriginalGaussianReads («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
  (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (χ := χ)
  (weight := weight) (weak := weak) (fields := fields) spray q


local notation "Stable" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y
local notation "Signed" B:arg imm:arg q:arg sign:arg y:arg => SignedGaussianDirection (b := b) (imm := imm) (radius := radius₁)
  (B := B) (q := q) (sign := sign) (ord := orderₚ) y
/-- The same buffered rotation buys one original polar-reader bound for both
signs. The bound precedes every pulse, row order and polar frame in its uses. -/
def BufferedGaussianReaderProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
          ∃ q∈U,∃ p∈U,extra p ∧ Regular B p imm ∧ Rotation B p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧ Reads spray p ∧
            MaterialPairRegular z (f := f) orderₚ radius₁ B p ∧
            (∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Stable B imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
              (lo := lowerₚ) (hi := upperₚ) radius₁ B,y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 → Signed B imm q sign y) ∧
            ∀ order : ℕ,∃ r κ cap bound : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<bound ∧
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B imm q p sign
                  order r κ cap bound

theorem BufferedGaussianProgram.with_original_reader_bound
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    {base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)} {sw : Fin 2 → M → ℝ}
    {cores supports : Site → Set M} {margin : ℝ}
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw cores supports d ds margin)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedGaussianReaderProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := program
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU origin
  obtain ⟨q,hq,p,hp,test,regular,rotation,energy,reads,pair,stable,signs,menus⟩ :=
    pick extra ae U openU origin
  refine ⟨q,hq,p,hp,test,regular,rotation,energy,reads,pair,stable,signs,?_⟩
  intro order
  obtain ⟨r,κ,cap,hr,hκ,hcap,menu⟩ := menus order
  have onto (k : PaidMark n M lowerₚ upperₚ) :
      Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ θ d ds δ C ε k) :=
    ((geom.choose_spec.2.2.1 k).1).1.1
  have pay (sg : ℝ) (hs : sg=1 ∨ sg= -1) :=
    (menu sg hs).with_original_reader_bound href (materialPulseInterval 4).2.1 spray hf hflag
      sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 onto
  obtain ⟨plus,hplus,payPlus⟩ := pay 1 (Or.inl rfl)
  obtain ⟨minus,hminus,payMinus⟩ := pay (-1) (Or.inr rfl)
  refine ⟨r,κ,cap,max plus minus,hr,hκ,hcap,hplus.trans_le (le_max_left _ _),?_⟩
  intro sg hs
  rcases hs with rfl | rfl
  · exact payPlus _ (le_max_left _ _)
  · exact payMinus _ (le_max_right _ _)

end OriginalHistory

#print axioms ambientPolarDerivative
#print axioms MaterialKernelPatch.gaussianAmbientReader_projected
#print axioms MaterialKernelPatch.gaussianAmbientReader_lift
#print axioms PaidGaussianRoom.with_original_reader_bound
#print axioms FiniteGaussianRooms.with_original_reader_bound
#print axioms BufferedGaussianProgram.with_original_reader_bound
#print axioms MaterialKernelPatch.gaussianAmbientReader_original_stress
#print axioms MaterialKernelPatch.gaussianAmbientReader_unique_original
#print axioms MaterialKernelPatch.gaussianAmbientReader_independent
#print axioms MaterialKernelPatch.gaussianAmbientFamily_lift
#print axioms MaterialKernelPatch.gaussianAmbientFamily_derivative
#print axioms MaterialKernelPatch.gaussianAmbientFamily_smoothAt
#print axioms MaterialKernelPatch.gaussianAmbientFamily_smoothOn
#print axioms MaterialKernelPatch.compact_ambient_family_jets
#print axioms MaterialKernelPatch.RawSignedProgram.ambientReaders_smooth
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_polar_reader_price
#print axioms MaterialKernelPatch.RawSignedProgram.compact_ambient_coefficient_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_ambient_pullback_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_ambient_fixed_parameter_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_ambient_gaussian_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress
open NativeStress.ElectedRows

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance reachedPacketObservationCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance rowoldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance rowoldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance rowoldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))


open CriticalEmbedding.Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open CriticalEmbedding.Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
section Complete

local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))

local notation "data₁" => strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
  let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i)

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (same : let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
    recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
        (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),
          basis x (EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ j))))

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x)
local notation "fullFrame" inv:max point:max => recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "time₁" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (pulse₁ x))
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i (Prod.fst v))
variable (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField)
  (parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "electedField" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (frameRawDecode (n:=n) parameter) time₁
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (frameRawDecode (n:=n) parameter) time₁ chartPoint
local notation "debit" => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "decode₀" => frameRawDecode (n := n) parameter
local notation "preCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse
local notation "obs" b:arg c:arg j:arg s:arg anchor:arg =>
  centeredShapeObservation b «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField spray parameter c
    data₁ graphCols graph₀ prior graphValid preCarry rp j s anchor

section GaussianRows
open GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open KernelTransport
open scoped Matrix.Norms.Elementwise
private local instance reachedGaussianFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × AngularPolynomial.Torus (n/20)
local notation "Par" => (Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "Cov" => Model →L[ℝ] ℝ
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × AngularPolynomial.Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4))))
    (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField μ}
  {old : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a₀ : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha₀ : (old,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
local notation "marked₀" => (a₀,Prod.snd (P.rawRead (old,a₀)))
local notation "cmp₀" => P.cubicCompression b old marked₀ (P.within_support (materialRawDecode old,a₀) ha₀) imm
local notation "forms₀" => materialCubicHeld (P.cubicOperator b marked₀)
local notation "reg₀" => Submodule.span ℝ (Set.range (P.cubicBeta marked₀))


/-- Apply the two actual continued right covectors of the winning group
to the complete reached spatial derivative. The raw parameter is literally
the chosen rotation parameter. Both the pulse and the angle come from the
same reached mark. -/
theorem MaterialKernelPatch.RawSignedProgram.priced_reached_rows
  {onto₀ : Surjective cmp₀} {stress₀ : (cmp₀).ker} {sign : ℝ}
  {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
  {F₀ : RegularSignedGroupFamily forms₀ cmp₀ onto₀ stress₀ sign plane reg₀ pivot
    (P.cubicBeta marked₀) (P.cubicMask marked₀) n}
  (prog : P.RawSignedProgram b old a₀ ha₀ imm F₀)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (price valPrice framePrice cap : ℝ)
    (hprice : 0≤price) (hval : 0≤valPrice) (hframe : 0≤framePrice)
    (readAll : ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy price valPrice framePrice)
    (a : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (group : Fin (n/(17*96)))
    (original : prog.originalReaderBoundAt ((parameter,a),ξ) group cap)
    (location : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      sprayMark ord₄ (μ a)=(x,angles₀ s x,pulse₁ x)) :
    ∃ hp : (parameter,a)∈P.rawSource,∀ l : Fin 2,
      let w := ((parameter,a),ξ)
      let e := P.gaussianNormalRead parameter a hp names (basis (μ a).1.1) (prog.u group w) (prog.right group w l)
      ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy e
        (cap*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)) := by
  rcases original with ⟨hp,prices⟩
  refine ⟨hp,?_⟩
  intro l w e
  let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
  let carrier := fun v : M => completeObservationMap names (Nrm v) (basis v)
  have src : (μ a).1.1=x := congrArg (fun v : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) => v.1) location
  let actual := (chartOutputCovector e).comp (carrier (μ a).1.1)
  have valued := (prices l names (basis (μ a).1.1)).2 actual
    (fun z => completeObservationMap_row names (Nrm (μ a).1.1) (basis (μ a).1.1) e z)
  have bounded : ‖(chartOutputCovector e).comp (carrier x)‖≤cap := by
    calc
      _ = ‖actual‖ := congrArg (fun k : M => ‖(chartOutputCovector e).comp (carrier k)‖) src.symm
      _ ≤ cap := valued.2
  exact ElectedFullJetReadAt.priced («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy price valPrice framePrice cap
    hprice hval hframe readAll e bounded

local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField
local notation "CoreMark" => PaidMark n M (materialPulseLower 4) (materialPulseUpper 4)

local notation "fullAt" j:arg b:arg c:arg pt:arg s:arg y:arg hy:arg P:arg A:arg L:arg => ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c pt s y hy P A L
local notation "paidAt" j:arg b:arg c:arg pt:arg s:arg y:arg hy:arg e:arg k:arg => ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c pt s y hy e k

/-- Read both winners on a given native unit stress through its actual
finite room. The same lifted point certifies the original spectral floor,
the stored jets, and the two priced full spatial readings. -/
theorem FiniteGaussianReaderRooms.reached_pair
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par) (sign : ℝ) (order : ℕ)
    (r κ jets total : ℝ) (hr : 0≤r)
    (menu : FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g ord₄ materialRad baseField
      imm old parameter sign order r κ jets total)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (price valPrice framePrice : ℝ)
    (hprice : 0≤price) (hval : 0≤valPrice) (hframe : 0≤framePrice)
    (full : fullAt j b c center s y hy price valPrice framePrice)
    (Y₀ : MovingMark) (unit : Y₀∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField)
    (rawEq : Y₀.val.1=parameter)
    (physical : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      (Y₀.val.2.1.proj,Y₀.val.2.2)=(x,angles₀ s x,pulse₁ x)) :
    ∃ (μ : ChartSpace → UnitMark)
      (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄ materialRad baseField μ)
      (a₀ : ChartSpace) (ha₀ : (old,a₀)∈P.rawSource),
    let m₀ := (a₀,(P.rawRead (old,a₀)).2)
    let cmp := P.cubicCompression b old m₀ (P.within_support (materialRawDecode old,a₀) ha₀) imm
    ∃ (onto : Surjective cmp) (τ₀ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b m₀)) cmp onto τ₀ sign plane
          (Submodule.span ℝ (Set.range (P.cubicBeta m₀))) (originalMaterialPivot pivot) (P.cubicBeta m₀) (P.cubicMask m₀) n)
        (L : P.RawSignedProgram b old a₀ ha₀ imm F) (i : Fin (n/(17*96))) (v : Fin 96 → ℝ)
        (K : Set ((Par×ChartSpace)×CubicKernelCoordinates cmp.ker))
        (low high : ℝ) (w : P.rawSource × CubicKernelCoordinates cmp.ker),
        κ≤low ∧ high≤jets ∧ IsCompact K ∧ K⊆L.region ∧ L.gaussianCoreReadings g i v K low ∧
        L.gaussianJetBounds (completeOutputOrder «D».beforePulse (n-1))
          (fun a => originalGaussianBasis (f:=f) imm (μ a).1.1) (fun a => originalGaussianTangent b (μ a).1.1)
          order K high ∧ (w.1.val,w.2)∈K ∧ P.movingStressMarkMap b old a₀ ha₀ imm w=Y₀ ∧
        ∃ hp : (parameter,w.1.val.2)∈P.rawSource,∀ l : Fin 2,
          let z₁ := ((parameter,w.1.val.2),w.2)
          let e := P.gaussianNormalRead parameter w.1.val.2 hp names (basis (μ w.1.val.2).1.1)
            (L.u i z₁) (L.right i z₁ l)
          paidAt j b c center s y hy e (total*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)) := by
  classical
  obtain ⟨count,O,paid,cover⟩ := menu
  have «near» : Y₀.val.1∈Metric.closedBall parameter r := by
    rw [rawEq,Metric.mem_closedBall,dist_self]
    exact hr
  obtain ⟨k,hk⟩ := cover Y₀ unit «near»
  obtain ⟨_,low,high,cost,hlow,hhigh,hcost,room⟩ := paid k
  obtain ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,i,v,K,compact,sub,core,jet,bound,hit⟩ := room
  obtain ⟨w,hw,eq⟩ := hit Y₀ hk
  refine ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,i,v,K,low,high,w,
    hlow,hhigh,compact,sub,core,jet,hw,eq,?_⟩
  have indexEq : w.1.val.1=parameter := (congrArg (fun z : MovingMark => z.val.1) eq).trans rawEq
  have place : sprayMark ord₄ (μ w.1.val.2)=(Y₀.val.2.1.proj,Y₀.val.2.2) :=
    congrArg (fun z : MovingMark => (z.val.2.1.proj,z.val.2.2)) eq
  have inCore : ((parameter,w.1.val.2),w.2)∈K := by rw [←indexEq]; exact hw
  obtain ⟨hp,estimate⟩ := bound _ inCore
  have common : L.originalReaderBoundAt ((parameter,w.1.val.2),w.2) i total := by
    refine ⟨hp,?_⟩
    intro l t j names frame e J actual
    have each := estimate l names frame
    refine ⟨each.1.trans hcost,?_⟩
    intro R hR
    have fee := each.2 R hR
    exact ⟨fee.1,fee.2.trans hcost⟩
  exact MaterialKernelPatch.RawSignedProgram.priced_reached_rows (prog:=L) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j c center s y hy price valPrice framePrice total
    hprice hval hframe full w.1.val.2 w.2 i common (place.trans physical)

end GaussianRows
end Complete
#print axioms MaterialKernelPatch.RawSignedProgram.priced_reached_rows
#print axioms FiniteGaussianReaderRooms.reached_pair
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
