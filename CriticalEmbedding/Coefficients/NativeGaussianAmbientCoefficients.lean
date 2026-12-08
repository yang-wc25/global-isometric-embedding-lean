import CriticalEmbedding.Coefficients.NativeGaussianGroupRegularity
import CriticalEmbedding.Coefficients.NativeMovingGaussianPrices
import CriticalEmbedding.Coefficients.NativeElectedTransposeRead

/-! The full physical normal covector, extended to the fixed ambient packet by the actual normal projection. Arbitrary normal coordinates cancel before differentiating. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection D raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Read" => ambientRead D raw z sf ds
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver D.name
local notation "Sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z D.name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld D raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow D raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak D raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord v => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch D raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor D raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)



open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06

section Patch
variable {D raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)

local notation "Paid" => Fin (D.beforePulse+1) → ℝ
local notation "Obs" => (Paid × Amb)
local notation "MarkAt" p:arg x:arg => (x,(P.rawRead (p,x)).2)
local notation "AtCompression" p:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b p (MarkAt p x) (P.within_support (materialRawDecode p,x) hx) imm
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

/-- Both components come from the original full transpose solution.
The weak part is extended by the actual orthogonal normal projection. -/
def MaterialKernelPatch.gaussianAmbientReader (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov) : Obs →L[ℝ] ℝ :=
  let e := P.gaussianNormalRead p.1 p.2 hp names basis u v
  (paidNormalCovector names e).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Paid Amb) +
    (physicalWeakReader (f := f) (μ p.2).1.1 names basis e).comp (ContinuousLinearMap.snd ℝ Paid Amb)

/-- Normal projection changes neither the paid reading nor the
physical weak reading of this fixed packet covector. -/
theorem MaterialKernelPatch.gaussianAmbientReader_projected
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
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
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (Q : Primitives) :
    P.gaussianAmbientReader p hp names basis u v (P.gaussianJointPacket b p Q)=materialPencilRead b Q u v := by
  let mark := μ p.2
  let hs := P.within_support (materialRawDecode p.1,p.2) hp
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  let s := MarkAt p.1 p.2
  let k := sprayMark ord mark
  let cot := P.cotangentReindex s hs
  let col := materialMarkColumn (f := f) ord radius B mark p.1
  let R := originalFourierResidual D raw z sf ds mark.1.1 (fun j => (col j).toLinearMap) mark.2
  let e := P.gaussianNormalRead p.1 p.2 hp names basis u v
  obtain ⟨e',⟨rep,_⟩,_⟩ := P.signed_weak_vector b width p.1 s hs imm onto gonto spray names basis u ⟨v,right⟩
  have exactRow (T : Old mark.1.1) :
      ∑ i,e' i*completePacketOperator names basis (Hold k).toLinearMap R T i=
        originalPolarRow mark.1.1 (cot u) (cot v) T := by
    simpa only [R,col,materialMarkColumn_elected D raw z m ρ sf θ d ds ε δ C code width radius B spray] using rep T
  have same : e=e' := P.gaussianNormalRead_unique b width spray p.1 p.2 hp imm onto gonto names basis u v e' exactRow
  have packet : P.gaussianJointPacket b p Q=(Hold k (co.symm Q),(R (co.symm Q)).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs]
    rfl
  change paidNormalCovector names e (P.gaussianJointPacket b p Q).1+
    physicalWeakReader (f := f) mark.1.1 names basis e (P.gaussianJointPacket b p Q).2=_
  rw [packet,physicalWeakReader_on_normal,←completeNormalCoefficient_split,same,exactRow]
  exact (P.gaussianPrimitivePolar b p.2 hs Q u v).symm


/-- The same coefficient reads the original stress tensor itself.
The paid coordinates and weak normal component come from the full
original packet, before any coordinate basis is used to test it. -/
theorem MaterialKernelPatch.gaussianAmbientReader_original_stress
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (T : Old (μ p.2).1.1) :
    let hs := P.within_support (materialRawDecode p.1,p.2) hp
    let e := (chart_tangent_equiv (P.material_source p.2 hs)).choose
    let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
    let R := originalFourierResidual D raw z sf ds (μ p.2).1.1
      (fun j => (col j).toLinearMap) (μ p.2).2
    P.gaussianAmbientReader p hp names basis u v (Hold (sprayMark ord (μ p.2)) T,(R T).val)=
      originalPolarRow (μ p.2).1.1 (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) T := by
  intro hs e col R
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  have packet : P.gaussianJointPacket b p (co T)=
      (Hold (sprayMark ord (μ p.2)) T,(R T).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs]
    change (Hold (sprayMark ord (μ p.2)) (co.symm (co T)),(R (co.symm (co T))).val)=_
    rw [co.symm_apply_apply]
  have read := P.gaussianAmbientReader_lift b width spray p hp imm onto gonto names basis u v right (co T)
  rw [packet,P.gaussianPrimitivePolar] at read
  simpa only [co,LinearEquiv.symm_apply_apply] using read

/-- A physical full-transpose coefficient with the canonical normal
extension is unique.  This identifies a later stress construction
directly with the already priced ambient covector. -/
theorem MaterialKernelPatch.gaussianAmbientReader_unique_original
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u)
    (candidate : Obs →L[ℝ] ℝ)
    (normal : ∀ value : Obs, candidate (value.1,(Nrm (μ p.2).1.1).starProjection value.2)=candidate value)
    (read :
      let hs := P.within_support (materialRawDecode p.1,p.2) hp
      let e := (chart_tangent_equiv (P.material_source p.2 hs)).choose
      let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
      let R := originalFourierResidual D raw z sf ds (μ p.2).1.1
        (fun j => (col j).toLinearMap) (μ p.2).2
      ∀ T : Old (μ p.2).1.1,
        candidate (Hold (sprayMark ord (μ p.2)) T,(R T).val)=
          originalPolarRow (μ p.2).1.1 (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) T) :
    candidate=P.gaussianAmbientReader p hp names basis u v := by
  ext value
  let projected : Obs := (value.1,(Nrm (μ p.2).1.1).starProjection value.2)
  obtain ⟨Q,hQ⟩ := (P.gaussianJointPacket_image b width spray p hp imm onto gonto projected).mpr
    ((Nrm (μ p.2).1.1).orthogonalProjectionOnto value.2).property
  let hs := P.within_support (materialRawDecode p.1,p.2) hp
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  let T := co.symm Q
  let col := materialMarkColumn (f := f) ord radius B (μ p.2) p.1
  let R := originalFourierResidual D raw z sf ds (μ p.2).1.1
    (fun j => (col j).toLinearMap) (μ p.2).2
  have packet : P.gaussianJointPacket b p Q=
      (Hold (sprayMark ord (μ p.2)) T,(R T).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs]
    rfl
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
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r h' r' : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1)
    (names' : Fin h' ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r'))
    (basis' : CriticalEmbedding.E r' ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u v : Cov)
    (right : v∈rightAt (Forms (MarkAt p.1 p.2)) (AtCompression p.1 p.2 hp imm) u) :
    P.gaussianAmbientReader p hp names basis u v=P.gaussianAmbientReader p hp names' basis' u v := by
  ext value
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

section Program
variable {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {onto : Surjective (AtCompression q a ha imm)}
  {τ : (AtCompression q a ha imm).ker} {sign : ℝ} {plane : Submodule ℝ Cov}
  {pivot : CubicWitnessPivot Cov ℝ}
  {F : RegularSignedGroupFamily (Forms (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
    (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n}
  (prog : P.RawSignedProgram b q a ha imm F)
  {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)

local notation "Gamma" => Fin (n/(17*96))
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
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
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (i : Index) : ContDiffOn ℝ ∞ (fun w => prog.ambientReaders names basis w i) prog.region := by
  let joint (w : Z) := P.gaussianJointPacket b w.1
  let polar (w : Z) := ((materialPencilRead b).flip (prog.u i.1 w)).flip (prog.right i.1 w i.2)
  let read (w : Z) := prog.ambientReaders names basis w i
  have physical (w : Z) (hw : w∈prog.region) :
      ∃ hx : w.1∈P.rawSource,Surjective (AtCompression w.1.1 w.1.2 hx imm) ∧
        prog.right i.1 w i.2∈rightAt (Forms (MarkAt w.1.1 w.1.2))
          (AtCompression w.1.1 w.1.2 hx imm) (prog.u i.1 w) := by
    obtain ⟨hx,_,_,_,_,onto',right,_⟩ := prog.physical w hw
    exact ⟨hx,onto',right i.1 i.2⟩
  have smoothF := P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol
  have base : ContMDiffOn 𝓘(ℝ,ChartSpace) IM ∞ (fun x => (μ x).1.1) P.support :=
    contMDiff_fst.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn P.mark_smooth)
  have normal : ContDiffOn ℝ ∞ (fun p : Parameter×ChartSpace =>
      (Nrm (μ p.2).1.1).starProjection) P.rawSource :=
    ((smooth_immersion_normal_projection (I := IM) f href imm).comp_contMDiffOn base).contDiffOn.comp
      contDiffOn_snd (fun p hp => P.within_support (materialRawDecode p.1,p.2) hp)
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply smoothAt_of_basis_evaluation
  intro value
  let target (w : Z) : Obs := (value.1,(Nrm (μ w.1.2).1.1).starProjection value.2)
  have near := prog.opened.mem_nhds hy
  obtain ⟨hx,e0,_⟩ := physical y hy
  have sj : ContDiffAt ℝ ∞ joint y :=
    (smoothF.contDiffAt (P.raw_submersion.1.mem_nhds hx)).comp y contDiffAt_fst
  have sl : ContDiffAt ℝ ∞ polar y := by
    apply smoothAt_of_basis_evaluation
    intro Q
    exact (contDiffAt_const.clm_apply ((prog.smooth i.1).1.contDiffAt near)).clm_apply
      (((prog.smooth i.1).2.1 i.2).contDiffAt near)
  have st : ContDiffAt ℝ ∞ target y := contDiffAt_const.prodMk
    (((normal.contDiffAt (P.raw_submersion.1.mem_nhds hx)).comp y contDiffAt_fst).clm_apply contDiffAt_const)
  apply smooth_image_polar_reading joint polar target (fun w => read w value) y sj sl st
  · filter_upwards [near] with w hw
    obtain ⟨hp,ep,_⟩ := physical w hw
    have dim (x : ChartSpace) : finrank ℝ (Nrm (μ x).1.1)=finrank ℝ (CriticalEmbedding.E r) :=
      (basis x).toLinearEquiv.finrank_eq.symm
    simp only [joint,P.gaussianJointPacket_rank b width spray w.1 hp imm ep (gonto _),
      P.gaussianJointPacket_rank b width spray y.1 hx imm e0 (gonto _),dim,le_refl]
  · filter_upwards [near] with w hw
    obtain ⟨hp,ep,_⟩ := physical w hw
    exact (P.gaussianJointPacket_image b width spray w.1 hp imm ep (gonto _) (target w)).mpr
      ((Nrm (μ w.1.2).1.1).orthogonalProjectionOnto value.2).property
  · filter_upwards [near] with w hw
    intro Q eq
    obtain ⟨hp,ep,right⟩ := physical w hw
    let reader := P.gaussianAmbientReader w.1 hp names (basis w.1.2) (prog.u i.1 w) (prog.right i.1 w i.2)
    calc
      read w value=reader value := by simp only [read,MaterialKernelPatch.RawSignedProgram.ambientReaders,dif_pos hp]
      _=reader (target w) := (P.gaussianAmbientReader_projected w.1 hp names (basis w.1.2)
        (prog.u i.1 w) (prog.right i.1 w i.2) value).symm
      _=reader (joint w Q) := congrArg reader eq.symm
      _=polar w Q := P.gaussianAmbientReader_lift b width spray w.1 hp imm ep (gonto _)
        names (basis w.1.2) (prog.u i.1 w) (prog.right i.1 w i.2) right Q

/-- One compact bound controls every paid and ambient-normal coefficient
operator and every joint derivative through the requested order. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_ambient_coefficient_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (order : ℕ) (K : Set Z) (compact : IsCompact K) (sub : K⊆prog.region) :
    ∃ price : ℝ,0<price ∧ ∀ i : Index,∀ j≤order,∀ w∈K,
      ‖iteratedFDeriv ℝ j (fun z => prog.ambientReaders names basis z i) w‖≤price :=
  compactChartFiniteOrders order (fun i w => prog.ambientReaders names basis w i)
    (fun _ => K) (fun _ => prog.region) (fun _ => compact) (fun _ => prog.opened) (fun _ => sub)
    (fun i => (prog.ambientReaders_smooth names basis href width spray hf hflag hsite hinner hsol gonto i).of_le (by simp))

/-- Arbitrary smooth changes of material, raw and stress coordinates
are applied to the actual ambient covector before taking derivatives. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_ambient_pullback_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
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
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (order : ℕ) (A : Set Parameter)
    (K : Set (ChartSpace×CubicKernelCoordinates (AtCompression q a ha imm).ker))
    (compactA : IsCompact A) (compactK : IsCompact K)
    (inside : ∀ p∈A,∀ x∈K,((p,x.1),x.2)∈prog.region) :
    ∃ price : ℝ,0<price ∧ ∀ i : Index,∀ j≤order,∀ p∈A,∀ x∈K,
      ‖iteratedFDeriv ℝ j (fun y => prog.ambientReaders names basis ((p,y.1),y.2) i) x‖≤price := by
  let join : Parameter×(ChartSpace×CubicKernelCoordinates (AtCompression q a ha imm).ker) → Z :=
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
    (coords : (x : ChartSpace) → Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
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


end Program
end Patch

#print axioms MaterialKernelPatch.gaussianAmbientReader_original_stress
#print axioms MaterialKernelPatch.gaussianAmbientReader_unique_original
#print axioms MaterialKernelPatch.gaussianAmbientReader_independent
#print axioms MaterialKernelPatch.RawSignedProgram.ambientReaders_smooth
#print axioms MaterialKernelPatch.RawSignedProgram.compact_ambient_coefficient_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_ambient_pullback_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_ambient_fixed_parameter_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_ambient_gaussian_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
