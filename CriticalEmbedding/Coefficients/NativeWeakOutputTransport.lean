import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import CriticalEmbedding.Coefficients.NativeRightPairIndependence
import CriticalEmbedding.Coefficients.NativeInstalledCubicRows
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.NativeElectedPencilLifts
import CriticalEmbedding.Coefficients.NativeGaussianCoreJets
import CriticalEmbedding.Coefficients.NativeGaussianSuccessNeighborhood
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection

/-! A winning physical group in its elected room gives the true P04
shape, both right covectors, all left tensors, the full mixed normal
epimorphism and the prescribed stress sign in the terminal chart. -/

noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 185000
set_option backward.isDefEq.respectTransparency true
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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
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
open scoped Matrix.Norms.Elementwise

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "rawSiteₜ" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (rawSiteₜ P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)


section Program
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv
  materialPencilRead
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation:max "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "At" w:arg => rawSiteₜ P (w).1.1 (w).1.2
local notation:max "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation:max "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

private def weakDualOfCoefficients {r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W) : (Fin r→ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
  ∑ i : Fin r,(LinearMap.proj i).smulRight
    (innerSL ℝ (frame ((EuclideanSpace.basisFun (Fin r) ℝ) i))).toLinearMap

theorem weakNormalCovector_from_native {h p r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin h≃Fin p⊕(Unit⊕Fin r)) (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W)
    (row : StrongDual ℝ (CriticalEmbedding.E h)) :
    weakDualOfCoefficients frame (nativeWeakOutputRead names row)=weakNormalCovector names frame
      (fun i => row ((EuclideanSpace.basisFun (Fin h) ℝ) i)) := by
  simp only [weakDualOfCoefficients,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  rfl

/-- The mixed coefficient of a true right vector restricts on the named
weak block to its original physical covector. Both identifications use
the same full packet on every stress tensor. -/
theorem MaterialKernelPatch.gaussian_metric_weak_read
    (P : Patch ord radius B μ)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (sur : Surjective (Cmp P p x hx imm))
    (gonto : Surjective (Hold (sprayMark ord (μ x))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)

    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ A : Fibre,A≠0 → 0<metric A A) {c : M} (chart : (μ x).1.1∈(extChartAt IM c).source)
    (u : Cov) (v : rightAt (Forms P (rawSiteₜ P p x)) (Cmp P p x hx imm) u) :
    let hs := P.within_support (materialRawDecode p,x) hx
    let change := (P.cotangentReindex (rawSiteₜ P p x) hs).trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B (μ x) names frame p
    let shape := chartNamedShape j chart packet.toLinearMap
    let e := fun i => metricRowCoefficient metric shape (mixedStressCovector j (change u) (change v.val))
      ((EuclideanSpace.basisFun (Fin h) ℝ) i)
    e=P.gaussianNormalRead p x hx names frame u v.val ∧
      weakNormalCovector names frame e=P.physicalWeakReading b p (rawSiteₜ P p x) hs imm sur u v := by
  intro hs change packet shape e
  have tables := P.gaussian_full_shape_tables b width spray p x hx imm sur gonto names frame j metric positive
    chart u v.val v.property (fun _ => 0) b 0
  have named : e=P.gaussianNormalRead p x hx names frame u v.val := by
    funext i
    change metricRowCoefficient metric shape (mixedStressCovector j (change u) (change v.val))
      ((EuclideanSpace.basisFun (Fin _) ℝ) i)=_
    refine (congrArg (fun (rowAtBasis : StrongDual ℝ (CriticalEmbedding.E h)) =>
      rowAtBasis ((EuclideanSpace.basisFun (Fin h) ℝ) i)) tables.2.1).trans ?_
    simp [chartOutputCovector_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  obtain ⟨e',⟨rep,correct⟩,_⟩ := P.signed_weak_vector b width p (rawSiteₜ P p x) hs imm sur gonto spray names frame u v
  have rep' (Q : Old (μ x).1.1) :
      ∑ i,e' i*(packet Q) i=originalPolarRow (μ x).1.1
        (P.cotangentReindex (rawSiteₜ P p x) hs u) (P.cotangentReindex (rawSiteₜ P p x) hs v.val) Q := by
    have colEq (l : OldLine n) :
        gaussianValueColumn (f := f) ord radius B (μ x) p l =
          SliceCoordinates.electedSliceColumn (f := f) «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray
            (materialRawDecode (n := n) p) (fun _ => physicalPulseCoordinate width (sprayMark ord (μ x)).2.2)
            l (μ x).1.1 :=
      materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray (μ x) p l
    simp only [packet,gaussianValuePacket,colEq]
    exact rep Q
  have equal := P.gaussianNormalRead_unique b width spray p x hx imm sur gonto names frame u v.val e' rep'
  exact ⟨named,(congrArg (weakNormalCovector names frame) (named.trans equal)).trans correct⟩

private theorem weak_independent_at_group {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {J : Type*} {read : J × Fin 2 → B}
    (ind : LinearIndependent ℝ read) (j : J) (D₁ : A →ₗ[ℝ] B) (v : Fin 2 → A)
    (ident : ∀ i,D₁ (v i) = read (j,i)) : LinearIndependent ℝ v := by
  let idx : Fin 2 → J × Fin 2 := fun i => (j,i)
  have inj : Injective idx := fun _ _ h => congrArg Prod.snd h
  have eq : D₁ ∘ v = read ∘ idx := funext ident
  apply LinearIndependent.of_comp D₁
  rw [eq]
  exact ind.comp idx inj

variable {b} in
/-- The high group keeps its appointed pair of independent weak duals
when represented by P04's metric row on the complete terminal output. -/
theorem MaterialKernelPatch.RawSignedProgram.high_named_weak_independent
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := (originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot)) F) (w : Z) (within : w∈L.region)
    (hp : w.1∈P.rawSource) (group : Groups)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (gonto : Surjective (Hold (Mark w))) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)

    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ A : Fibre,A≠0 → 0<metric A A) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source) :
    let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hp
    let change := (P.cotangentReindex (At w) hs).trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B (μ w.1.2) names frame w.1.1
    let shape := chartNamedShape j chart packet.toLinearMap
    LinearIndependent ℝ (fun i : Fin 2 => nativeWeakOutputRead names
      (metricRowCoefficient metric shape (mixedStressCovector j (change (L.u group w)) (change (L.right group w i))))) := by
  intro hs change packet shape
  have rows := (L.physical w within).choose_spec
  have sur := rows.2.2.2.2.choose
  have member := rows.2.2.2.2.choose_spec.choose
  have hi := rows.2.2.2.2.choose_spec.choose_spec.1
  let v := fun i : Fin 2 => (⟨L.right group w i,member group i⟩ : rightAt (Forms P (At w)) (CmpAt w hp) (L.u group w))
  have eq (i : Fin 2) := (P.gaussian_metric_weak_read b width spray w.1.1 w.1.2 hp imm sur gonto names frame j metric
    positive chart (L.u group w) (v i)).2
  let cov := fun i => metricRowCoefficient metric shape
    (mixedStressCovector j (change (L.u group w)) (change (L.right group w i)))
  exact weak_independent_at_group hi group (weakDualOfCoefficients frame)
    (fun i => nativeWeakOutputRead names (cov i)) (fun i =>
      (weakNormalCovector_from_native names frame (cov i)).trans (eq i))

end Program
#print axioms weakNormalCovector_from_native
#print axioms MaterialKernelPatch.gaussian_metric_weak_read
#print axioms MaterialKernelPatch.RawSignedProgram.high_named_weak_independent
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
