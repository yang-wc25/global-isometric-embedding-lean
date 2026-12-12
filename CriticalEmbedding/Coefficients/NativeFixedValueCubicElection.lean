import CriticalEmbedding.ThirdBatch06.ContractionCoordinates
import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns
import CriticalEmbedding.SignedPencils.P04.PhysicalCubicElection

/-! Selection of successful real contraction minors in the original
raw rotations, on the exact fiber of all the first marked values. -/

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

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem smoothProjectedPair {X A V W I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fintype I] [Fintype J] (L : X → I → A →L[ℝ] V)
    (P : V →L[ℝ] W) (w : I → J → A) (smooth : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun x i j => P (L x i (w i j))) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact P.contDiff.comp (((contDiff_apply ℝ _ i).comp smooth).clm_apply contDiff_const)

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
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
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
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


open SignedPencils.P04 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd y))) : M×ℝ)
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

theorem materialPairRead_smooth (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (v : UnitMark) : ContDiff ℝ ∞ (materialPairRead z (f := f) ord radius B v) := by
  obtain ⟨_,smooth,_⟩ := spray
  have all : ContDiff ℝ ∞ (fun p : Parameter => (Ωat B radius ord) (materialRawDecode p) v.1) :=
    (smooth.comp ((materialRawDecode (n := n)).contDiff.contMDiff.prodMk contMDiff_const)).contDiff
  exact smoothProjectedPair _ (Nrm v.1.1).orthogonalProjectionOnto (sprayTwoReads z v) all

def materialMarkColumn (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (v : UnitMark) (q : Parameter) (l : OldLine n) : FourEnergy →L[ℝ] Nrm v.1.1 :=
  (Nrm v.1.1).orthogonalProjectionOnto.comp ((Ωat B radius ord) (materialRawDecode q) v.1 ((ℓ).symm l))

theorem materialMarkColumn_residual_eq (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (v : UnitMark) (p q : Parameter)
    (eq : ∀ i,materialPairRead z (f := f) ord radius B v p i 0=materialPairRead z (f := f) ord radius B v q i 0) :
    let col := materialMarkColumn (f := f) ord radius B v
    originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col p l).toLinearMap) v.2=
      originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col q l).toLinearMap) v.2 := by
  intro col
  apply LinearMap.ext
  intro Q
  simp only [originalFourierResidual_apply]
  apply Finset.sum_congr rfl
  intro l _
  apply congrArg (fun t : Nrm v.1.1 => _ • t)
  obtain ⟨j,rfl⟩ := (ℓ).surjective l
  simpa only [col,materialMarkColumn,terminalFourierVector,materialPairRead,sprayTwoReads,
    integerEnergyValue,Equiv.symm_apply_apply] using eq j

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd P.center)))))
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "Table" => (Fin 2 → Matrix (Fin 96) (Fin 96) ℝ)
local notation "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- For each fixed original mark and its entire signed set of groups,
one arbitrarily close global rotation leaves every first value
unchanged and opens the two tested minors in every group. -/
theorem MaterialKernelPatch.fixed_value_cubic_minors
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (regular : MaterialPairRegular z (f := f) ord radius B q)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (onto : Surjective (C₀ q s hs imm)) (τ : (C₀ q s hs imm).ker) (sign : ℝ) (S : Set Cov) {N : ℕ}
    (g : Fin N → SignedGroupMark (Forms s) (C₀ q s hs imm) τ sign S (P.cubicBeta s) (P.cubicMask s) 96)
    (free : LinearIndependent ℝ (fun i : Fin N × Fin 2 => (g i.1).reading onto i.2))
    (offset : Fin N × Fin 2 → Table) (U : Set Parameter) (hU : U∈𝓝 q) :
    let v := μ s.1
    let H := materialPairRead z (f := f) ord radius B v
    let Λ := fun i : Fin N × Fin 2 => P.physicalWeakReading b q s hs imm onto (g i.1).u ((g i.1).rightPair i.2)
    let col := fun i j => P.cubicMask s j • markedCubicColumn
      (fun k => kernelForm (Forms s) (C₀ q s hs imm) ((g i).leftVector k))
      (fun ν => ((g i).rightPair ν : Cov)) (P.cubicBeta s j)
    ∃ p∈U,(∀ j,H p j 0=H q j 0) ∧
      (let A := materialMarkColumn (f := f) ord radius B v
       originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (A p l).toLinearMap) v.2=
         originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (A q l).toLinearMap) v.2) ∧
      ∀ i : Fin N,let target := offset + maskedCubicReadings Λ col (fun j => H p j 1)
        let w := contractionReadings (fun ν σ => target (i,σ) ν)
        (w.2.map Complex.re).det≠0 ∧ (physicalEvaluationMinor w).det≠0 := by
  intro v H Λ col
  let bare (p : Parameter) := ((fun i : Label => H p i 0),maskedCubicReadings Λ col (fun i => H p i 1))
  have db := P.signed_cubic_raw_derivative b imm q s hs regular onto τ sign S g free
  have hBare : HasFDerivAt bare (fderiv ℝ bare q) q := db.1
  have smH := materialPairRead_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray v
  have hs0 (j : Fin 2) : ContDiff ℝ ∞ (fun p : Parameter => fun i : Label => H p i j) :=
    contDiff_pi.mpr (fun i => (contDiff_apply ℝ _ j).comp ((contDiff_apply ℝ _ i).comp smH))
  have sm : ContDiff ℝ ∞ bare := (hs0 0).prodMk ((maskedCubicReadings Λ col).contDiff.comp (hs0 1))
  let obs := fun t : Parameter => (0,offset)+bare (q+t)
  have rec : HasFDerivAt (fun t : Parameter => q+t) (ContinuousLinearMap.id ℝ Parameter) 0 :=
    (hasFDerivAt_id _).const_add q
  have d : HasFDerivAt obs (fderiv ℝ bare q) 0 := by
    have base := hBare.comp_of_eq 0 rec (add_zero q)
    simpa only [ContinuousLinearMap.comp_id] using base.const_add (0,offset)
  have smoothObs : ContDiff ℝ ∞ obs := contDiff_const.add (sm.comp (contDiff_const.add contDiff_id))
  have room : (fun t : Parameter => q+t) ⁻¹' U∈𝓝 0 :=
    (show Tendsto (fun t : Parameter => q+t) (𝓝 0) (𝓝 q) by simpa using rec.continuousAt.tendsto) hU
  obtain ⟨t,ht,first,tests⟩ := exists_simultaneous_physical_tables_at_fixed_values obs smoothObs.contDiffAt
    (d.fderiv.symm ▸ db.2) room
  have fixed (j : Label) : H (q+t) j 0=H q j 0 := by
    simpa [obs,bare] using congrFun first j
  exact ⟨q+t,ht,fixed,materialMarkColumn_residual_eq «D» raw z sf ds ord radius B v _ _ fixed,tests⟩

end MaterialPatchProofs
#print axioms materialPairRead_smooth
#print axioms materialMarkColumn_residual_eq
#print axioms MaterialKernelPatch.fixed_value_cubic_minors

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
