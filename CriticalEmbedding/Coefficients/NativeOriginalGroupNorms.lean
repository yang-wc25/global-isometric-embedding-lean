import CriticalEmbedding.Coefficients.NativeMovingSignedFloors
import CriticalEmbedding.Coefficients.NativeGaussianJointPacket

/-! Quantitative frame bounds in the prescribed stress metric and the original reference-normal space. -/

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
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
local notation "Pressed" ord v => (Hold (sprayMark ord v)).ker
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

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ s.1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "AtMark" t:arg => sprayMark ord (μ t)


local notation "Pos" => Fin (finrank ℝ P.domain)

private def MaterialKernelPatch.ambientWeakProbe (p : Parameter×ChartSpace) (j : Pos) : Amb :=
  (P.gaussianJointPacket b p (P.primitive b p.2 (finBasis ℝ P.domain j))).2

private theorem MaterialKernelPatch.ambientWeakProbe_smooth
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (j : Pos) :
    ContDiffOn ℝ ∞ (fun p => P.ambientWeakProbe b p j) P.rawSource := by
  have ready : MapsTo (Prod.snd : Parameter×ChartSpace → ChartSpace) P.rawSource P.support :=
    fun p hp => P.within_support (materialRawDecode p.1,p.2) hp
  have smooth := (P.primitive_smooth b).comp contDiffOn_snd ready
  exact ((P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol).clm_apply
    (smooth.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Parameter×ChartSpace => finBasis ℝ P.domain j) _))).snd

private theorem MaterialKernelPatch.ambientWeakProbe_original (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (j : Pos) :
    let hs := P.within_support (materialRawDecode p,x) hx
    let k := sprayMark ord (μ x)
    P.ambientWeakProbe b (p,x) j =
      (MC radius B (materialRawDecode p) k (P.heldCoord x hs (finBasis ℝ P.domain j))).val := by
  intro hs k
  let v := μ x
  let co := originalStressCoordinates b (P.material_source x hs)
  let col := materialMarkColumn (f := f) ord radius B v p
  let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) v.2
  let T := P.heldCoord x hs (finBasis ℝ P.domain j)
  have restrict : R.domRestrict (Hold k).ker=(MC radius B (materialRawDecode p) k).toLinearMap := by
    simpa only [R,col,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using
      electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray (materialRawDecode p)
        (fun _ => k.2.2) k.1 v.2
  unfold MaterialKernelPatch.ambientWeakProbe MaterialKernelPatch.gaussianJointPacket
  rw [dif_pos hs,P.primitive_original b x hs]
  change (R (co.symm (co T.val))).val=_
  rw [co.symm_apply_apply]
  exact congrArg Subtype.val (DFunLike.congr_fun restrict T)

private theorem finite_probe_norm {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype I] [Fintype J]
    (probe : J → X) (weak : I → Module.Dual ℝ X) (row : I → J → ℝ)
    (same : ∀ i j,row i j=weak i (probe j)) {B : ℝ} (hB : 0≤B) (cap : ∀ j,‖probe j‖≤B) (v : I → ℝ) :
    ‖∑ i,v i • row i‖ ≤ ‖(∑ i,v i • weak i).toContinuousLinearMap‖*B := by
  let W := (∑ i,v i • weak i).toContinuousLinearMap
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg W) hB)).mpr
  intro j
  have value : (∑ i,v i • row i) j = W (probe j) := by
    change (∑ i,v i • row i) j = (∑ i,v i • weak i) (probe j)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,LinearMap.sum_apply,LinearMap.smul_apply,same]
  rw [value]
  exact (W.le_opNorm (probe j)).trans (mul_le_mul_of_nonneg_left (cap j) (norm_nonneg W))

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

/-- The norm is the one induced by the prescribed metric on genuine
stress tensors, even as their base point and kernel change. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_left_energy
    (L : P.RawSignedProgram b q a ha imm F) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
      let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
      let frame := fun i : G×Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv _).symm (L.left i.1 w i.2)))).val
      ∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤stressMetricForm g (k₀ w).1 (∑ i,t i • frame i) (∑ i,t i • frame i) := by
  classical
  let A := G×Fin 96
  let sphere := Metric.sphere (0 : A → ℝ) 1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : CompactSpace sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := K×sphere
  let π := P.movingStressMarkMap b q a ha imm
  let point (w : K) : P.rawSource := ⟨w.val.1,(L.physical w.val (sub w.property)).choose⟩
  let coeff (y : X) := ∑ i : A,y.2.val i • L.left i.1 y.1.val i.2
  have cp : Continuous point := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have cl (i : A) : Continuous (fun y : X => L.left i.1 y.1.val i.2) :=
    ((L.smooth i.1).2.2 i.2).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_fst) (fun y => sub y.1.property)
  have cc : Continuous coeff := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul (cl i)
  let tensor (y : X) := (π (point y.1,coeff y)).val.2.1
  have ct : Continuous tensor := continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp
    ((P.movingStressMarkMap_continuous b q a ha imm).comp ((cp.comp continuous_fst).prodMk cc))))
  let energy (y : X) := stressMetricForm g (tensor y).proj (tensor y).snd (tensor y).snd
  have ce : Continuous energy := (originalStressEnergy_continuous g).comp ct
  have pos (y : X) : 0<energy y := by
    apply stressMetricForm_pos
    intro zero
    let w := y.1.val
    let hx := (point y.1).property
    let e := (cubicKernelCoordinatesEquiv (C₀).ker).symm.trans ((P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm).trans
      (P.nativeStressAtMark b w.1.1 w.1.2 hx imm))
    have van : e (coeff y)=0 := Subtype.ext zero
    have scalar : coeff y=0 := e.injective (van.trans e.map_zero.symm)
    have ind : LinearIndependent ℝ (fun i : A => L.left i.1 w i.2) :=
      LinearIndependent.of_comp e.toLinearMap (L.physical w (sub y.1.property)).choose_spec.1.1
    have gone : y.2.val=0 := funext ((Fintype.linearIndependent_iff.mp ind) y.2.val scalar)
    have unit : ‖y.2.val‖=1 := by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using y.2.property
    rw [gone,norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨κ,hκ,low⟩ := compact_positive_reading (univ:Set X) isCompact_univ energy ce.continuousOn (fun y _ => pos y)
  refine ⟨κ,hκ,?_⟩
  intro w hw
  let z₀ : K := ⟨w,hw⟩
  let src := point z₀
  refine ⟨src.property,?_⟩
  intro e nat frame t ht
  let t₀ : sphere := ⟨t,by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using ht⟩
  let map := (cubicKernelCoordinatesEquiv (C₀).ker).symm.trans (e.trans nat)
  have tensorEq : (tensor (z₀,t₀)).snd=∑ i,t i • frame i := by
    let lin := (NativeKer radius B (materialRawDecode w.1.1) (k₀ w)).subtype.comp map.toLinearMap
    change lin (∑ i : A,t i • L.left i.1 w i.2)=∑ i,t i • frame i
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => lin.map_smul _ _
  have h := low (z₀,t₀) (mem_univ _)
  change κ≤stressMetricForm g (k₀ w).1 (tensor (z₀,t₀)).snd (tensor (z₀,t₀)).snd at h
  rwa [tensorEq] at h

/-- The operator norms are on the actual reference-normal fibers. The
uniform upper bound for all basis probes comes from the smooth ambient
packet over the same compact core. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_weak_norm
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hx
      ∃ (onto' : Surjective (C_at w hx)) (right : ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)),
        let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
        ∀ v : G×Fin 2 → ℝ,‖v‖=1 → κ≤‖(∑ i,v i • weak i).toContinuousLinearMap‖ := by
  classical
  let samples (w : Z) (j : Pos) := P.ambientWeakProbe b w.1 j
  have cont : ContinuousOn samples K := continuousOn_pi.mpr fun j =>
    ((P.ambientWeakProbe_smooth b spray hf hflag hsite hinner hsol j).comp
      contDiffOn_fst (fun w hw => (L.physical w (sub hw)).choose)).continuousOn
  obtain ⟨bound,hbound⟩ := compact.bddAbove_image cont.norm
  let T := max 1 bound
  have posT : 0<T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cap (w : Z) (hw : w∈K) (j : Pos) : ‖samples w j‖≤T := by
    have component := (pi_norm_le_iff_of_nonneg (norm_nonneg (samples w))).mp le_rfl j
    exact component.trans ((hbound ⟨w,hw,rfl⟩).trans (le_max_right _ _))
  obtain ⟨c,pc,low⟩ := compact_synthesis_floor K compact L.weakValues
    (fun i => ((contDiffOn_pi.mp L.smoothWeak) i).continuousOn.mono sub)
    (fun w hw => (L.physical w (sub hw)).choose_spec.2.1)
  refine ⟨c/T,div_pos pc posT,?_⟩
  intro w hw
  let hx := (L.physical w (sub hw)).choose
  have actual := (L.physical w (sub hw)).choose_spec
  obtain ⟨sur,right,ind,polar⟩ := actual.2.2.2.2
  refine ⟨hx,sur,right,?_⟩
  intro weak v hv
  let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hx
  let probe (j : Pos) := MC radius B (materialRawDecode w.1.1) (k₀ w) (P.heldCoord w.1.2 hs (finBasis ℝ P.domain j))
  have cap' (j : Pos) : ‖probe j‖≤T := by
    change ‖(probe j).val‖≤T
    have eq := P.ambientWeakProbe_original b width spray w.1.1 w.1.2 hx j
    change P.ambientWeakProbe b w.1 j=(probe j).val at eq
    rw [←eq]
    exact cap w hw j
  have same (i : G×Fin 2) (j : Pos) : L.weakValues w i j=weak i (probe j) := by
    let s := mark₀ w
    let C' := C_at w hx
    let W' := W_at w
    let read := P.formEquiv b s hs
    let vec : rightAt W' C' (L.u i.1 w) := ⟨_,right i.1 i.2⟩
    let λ' := weakReading W' C' sur (L.u i.1 w) vec
    have coord := congrFun (P.weakBasisValues_read b w.1.1 w.1.2 hx imm sur (L.u i.1 w) vec) j
    change λ' (C' (read (finBasis ℝ P.domain j)))=P.weakBasisValues b w.1.1 w.1.2 (L.u i.1 w) (L.right i.1 w i.2) j at coord
    refine (congrFun (actual.2.2.1 i) j).trans (coord.symm.trans ?_)
    change λ' (C' (read (finBasis ℝ P.domain j)))=λ' (P.normalCoord s imm (probe j))
    simp only [C',MaterialKernelPatch.cubicCompression,MaterialKernelPatch.formCompression,
      LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,read,LinearEquiv.symm_apply_apply,probe,s]
  exact (div_le_iff₀ posT).mpr ((low w hw v hv).trans (finite_probe_norm probe weak (L.weakValues w) same posT.le cap' v))

/-- The four numerical inequalities and both original geometric norms
hold on the same compact set with a single strictly positive constant. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_group_norms
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
      let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
      let frame := fun i : G×Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv _).symm (L.left i.1 w i.2)))).val
      let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hx
      L.floorAt w hx κ ∧
        (∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤stressMetricForm g (k₀ w).1 (∑ i,t i • frame i) (∑ i,t i • frame i)) ∧
        ∃ (onto' : Surjective (C_at w hx)) (right : ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)),
          let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
          ∀ t : G×Fin 2 → ℝ,‖t‖=1 → κ≤‖(∑ i,t i • weak i).toContinuousLinearMap‖ := by
  obtain ⟨a₀,p₀,floors⟩ := L.compact_floors width spray hf hflag hsite K compact sub
  obtain ⟨a₁,p₁,energy⟩ := L.compact_original_left_energy g K compact sub
  obtain ⟨a₂,p₂,dual⟩ := L.compact_original_weak_norm width spray hf hflag hsite hinner hsol K compact sub
  let κ := min a₀ (min a₁ a₂)
  have le₀ : κ≤a₀ := min_le_left _ _
  have le₁ : κ≤a₁ := (min_le_right _ _).trans (min_le_left _ _)
  have le₂ : κ≤a₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ,lt_min p₀ (lt_min p₁ p₂),?_⟩
  intro w hw
  obtain ⟨hx,bound⟩ := floors w hw
  obtain ⟨hx₁,low₁⟩ := energy w hw
  obtain ⟨hx₂,sur,right,low₂⟩ := dual w hw
  refine ⟨hx,L.floorAt_mono le₀ bound,fun t ht => le₁.trans (low₁ t ht),sur,right,?_⟩
  intro weak t ht
  exact le₂.trans (low₂ t ht)

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_left_energy
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_weak_norm
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_group_norms

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
