import CriticalEmbedding.Coefficients.NativeRegisteredSchurTuples
import CriticalEmbedding.Coefficients.NativeSignedWeakReaders

/-! The elected weak functionals at nearby marks are tested on a fixed
basis of the actual held domain. Their values there are the material
polar rows, smooth in the mark and the two continued directions. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section WeakCoordinates

variable {U Y I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]

def weakBasisRead (d : Basis I ℝ U) (T : U →ₗ[ℝ] Y) :
    Module.Dual ℝ Y →ₗ[ℝ] (I → ℝ) where
  toFun L i := L (T (d i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weakBasisRead_injective (d : Basis I ℝ U) (T : U →ₗ[ℝ] Y) (onto : Surjective T) :
    Injective (weakBasisRead d T) := by
  intro L L' h
  have all : L.comp T=L'.comp T := d.ext fun i => congrFun h i
  apply LinearMap.ext
  intro y
  obtain ⟨u,rfl⟩ := onto y
  exact DFunLike.congr_fun all u

theorem onto_of_same_kernel_dimension {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Y]
    (T : U →ₗ[ℝ] Y) (S : W →ₗ[ℝ] Y) (e : U ≃ₗ[ℝ] W) (k : T.ker ≃ₗ[ℝ] S.ker)
    (onto : Surjective T) : Surjective S := by
  have source := T.finrank_range_add_finrank_ker
  have target := S.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at source
  have d := e.finrank_eq
  have l := k.finrank_eq
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

/-- Testing on the transported held basis preserves independence on an
open neighborhood. The normal fiber enters only at the center. -/
private theorem independent_basis_values_near {Z J : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype I] [Fintype J]
    (d : Basis I ℝ U) (T : U →ₗ[ℝ] Y) (onto : Surjective T)
    (r : J → Module.Dual ℝ Y) (ind : LinearIndependent ℝ r)
    {A : Set Z} {z : Z} (op : IsOpen A) (hz : z ∈ A)
    (values : Z → J → I → ℝ) (base : ∀ j, weakBasisRead d T (r j) = values z j)
    (sm : ∀ j, ContDiffOn ℝ ∞ (fun w => values w j) A) :
    ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧ V ⊆ A ∧
      (∀ j, ContDiffOn ℝ ∞ (fun w => values w j) V) ∧
      ∀ w ∈ V, LinearIndependent ℝ (values w) := by
  let R := weakBasisRead d T
  have read : R ∘ r = values z := funext base
  have initial : LinearIndependent ℝ (values z) := by
    rw [← read]
    exact ind.map' R (LinearMap.ker_eq_bot.mpr (weakBasisRead_injective d T onto))
  let V := A ∩ {w | LinearIndependent ℝ (values w)}
  have opened : IsOpen V := (contDiffOn_pi.mpr sm).continuousOn.isOpen_inter_preimage op
    isOpen_setOfPred_linearIndependent
  exact ⟨V,opened,⟨hz,initial⟩,inter_subset_left,fun j => (sm j).mono inter_subset_left,fun _ h => h.2⟩

private theorem physical_basis_value {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (d : Basis I ℝ U) (e : U ≃ₗ[ℝ] V) (A : V →ₗ[ℝ] Y) (coord : W → Y) (f : U → W)
    (agrees : ∀ v, A v = coord (f (e.symm v))) (r : Module.Dual ℝ Y) (values : I → ℝ)
    (read : weakBasisRead d (A.comp e.toLinearMap) r = values) (i : I) :
    r (coord (f (d i))) = values i := by
  have h := congrFun read i
  change r (A (e (d i))) = values i at h
  rw [agrees,e.symm_apply_apply] at h
  exact h

end WeakCoordinates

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
local notation "IM" => 𝓘(ℝ,Model)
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
end
attribute [local instance] oldNorm oldSpace oldFinite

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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

local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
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

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance weakNeighborhoodFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

theorem MaterialKernelPatch.cubicCompression_onto_near (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression q a ha imm)) : Surjective (AtCompression q x hx imm) := by
  let sa := P.within_support (materialRawDecode (n := n) q,a) ha
  let sx := P.within_support (materialRawDecode (n := n) q,x) hx
  let e := (P.formEquiv b (MarkAt q a) sa).symm.trans (P.formEquiv b (MarkAt q x) sx)
  let chart (y : ChartSpace) (hy : (q,y)∈P.rawSource) :
      ModelKer P ≃ₗ[ℝ] (AtCompression q y hy imm).ker :=
    let h := P.registeredOrderedFrame_image b q (MarkAt q y) hy imm
    (LinearEquiv.ofInjective (P.registeredOrderedFrame b q (MarkAt q y) hy)
      h.1).trans (LinearEquiv.ofEq _ _ h.2)
  exact onto_of_same_kernel_dimension (AtCompression q a ha imm)
    (AtCompression q x hx imm) e ((chart a ha).symm.trans (chart x hx)) onto

section Family

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual polar readings are evaluated on every vector of the
fixed material held basis. The measured velocity at the varying
point belongs to the original rotation. -/
def MaterialKernelPatch.weakBasisValues (q : Parameter) (x : ChartSpace) (u v : Cov) :
    Fin (finrank ℝ P.domain) → ℝ :=
  fun j => P.cubicOperator b (MarkAt q x) (finBasis ℝ P.domain j) u v

theorem MaterialKernelPatch.weakBasisValues_read (q : Parameter) (x : ChartSpace)
    (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression q x hx imm)) (u : Cov)
    (v : rightAt (Forms b P (MarkAt q x)) (AtCompression q x hx imm) u) :
    let s := MarkAt q x
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    let C' := AtCompression q x hx imm
    let T := C'.comp (P.formEquiv b s hs).toLinearMap
    weakBasisRead (finBasis ℝ P.domain) T (weakReading (Forms b P s) C' onto u v)=
      P.weakBasisValues b q x u v.val := by
  intro s hs C' T
  funext k
  exact weakReading_apply (Forms b P s) C' onto u v (P.formEquiv b s hs (finBasis ℝ P.domain k))

set_option synthInstance.maxSize 4096 in
private theorem MaterialKernelPatch.weakBasisValues_smooth (q : Parameter)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (A : Set Z) (x : Z → ChartSpace) (u v : Z → Cov)
    (admitted : ∀ w∈A,(q,x w)∈P.rawSource)
    (xs : ContDiffOn ℝ ∞ x A) (us : ContDiffOn ℝ ∞ u A) (vs : ContDiffOn ℝ ∞ v A) :
    ContDiffOn ℝ ∞ (fun w => P.weakBasisValues b q (x w) (u w) (v w)) A := by
  have val := P.cubic_inputs b hf hflag hsite
  have rawSm : ContDiffOn ℝ ∞ (fun w => P.rawRead (q,x w)) A :=
    P.raw_submersion.2.1.comp (contDiffOn_const.prodMk xs) admitted
  have cub : ContDiffOn ℝ ∞ (fun w => P.cubicOperator b (MarkAt q (x w))) A :=
    val.2.1.comp (xs.prodMk rawSm.snd) (fun w hw => val.2.2.2.2 (q,x w) (admitted w hw))
  exact contDiffOn_pi.mpr fun i =>
    ((cub.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Z => finBasis ℝ P.domain i) A)).clm_apply us).clm_apply vs

/-- Shrink a neighborhood carrying nominated right directions only
once for all groups. Their true weak readings are linearly independent
on each original normal space. The complete fixed held-basis table is
smooth on the resulting neighborhood and equals their pullback. -/
theorem MaterialKernelPatch.weak_group_window
    (q : Parameter) (z₀ : Z) (A : Set Z) (op : IsOpen A) (hz : z₀∈A)
    (x : Z → ChartSpace) (admitted : ∀ w∈A,(q,x w)∈P.rawSource) (xs : ContDiffOn ℝ ∞ x A)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (u : G → Z → Cov) (r : G → Z → Fin 2 → Cov)
    (su : ∀ j,ContDiffOn ℝ ∞ (u j) A) (sr : ∀ j i,ContDiffOn ℝ ∞ (fun w => r j w i) A)
    (right : ∀ w (hw : w∈A) j i,r j w i∈rightAt (Forms b P (MarkAt q (x w)))
      (AtCompression q (x w) (admitted w hw) imm) (u j w)) :
    let a := x z₀
    let ha := admitted z₀ hz
    let C₀ := AtCompression q a ha imm
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀),
      LinearIndependent ℝ (fun i : G × Fin 2 => weakReading W₀ C₀ onto (u i.1 z₀) ⟨r i.1 z₀ i.2,right z₀ hz i.1 i.2⟩) →
        ∃ A' : Set Z,IsOpen A' ∧ z₀∈A' ∧ A'⊆A ∧
          (∀ i : G × Fin 2,ContDiffOn ℝ ∞ (fun w => P.weakBasisValues b q (x w) (u i.1 w) (r i.1 w i.2)) A') ∧
          ∀ w∈A',∃ hw : w∈A,∃ onto' : Surjective (AtCompression q (x w) (admitted w hw) imm),
            let h := P.within_support (materialRawDecode (n := n) q,x w) (admitted w hw)
            let s := MarkAt q (x w)
            let R := fun i : G × Fin 2 => P.physicalWeakReading b q s h imm onto' (u i.1 w)
              ⟨r i.1 w i.2,right w hw i.1 i.2⟩
            LinearIndependent ℝ R ∧ ∀ i k,R i (MC radius B (materialRawDecode (n := n) q) (sprayMark ord (μ (x w)))
              (P.heldCoord (x w) h (finBasis ℝ P.domain k)))=P.weakBasisValues b q (x w) (u i.1 w) (r i.1 w i.2) k := by
  intro a ha C₀ W₀ onto weak
  let vals (w : Z) (i : G × Fin 2) := P.weakBasisValues b q (x w) (u i.1 w) (r i.1 w i.2)
  have sm (i : G × Fin 2) : ContDiffOn ℝ ∞ (fun w => vals w i) A :=
    P.weakBasisValues_smooth b q hf hflag hsite A x (u i.1) (fun w => r i.1 w i.2) admitted xs (su i.1) (sr i.1 i.2)
  let f₀ := P.formEquiv b (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)
  obtain ⟨V,ov,mem,sub,regular,independentAt⟩ := independent_basis_values_near
    (finBasis ℝ P.domain) (C₀.comp f₀.toLinearMap) (onto.comp f₀.surjective)
    (fun i : G × Fin 2 => weakReading W₀ C₀ onto (u i.1 z₀) ⟨r i.1 z₀ i.2,right z₀ hz i.1 i.2⟩)
    weak op hz vals (fun i => P.weakBasisValues_read b q a ha imm onto (u i.1 z₀)
      ⟨r i.1 z₀ i.2,right z₀ hz i.1 i.2⟩) sm
  refine ⟨V,ov,mem,sub,regular,?_⟩
  intro w hw
  have hwA := sub hw
  have hx := admitted w hwA
  let s := MarkAt q (x w)
  let hs := P.within_support (materialRawDecode (n := n) q,x w) hx
  let C' := AtCompression q (x w) hx imm
  have onto' := P.cubicCompression_onto_near b q a ha (x w) hx imm onto
  let f' := P.formEquiv b s hs
  let R' := weakBasisRead (finBasis ℝ P.domain) (C'.comp f'.toLinearMap)
  let vec (i : G × Fin 2) : rightAt (Forms b P s) C' (u i.1 w) := ⟨r i.1 w i.2,right w hwA i.1 i.2⟩
  let λ' (i : G × Fin 2) := weakReading (Forms b P s) C' onto' (u i.1 w) (vec i)
  have eq (i : G × Fin 2) : R' (λ' i)=vals w i :=
    P.weakBasisValues_read b q (x w) hx imm onto' _ (vec i)
  have ind : LinearIndependent ℝ (R' ∘ λ') := by
    rw [show R' ∘ λ' = vals w from funext eq]
    exact independentAt w hw
  have independent := P.physicalWeakReading_independent b q s hs imm onto' (fun i : G × Fin 2 => u i.1 w) vec
    (LinearIndependent.of_comp R' ind)
  refine ⟨hwA,onto',independent,?_⟩
  intro i k
  exact physical_basis_value (finBasis ℝ P.domain) f' C' (P.normalCoord s imm)
    (fun t => MC radius B (materialRawDecode (n := n) q) (sprayMark ord (μ (x w)))
      (P.heldCoord (x w) hs t)) (fun _ => rfl) (λ' i) (vals w i) (eq i) k

end Family
end MaterialPatchProofs

#print axioms weakBasisRead
#print axioms weakBasisRead_injective
#print axioms onto_of_same_kernel_dimension
#print axioms MaterialKernelPatch.cubicCompression_onto_near
#print axioms MaterialKernelPatch.weakBasisValues
#print axioms MaterialKernelPatch.weakBasisValues_read
#print axioms MaterialKernelPatch.weak_group_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
