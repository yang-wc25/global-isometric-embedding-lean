import CriticalEmbedding.Coefficients.NativeProjectiveQuadraticHost
import CriticalEmbedding.Coefficients.NativeOriginalOrdinarySpectrum
import CriticalEmbedding.Coefficients.NativeTransportedOpening

/-! Ambient ordinary charts for the angular pencil of a winning material
group. The direction variable ranges over the full normalized cotangent
hyperplane. Both angular labels in the mixed test are physical covectors. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

/- A signed diagonal is continuous on the whole affine chart, before
choosing a material point or applying a change of covectors. -/
private theorem open_signed_pencil_guard {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [TopologicalSpace Y] (form : LinearMap.BilinForm ℝ X) (sign : ℝ)
    (shift : Y → X) (h : Continuous shift) :
    IsOpen {y | 0 < sign * form (shift y) (shift y)} := by
  let B : X →ₗ[ℝ] X →L[ℝ] ℝ := {
    toFun := fun x => (form x).toContinuousLinearMap
    map_add' := fun x y => ContinuousLinearMap.ext fun v => DFunLike.congr_fun (map_add form x y) v
    map_smul' := fun r x => ContinuousLinearMap.ext fun v => DFunLike.congr_fun (map_smul form r x) v }
  have cont : Continuous (fun y => sign * form (shift y) (shift y)) :=
    continuous_const.mul ((B.toContinuousLinearMap.continuous.comp h).clm_apply h)
  exact isOpen_Ioi.preimage cont

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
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

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation:max "TrueCov" w:arg => (TangentSpace IM (μ (w).1.2).1.1 →L[ℝ] ℝ)

/-- The measured high direction supplies the centered homogeneous chart.
Every point of the open ordinary sheet has the paid finite jet menu for
quadratics on the actual cotangent space at this mark. -/
def MaterialKernelPatch.RawSignedProgram.originalHostAt
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hx : w.1∈P.rawSource) (j : G) : Prop :=
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let u := L.u j w
  let cot := (Cot w hx).toContinuousLinearEquiv
  let τ' := (Native w hx) ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),
    let chart := (originalAngularChart pivot u gauge).trans cot
    let ang (x : pivot.read.ker) := chart (1,x)
    let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt W' C' (u+(x:Cov)))=2}
    IsOpen U ∧ 0∈U ∧ (0:pivot.read.ker)∈closure (U∩ordinary) ∧
      finrank ℝ (TrueCov w)=n ∧
      (∀ x∈U,0<sign*originalSquare (I := IM) k.1 (ang x) τ'.val) ∧
      (∀ x∈U∩ordinary,
        let actual := (rightAt W' C' (u+(x:Cov))).map cot.toLinearMap
        finrank ℝ actual=2 ∧
        (∀ η,η∈actual ↔ ∀ Q : K,packetPolarRow (n := n) (M := M) k.1 (ang x) η Q.val=0) ∧
        OriginalOrdinaryJetAt 96 chart ordinary U x) ∧
      (∀ O : Set pivot.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ (TrueCov w),Q≠0 → ∃ x∈O∩(U∩ordinary),Q (ang x)≠0) ∧
      ∀ O O' : Set pivot.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ (TrueCov w) (QuadraticForm ℝ (TrueCov w)),B≠0 →
          ∃ x∈O∩(U∩ordinary),∃ x'∈O'∩(U∩ordinary),B (ang x) (ang x')≠0

attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex

set_option backward.isDefEq.respectTransparency true in
theorem MaterialKernelPatch.RawSignedProgram.original_host_of_schur
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (sur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    L.originalHostAt w hx j := by
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let u := L.u j w
  let cot := (Cot w hx).toContinuousLinearEquiv
  let e := AtStress w hx
  let native := Native w hx
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  let polar (v v' : TrueCov w) (t : K) := packetPolarRow (n := n) (M := M) k.1 v v' t.val
  let sq (v : TrueCov w) (t : K) := originalSquare (I := IM) k.1 v t.val
  have material := (L.physical w hw).choose_spec.1
  have reading (Q : C'.ker) (v v' : Cov) :
      pencilAt W' C' v v' Q = polar (cot v) (cot v') (native Q) :=
    material.2.1 Q v v'
  have diag (t : K) (v : TrueCov w) : polar v v t = sq v t :=
    HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val v
  have high := material.2.2 j
  have gauge : pivot.read u = 1 := high.2.1
  have rank : finrank ℝ (rightAt W' C' u) = 96 := high.2.2.2.1
  have square₀ := RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := C₀) F j
  have square : finrank ℝ C'.ker=finrank ℝ Cov := e.finrank_eq.symm.trans square₀
  let chart := (originalAngularChart pivot u gauge).trans cot
  let shift : pivot.read.ker → Cov := fun x => u+(x:Cov)
  let «guard» := {x : pivot.read.ker | 0<sign*kernelForm W' C' τ' (shift x) (shift x)}
  have hsign := transportedOpening_positive_iff (V := TrueCov w) (K := ↥K)
    W' C' (Cot w hx) native polar reading sq diag τ' sign
  have hguard : IsOpen «guard» := open_signed_pencil_guard (kernelForm W' C' τ') sign shift
    (continuous_const.add pivot.read.ker.subtypeL.continuous)
  have zero : 0∈«guard» := by
    change 0<sign*kernelForm W' C' τ' (u+((0:pivot.read.ker):Cov)) (u+((0:pivot.read.ker):Cov))
    simpa only [Submodule.coe_zero,add_zero] using (hsign u).mpr high.2.2.1
  obtain ⟨U,oU,zU,inside,acc,jets,single,pair⟩ :=
    original_quadratic_host W' C' pivot u gauge cot Tang square (by decide : 4≤96) rank sur «guard» hguard zero
  have chartValue (x : pivot.read.ker) : chart (1,x)=cot (shift x) :=
    congrArg cot (originalAngularChart_affine pivot u gauge x)
  refine ⟨gauge,U,oU,zU,acc,originalCotangent_finrank (I := IM) b k.1,?_,?_,single,pair⟩
  · intro x hx'
    change 0<sign*originalSquare (I := IM) k.1 (chart (1,x)) (native τ').val
    rw [chartValue]
    exact (hsign _).mp (inside hx')
  · intro x hx'
    let R := rightAt W' C' (shift x)
    have rankTwo : finrank ℝ R=2 := hx'.2
    refine ⟨(R.equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.symm.trans rankTwo,?_,jets x hx'⟩
    intro η
    change η∈R.map cot.toLinearMap ↔ ∀ Q : K,polar (chart (1,x)) η Q = 0
    rw [chartValue]
    exact transportedOpening_right_iff (V := TrueCov w) (K := ↥K)
      W' C' (Cot w hx) native polar reading native.surjective (shift x) η

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.original_host_of_schur

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
