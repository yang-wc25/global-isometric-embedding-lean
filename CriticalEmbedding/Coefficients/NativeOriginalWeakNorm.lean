import CriticalEmbedding.Coefficients.NativeMovingSignedFloors
import CriticalEmbedding.Coefficients.NativeGaussianJointPacket

/-! Quantitative frame bounds in the prescribed stress metric and the original reference-normal space. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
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

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem compact_finite_probe_bound {X I Y : Type*} [TopologicalSpace X]
    [Fintype I] [NormedAddCommGroup Y] {K : Set X} (compact : IsCompact K)
    (samples : X → I → Y) (cont : ∀ j,ContinuousOn (fun w => samples w j) K) :
    ∃ T : ℝ,1 ≤ T ∧ ∀ w∈K,∀ j,‖samples w j‖ ≤ T := by
  have h : ContinuousOn samples K := continuousOn_pi.mpr cont
  obtain ⟨bound,hbound⟩ := compact.bddAbove_image h.norm
  refine ⟨max 1 bound,le_max_left _ _,?_⟩
  intro w hw j
  have component : ‖samples w j‖ ≤ ‖samples w‖ := norm_le_pi_norm (samples w) j
  exact component.trans ((hbound ⟨w,hw,rfl⟩).trans (le_max_right _ _))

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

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

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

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
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=basisArg) (P:=patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Pos" => Fin (finrank ℝ P.domain)

private def MaterialKernelPatch.ambientWeakProbe (p : Parameter×ChartSpace) (j : Pos) : Amb :=
  (P.gaussianJointPacket b p (P.primitive b p.2 (finBasis ℝ P.domain j))).2

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3000000 in
private theorem MaterialKernelPatch.ambientWeakProbe_smooth
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (j : Pos) :
    ContDiffOn ℝ ∞ (fun p => P.ambientWeakProbe b p j) P.rawSource := by
  have ready : MapsTo (Prod.snd : Parameter×ChartSpace → ChartSpace) P.rawSource P.support :=
    fun p hp => P.within_support (materialRawDecode (n := n) p.1,p.2) hp
  have atBasis : ContDiffOn ℝ ∞ (fun x => P.primitive b x (finBasis ℝ P.domain j)) P.support :=
    (P.primitive_smooth b).clm_apply contDiffOn_const
  exact ((P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol).clm_apply
    (atBasis.comp contDiffOn_snd ready)).snd

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3000000 in
private theorem MaterialKernelPatch.ambientWeakProbe_original (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (j : Pos) :
    let hs := P.within_support (materialRawDecode (n := n) p,x) hx
    let k := sprayMark ord (μ x)
    P.ambientWeakProbe b (p,x) j =
      (MC radius B (materialRawDecode (n := n) p) k (P.heldCoord x hs (finBasis ℝ P.domain j))).val := by
  intro hs k
  let v := μ x
  let co := originalStressCoordinates b (P.material_source x hs)
  let col (l : OldLine n) : FourEnergy →L[ℝ] normalSpace (I := IM) f v.1.1 :=
    (normalSpace (I := IM) f v.1.1).orthogonalProjectionOnto.comp
      (materialSpray (f := f) radius B (materialRawDecode (n := n) p) (spraySlow ord v.1) ((sprayLabel n).symm l))
  let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) v.2
  let T := P.heldCoord x hs (finBasis ℝ P.domain j)
  have restrict : R.domRestrict (Hold k).ker=(MC radius B (materialRawDecode (n := n) p) k).toLinearMap := by
    apply LinearMap.ext
    intro w
    simp only [materialCompression, SmallEndpoint.weak, SmallEndpoint.operator_coordinates] <;> rfl
  have probe : P.primitive b x (finBasis ℝ P.domain j) = co T.val :=
    P.primitive_original b x hs (finBasis ℝ P.domain j)
  have read : R T.val = MC radius B (materialRawDecode (n := n) p) k T :=
    DFunLike.congr_fun restrict T
  unfold MaterialKernelPatch.ambientWeakProbe MaterialKernelPatch.gaussianJointPacket
  rw [dif_pos hs,probe]
  change (R (co.symm (co T.val))).val=_
  rw [co.symm_apply_apply]
  exact congrArg Subtype.val read

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}


set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3000000 in
/-- The uniform probe cap is at least one, so dividing the table floor
by it preserves the other three lower bounds as well. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_weak_with_floors
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
      L.floorAt w hx κ ∧ ∃ (onto' : Surjective (C_at w hx)) (right : ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)),
        let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
        ∀ v : G×Fin 2 → ℝ,‖v‖=1 → κ≤‖(∑ i,v i • weak i).toContinuousLinearMap‖ := by
  classical
  let samples (w : Z) (j : Pos) := P.ambientWeakProbe b w.1 j
  have bounds := compact_finite_probe_bound compact samples (fun j =>
    ((P.ambientWeakProbe_smooth b spray hf hflag hsite hinner hsol j).comp
      contDiffOn_fst (fun w hw => (L.physical w (sub hw)).choose)).continuousOn)
  let T := bounds.choose
  have oneT : 1≤T := bounds.choose_spec.1
  have posT : 0<T := zero_lt_one.trans_le oneT
  have cap := bounds.choose_spec.2
  have sale := L.compact_floors width spray hf hflag hsite K compact sub
  let c := sale.choose
  have pc : 0<c := sale.choose_spec.1
  have low := sale.choose_spec.2
  have smaller : c/T ≤ c := div_le_self pc.le oneT
  refine ⟨c/T,div_pos pc posT,?_⟩
  intro w hw
  let hx := (low w hw).choose
  have floors := (low w hw).choose_spec
  have actual := (L.physical w (sub hw)).choose_spec
  have chart₀ := actual.2.2.2.2
  have sur := chart₀.choose
  have right := chart₀.choose_spec.choose
  have polar := chart₀.choose_spec.choose_spec.2
  refine ⟨hx,L.floorAt_mono smaller floors,sur,right,?_⟩
  intro weak v hv
  let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
  let probe (j : Pos) := MC radius B (materialRawDecode (n := n) w.1.1) (k₀ w) (P.heldCoord w.1.2 hs (finBasis ℝ P.domain j))
  have cap' (j : Pos) : ‖probe j‖≤T := by
    change ‖(probe j).val‖≤T
    have eq := P.ambientWeakProbe_original b width spray w.1.1 w.1.2 hx j
    change P.ambientWeakProbe b w.1 j=(probe j).val at eq
    rw [←eq]
    exact cap w hw j
  have same (i : G×Fin 2) (j : Pos) : L.weakValues w i j=weak i (probe j) := by
    let s := mark₀ w
    let Q := finBasis ℝ P.domain j
    refine (congrFun (actual.2.2.1 i) j).trans ?_
    refine Eq.trans ?_ (polar i (P.heldCoord w.1.2 hs Q)).symm
    exact P.materialForm_original b s hs Q (L.u i.1 w) (L.right i.1 w i.2)
  exact (div_le_iff₀ posT).mpr ((floors.2.2.1 v hv).trans
    (finite_probe_norm probe weak (L.weakValues w) same posT.le cap' v))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3000000 in
/-- The operator norms are on the actual reference-normal fibers. The
uniform upper bound for all basis probes comes from the smooth ambient
packet over the same compact core. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_weak_norm
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,∃ hx : w.1∈P.rawSource,
      let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
      ∃ (onto' : Surjective (C_at w hx)) (right : ∀ j i,L.right j w i∈rightAt (W_at w) (C_at w hx) (L.u j w)),
        let weak := fun i : G×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
        ∀ v : G×Fin 2 → ℝ,‖v‖=1 → κ≤‖(∑ i,v i • weak i).toContinuousLinearMap‖ := by
  have joint := L.compact_weak_with_floors width spray hf hflag hsite hinner hsol K compact sub
  let κ := joint.choose
  have hκ := joint.choose_spec.1
  have readings := joint.choose_spec.2
  refine ⟨κ,hκ,?_⟩
  intro w hw
  exact ⟨(readings w hw).choose,(readings w hw).choose_spec.2⟩

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.compact_weak_with_floors
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_weak_norm

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
