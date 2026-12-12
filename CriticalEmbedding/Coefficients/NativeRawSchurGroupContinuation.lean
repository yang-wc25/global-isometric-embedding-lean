import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood
import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField

/-! Continue all signed Schur groups over the actual rotation, material
mark and tested stress. Choosing the lifts on operator space makes every
group coordinate constant along each fixed zeroth-reading fiber. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology


section RawBasisTransfer

variable {A B Idx : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

private theorem raw_basis_of_left_equivalence (e : A ≃ₗ[ℝ] B) (L : Submodule ℝ A) (R : Submodule ℝ B)
    (b : Module.Basis Idx ℝ L) (members : ∀ x,x∈L ↔ e x∈R) :
    ∃ c : Module.Basis Idx ℝ R,∀ i,(c i:B)=e (b i:A) := by
  have hit : L.map e.toLinearMap=R := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    constructor
    · rintro ⟨y,hy,eq⟩
      exact (members x).mp (e.injective eq ▸ hy)
    · intro h
      exact ⟨x,(members x).mpr h,rfl⟩
  let F := (L.equivMapOfInjective e.toLinearMap e.injective).trans (LinearEquiv.ofEq _ _ hit)
  refine ⟨b.map F,?_⟩
  intro i
  rw [Module.Basis.map_apply] <;> rfl

end RawBasisTransfer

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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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
end
attribute [local instance] oldNorm oldSpace oldFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

private abbrev rawContinuationPair (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (v : ((M × Icc (0:ℝ) 1) × Torus (n/20))) (p : Parameter) (i : Label) (j : Fin 2) : normalSpace (I := IM) f v.1.1 :=
  (normalSpace (I := IM) f v.1.1).orthogonalProjectionOnto
    (materialSpray (f := f) radius B (materialRawDecode (n := n) p) (spraySlow ord v.1) i
      (sprayTwoReads z v i j))

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance varyingGroupFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

/-- Exact invariance of the numerical group data at equal zeroth
material readings. The stress coefficient is held fixed in the
original ordered frame. The admissible window has the same invariance
relative to the elected raw chart. -/
def MaterialKernelPatch.fixedValueGroupData {K : Type*} (U : Set ((Parameter×ChartSpace)×K))
    (u : G → (Parameter×ChartSpace)×K → Cov) (r : G → (Parameter×ChartSpace)×K → Fin 2 → Cov)
    (l : G → (Parameter×ChartSpace)×K → Fin 96 → K) : Prop :=
  ∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
    (∀ i,rawContinuationPair z (f := f) ord radius B (μ x) p i 0 =
      rawContinuationPair z (f := f) ord radius B (μ x) p' i 0) →
    ∀ v,let c := ((p,x),v); let c' := ((p',x),v)
        (c∈U ↔ c'∈U) ∧ ∀ j,u j c=u j c' ∧ r j c=r j c' ∧ l j c=l j c'

/-- The conclusions concern the true compressed kernel at the new
rotation, including its entire ordered left basis. -/
def MaterialKernelPatch.rawSchurGroupAt (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) : Prop :=
  let s := MarkAt p x
  let k := sprayMark ord (μ x)
  let C' := AtCompression p x hx imm
  let W' := Forms b P s
  let e := P.varyingStressEquiv b q a ha p x hx imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let native := P.intrinsicStressAtMark b p x hx imm
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
  LinearIndependent ℝ (fun i : G×Fin 96 => native (e (enc.symm (l i.1 i.2)))) ∧
    (∀ Q v₁ v₂,pencilAt W' C' v₁ v₂ Q=HeldPencil.bilinear
      (Stress.referenceNormalSprayStressQuadratic IM M k.1) (native Q).val (cot v₁) (cot v₂)) ∧
    ∀ j,u j∈plane ∧ pivot.read (u j)=1 ∧
      0<sign*originalSquare (I := IM) k.1 (cot (u j)) (native (e (enc.symm v))).val ∧
      finrank ℝ (rightAt W' C' (u j))=96 ∧ (∀ i,r j i∈rightAt W' C' (u j)) ∧
      ∃ basis : Module.Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=e (enc.symm (l j i))

set_option maxHeartbeats 1600000 in
/-- The implicit-function selection is made on the space of pencil
operators before composition with the actual raw and material map.
This gives equality along zeroth-value fibers of every continued row,
without prescribing any first derivative of the rotation. -/
theorem MaterialKernelPatch.raw_signed_group_window
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let enc := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      let center : Zraw C₀ := ((q,a),enc τ)
      ∃ (U : Set (Zraw C₀)) (u : G → Zraw C₀ → Cov) (r : G → Zraw C₀ → Fin 2 → Cov)
        (l : G → Zraw C₀ → Fin 96 → CubicKernelCoordinates C₀.ker),
        IsOpen U ∧ center∈U ∧ P.fixedValueGroupData U u r l ∧
          (∀ j,u j center=(F.mark j).u ∧ (∀ i,r j center i=((F.mark j).rightPair i).val) ∧
            ∀ i,l j center i=enc ((F.mark j).leftVector i)) ∧
          (∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
            ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U) ∧
          ∀ w∈U,∃ hx : w.1∈P.rawSource,P.rawSchurGroupAt b q a ha w.1.1 w.1.2 hx imm w.2
            sign plane pivot (fun j => u j w) (fun j => r j w) (fun j => l j w) := by
  intro C₀ enc W₀ onto τ sign plane pivot F center
  let first : G := ⟨0,Nat.div_pos room (by decide)⟩
  have square := RegularSignedGroupFamily.square_at_group (W := W₀) (C := C₀) F first
  obtain ⟨A,sA,atA,actual,fixed⟩ := P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite
  let E := Cov →L[ℝ] Cov →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
  let op₀ : E := originalDirectionOperator W₀ C₀
  obtain ⟨V,u,r,l,openV,base,_,init,ss,groups⟩ :=
    RegularSignedGroupFamily.signed_neighborhood (W := W₀) (C := C₀) F square
      (id : E → E) op₀ univ isOpen_univ (mem_univ _) contDiffOn_id rfl
  let read (w : Zraw C₀) := (A w.1,w.2)
  let domain : Set (Zraw C₀) := P.rawSource ×ˢ univ
  have openD : IsOpen domain := P.raw_submersion.1.prod isOpen_univ
  have smRead : ContDiffOn ℝ ∞ read domain :=
    (sA.comp contDiffOn_fst (fun _ h => h.1)).prodMk contDiffOn_snd
  let U := domain ∩ read ⁻¹' V
  have openU : IsOpen U := smRead.continuousOn.isOpen_inter_preimage openD openV
  have middle : read center=(op₀,enc τ) := Prod.ext atA rfl
  have hcenter : center∈U := ⟨⟨ha,mem_univ _⟩,by change read center ∈ V; rw [middle]; exact base⟩
  have pull {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (h : E×CubicKernelCoordinates C₀.ker → H)
      (smooth : ContDiffOn ℝ ∞ h V) : ContDiffOn ℝ ∞ (h ∘ read) U :=
    smooth.comp (smRead.mono inter_subset_left) (fun _ hw => hw.2)
  refine ⟨U,fun j => u j ∘ read,fun j => r j ∘ read,fun j => l j ∘ read,openU,hcenter,?_,?_,?_,?_⟩
  · intro p p' x hp hp' same v c c'
    have eq : read c=read c' := Prod.ext (fixed p p' x hp hp' same) rfl
    refine ⟨⟨fun h => ⟨⟨hp',mem_univ _⟩,by change read c' ∈ V; rw [← eq]; exact h.2⟩,
      fun h => ⟨⟨hp,mem_univ _⟩,by change read c ∈ V; rw [eq]; exact h.2⟩⟩,?_⟩
    exact fun j => ⟨congrArg (u j) eq,congrArg (r j) eq,congrArg (l j) eq⟩
  · intro j
    simpa only [Function.comp_apply,middle] using init j
  · intro j
    exact ⟨pull _ (ss j).1,fun i => pull _ ((ss j).2.1 i),fun i => pull _ ((ss j).2.2 i)⟩
  · intro w hw
    have hx : w.1∈P.rawSource := hw.1.1
    refine ⟨hx,?_⟩
    intro s k C' W' e enc' native cot
    let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
    let H := HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
    have polar (Q : C'.ker) (u₁ v₁ : Cov) :
        pencilAt W' C' u₁ v₁ Q = H (native Q).val (cot u₁) (cot v₁) :=
      (P.toOriginalForm_apply b s hs Q.val u₁ v₁).trans
        (congrArg (packetPolarRow k.1 (cot u₁) (cot v₁))
          (P.nativeStressAtMark_eq_tensor b w.1.1 w.1.2 hx imm Q).symm)
    obtain ⟨ind,rows⟩ := groups (read w) hw.2
    let fwd := enc.symm.trans (e.trans native)
    have indNative := ind.map' fwd.toLinearMap (LinearMap.ker_eq_bot.mpr fwd.injective)
    refine ⟨indNative,polar,?_⟩
    intro j
    obtain ⟨inPlane,unit,positive,corank,right,basis,repr⟩ := rows j
    let u' := u j (read w)
    let T := A w.1 u'
    obtain ⟨kerEq,eval⟩ := actual w.1.1 w.1.2 hx u'
    have value (η : Cov) (Q : C₀.ker) :
        (cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (T η) Q=pencilAt W' C' u' η (e Q) := eval η Q
    let Q₀ := e (enc.symm w.2)
    have diag := (value u' (enc.symm w.2)).trans
      ((polar Q₀ u' u').trans (HeldPencil.bilinear_diagonal
        (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (native Q₀).val (cot u')))
    refine ⟨inPlane,unit,?_,?_,?_,?_⟩
    · exact lt_of_lt_of_eq positive (congrArg (fun t : ℝ => sign*t) diag)
    · exact (congrArg (fun R : Submodule ℝ Cov => finrank ℝ R) kerEq).symm.trans corank
    · intro i
      exact Eq.mp (congrArg (fun R : Submodule ℝ Cov => r j (read w) i ∈ R) kerEq) (right i)
    · let LT₀ := signedLeftReading (K := C₀.ker) T
      have relate (Q : C₀.ker) : Q∈LT₀.ker ↔ e Q∈leftAt W' C' u' := by
        have h : LT₀ Q = (kernelForm W' C').flip u' (e Q) :=
          LinearMap.ext fun η => value η Q
        exact ⟨fun h₀ => h.symm.trans h₀,fun h₀ => h.trans h₀⟩
      obtain ⟨out,back⟩ := raw_basis_of_left_equivalence e LT₀.ker
        (leftAt W' C' u') basis relate
      exact ⟨out,fun i => (back i).trans (congrArg e (repr i))⟩

end MaterialPatchProofs

#print axioms MaterialKernelPatch.raw_signed_group_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
