import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField
import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood
import CriticalEmbedding.Coefficients.NativeOriginalStressFrame

/-! Continue all signed Schur groups over the actual rotation, material
mark and tested stress. Choosing the lifts on operator space makes every
group coordinate constant along each fixed zeroth-reading fiber. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section RawSelection
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance selectionFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)
variable {hC : Surjective C} {τ : C.ker} {sign : ℝ} {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ}
  {β : J → X} {mask : J → ℝ} {n : ℕ}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "KCoord" => CubicKernelCoordinates C.ker
local notation "Kenc" => cubicKernelCoordinatesEquiv C.ker
local notation "DualEnc" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)
local notation "G" => Fin (n/(17*96))
local notation "Op" => originalDirectionOperator W C

private theorem selectOnRawPencil
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X) (A : Z → X →L[ℝ] (X →L[ℝ] Y))
    (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U)
    (sm : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op) :
    let c := (z,Kenc τ)
    ∃ (V : Set (Z×KCoord)) (u : G → Z×KCoord → X) (r : G → Z×KCoord → Fin 2 → X)
      (l : G → Z×KCoord → Fin 96 → KCoord),IsOpen V ∧ c∈V ∧ V⊆U×ˢuniv ∧
      (∀ y∈U,∀ y'∈U,A y=A y' → ∀ v,
        ((y,v)∈V ↔ (y',v)∈V) ∧ ∀ j,u j (y,v)=u j (y',v) ∧ r j (y,v)=r j (y',v) ∧ l j (y,v)=l j (y',v)) ∧
      (∀ j,u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
        ∀ i,l j c i=Kenc ((F.mark j).leftVector i)) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,LinearIndependent ℝ (fun i : G×Fin 96 => l i.1 w i.2) ∧
        ∀ j,u j w∈«D» ∧ pivot.read (u j w)=1 ∧
          0<sign*((DualEnc).symm (A w.1 (u j w) (u j w))) ((Kenc).symm w.2) ∧
          finrank ℝ (A w.1 (u j w)).ker=96 ∧ (∀ i,r j w i∈(A w.1 (u j w)).ker) ∧
          ∃ b : Basis (Fin 96) ℝ (signedLeftReading (A w.1 (u j w))).ker,
            ∀ i,(b i : C.ker)=(Kenc).symm (l j w i) := by
  intro c
  let OpSpace := X →L[ℝ] (X →L[ℝ] Y)
  obtain ⟨V,u,r,l,openV,base,_,init,ss,groups⟩ :=
    RegularSignedGroupFamily.signed_neighborhood (W := W) (C := C) F square
      (id : OpSpace → OpSpace) Op univ isOpen_univ (mem_univ _) contDiffOn_id rfl
  let read (w : Z × KCoord) := (A w.1,w.2)
  let domain : Set (Z × KCoord) := U ×ˢ univ
  have openD : IsOpen domain := op.prod isOpen_univ
  have smRead : ContDiffOn ℝ ∞ read domain :=
    (sm.comp contDiffOn_fst (fun _ h => h.1)).prodMk contDiffOn_snd
  let N := domain ∩ read ⁻¹' V
  have openN : IsOpen N := smRead.continuousOn.isOpen_inter_preimage openD openV
  have middle : read c = (Op,Kenc τ) := Prod.ext atCenter rfl
  have hcenter : c∈N := ⟨⟨hz,mem_univ _⟩,middle.symm ▸ base⟩
  have pull {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (h : OpSpace × KCoord → H)
      (smooth : ContDiffOn ℝ ∞ h V) : ContDiffOn ℝ ∞ (h ∘ read) N :=
    smooth.comp (smRead.mono inter_subset_left) (fun _ hw => hw.2)
  refine ⟨N, fun j => u j ∘ read, fun j => r j ∘ read, fun j => l j ∘ read,
    openN,hcenter,inter_subset_left,?_,?_,?_,?_⟩
  · intro y hy y' hy' eq v
    have same : read (y,v)=read (y',v) := Prod.ext eq rfl
    exact ⟨⟨fun h => ⟨⟨hy',mem_univ _⟩,same ▸ (show read (y,v) ∈ V from h.2)⟩,
      fun h => ⟨⟨hy,mem_univ _⟩,same.symm ▸ (show read (y',v) ∈ V from h.2)⟩⟩,
      fun j => ⟨congrArg (u j) same,congrArg (r j) same,congrArg (l j) same⟩⟩
  · intro j
    simpa only [Function.comp_apply,middle] using init j
  · intro j
    exact ⟨pull _ (ss j).1,fun i => pull _ ((ss j).2.1 i),fun i => pull _ ((ss j).2.2 i)⟩
  · exact fun w hw => groups (read w) hw.2

end RawSelection

section RawLeft
variable {A B «ι» : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

private theorem rawLeftBasis (e : A ≃ₗ[ℝ] B) (L : Submodule ℝ A) (R : Submodule ℝ B)
    (b : Basis «ι» ℝ L) (members : ∀ x,x∈L ↔ e x∈R) :
    ∃ c : Basis «ι» ℝ R,∀ i,(c i:B)=e (b i:A) := by
  have hit : L.map e.toLinearMap=R := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    constructor
    · rintro ⟨y,hy,eq⟩
      have same : y = x := e.injective eq
      exact (members x).mp (same ▸ hy)
    · intro h
      exact ⟨x,(members x).mpr h,rfl⟩
  let F := (L.equivMapOfInjective e.toLinearMap e.injective).trans (LinearEquiv.ofEq _ _ hit)
  refine ⟨b.map F,?_⟩
  intro i
  rw [Module.Basis.map_apply] <;> rfl

end RawLeft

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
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
    (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0 =
      materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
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
      ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=e (enc.symm (l j i))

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
  refine Exists.elim (P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite) ?_
  intro A spec
  have actual := spec.2.2.1
  have fixed := spec.2.2.2
  obtain ⟨U,u,r,l,openU,base,hsub,fiber,init,sm,groups⟩ :=
    selectOnRawPencil W₀ C₀ F square A (q,a) P.rawSource P.raw_submersion.1 ha spec.1 spec.2.1
  refine ⟨U,u,r,l,openU,base,?_,init,sm,?_⟩
  · exact fun p p' x hp hp' same v => fiber (p,x) hp (p',x) hp' (fixed p p' x hp hp' same) v
  · intro w hw
    have hx : w.1∈P.rawSource := (hsub hw).1
    refine ⟨hx,?_⟩
    intro s k C' W' e enc' native cot
    let σ := Stress.referenceNormalSprayStressQuadratic IM M k.1
    have polar (Q : C'.ker) (u v : Cov) :
        pencilAt W' C' u v Q = HeldPencil.bilinear σ (native Q).val (cot u) (cot v) :=
      (P.toOriginalForm_apply b s
        (P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx) Q.val u v).trans
        (congrArg (fun t => HeldPencil.bilinear σ t (cot u) (cot v))
          (P.nativeStressAtMark_eq_tensor b w.1.1 w.1.2 hx imm Q).symm)
    obtain ⟨ind,rows⟩ := groups w hw
    let fwd := enc.symm.trans (e.trans native)
    have indNative := ind.map' fwd.toLinearMap (LinearMap.ker_eq_bot.mpr fwd.injective)
    refine ⟨indNative,polar,?_⟩
    intro j
    obtain ⟨inPlane,unit,positive,corank,right,basis,repr⟩ := rows j
    let u' := u j w
    let T := A w.1 u'
    obtain ⟨kerEq,eval⟩ := actual w.1.1 w.1.2 hx u'
    have value (η : Cov) (Q : C₀.ker) :
        (cubicKernelCoordinatesEquiv _).symm (T η) Q=pencilAt W' C' u' η (e Q) := eval η Q
    have actualSign : 0<sign*kernelForm W' C' (e (enc.symm w.2)) u' u' :=
      (congrArg (fun t : ℝ => 0 < sign * t) (value u' (enc.symm w.2))).mp positive
    refine ⟨inPlane,unit,?_,kerEq ▸ corank,fun i => kerEq ▸ right i,?_⟩
    · let Q := e (enc.symm w.2)
      have sq := (polar Q u' u').trans (HeldPencil.bilinear_diagonal σ (native Q).val (cot u'))
      exact (congrArg (fun t : ℝ => 0 < sign * t) sq).mp actualSign
    · have relate (Q : C₀.ker) : Q∈(signedLeftReading (K := ↥C₀.ker) T).ker ↔ e Q∈leftAt W' C' u' := by
        constructor
        · intro h
          change (kernelForm W' C').flip u' (e Q)=0
          apply LinearMap.ext
          intro η
          exact (value η Q).symm.trans (DFunLike.congr_fun (show signedLeftReading (K := ↥C₀.ker) T Q=0 from h) η)
        · intro h
          change signedLeftReading (K := ↥C₀.ker) T Q=0
          apply LinearMap.ext
          intro η
          exact (value η Q).trans (DFunLike.congr_fun (show (kernelForm W' C').flip u' (e Q)=0 from h) η)
      obtain ⟨out,back⟩ := rawLeftBasis e (signedLeftReading (K := ↥C₀.ker) T).ker (leftAt W' C' u') basis relate
      exact ⟨out,fun i => (back i).trans (congrArg e (repr i))⟩

end MaterialPatchProofs

#print axioms MaterialKernelPatch.raw_signed_group_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
