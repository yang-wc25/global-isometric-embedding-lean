import CriticalEmbedding.Coefficients.NativeMarkedStressSections

/-! Original marked stress coordinates throughout the raw parameter
neighborhood. The base of each tensor, its kernel membership and the
parameter producing its compression are all part of the same point. -/

noncomputable section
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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private def movingTensorPack {M F R T : Type*} {E : M → Type*}
    (U : ∀ k : T × M × R, E k.2.1 → Prop)
    (k : T × M × R) (z : {v : E k.2.1 // U k v}) :
    {w : T × TotalSpace F E × R // U (w.1,w.2.1.proj,w.2.2) w.2.1.snd} :=
  ⟨(k.1,TotalSpace.mk' F (E := E) k.2.1 z.val,k.2.2),z.property⟩

private theorem movingTensorPack_decode {M F R T V : Type*} {E : M → Type*}
    (U : ∀ k : T × M × R, E k.2.1 → Prop)
    (k : T × M × R) (e : V ≃ {v : E k.2.1 // U k v})
    (read : {w : T × TotalSpace F E × R // U (w.1,w.2.1.proj,w.2.2) w.2.1.snd} → V)
    (left : ∀ v, read (movingTensorPack U k (e v)) = v)
    (y : {w : T × TotalSpace F E × R // U (w.1,w.2.1.proj,w.2.2) w.2.1.snd})
    (hit : k = (y.val.1,y.val.2.1.proj,y.val.2.2)) :
    movingTensorPack (F := F) U k (e (read y)) = y :=
  stress_decode_of_equiv (L := T × M × R) (K := fun t => {v : E t.2.1 // U t v})
    (movingTensorPack (F := F) U) (fun y => (y.val.1,y.val.2.1.proj,y.val.2.2))
    (fun y => ⟨⟨y.val.2.1.snd,y.property⟩,rfl⟩) k e read left y hit

private theorem continuous_in_open_chart {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Y Z) (f : X → Y) (inside : ∀ x,f x∈e.source)
    (g : X → Z) (cg : Continuous g) (rep : ∀ x,e (f x)=g x) : Continuous f := by
  have cont : Continuous (e.symm ∘ g) :=
    e.symm.continuousOn.comp_continuous cg (fun x => by
      rw [← rep x]
      exact e.map_source (inside x))
  have eq : e.symm ∘ g = f := by
    funext x
    exact (congrArg e.symm (rep x).symm).trans (e.left_inv (inside x))
  rw [eq] at cont
  exact cont

/- Relate the numerical chart to the actual tensor by specializing
the three linear equivalences only after the evaluation rule is proved. -/
private structure MovingFrameLaw {V K H : Type*} (frame : V ≃ K)
    (coord : K → H) (chart : V → H) : Prop where
  value : ∀ v, coord (frame v) = chart v

private theorem movingFrameLaw_linear {V A B K H : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid A] [Module ℝ A]
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid K] [Module ℝ K]
    (enc : A ≃ₗ[ℝ] V) (e : A ≃ₗ[ℝ] B) (native : B ≃ₗ[ℝ] K)
    (coord : K → H) (chart : V → H)
    (law : ∀ v, coord (native (e (enc.symm v))) = chart v) :
    MovingFrameLaw (enc.toEquiv.symm.trans (e.toEquiv.trans native.toEquiv)) coord chart :=
  ⟨law⟩

private theorem movingFrameLaw_injective {V K H : Type*}
    {frame : V ≃ K} {coord : K → H} {chart : V → H}
    (law : MovingFrameLaw frame coord chart) (mono : Injective coord) :
    Injective chart :=
  fun v w eq => frame.injective (mono ((law.value v).trans (eq.trans (law.value w).symm)))

private structure MovingDisplay {X V M R F T H : Type*} {E : M → Type*}
    (U : ∀ k : T × M × R, E k.2.1 → Prop)
    (pack : X × V → {w : T × TotalSpace F E × R // U (w.1,w.2.1.proj,w.2.2) w.2.1.snd})
    (place : X → T × M × R) (anchor : TotalSpace F E → H)
    (chart : X → V → H) (read : X → H → V) : Prop where
  foot : ∀ w, ((pack w).val.1,(pack w).val.2.1.proj,(pack w).val.2.2) = place w.1
  value : ∀ w, anchor (pack w).val.2.1 = chart w.1 w.2
  recover : ∀ w, read w.1 (anchor (pack w).val.2.1) = w.2
  decode : ∀ x (y : {w : T × TotalSpace F E × R // U (w.1,w.2.1.proj,w.2.2) w.2.1.snd}),
    place x = (y.val.1,y.val.2.1.proj,y.val.2.2) → pack (x,read x (anchor y.val.2.1)) = y

private theorem movingDisplay_of_frame {X V M R F T H : Type*} {E : M → Type*}
    (U : ∀ k : T × M × R, E k.2.1 → Prop) (place : X → T × M × R)
    (frame : ∀ x, V ≃ {v : E (place x).2.1 // U (place x) v})
    (anchor : TotalSpace F E → H) (coord : ∀ x, E (place x).2.1 → H)
    (chart : X → V → H) (read : X → H → V)
    (eval : ∀ x z, anchor (TotalSpace.mk' F (E:=E) (place x).2.1 z) = coord x z)
    (law : ∀ x, MovingFrameLaw (frame x) (fun z => coord x z.val) (chart x))
    (inv : ∀ x v, read x (chart x v) = v) :
    MovingDisplay U (fun w => movingTensorPack U (place w.1) (frame w.1 w.2))
      place anchor chart read := by
  have value (x : X) (v : V) :
      anchor (movingTensorPack U (place x) (frame x v)).val.2.1 = chart x v :=
    (eval x (frame x v).val).trans ((law x).value v)
  have left (x : X) (v : V) :
      read x (anchor (movingTensorPack U (place x) (frame x v)).val.2.1) = v :=
    (congrArg (read x) (value x v)).trans (inv x v)
  exact ⟨fun _ => rfl,fun w => value w.1 w.2,fun w => left w.1 w.2,fun x y mark =>
    movingTensorPack_decode (F:=F) U (place x) (frame x)
      (fun z => read x (anchor z.val.2.1)) (left x) y mark⟩

private theorem moving_product_section {X V M R T H BaseFiber : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace R] [TopologicalSpace T]
    [TopologicalSpace BaseFiber] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set (T × X)) (Q : T × BaseFiber × R → Prop)
    (base : BaseFiber → M) (cb : Continuous base) (mark : X → M × R)
    (pack : S × V → Subtype Q) (w : S × V) (op : IsOpen S)
    (sectionAt : LocalMarkSectionAt mark w.1.val.2)
    (hit : ((pack w).val.1,base (pack w).val.2.1,(pack w).val.2.2) =
      (w.1.val.1,mark w.1.val.2))
    (read : T × X → H →L[ℝ] V) (cr : ContinuousOn read S)
    (anchor : BaseFiber → H) (ca : ContinuousAt anchor (pack w).val.2.1)
    (recover : read w.1.val (anchor (pack w).val.2.1) = w.2)
    (decode : ∀ (t : S) (y : Subtype Q),
      (t.val.1,mark t.val.2) = (y.val.1,base y.val.2.1,y.val.2.2) →
        pack (t,read t.val (anchor y.val.2.1)) = y) :
    LocalMarkSectionAt pack w := by
  let foot := fun y : Subtype Q => (y.val.1,base y.val.2.1,y.val.2.2)
  have pr : Continuous (fun y : Subtype Q => y.val.2.1) :=
    continuous_snd.fst.comp continuous_subtype_val
  have co : Continuous foot := (continuous_fst.comp continuous_subtype_val).prodMk
    ((cb.comp pr).prodMk (continuous_snd.snd.comp continuous_subtype_val))
  have identitySection : LocalMarkSectionAt (id : T → T) w.1.val.1 :=
    ⟨id,continuousAt_id,rfl,Filter.Eventually.of_forall fun _ => rfl⟩
  have lift := local_section_on_open (Prod.map (id : T → T) mark) op w.1
    (identitySection.prod sectionAt)
  exact fixed_section_from_recovery pack (fun t : S => (t.val.1,mark t.val.2)) foot w lift co hit
    (fun t : S => read t.val)
    (cr.comp_continuous continuous_subtype_val (fun t => t.property))
    (fun y : Subtype Q => anchor y.val.2.1)
    (ContinuousAt.comp (f := fun y : Subtype Q => y.val.2.1) (x := pack w) ca pr.continuousAt)
    recover decode

private theorem moving_product_continuous {X M R T H F : Type*} {E : M → Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace R] [TopologicalSpace T]
    [TopologicalSpace H] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    (Q : T × TotalSpace F E × R → Prop) (pack : X → Subtype Q)
    (place : X → T × M × R) (cp : Continuous place)
    (hit : ∀ x, ((pack x).val.1,(pack x).val.2.1.proj,(pack x).val.2.2) = place x)
    (tr : Bundle.Trivialization F (TotalSpace.proj (F:=F) (E:=E))) (a : F ≃ₜ H)
    (inside : ∀ x, (place x).2.1 ∈ tr.baseSet)
    (chart : X → H) (cc : Continuous chart)
    (realize : ∀ x, a (tr (pack x).val.2.1).2 = chart x) :
    Continuous pack := by
  let tensor := fun x => (pack x).val.2.1
  have foot (x : X) : (tensor x).proj = (place x).2.1 :=
    congrArg (fun p : T × M × R => p.2.1) (hit x)
  have src (x : X) : tensor x ∈ tr.source := by
    apply tr.mem_source.mpr
    rw [foot x]
    exact inside x
  have rep (x : X) : tr (tensor x) = ((place x).2.1,a.symm (chart x)) :=
    Prod.ext ((tr.coe_fst (src x)).trans (foot x))
      (a.injective ((realize x).trans (a.apply_symm_apply _).symm))
  have ct : Continuous tensor := continuous_in_open_chart tr.toOpenPartialHomeomorph tensor src
    (fun x => ((place x).2.1,a.symm (chart x))) (cp.snd.fst.prodMk (a.symm.continuous.comp cc)) rep
  have footC : Continuous (fun x => ((pack x).val.1,(pack x).val.2.1.proj,(pack x).val.2.2)) := by
    rw [funext hit]
    exact cp
  exact (footC.fst.prodMk (ct.prodMk footC.snd.snd)).subtype_mk (fun x => (pack x).property)

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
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

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Marks" => PaidMark n M lo hi

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "SF" => SymmetricSquare Model

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

/-- Total marked space over rotations. The topology is induced from
the rotation, the genuine original stress bundle, and the physical
angular and closed pulse marks. -/
abbrev MovingOriginalStressMarks (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) :=
  {w : Parameter × (TotalSpace SF (fun x : M => Old x) × Angles × Icc lo hi) //
    w.2.1.snd∈chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      radius B (materialRawDecode (n := n) w.1) (w.2.1.proj,w.2.2)}

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance movingMarkFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation:max "MoveEquivAt" q:arg a:arg ha:arg p:arg x:arg hx:arg imm:arg =>
  ((P.graphFrameEquiv b q a ha imm).symm.trans
    (P.graphFrameEquiv b p x hx imm))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "NativeAt" x:arg => sprayMark ord (μ x)
local notation:max "Coords" q:arg a:arg ha:arg imm:arg => CubicKernelCoordinates (AtCompression q a ha imm).ker

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "Place" t:arg => ((t).1,sprayMark ord (μ ((t).2)))

/-- The central ordered coordinates are fixed while the original graph
and the original frame move with the raw parameter and material mark. -/
def MaterialKernelPatch.movingStressChart (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) :
    Coords q a ha imm →L[ℝ] StressModel :=
  let e₀ := P.graphFrameEquiv b q a ha imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  (P.kernelStressFrame t.1 t.2).comp (enc.symm.trans e₀.symm).toContinuousLinearEquiv.toContinuousLinearMap

set_option maxHeartbeats 1000000 in
theorem MaterialKernelPatch.movingStressChart_read (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) (ht : t∈P.rawSource)
    (v : Coords q a ha imm) :
    let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let e := MoveEquivAt q a ha t.1 t.2 ht imm
    let native := P.intrinsicStressAtMark b t.1 t.2 ht imm
    let hs := P.within_support (materialRawDecode (n := n) t.1,t.2) ht
    P.ambient t.2 hs (native (e (enc.symm v))).val=P.movingStressChart b q a ha imm t v :=
  P.kernelStressFrame_realizes b t.1 t.2 ht imm
    ((P.graphFrameEquiv b q a ha imm).symm
      ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm v))

set_option maxHeartbeats 650000 in
theorem MaterialKernelPatch.movingStressChart_smooth (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : ContDiffOn ℝ ∞ (P.movingStressChart b q a ha imm) P.rawSource := by
  have inc : ContDiffOn ℝ ∞ (fun t : Parameter×ChartSpace => P.inclusion t.2) P.rawSource :=
    P.inclusion_smooth.comp contDiffOn_snd (fun t ht => P.within_support (materialRawDecode (n := n) t.1,t.2) ht)
  have frames : ContDiffOn ℝ ∞ (fun t : Parameter×ChartSpace => P.kernelStressFrame t.1 t.2) P.rawSource :=
    inc.clm_comp (contDiffOn_const.clm_comp (contDiffOn_const.add (contDiffOn_const.clm_comp P.raw_submersion.2.1.fst)))
  exact frames.clm_comp contDiffOn_const

set_option maxHeartbeats 1000000 in
private theorem MaterialKernelPatch.movingStressChart_frame
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) (ht : t∈P.rawSource) :
    MovingFrameLaw (P.markTensorEquiv b q a ha t.1 t.2 ht imm)
      (fun Q => P.ambient t.2 (P.within_support (materialRawDecode (n := n) t.1,t.2) ht) Q.val)
      (P.movingStressChart b q a ha imm t) :=
  movingFrameLaw_linear
    (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker)
    (MoveEquivAt q a ha t.1 t.2 ht imm)
    (P.intrinsicStressAtMark b t.1 t.2 ht imm)
    (fun Q => P.ambient t.2 (P.within_support (materialRawDecode (n := n) t.1,t.2) ht) Q.val)
    (P.movingStressChart b q a ha imm t)
    (P.movingStressChart_read b q a ha imm t ht)

set_option maxHeartbeats 1000000 in
theorem MaterialKernelPatch.movingStressChart_injective (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) (ht : t∈P.rawSource) :
    Injective (P.movingStressChart b q a ha imm t) := by
  apply movingFrameLaw_injective (P.movingStressChart_frame b q a ha imm t ht)
  intro u v eq
  exact Subtype.ext ((P.ambient t.2 (P.within_support (materialRawDecode (n := n) t.1,t.2) ht)).injective eq)

def MaterialKernelPatch.movingStressRecovery (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) :
    StressModel →L[ℝ] Coords q a ha imm :=
  ProbeRetraction.retract (NativeNormalCoefficients.coordinatePairing StressModel) (P.movingStressChart b q a ha imm t)

set_option maxHeartbeats 650000 in
theorem MaterialKernelPatch.movingStressRecovery_smooth (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : ContDiffOn ℝ ∞ (P.movingStressRecovery b q a ha imm) P.rawSource := by
  intro t ht
  exact (ProbeRetraction.retract_smoothAt (NativeNormalCoefficients.coordinatePairing StressModel)
    NativeNormalCoefficients.coordinatePairing_pos (P.movingStressChart b q a ha imm)
    t ((P.movingStressChart_smooth b q a ha imm).contDiffAt (P.raw_submersion.1.mem_nhds ht))
    (P.movingStressChart_injective b q a ha imm t ht)).contDiffWithinAt

def MaterialKernelPatch.movingStressMarkMap (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : (P.rawSource × Coords q a ha imm) → Moving := fun w =>
  let t := w.1.val
  movingTensorPack (F := SF) (E := fun x : M => Old x) (T := Parameter) (R := Angles × Icc lo hi)
    (fun k v => v ∈ NativeKer radius B (materialRawDecode (n := n) k.1) k.2)
    (Place t) (P.markTensorEquiv b q a ha t.1 t.2 w.1.property imm w.2)

set_option maxHeartbeats 1000000 in
private theorem MaterialKernelPatch.movingStressMarkMap_display
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    MovingDisplay (F:=SF) (E:=fun u : M => Old u) (R:=Angles × Icc lo hi)
      (T:=Parameter) (X:=↥(P.rawSource)) (V:=Coords q a ha imm) (H:=StressModel)
      (fun k v => v ∈ NativeKer radius B (materialRawDecode (n := n) k.1) k.2)
      (P.movingStressMarkMap b q a ha imm) (fun t => Place t.val)
      P.originalStressAnchor (fun t => P.movingStressChart b q a ha imm t.val)
      (fun t => P.movingStressRecovery b q a ha imm t.val) :=
  movingDisplay_of_frame (F:=SF) (E:=fun u : M => Old u) (R:=Angles × Icc lo hi)
    (T:=Parameter) (X:=↥(P.rawSource)) (V:=Coords q a ha imm) (H:=StressModel)
    (fun k v => v ∈ NativeKer radius B (materialRawDecode (n := n) k.1) k.2)
    (fun t => Place t.val)
    (fun t => P.markTensorEquiv b q a ha t.val.1 t.val.2 t.property imm)
    P.originalStressAnchor
    (fun t => P.ambient t.val.2
      (P.within_support (materialRawDecode (n := n) t.val.1,t.val.2) t.property))
    (fun t => P.movingStressChart b q a ha imm t.val)
    (fun t => P.movingStressRecovery b q a ha imm t.val)
    (fun t => P.originalStressAnchor_apply t.val.2
      (P.within_support (materialRawDecode (n := n) t.val.1,t.val.2) t.property))
    (fun t => P.movingStressChart_frame b q a ha imm t.val t.property)
    (fun t => ProbeRetraction.retract_left (NativeNormalCoefficients.coordinatePairing StressModel)
      NativeNormalCoefficients.coordinatePairing_pos (P.movingStressChart b q a ha imm t.val)
      (P.movingStressChart_injective b q a ha imm t.val t.property))

set_option maxHeartbeats 750000 in
private theorem MaterialKernelPatch.movingStressMarkMap_anchor (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (w : P.rawSource × Coords q a ha imm) :
    P.originalStressAnchor (P.movingStressMarkMap b q a ha imm w).val.2.1 =
      P.movingStressChart b q a ha imm w.1.val w.2 := by
  exact (P.movingStressMarkMap_display b q a ha imm).value w

set_option maxHeartbeats 1000000 in
/-- Read back the numerical coordinate of every tensor in an admitted
moving chart, and in particular that of the center itself. -/
theorem MaterialKernelPatch.movingStressMarkMap_recover (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (w : P.rawSource × Coords q a ha imm) :
    let y := P.movingStressMarkMap b q a ha imm w
    P.movingStressRecovery b q a ha imm w.1.val (P.originalStressAnchor y.val.2.1)=w.2 := by
  exact (P.movingStressMarkMap_display b q a ha imm).recover w

set_option maxHeartbeats 1000000 in
/-- A base lift represents the whole original kernel above that base.
Both the tensor and its raw parameter agree, including at pulse endpoints. -/
theorem MaterialKernelPatch.movingStressMarkMap_decode (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : P.rawSource) (y : Moving) (hit : Place t.val=Foot y) :
    P.movingStressMarkMap b q a ha imm (t,P.movingStressRecovery b q a ha imm t.val (P.originalStressAnchor y.val.2.1))=y := by
  exact (P.movingStressMarkMap_display b q a ha imm).decode t y hit

set_option maxHeartbeats 1000000 in
/-- A genuine continuous local right section, joint in the physical
mark, tensor, and original raw parameter. -/
theorem MaterialKernelPatch.moving_stress_mark_section (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (w : P.rawSource × Coords q a ha imm) :
    LocalMarkSectionAt (P.movingStressMarkMap b q a ha imm) w := by
  let hs := P.within_support (materialRawDecode (n := n) w.1.val.1,w.1.val.2) w.1.property
  exact moving_product_section (X:=ChartSpace) (V:=Coords q a ha imm)
    (BaseFiber:=TotalSpace SF (fun x : M => Old x)) (M:=M) (T:=Parameter)
    (R:=Angles × Icc lo hi) (H:=StressModel) P.rawSource
    (fun y => y.2.1.snd ∈ NativeKer radius B (materialRawDecode (n := n) y.1)
      (y.2.1.proj,y.2.2))
    (TotalSpace.proj (F:=SF) (E:=fun x : M => Old x))
    (FiberBundle.continuous_proj SF (fun x : M => Old x))
    (fun x => NativeAt x) (P.movingStressMarkMap b q a ha imm) w P.raw_submersion.1
    (P.original_mark_section w.1.val.2 hs)
    ((P.movingStressMarkMap_display b q a ha imm).foot w)
    (P.movingStressRecovery b q a ha imm)
    (P.movingStressRecovery_smooth b q a ha imm).continuousOn P.originalStressAnchor
    (P.originalStressAnchor_continuousAt (P.movingStressMarkMap b q a ha imm w).val.2.1
      (P.anchor_mem w.1.val.2 hs))
    (P.movingStressMarkMap_recover b q a ha imm w)
    (P.movingStressMarkMap_decode b q a ha imm)

set_option maxHeartbeats 1000000 in
/-- Track each actual stress in the tensor bundle while moving the
raw parameter. No differentiability of a pulse inverse is needed. -/
theorem MaterialKernelPatch.movingStressMarkMap_continuous (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Continuous (P.movingStressMarkMap b q a ha imm) := by
  let X := P.rawSource × Coords q a ha imm
  let «π» := P.movingStressMarkMap b q a ha imm
  let t (w : X) := w.1.val
  let T := trivializationAt SF (fun x : M => Old x) P.anchor
  have ct : Continuous t := continuous_subtype_val.comp continuous_fst
  have supported (w : X) := P.within_support (materialRawDecode (n := n) (t w).1,(t w).2) w.1.property
  have cm : Continuous (fun w : X => μ (t w).2) := P.mark_smooth.continuousOn.comp_continuous ct.snd supported
  have pulse : Continuous (sprayPulse lo hi ord) := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)
  have marks : Continuous (fun w : X => NativeAt (t w).2) := cm.fst.fst.prodMk (cm.snd.prodMk (pulse.comp cm.fst.snd))
  have coords : Continuous (fun w : X => P.movingStressChart b q a ha imm (t w) w.2) :=
    ((P.movingStressChart_smooth b q a ha imm).continuousOn.comp_continuous ct (fun w => w.1.property)).clm_apply continuous_snd
  exact moving_product_continuous (X:=X) (T:=Parameter) (M:=M) (R:=Angles × Icc lo hi)
    (F:=SF) (E:=fun x : M => Old x) (H:=StressModel)
    (fun y => y.2.1.snd ∈ NativeKer radius B (materialRawDecode (n := n) y.1)
      (y.2.1.proj,y.2.2))
    «π» (fun w => Place (t w)) (ct.fst.prodMk marks)
    (P.movingStressMarkMap_display b q a ha imm).foot
    T P.anchor_model.toHomeomorph
    (fun w => P.anchor_mem (t w).2 (supported w))
    (fun w => P.movingStressChart b q a ha imm (t w) w.2) coords
    (P.movingStressMarkMap_anchor b q a ha imm)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.movingStressMarkMap_decode
#print axioms MaterialKernelPatch.moving_stress_mark_section
#print axioms MaterialKernelPatch.movingStressMarkMap_continuous

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
