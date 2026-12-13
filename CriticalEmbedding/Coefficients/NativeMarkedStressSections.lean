import CriticalEmbedding.Coefficients.NativeOriginalStressFrame

/-! Passage to open neighborhoods in the original space of physical
marked stresses. This space is the actual stress total space with
the torus and closed-pulse variables and the kernel condition. -/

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

/-- Every point over the selected mark has a coordinate.  Reading a packed
point recovers that coordinate, so packing the reading recovers the point. -/
theorem stress_decode_of_equiv {L Y V : Type*} {K : L → Type*}
    (pack : ∀ k, K k → Y) (foot : Y → L)
    (cover : ∀ y, ∃ z : K (foot y), pack (foot y) z = y)
    (k : L) (e : V ≃ K k) (read : Y → V)
    (left : ∀ v, read (pack k (e v)) = v)
    (y : Y) (hit : k = foot y) :
    pack k (e (read y)) = y := by
  have atK : ∃ z : K k, pack k z = y :=
    Eq.mpr (congrArg (fun t => ∃ z : K t, pack t z = y) hit) (cover y)
  obtain ⟨z,hz⟩ := atK
  let f (v : V) := pack k (e v)
  have hv : f (e.symm z) = y :=
    (congrArg (pack k) (e.apply_symm_apply z)).trans hz
  have back : read y = e.symm z :=
    (congrArg read hv.symm).trans (left (e.symm z))
  exact (congrArg f back).trans hv

/- Compare the inverse formula while all three linear equivalences are
variables. The graph of a concrete material compression is very large.
The physical specialization below checks only the parameters of this
proposition, never a reduction of the composite inverse at a tensor. -/
private structure TensorReadback {V K H : Type*} (frame : V ≃ K)
    (coord : K → H) (read : H → V) : Prop where
  inverse : ∀ z, read (coord z) = frame.symm z

private theorem tensorReadback_linear {V A B K H : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid A] [Module ℝ A]
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid K] [Module ℝ K]
    (enc : A ≃ₗ[ℝ] V) (e : A ≃ₗ[ℝ] B) (native : B ≃ₗ[ℝ] K)
    (coord : K → H) (read : H → V)
    (law : ∀ z, read (coord z) = enc (e.symm (native.symm z))) :
    TensorReadback (enc.toEquiv.symm.trans (e.toEquiv.trans native.toEquiv)) coord read :=
  ⟨law⟩

private def fixedTensorPack {M F R : Type*} {E : M → Type*}
    (U : ∀ k : M × R, E k.1 → Prop)
    (k : M × R) (z : {v : E k.1 // U k v}) :
    {w : TotalSpace F E × R // U (w.1.proj,w.2) w.1.snd} :=
  ⟨(TotalSpace.mk' F (E := E) k.1 z.val,k.2),z.property⟩

private theorem fixedTensorPack_recover {M F R V H : Type*} {E : M → Type*}
    (U : ∀ k : M × R, E k.1 → Prop) (k : M × R) (e : V ≃ {v : E k.1 // U k v})
    (anchor : TotalSpace F E → H) (coord : E k.1 → H) (read : H → V)
    (eval : ∀ z : E k.1, anchor (TotalSpace.mk' F (E:=E) k.1 z) = coord z)
    (inv : ∀ z : {v : E k.1 // U k v}, read (coord z.val) = e.symm z) (v : V) :
    read (anchor (fixedTensorPack U k (e v)).val.1) = v :=
  (congrArg read (eval (e v).val)).trans ((inv (e v)).trans (e.symm_apply_apply v))

private theorem fixedTensorPack_decode {M F R V : Type*} {E : M → Type*}
    (U : ∀ k : M × R, E k.1 → Prop)
    (k : M × R) (e : V ≃ {v : E k.1 // U k v})
    (read : {w : TotalSpace F E × R // U (w.1.proj,w.2) w.1.snd} → V)
    (left : ∀ v, read (fixedTensorPack U k (e v)) = v)
    (y : {w : TotalSpace F E × R // U (w.1.proj,w.2) w.1.snd})
    (hit : k = (y.val.1.proj,y.val.2)) :
    fixedTensorPack (F := F) U k (e (read y)) = y :=
  stress_decode_of_equiv (L := M × R) (K := fun t => {v : E t.1 // U t v})
    (fixedTensorPack (F := F) U) (fun y => (y.val.1.proj,y.val.2))
    (fun y => ⟨⟨y.val.1.snd,y.property⟩,rfl⟩) k e read left y hit

/- Keep the foot, recovery and decoding laws together. All reductions
of the packed dependent pair take place with an abstract fiber. -/
private structure TensorDisplay {X V M R F H : Type*} {E : M → Type*}
    (U : ∀ k : M × R, E k.1 → Prop)
    (pack : X × V → {w : TotalSpace F E × R // U (w.1.proj,w.2) w.1.snd})
    (place : X → M × R) (anchor : TotalSpace F E → H) (read : X → H → V) : Prop where
  foot : ∀ w, ((pack w).val.1.proj,(pack w).val.2) = place w.1
  recover : ∀ w, read w.1 (anchor (pack w).val.1) = w.2
  decode : ∀ x (y : {w : TotalSpace F E × R // U (w.1.proj,w.2) w.1.snd}),
    place x = (y.val.1.proj,y.val.2) → pack (x,read x (anchor y.val.1)) = y

private theorem tensorDisplay_of_readback {X V M R F H : Type*} {E : M → Type*}
    (U : ∀ k : M × R, E k.1 → Prop) (place : X → M × R)
    (frame : ∀ x, V ≃ {v : E (place x).1 // U (place x) v})
    (anchor : TotalSpace F E → H) (coord : ∀ x, E (place x).1 → H)
    (read : X → H → V)
    (eval : ∀ x z, anchor (TotalSpace.mk' F (E:=E) (place x).1 z) = coord x z)
    (inv : ∀ x, TensorReadback (frame x) (fun z => coord x z.val) (read x)) :
    TensorDisplay U (fun w => fixedTensorPack U (place w.1) (frame w.1 w.2)) place anchor read := by
  have left (x : X) (v : V) :=
    fixedTensorPack_recover U (place x) (frame x) anchor (coord x) (read x)
      (eval x) (inv x).inverse v
  exact ⟨fun _ => rfl,fun w => left w.1 w.2,fun x y mark =>
    fixedTensorPack_decode (F:=F) U (place x) (frame x)
      (fun z => read x (anchor z.val.1)) (left x) y mark⟩

private theorem anchor_continuous_at
    {M F H : Type*} {E : M → Type*}
    [TopologicalSpace M] [TopologicalSpace F] [TopologicalSpace H]
    [TopologicalSpace (TotalSpace F E)]
    (T : Bundle.Trivialization F (TotalSpace.proj (F := F) (E := E)))
    (a : F → H) (ca : Continuous a) (v : TotalSpace F E)
    (hv : v.proj ∈ T.baseSet) :
    ContinuousAt (fun y => a (T y).2) v := by
  have here : v ∈ T.source := T.mem_source.mpr hv
  have ct : ContinuousAt T v :=
    T.continuousOn.continuousAt (T.open_source.mem_nhds here)
  exact ca.continuousAt.comp ct.snd

theorem local_section_on_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) {U : Set X} (openU : IsOpen U) (x : U) (sectionAt : LocalMarkSectionAt p x.val) :
    LocalMarkSectionAt (fun v : U => p v.val) x := by
  obtain ⟨l,cl,lx,back⟩ := sectionAt
  let g (y : Y) : U := if h : l y∈U then ⟨l y,h⟩ else x
  have cv : Tendsto l (𝓝 (p x.val)) (𝓝 x.val) := by
    change Tendsto l (𝓝 (p x.val)) (𝓝 (l (p x.val))) at cl
    simpa only [lx] using cl
  have stays : ∀ᶠ y in 𝓝 (p x.val),l y∈U := cv (openU.mem_nhds x.property)
  have eg : (fun y => (g y).val)=ᶠ[𝓝 (p x.val)] l := stays.mono fun y h => by simp only [g,dif_pos h]
  have cs : ContinuousAt (fun y => (g y).val) (p x.val) := (continuousAt_congr eg).2 cl
  refine ⟨g,?_,?_,?_⟩
  · apply tendsto_subtype_rng.mpr
    exact cs
  · apply Subtype.ext
    have hy : l (p x.val)∈U := by rw [lx]; exact x.property
    simpa only [g,dif_pos hy] using lx
  · filter_upwards [eg,back] with y h1 h2
    exact (congrArg p h1).trans h2

theorem fixed_section_from_recovery {T V E Y L : Type*}
    [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [TopologicalSpace L]
    («π» : T × V → Y) (place : T → L) (foot : Y → L) (w : T × V)
    (spec : LocalMarkSectionAt place w.1) (co : Continuous foot)
    (hit : foot («π» w)=place w.1)
    (R : T → E →L[ℝ] V) (cr : Continuous R) (A : Y → E) (ca : ContinuousAt A («π» w))
    (read : R w.1 (A («π» w))=w.2)
    (decode : ∀ t y,place t=foot y → «π» (t,R t (A y))=y) :
    LocalMarkSectionAt «π» w := by
  obtain ⟨lift,cl,center,back⟩ := spec
  rw [← hit] at cl center back
  let pick (y : Y) := lift (foot y)
  let value (y : Y) := R (pick y) (A y)
  have cm : ContinuousAt pick («π» w) := cl.comp co.continuousAt
  have atCenter : pick («π» w)=w.1 := center
  have cv : ContinuousAt value («π» w) := (cr.continuousAt.comp cm).clm_apply ca
  refine ⟨fun y => (pick y,value y),cm.prodMk cv,Prod.ext atCenter ?_,?_⟩
  · change R (pick («π» w)) (A («π» w))=w.2
    rw [atCenter]
    exact read
  · have back' : ∀ᶠ y in 𝓝 («π» w),place (pick y)=foot y := co.continuousAt.eventually back
    exact back'.mono fun y hy => decode (pick y) y hy

/-- Prove the subtype and product continuity facts before specializing to
the stress bundle and the dimension of the compression kernel. -/
private theorem marked_product_section {X BaseFiber M B E V : Type*}
    [TopologicalSpace X] [TopologicalSpace BaseFiber] [TopologicalSpace M] [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set X) (Q : BaseFiber × B → Prop) (base : BaseFiber → M) (cb : Continuous base)
    (place : X → M × B) (F : U × V → Subtype Q) (w : U × V)
    (op : IsOpen U) (sectionAt : LocalMarkSectionAt place w.1.val)
    (hit : (base (F w).val.1,(F w).val.2) = place w.1.val)
    (R : X → E →L[ℝ] V) (cr : ContinuousOn R U)
    (A : BaseFiber → E) (ca : ContinuousAt A (F w).val.1)
    (recover : R w.1.val (A (F w).val.1) = w.2)
    (decode : ∀ (x : U) (y : Subtype Q), place x.val = (base y.val.1,y.val.2) →
      F (x,R x.val (A y.val.1)) = y) :
    LocalMarkSectionAt F w := by
  have proj : Continuous (fun y : Subtype Q => y.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have foot : Continuous (fun y : Subtype Q => (base y.val.1,y.val.2)) :=
    (cb.comp proj).prodMk (continuous_snd.comp continuous_subtype_val)
  have read : Continuous (fun t : U => R t.val) :=
    cr.comp_continuous continuous_subtype_val (fun t => t.property)
  exact fixed_section_from_recovery F (fun t : U => place t.val)
    (fun y : Subtype Q => (base y.val.1,y.val.2)) w
    (local_section_on_open place op w.1 sectionAt) foot hit
    (fun t : U => R t.val) read (fun y : Subtype Q => A y.val.1)
    (ContinuousAt.comp (f := fun y : Subtype Q => y.val.1) (x := F w) ca proj.continuousAt)
    recover decode

private theorem marked_product_image {X V Y : Type*}
    [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace Y]
    (S : Set X) (F : S × V → Y) (w : S × V)
    (sectionAt : LocalMarkSectionAt F w) (U : Set (X × V))
    (op : IsOpen U) (hw : (w.1.val,w.2) ∈ U) :
    F '' {v | (v.1.val,v.2) ∈ U} ∈ 𝓝 (F w) := by
  have proj : Continuous (fun v : S × V => (v.1.val,v.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact sectionAt.image_mem_nhds ((op.preimage proj).mem_nhds hw)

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

/-- The topology comes from the original stress bundle and the two
physical mark factors. The tensor retains its own base point. -/
abbrev OriginalStressMarks (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (q : Parameter) :=
  {v : TotalSpace SF (fun x : M => Old x) × Angles × Icc lo hi //
    v.1.snd ∈ chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B (materialRawDecode (n := n) q)
      (v.1.proj,v.2)}

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance totalFrameFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Admitted" q:arg => {x : ChartSpace // (q,x)∈P.rawSource}
local notation:max "Physical" q:arg => OriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B q
local notation:max "MarkOf" y:arg => ((y).val.1.proj,(y).val.2)
local notation:max "NativeAt" x:arg => sprayMark ord (μ x)
local notation:max "Coords" q:arg a:arg ha:arg imm:arg => CubicKernelCoordinates (AtCompression q a ha imm).ker

/-- Use one compression fiber at the origin and the same graph frame at
every other marked parameter. -/
def MaterialKernelPatch.markTensorEquiv
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    Coords q a ha imm ≃
      ↥(NativeKer radius B (materialRawDecode (n := n) p) (NativeAt x)) :=
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e := (P.graphFrameEquiv b q a ha imm).symm.trans
    (P.graphFrameEquiv b p x hx imm)
  let nat := P.intrinsicStressAtMark b p x hx imm
  enc.toEquiv.symm.trans (e.toEquiv.trans nat.toEquiv)

/-- Send the numerical stress to its actual tensor in the original
kernel. A single admissible mark domain accommodates all coefficients. -/
def MaterialKernelPatch.originalStressMarkMap (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (Admitted q × Coords q a ha imm) → Physical q := fun w =>
  fixedTensorPack (F := SF) (E := fun x : M => Old x) (R := Angles × Icc lo hi)
    (fun k v => v ∈ NativeKer radius B (materialRawDecode (n := n) q) k)
    (NativeAt w.1.val) (P.markTensorEquiv b q a ha q w.1.val w.1.property imm w.2)

def MaterialKernelPatch.originalStressAnchor (v : TotalSpace SF (fun x : M => Old x)) : StressModel :=
  P.anchor_model ((trivializationAt SF (fun x : M => Old x) P.anchor) v).2

theorem MaterialKernelPatch.originalStressAnchor_apply
    (x : ChartSpace) (hx : x∈P.support) (v : Old (μ x).1.1) :
    P.originalStressAnchor (TotalSpace.mk' SF (E := fun x : M => Old x) (μ x).1.1 v)=P.ambient x hx v :=
  (P.ambient_eq x hx v).symm

theorem MaterialKernelPatch.originalStressAnchor_continuousAt
    (v : TotalSpace SF (fun x : M => Old x))
    (h : v.proj∈(trivializationAt SF (fun x : M => Old x) P.anchor).baseSet) :
    ContinuousAt P.originalStressAnchor v := by
  exact anchor_continuous_at (trivializationAt SF (fun x : M => Old x) P.anchor)
    P.anchor_model P.anchor_model.continuous v h

set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.originalStressMarkMap_readback
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) :
    TensorReadback (P.markTensorEquiv b q a ha q x hx imm)
      (fun Q => P.ambient x (P.within_support (materialRawDecode (n := n) q,x) hx) Q.val)
      (P.originalStressRecovery b q a ha imm x) :=
  tensorReadback_linear
    (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker)
    (P.frameBetweenMarks b q a ha x hx imm)
    (P.intrinsicStressAtMark b q x hx imm)
    (fun Q => P.ambient x (P.within_support (materialRawDecode (n := n) q,x) hx) Q.val)
    (P.originalStressRecovery b q a ha imm x)
    (P.originalStressRecovery_read b q a ha imm x hx)

set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.originalStressMarkMap_display
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    TensorDisplay (F:=SF) (E:=fun u : M => Old u) (R:=Angles × Icc lo hi)
      (X:=Admitted q) (V:=Coords q a ha imm) (H:=StressModel)
      (fun k v => v ∈ NativeKer radius B (materialRawDecode (n := n) q) k)
      (P.originalStressMarkMap b q a ha imm) (fun x => NativeAt x.val)
      P.originalStressAnchor (fun x => P.originalStressRecovery b q a ha imm x.val) :=
  tensorDisplay_of_readback (F:=SF) (E:=fun u : M => Old u) (R:=Angles × Icc lo hi)
    (X:=Admitted q) (V:=Coords q a ha imm) (H:=StressModel)
    (fun k v => v ∈ NativeKer radius B (materialRawDecode (n := n) q) k)
    (fun x => NativeAt x.val)
    (fun x => P.markTensorEquiv b q a ha q x.val x.property imm)
    P.originalStressAnchor
    (fun x => P.ambient x.val (P.within_support (materialRawDecode (n := n) q,x.val) x.property))
    (fun x => P.originalStressRecovery b q a ha imm x.val)
    (fun x => P.originalStressAnchor_apply x.val
      (P.within_support (materialRawDecode (n := n) q,x.val) x.property))
    (fun x => P.originalStressMarkMap_readback b q a ha imm x.val x.property)

set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.originalStressMarkMap_recover
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (w : Admitted q × Coords q a ha imm) :
    P.originalStressRecovery b q a ha imm w.1.val
      (P.originalStressAnchor (P.originalStressMarkMap b q a ha imm w).val.1) = w.2 := by
  exact (P.originalStressMarkMap_display b q a ha imm).recover w

set_option maxHeartbeats 1000000 in
theorem MaterialKernelPatch.originalStressMarkMap_decode
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : Admitted q) (y : Physical q) (mark : NativeAt x.val=MarkOf y) :
    P.originalStressMarkMap b q a ha imm
      (x,P.originalStressRecovery b q a ha imm x.val (P.originalStressAnchor y.val.1))=y := by
  exact (P.originalStressMarkMap_display b q a ha imm).decode x y mark

set_option maxHeartbeats 1200000 in
/-- Local section through the exact chosen stress, in the topology of
the original kernel-tensor total space. The inverse pulse lift can be
nonsmooth at a closed endpoint and is used only for continuity. -/
theorem MaterialKernelPatch.original_stress_mark_section
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (w : Admitted q × Coords q a ha imm) : LocalMarkSectionAt (P.originalStressMarkMap b q a ha imm) w := by
  let hs := P.within_support (materialRawDecode (n := n) q,w.1.val) w.1.property
  exact marked_product_section (X := ChartSpace) (V := Coords q a ha imm)
    (BaseFiber := TotalSpace SF (fun x : M => Old x)) (M := M) (B := Angles × Icc lo hi)
    (E := StressModel) {x | (q,x) ∈ P.rawSource}
    (fun v => v.1.snd ∈ NativeKer radius B (materialRawDecode (n := n) q) (v.1.proj,v.2))
    (TotalSpace.proj (F := SF) (E := fun x : M => Old x))
    (FiberBundle.continuous_proj SF (fun x : M => Old x))
    (fun x => NativeAt x) (P.originalStressMarkMap b q a ha imm) w
    (P.raw_submersion.1.preimage ((continuous_const (y := q)).prodMk continuous_id))
    (P.original_mark_section w.1.val hs) ((P.originalStressMarkMap_display b q a ha imm).foot w)
    (P.originalStressRecovery b q a ha imm)
    (P.originalStressRecovery_smooth b q a ha imm).continuousOn
    P.originalStressAnchor
    (P.originalStressAnchor_continuousAt (P.originalStressMarkMap b q a ha imm w).val.1
      (P.anchor_mem w.1.val hs))
    (P.originalStressMarkMap_recover b q a ha imm w)
    (P.originalStressMarkMap_decode b q a ha imm)

/-- An open set of the selected chart and stress coefficients therefore
contains a neighborhood of its image in the original physical space. -/
theorem MaterialKernelPatch.original_stress_open_image
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (w : Admitted q × Coords q a ha imm) (U : Set (ChartSpace × Coords q a ha imm))
    (op : IsOpen U) (hw : (w.1.val,w.2)∈U) :
    P.originalStressMarkMap b q a ha imm '' {v | (v.1.val,v.2)∈U} ∈𝓝 (P.originalStressMarkMap b q a ha imm w) := by
  exact marked_product_image (X := ChartSpace) (V := Coords q a ha imm) (Y := Physical q)
    {x | (q,x) ∈ P.rawSource} (P.originalStressMarkMap b q a ha imm) w
    (P.original_stress_mark_section b q a ha imm w) U op hw

end MaterialPatchProofs

#print axioms local_section_on_open
#print axioms MaterialKernelPatch.originalStressAnchor_apply

#print axioms MaterialKernelPatch.originalStressAnchor_continuousAt

#print axioms MaterialKernelPatch.originalStressMarkMap_decode

#print axioms MaterialKernelPatch.original_stress_mark_section

#print axioms MaterialKernelPatch.original_stress_open_image


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
