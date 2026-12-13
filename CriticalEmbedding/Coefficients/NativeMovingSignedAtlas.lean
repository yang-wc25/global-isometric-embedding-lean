import CriticalEmbedding.Coefficients.NativeRawSignedTables
import CriticalEmbedding.Coefficients.NativeMovingUnitStressWindow

/-! Finite continued signed families for every prescribed unit stress
throughout one common raw parameter ball. Each physical chart contains
both its full table and the compact numerical region used to lift all
the marked stresses assigned to it. -/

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

private theorem marked_compact_core {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MetricSpace Z] [ProperSpace Z]
    («π» : X → Y) (strip : X → Z) (cs : Continuous strip) (w : X)
    (hs : LocalMarkSectionAt «π» w) (y : Y) (hit : «π» w=y)
    (U : Set Z) (op : IsOpen U) (hw : strip w∈U) :
    ∃ (O : Set Y) (core : Set Z),IsOpen O ∧ y∈O ∧ IsCompact core ∧ strip w∈core ∧
      core⊆U ∧ ∀ y'∈O,∃ x,strip x∈core ∧ «π» x=y' := by
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hw)
  let core := Metric.closedBall (strip w) (r/2)
  have hcore : core∈𝓝 (strip w) := Metric.closedBall_mem_nhds _ (half_pos hr)
  have pre : strip ⁻¹' core∈𝓝 w := cs.continuousAt hcore
  have image := hs.image_mem_nhds pre
  rw [hit] at image
  obtain ⟨O,sub,openO,hO⟩ := mem_nhds_iff.mp image
  exact ⟨O,core,openO,hO,isCompact_closedBall _ _,Metric.mem_closedBall_self (half_pos hr).le,
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans inside,fun _ h => sub h⟩

private theorem common_signed_radius (A : ℝ → ℝ → Prop)
    (one : ∀ s : ℝ,s=1 ∨ s= -1 → ∃ r : ℝ,0<r ∧ A s r)
    (shrink : ∀ s r t : ℝ,t≤r → A s r → A s t) :
    ∃ r : ℝ,0<r ∧ ∀ s : ℝ,s=1 ∨ s= -1 → A s r := by
  obtain ⟨rp,hp,positive⟩ := one 1 (Or.inl rfl)
  obtain ⟨rn,hn,negative⟩ := one (-1) (Or.inr rfl)
  refine ⟨min rp rn,lt_min hp hn,?_⟩
  intro s test
  rcases test with rfl | rfl
  · exact shrink 1 rp _ (min_le_left _ _) positive
  · exact shrink (-1) rn _ (min_le_right _ _) negative

/-- A finite-window selection retains the local program originally chosen
at each of its centers. -/
private theorem finite_signed_programs {Y X : Type*} [TopologicalSpace Y] [MetricSpace X]
    (K : Set Y) (base : Y → X) (q : X)
    (available : {y : Y // y ∈ K ∧ base y = q} → Set Y → Prop)
    (localData : ∀ j : {y : Y // y ∈ K ∧ base y = q}, ∃ O : Set Y, IsOpen O ∧ j.val ∈ O ∧ available j O)
    (window : ∀ O : {y : Y // y ∈ K ∧ base y = q} → Set Y, (∀ j, IsOpen (O j)) →
      (∀ y ∈ K, base y = q → ∃ j, y ∈ O j) →
      ∃ (s : Finset {y : Y // y ∈ K ∧ base y = q}) (r : ℝ), 0 < r ∧
        ∀ y ∈ K, base y ∈ Metric.closedBall q r → ∃ j ∈ s, y ∈ O j) :
    ∃ r : ℝ, 0 < r ∧
      ∃ (s : Finset {y : Y // y ∈ K ∧ base y = q}) (O : {y : Y // y ∈ K ∧ base y = q} → Set Y),
        (∀ j ∈ s, IsOpen (O j) ∧ j.val ∈ O j ∧ available j (O j)) ∧
        ∀ y ∈ K, base y ∈ Metric.closedBall q r → ∃ j ∈ s, y ∈ O j := by
  choose O opened center chart using localData
  have covered (y : Y) (hy : y ∈ K) (eq : base y = q) : ∃ j, y ∈ O j :=
    ⟨⟨y,hy,eq⟩,center ⟨y,hy,eq⟩⟩
  obtain ⟨s,r,hr,all⟩ := window O opened covered
  exact ⟨r,hr,s,O,fun j _ => ⟨opened j,center j,chart j⟩,all⟩

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem atlasUnit_ne_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : LinearMap.BilinForm ℝ E) (v : E) (h : A v v = 1) : v ≠ 0 := by
  intro hv
  exact (zero_ne_one : (0:ℝ) ≠ 1) ((map_zero (A v)).symm.trans ((congrArg (A v) hv.symm).trans h))

private theorem atlasDecode_nonzero {V X Y : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid X] [Module ℝ X] (enc : X ≃ₗ[ℝ] V) (read : V → Y)
    (vanishes : Y → Prop) (atZero : vanishes (read 0)) (v : V) (y : Y)
    (hit : read v = y) (nz : ¬vanishes y) :
    read (enc (enc.symm v)) = y ∧ enc.symm v ≠ 0 := by
  refine ⟨(congrArg read (enc.apply_symm_apply v)).trans hit, ?_⟩
  intro hz
  have vz : v = 0 := (enc.apply_symm_apply v).symm.trans ((congrArg enc hz).trans enc.map_zero)
  exact nz ((congrArg vanishes (hit.symm.trans (congrArg read vz))).mpr atZero)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
open CategoryTheory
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
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=basisArg) (P:=patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "AtMark" t:arg => sprayMark ord (μ t)

-- Generate the projections on the fixed tuple of table types. None of
-- these projections needs to unfold the cubic compression, the local
-- metric or the symmetric-square instances of a particular patch.
set_option genInjectivity false in
set_option genSizeOf false in
structure SignedProgramData (Z U R L V A : Type)
    (centerPoint : Z)
    (openSet : Set Z → Prop)
    (fiber : Set Z → U → R → L → Prop)
    (starts : U → R → L → Prop)
    (regular : Set Z → U → R → L → Prop)
    (regularWeak : Set Z → V → Prop)
    (regularColumns : Set Z → A → Prop)
    (equalTables : V → A → Prop)
    (reads : Set Z → U → R → L → V → A → Prop) where
  region : Set Z
  u : U
  right : R
  left : L
  weakValues : V
  columns : A
  opened : openSet region
  center : centerPoint ∈ region
  fixed : fiber region u right left
  initial : starts u right left
  smooth : regular region u right left
  smoothWeak : regularWeak region weakValues
  smoothColumns : regularColumns region columns
  fixedTables : equalTables weakValues columns
  physical : reads region u right left weakValues columns

set_option maxHeartbeats 4000000 in
/-- One continued table, including its equality on every fixed
zeroth-value fiber. Each original group keeps its own center data. -/
abbrev MaterialKernelPatch.RawSignedProgram (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) {onto : Surjective (AtCompression q a ha imm)}
    {τ : (AtCompression q a ha imm).ker} {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X:=Cov) (E:=Fin (n-1) → ℝ) (J:=Label)
      (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
      (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n) :=
  let C₀ := AtCompression q a ha imm
  let Z := Zraw C₀
  SignedProgramData Z (G → Z → Cov) (G → Z → Fin 2 → Cov)
    (G → Z → Fin 96 → CubicKernelCoordinates C₀.ker)
    (Z → G×Fin 2 → Fin (finrank ℝ P.domain) → ℝ) (Z → G → Label → Table)
    ((q,a),cubicKernelCoordinatesEquiv C₀.ker τ) IsOpen
    (fun region u right left => P.fixedValueGroupData region u right left)
    (fun u right left =>
      let c := ((q,a),cubicKernelCoordinatesEquiv C₀.ker τ)
      ∀ j,u j c=(F.mark j).u ∧ (∀ i,right j c i=((F.mark j).rightPair i).val) ∧
          ∀ i,left j c i=cubicKernelCoordinatesEquiv C₀.ker ((F.mark j).leftVector i))
    (fun region u right left =>
      ∀ j,ContDiffOn ℝ ∞ (u j) region ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => right j w i) region) ∧
          ∀ i,ContDiffOn ℝ ∞ (fun w => left j w i) region)
    (fun region weakValues => ContDiffOn ℝ ∞ weakValues region)
    (fun region columns => ContDiffOn ℝ ∞ columns region)
    (fun weakValues columns =>
      ∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
          (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0=materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
          ∀ v,weakValues ((p,x),v)=weakValues ((p',x),v) ∧ columns ((p,x),v)=columns ((p',x),v))
    (fun region u right left weakValues columns =>
      ∀ w∈region,∃ hx : w.1∈P.rawSource,
          let p := w.1.1
          let x := w.1.2
          let s := MarkAt p x
          let W' := Forms b P s
          let C' := AtCompression p x hx imm
          let hs := P.within_support (materialRawDecode (n := n) p,x) hx
          P.rawSchurGroupAt b q a ha p x hx imm w.2 sign plane pivot (fun j => u j w) (fun j => right j w) (fun j => left j w) ∧
            LinearIndependent ℝ (weakValues w) ∧ (∀ i,weakValues w i=P.weakBasisValues b p x (u i.1 w) (right i.1 w i.2)) ∧
            (∀ j,Submodule.span ℝ (range (columns w j))=⊤ ∧
              columns w j=P.rawSignedCubic b q a ha p x hx imm (left j w) (right j w)) ∧
            ∃ (onto' : Surjective C') (memRight : ∀ j i,right j w i∈rightAt W' C' (u j w)),
              let weak := fun i : G×Fin 2 => P.physicalWeakReading b p s hs imm onto' (u i.1 w) ⟨_,memRight i.1 i.2⟩
              LinearIndependent ℝ weak ∧ ∀ i (t : (Hold (sprayMark ord (μ x))).ker),
                weak i (MC radius B (materialRawDecode (n := n) p) (sprayMark ord (μ x)) t)=
                  packetPolarRow (n := n) (M := M) (μ x).1.1 (P.cotangentReindex s hs (u i.1 w)) (P.cotangentReindex s hs (right i.1 w i.2)) t.val)

set_option maxHeartbeats 4000000 in
private theorem MaterialKernelPatch.atlasProgramOfTables
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) {onto : Surjective (AtCompression q a ha imm)}
    {τ : (AtCompression q a ha imm).ker} {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X:=Cov) (E:=Fin (n-1) → ℝ) (J:=Label)
      (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
      (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n) :
    Nonempty (P.RawSignedProgram b q a ha imm F) := by
  refine Exists.elim (P.raw_signed_tables_window b width spray room q a ha imm hf hflag hsite
    onto τ sign plane pivot F) ?_
  intro U hU
  refine Exists.elim hU ?_
  intro u hu
  refine Exists.elim hu ?_
  intro r hr
  refine Exists.elim hr ?_
  intro l hl
  refine Exists.elim hl ?_
  intro weakArray hw
  refine Exists.elim hw ?_
  intro col data
  have rows := data.2.2.2.2
  exact ⟨⟨U,u,r,l,weakArray,col,data.1,data.2.1,data.2.2.1,data.2.2.2.1,
    rows.1,rows.2.1,rows.2.2.1,rows.2.2.2.1,rows.2.2.2.2⟩⟩

/-- A chart program is selected once. Its entire physical open set is
represented on one compact numerical core inside its open Schur domain. -/
def MaterialKernelPatch.movingSignedPatch (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (y : Moving) (sign : ℝ) (O : Set Moving) : Prop :=
  let C₀ := AtCompression q a ha imm
  let W₀ := Forms b P (MarkAt q a)
  let «π» := P.movingStressMarkMap b q a ha imm
  ∃ (onto : Surjective C₀) (τ : C₀.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
    finrank ℝ plane=n/9 ∧
    ∃ F : RegularSignedGroupFamily (X:=Cov) (E:=Fin (n-1) → ℝ) (J:=Label)
      W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) (originalMaterialPivot (X := Cov) pivot)
      (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n,
      ∃ program : P.RawSignedProgram b q a ha imm F,
        let c := ((q,a),cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker τ)
        ∃ core : Set (Zraw C₀),IsCompact core ∧ c∈core ∧ core⊆program.region ∧
          «π» (⟨(q,a),ha⟩,c.2)=y ∧
          ∀ y'∈O,∃ w : P.rawSource × CubicKernelCoordinates C₀.ker,
            (w.1.val,w.2)∈core ∧ «π» w=y'

theorem MaterialKernelPatch.moving_signed_patch_at
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (fiber : P.windowRegularFiber b imm q (MarkAt q a) ha) (y : Moving) (hit : (q,AtMark a)=Foot y)
    (nz : y.val.2.1.snd≠0) (sign : ℝ) (hsign : sign=1 ∨ sign= -1) :
    ∃ O : Set Moving,IsOpen O ∧ y∈O ∧ P.movingSignedPatch b q a ha imm y sign O := by
  let C₀ := AtCompression q a ha imm
  let enc := cubicKernelCoordinatesEquiv C₀.ker
  let t : P.rawSource := ⟨(q,a),ha⟩
  let «π» := P.movingStressMarkMap b q a ha imm
  let v := P.movingStressRecovery b q a ha imm t.val (P.originalStressAnchor y.val.2.1)
  let τ := enc.symm v
  have decoded := atlasDecode_nonzero enc (fun u => «π» (t,u))
    (fun y' : Moving => y'.val.2.1.snd = 0) (P.movingStressMarkMap_zero b q a ha imm t)
    v y (P.movingStressMarkMap_decode b q a ha imm t y hit) nz
  have physical : «π» (t,enc τ)=y := decoded.1
  have nonzero : τ≠0 := decoded.2
  obtain ⟨onto,chooseGroup⟩ := fiber
  obtain ⟨plane,pivot,dim,⟨F⟩⟩ := chooseGroup τ nonzero sign hsign
  refine Nonempty.elim (P.atlasProgramOfTables b width spray room q a ha hf hflag hsite
    imm (onto:=onto) (τ:=τ) (sign:=sign) (plane:=plane) (pivot:=originalMaterialPivot (X:=Cov) pivot) F) ?_
  intro program
  let strip (w : P.rawSource × CubicKernelCoordinates C₀.ker) : Zraw C₀ := (w.1.val,w.2)
  have cs : Continuous strip := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  obtain ⟨O,core,openO,hO,compact,present,inside,back⟩ := marked_compact_core «π» strip cs (t,enc τ)
    (P.moving_stress_mark_section b q a ha imm (t,enc τ)) y physical program.region program.opened program.center
  exact ⟨O,openO,hO,onto,τ,plane,pivot,dim,F,program,core,compact,present,inside,physical,back⟩

end MaterialPatchProofs

/-- A finite family of genuine programs on one moving raw ball. The
compact core of each selected program and all its physical identities
remain available at every point assigned to it. -/
def MovingSignedAtlas (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter) (sign δraw : ℝ) : Prop :=
  let Y := MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B
  let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
  let J := {y : Y // y∈K ∧ y.val.1=q}
  ∃ (s : Finset J) (O : J → Set Y),
    (∀ y∈s,IsOpen (O y) ∧ y.val∈O y ∧
      ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
        sprayMark ord (μ a)=(y.val.val.2.1.proj,y.val.val.2.2) ∧
        P.movingSignedPatch b q a ha imm y.val sign (O y)) ∧
    ∀ y∈K,y.val.1∈Metric.closedBall q δraw → ∃ j∈s,y∈O j

theorem MovingSignedAtlas.mono (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter) (sign δ₁ δ₂ : ℝ) (h : δ₂≤δ₁)
    (atlas : MovingSignedAtlas b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign δ₁) :
    MovingSignedAtlas b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign δ₂ := by
  obtain ⟨s,O,program,covers⟩ := atlas
  exact ⟨s,O,program,fun y hy hp => covers y hy (Metric.closedBall_subset_closedBall h hp)⟩

theorem OriginalRegularSignedGroupRotation.moving_signed_atlas
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : StressMarkRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm q)
    (sign : ℝ) (hsign : sign=1 ∨ sign= -1) :
    ∃ r : ℝ,0<r ∧ MovingSignedAtlas b «D» raw z m ρ sf θ d ds ε δ C code g width.le radius B imm q sign r := by
  classical
  let Y := MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B
  let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
  let J := {y : Y // y∈K ∧ y.val.1=q}
  let available (y : J) (O : Set Y) : Prop :=
      ∃ (μ : ChartSpace → UnitMark) (P : Patch width.le radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
        sprayMark width.le (μ a)=(y.val.val.2.1.proj,y.val.val.2.2) ∧
          P.movingSignedPatch b q a ha imm y.val sign O
  have localProgram (y : J) : ∃ O : Set Y, IsOpen O ∧ y.val ∈ O ∧ available y O := by
    let k : Marks := (y.val.val.2.1.proj,y.val.val.2.2)
    obtain ⟨centers,U,μ,L,count,P,_,covers,good⟩ := elected
    obtain ⟨j,a,_,i,hit,ha⟩ := covers k
    have nz : y.val.val.2.1.snd≠0 :=
      atlasUnit_ne_zero (stressMetricForm g y.val.val.2.1.proj) y.val.val.2.1.snd y.property.1
    obtain ⟨O,op,hO,rows⟩ := (P j i).moving_signed_patch_at b width spray room q a ha imm hf hflag hsite
      (good j i a ha) y.val (Prod.ext y.property.2.symm hit) nz sign hsign
    exact ⟨O,op,hO,μ j,P j i,a,ha,hit,rows⟩
  exact finite_signed_programs K (fun y : Y => y.val.1) q available localProgram
    (movingUnitStressMarks_finite_window b «D» raw z m ρ sf θ d ds ε δ C code g
      width.le radius B imm q elected (J := J))

/-- The same finite eigenframe and cubic programs work on a common
positive raw ball for both prescribed signs. -/
theorem OriginalRegularSignedGroupRotation.moving_signed_atlas_both
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : StressMarkRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm q) :
    ∃ r : ℝ,0<r ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      MovingSignedAtlas b «D» raw z m ρ sf θ d ds ε δ C code g width.le radius B imm q sign r := by
  exact common_signed_radius (MovingSignedAtlas b «D» raw z m ρ sf θ d ds ε δ C code g width.le radius B imm q)
    (OriginalRegularSignedGroupRotation.moving_signed_atlas b «D» raw z m ρ sf θ d ds ε δ C code
      g width radius B spray imm q room hf hflag hsite elected)
    (MovingSignedAtlas.mono b «D» raw z m ρ sf θ d ds ε δ C code g width.le radius B imm q)

#print axioms SignedProgramData
#print axioms MaterialKernelPatch.RawSignedProgram
#print axioms MaterialKernelPatch.movingSignedPatch
#print axioms MaterialKernelPatch.moving_signed_patch_at
#print axioms MovingSignedAtlas
#print axioms MovingSignedAtlas.mono
#print axioms OriginalRegularSignedGroupRotation.moving_signed_atlas
#print axioms OriginalRegularSignedGroupRotation.moving_signed_atlas_both

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
