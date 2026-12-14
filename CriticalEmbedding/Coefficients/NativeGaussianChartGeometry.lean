import CriticalEmbedding.Coefficients.NativeGaussianReaderProgram
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-! The preferred tangent and stress coordinates on a compact Gaussian core.
The finite sums use the actual nonempty overlaps of the selected rooms,
with one joint bound for both signs on the original closed rotation ball. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology Matrix.Norms.Elementwise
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
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb}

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
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section ChartInstances

private local instance geometryFormAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
end ChartInstances

section CoordinateChanges

local notation "SF₁" => SymmetricSquare Model
local notation:max "TrS" c:arg => trivializationAt SF₁ (fun x : M => Old x) c
local notation:max "TrV" c:arg => trivializationAt Model (TangentSpace IM) c
local notation "Anchored" c:arg x:arg => x∈(extChartAt IM c).source

theorem spectral_stress_base {c x : M} (hx : Anchored c x) : x∈(TrS c).baseSet := by
  change x∈(chartAt Model c).source
  simpa only [extChartAt_source] using hx

private theorem spectral_tangent_base {c x : M} (hx : Anchored c x) : x∈(TrV c).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx

private theorem spectral_tangent_trivialization {c x : M} (hx : Anchored c x) (v : TangentSpace IM x) :
    (chart_tangent_equiv hx).choose v=(TrV c).continuousLinearEquivAt ℝ x (spectral_tangent_base hx) v := by
  let t := TrV c
  have ordinary : x∈(chartAt Model c).source := by simpa only [extChartAt_source] using hx
  have eq : t.continuousLinearMapAt ℝ x=mvfderiv IM (extChartAt IM c) x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (I:=IM) ordinary).trans
      (ContinuousLinearMap.ext fun _ => rfl)
  calc
    _ = mvfderiv IM (extChartAt IM c) x v := DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec v
    _ = t.continuousLinearMapAt ℝ x v := DFunLike.congr_fun eq.symm v
    _ = _ := DFunLike.congr_fun
      (t.coe_continuousLinearEquivAt_eq' (R:=ℝ) (spectral_tangent_base hx)).symm v

private theorem spectral_tangent_change {a c x : M} (ha : Anchored a x) (hc : Anchored c x)
    (v : TangentSpace IM x) :
    (chart_tangent_equiv hc).choose v=(TrV a).coordChangeL ℝ (TrV c) x ((chart_tangent_equiv ha).choose v) := by
  let ta := (TrV a).continuousLinearEquivAt ℝ x (spectral_tangent_base ha)
  let tc := (TrV c).continuousLinearEquivAt ℝ x (spectral_tangent_base hc)
  have eq : (TrV a).coordChangeL ℝ (TrV c) x (ta v) = tc (ta.symm (ta v)) :=
    DFunLike.congr_fun (Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrV a) (TrV c)
      ⟨spectral_tangent_base ha,spectral_tangent_base hc⟩).symm (ta v)
  rw [spectral_tangent_trivialization ha,spectral_tangent_trivialization hc]
  change tc v = (TrV a).coordChangeL ℝ (TrV c) x (ta v)
  rw [eq,ta.symm_apply_apply]

private theorem spectral_stress_change {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (j : H ≃ₗ[ℝ] SF₁) {a c x : M} (ha : Anchored a x) (hc : Anchored c x)
    (v : StressCoordinateModel n) :
    originalChartTensorEquiv j hc (originalStressFrame b a x ha v)=
      chartMaterialStressFrame j b c ((NativeStress.coordinateEquiv b)
        ((TrS a).coordChangeL ℝ (TrS c) x ((NativeStress.coordinateEquiv b).symm v))) := by
  let ta := (TrS a).continuousLinearEquivAt ℝ x (spectral_stress_base ha)
  let tc := (TrS c).continuousLinearEquivAt ℝ x (spectral_stress_base hc)
  let e := NativeStress.coordinateEquiv b
  have eq : (TrS a).coordChangeL ℝ (TrS c) x ((NativeStress.coordinateEquiv b).symm v)=
      tc (ta.symm (e.symm v)) :=
    DFunLike.congr_fun (Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrS a) (TrS c)
      ⟨spectral_stress_base ha,spectral_stress_base hc⟩).symm (e.symm v)
  rw [eq,←chartMaterialStressFrame_original j b hc]
  apply congrArg (originalChartTensorEquiv j hc)
  change ta.symm (e.symm v)=tc.symm (e.symm (e (tc (ta.symm (e.symm v)))))
  rw [e.symm_apply_apply,tc.symm_apply_apply]

/-- The first sum includes both right slots. The second uses all left
slots. An empty overlap admits the same positive price convention. -/
private theorem compact_chart_cost {X V H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
    {m r : ℕ} {A : Set X} (ca : IsCompact A)
    (dv : X → V →L[ℝ] V) (cv : ContinuousOn dv A)
    (tv : Fin r → Fin m → X → V) (ctv : ∀ ν i, Continuous (tv ν i))
    (stress : Fin m → X → H) (cs : ∀ i, ContinuousOn (stress i) A) :
    ∃ G > 0, ∀ w ∈ A,
      (∑ ν, ∑ i, ‖dv w (tv ν i w)‖) * (∑ i, ‖stress i w‖) ≤ G := by
  let cost (w : X) := (∑ ν, ∑ i, ‖dv w (tv ν i w)‖) * (∑ i, ‖stress i w‖)
  have cont : ContinuousOn cost A :=
    (continuousOn_finsetSum _ (fun ν _ => continuousOn_finsetSum _ (fun i _ =>
      (cv.clm_apply (ctv ν i).continuousOn).norm))).mul
      (continuousOn_finsetSum _ (fun i _ => (cs i).norm))
  obtain ⟨G, paid⟩ := ca.bddAbove_image cont
  refine ⟨max G 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro w hw
  exact (paid ⟨w, hw, rfl⟩).trans (le_max_left _ _)

end CoordinateChanges

section BufferedCore

open CriticalEmbedding.ThirdBatch06
local notation:max "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a)
  ((P).within_support (materialRawDecode (n:=n) p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
attribute [local instance] geometryFormAddGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
  {μ : ChartSpace → UnitMark} {P : Patch ord radius B μ} {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {onto : Surjective (Cmp P q a ha imm)}
  {τ : (Cmp P q a ha imm).ker} {plane : Submodule ℝ Cov} {pivot : Fin (finrank ℝ Cov)} {sign : ℝ}
  {F : RegularSignedGroupFamily (Forms P (S P q a)) (Cmp P q a ha imm) onto τ sign plane (Register P (S P q a))
    (originalMaterialPivot (X:=Cov) pivot) (P.cubicBeta (S P q a)) (P.cubicMask (S P q a)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "At" w:arg => S P (w).1.1 (w).1.2

variable {b}

private theorem MaterialKernelPatch.gaussian_anchor_tangent
    (point : Parameter×ChartSpace) (hs : point.2∈P.support) (A : Primitives) (η : Cov) :
    let x := (μ point.2).1.1
    let h := P.material_source point.2 hs
    let e := (chart_tangent_equiv h).choose
    let Q := (originalStressCoordinates b h).symm A
    e (originalStressTangent x Q (η.comp e.toContinuousLinearMap))=
      ∑ i,materialPencilRead b A (b.coord i).toContinuousLinearMap η • b i := by
  intro x h e Q
  rw [←b.sum_repr (e (originalStressTangent x Q (η.comp e.toContinuousLinearMap)))]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun t : ℝ => t • b i)
  change ((b.coord i).toContinuousLinearMap.comp e.toContinuousLinearMap)
    (originalStressTangent x Q (η.comp e.toContinuousLinearMap))=_
  rw [originalStressTangent_read]
  exact (P.gaussianPrimitivePolar b point.2 hs A (b.coord i).toContinuousLinearMap η).symm

/-- Before any rotation widths are chosen, price the chart coordinates of
all actual left tensors and both right contractions on the overlap of the
elected compact core with a compact material chart core. The latter uses
its own preferred tangent and stress trivializations. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_terminal_geometry
    (L : P.RawSignedProgram b q a ha imm F) (j : Groups)
    (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (c : M)
    (D₀ : Set M) (compactD : IsCompact D₀) (inChart : D₀⊆(extChartAt IM c).source) :
    ∃ price>0,∀ w∈K,∀ base : (μ w.1.2).1.1∈D₀,∀ hp : w.1∈P.rawSource,
      let hs := P.within_support (materialRawDecode (n:=n) w.1.1,w.1.2) hp
      let cot := P.cotangentReindex (At w) hs
      let mark := μ w.1.2
      let source := inChart base
      let Y := fun k => P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hp (L.left j w k)
      (∑ ν : Fin 2,∑ i : Fin 96,‖(chart_tangent_equiv source).choose
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))‖) *
        (∑ k : Fin 96,‖originalChartTensorEquiv tensor source (Y k)‖) ≤ price := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let foot (w : K) := (μ w.val.1.2).1.1
  have supp (w : K) : w.val.1.2∈P.support :=
    P.within_support _ (L.physical w.val (sub w.property)).choose
  have cf : Continuous foot := ((P.mark_smooth.continuousOn.comp_continuous
    (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)) supp).fst).fst
  let A₀ := foot ⁻¹' D₀
  have compA : IsCompact A₀ := (compactD.isClosed.preimage cf).isCompact
  let t₀ := trivializationAt Model (TangentSpace IM) P.anchor
  let t₁ := trivializationAt Model (TangentSpace IM) c
  let s₀ := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) P.anchor
  let s₁ := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  let dv (w : K) : Model →L[ℝ] Model := t₀.coordChangeL ℝ t₁ (foot w)
  let dt (w : K) : SymmetricSquare Model →L[ℝ] SymmetricSquare Model := s₀.coordChangeL ℝ s₁ (foot w)
  have cv : ContinuousOn dv A₀ :=
    (continuousOn_coordChange (R:=ℝ) t₀ t₁).comp cf.continuousOn
      (fun w hw => ⟨spectral_tangent_base (P.material_source _ (supp w)),spectral_tangent_base (inChart hw)⟩)
  have cs : ContinuousOn dt A₀ :=
    (continuousOn_coordChange (R:=ℝ) s₀ s₁).comp cf.continuousOn
      (fun w hw => ⟨spectral_stress_base (P.material_source _ (supp w)),spectral_stress_base (inChart hw)⟩)
  let U (i : Fin 96) (w : Z) := P.gaussianLeftPrimitive b q a ha imm w.1 (L.left j w i)
  have cu (i : Fin 96) : Continuous fun w : K => U i w.val := by
    have gU : ContinuousOn (U i) K := by
      intro w hw
      have smooth := P.gaussianLeftPrimitive_smoothAt b q a ha imm Prod.fst (fun v => L.left j v i)
        w (L.physical w (sub hw)).choose contDiffAt_fst (((L.smooth j).2.2 i).contDiffAt (L.opened.mem_nhds (sub hw)))
      exact smooth.continuousAt.continuousWithinAt
    exact gU.domRestrict
  let R (ν : Fin 2) (w : K) := L.right j w.val ν
  have cr (ν : Fin 2) : Continuous (R ν) :=
    ((L.smooth j).2.1 ν).continuousOn.comp_continuous continuous_subtype_val (fun w => sub w.property)
  let tv (ν : Fin 2) (i : Fin 96) (w : K) := ∑ h : Fin n,
    materialPencilRead b (U i w.val) (b.coord h).toContinuousLinearMap (R ν w) • b h
  have ctv (ν : Fin 2) (i : Fin 96) : Continuous (tv ν i) := by
    apply continuous_finsetSum
    intro h _
    exact ((((materialPencilRead b).continuous.comp (cu i)).clm_apply continuous_const).clm_apply (cr ν)).smul continuous_const
  let model := modelPrimitiveCoordinates (I:=IM) b P.anchor
  let e := NativeStress.coordinateEquiv b
  let castStress := (chartMaterialStressFrame tensor b c).toContinuousLinearEquiv
  let stress (i : Fin 96) (w : K) := castStress (e (dt w (e.symm (model.symm (U i w.val)))))
  have cstress (i : Fin 96) : ContinuousOn (stress i) A₀ :=
    castStress.continuous.comp_continuousOn (e.continuous.comp_continuousOn (cs.clm_apply
      ((e.symm.continuous.comp (model.symm.continuous.comp (cu i))).continuousOn)))
  obtain ⟨G,hG,paid⟩ := compact_chart_cost compA dv cv tv ctv stress cstress
  refine ⟨G,hG,?_⟩
  intro w hw base hp hs cot mark source Y
  let t : K := ⟨w,hw⟩
  let h₀ := P.material_source w.1.2 hs
  let co := originalStressCoordinates b h₀
  have primitive (i : Fin 96) : co.symm (U i w)=Y i := by
    have id₀ := P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (L.left j w i)
    change U i w=co (Y i) at id₀
    rw [id₀,co.symm_apply_apply]
  have tangent (ν : Fin 2) (i : Fin 96) : (chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))=dv t (tv ν i t) := by
    rw [spectral_tangent_change h₀ source]
    apply congrArg (dv t)
    have id₀ := MaterialKernelPatch.gaussian_anchor_tangent (P:=P) (b:=b)
      w.1 hs (U i w) (L.right j w ν)
    change (chart_tangent_equiv h₀).choose
      (originalStressTangent mark.1.1 (co.symm (U i w)) (cot (L.right j w ν))) = tv ν i t at id₀
    rw [primitive i] at id₀
    exact id₀
  have chartStress (i : Fin 96) : originalChartTensorEquiv tensor source (Y i)=stress i t := by
    let v := model.symm (U i w)
    have frame : originalStressFrame b P.anchor mark.1.1 h₀ v=Y i := by
      apply co.injective
      rw [←modelPrimitiveCoordinates_original b h₀ v]
      exact (model.apply_symm_apply (U i w)).trans
        (P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (L.left j w i))
    rw [←frame]
    exact spectral_stress_change b tensor h₀ source v
  simp only [tangent,chartStress]
  exact paid t base

/-- The geometry cost for this particular group in an actual preferred chart
of the material atlas. Empty overlaps require no lower bound on a point. -/
def MaterialKernelPatch.RawSignedProgram.chartGeometryOn
    (L : P.RawSignedProgram b q a ha imm F) (j : Groups) (K : Set Z)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (D₀ : Set M)
    (inChart : D₀⊆(extChartAt IM c).source) (price : ℝ) : Prop :=
  ∀ w∈K,∀ base : (μ w.1.2).1.1∈D₀,∀ hp : w.1∈P.rawSource,
    let hs := P.within_support (materialRawDecode (n:=n) w.1.1,w.1.2) hp
    let cot := P.cotangentReindex (At w) hs
    let mark := μ w.1.2
    let source := inChart base
    let Y := fun k => P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hp (L.left j w k)
    (∑ ν : Fin 2,∑ i : Fin 96,‖(chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))‖) *
      (∑ k : Fin 96,‖originalChartTensorEquiv tensor source (Y k)‖) ≤ price

end BufferedCore

section JointFiniteRooms

open CriticalEmbedding.ThirdBatch06
attribute [local instance] geometryFormAddGroup

variable (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a) ((P).within_support (materialRawDecode (n:=n) p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (Prod.fst (Prod.fst (μ x))))
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (Prod.fst (Prod.fst (μ x))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : Type*} [Fintype J] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (center : J → M)
  (core₀ : J → Set M) (inChart : ∀ i,core₀ i⊆(extChartAt IM (center i)).source)

def PaidGaussianChartRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign : ℝ)
    (order : ℕ) (O : Set (Moving radius B)) (κ price bound geometry : ℝ) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := S P q a
    let cmp := Cmp P q a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot (X:=Cov) pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm F) (j : Fin (n/(17*96)))
        (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace)×CubicKernelCoordinates cmp.ker)),
        IsCompact K ∧ K⊆prog.region ∧ prog.gaussianCoreReadings g j v K κ ∧
          prog.gaussianJetBounds Names (NB imm μ) (TC μ) order K price ∧
          (∀ w∈K,prog.originalReaderBoundAt w j bound) ∧
          (∀ i : J,prog.chartGeometryOn j K tensor (center i) (core₀ i) (inChart i) geometry) ∧
          ∀ y∈O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
            P.movingStressMarkMap b q a ha imm w=y

def FiniteGaussianChartRooms (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (order : ℕ) (r κ price bound geometry : ℝ) : Prop :=
  ∃ count : ℕ,∃ O : Fin count → Set (Moving radius B),
    (∀ i,IsOpen (O i) ∧ ∃ low high cost : ℝ,κ≤low ∧ high≤price ∧ cost≤bound ∧
      PaidGaussianChartRoom b «D» raw z m ρ sf θ d ds ε δ C code g tensor center core₀ inChart
        ord radius B imm q sign order (O i) low high cost geometry) ∧
    ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ i,y∈O i

variable {b «D» raw z m ρ sf θ d ds ε δ C code g}
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {q p : Parameter} {order : ℕ}
  {r κ price bound sign : ℝ}

local notation:max "OldAtlas" sg:arg => FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g
  ord radius B imm q p sg order r κ price bound
local notation:max "OldRoom" sg:arg O:arg low:arg high:arg cap:arg => PaidGaussianReaderRoom b «D» raw z m ρ sf θ d ds ε δ C code g
  ord radius B imm q sg order O low high cap
local notation:max "ChartRoom" sg:arg O:arg low:arg high:arg cap:arg geom:arg => PaidGaussianChartRoom b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q sg order O low high cap geom
local notation:max "ChartMenus" sg:arg geom:arg => FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q p sg order r κ price bound geom

theorem PaidGaussianReaderRoom.with_chart_geometry
    (closedCore : ∀ i,IsCompact (core₀ i)) {O : Set (Moving radius B)} {low high cap : ℝ}
    (room : OldRoom sign O low high cap) :
    ∃ threshold>0,∀ geometry≥threshold,ChartRoom sign O low high cap geometry := by
  classical
  obtain ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,jets,reader,hit⟩ := room
  have localFee (i : J) : ∃ G>0,L.chartGeometryOn j K tensor (center i) (core₀ i) (inChart i) G :=
    L.compact_terminal_geometry j K compact sub tensor (center i) (core₀ i) (closedCore i) (inChart i)
  choose G positive pay using localFee
  let total := 1+∑ i,G i
  have nonneg : 0≤∑ i,G i := Finset.sum_nonneg fun i _ => (positive i).le
  refine ⟨total,add_pos_of_pos_of_nonneg zero_lt_one nonneg,?_⟩
  intro geometry ample
  refine ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,jets,reader,?_,hit⟩
  intro i w hw base hp
  have le : G i≤∑ k,G k :=
    Finset.single_le_sum (f:=G) (fun k _ => (positive k).le) (Finset.mem_univ i)
  have reserve : G i≤total := le.trans (le_add_of_nonneg_left zero_le_one)
  exact (pay i w hw base hp).trans (reserve.trans ample)

/-- The geometry menu has the same rooms, nominations, floors, raw center,
and preselected reader price. The sum also covers an empty site family. -/
theorem FiniteGaussianReaderRooms.with_chart_geometry
    (closedCore : ∀ i,IsCompact (core₀ i)) (menu : OldAtlas sign) :
    ∃ threshold>0,∀ geometry≥threshold,ChartMenus sign geometry := by
  classical
  obtain ⟨count,O,funded,cover⟩ := menu
  have selected (i : Fin count) : ∃ low high cost G : ℝ,κ≤low ∧ high≤price ∧ cost≤bound ∧
      0<G ∧ ∀ geometry≥G,ChartRoom sign (O i) low high cost geometry := by
    obtain ⟨_,low,high,cost,hl,hh,hc,room⟩ := funded i
    obtain ⟨G,hG,pay⟩ := room.with_chart_geometry tensor center core₀ inChart closedCore
    exact ⟨low,high,cost,G,hl,hh,hc,hG,pay⟩
  choose low high cost G hl hh hc posG pay using selected
  let total := 1+∑ i,G i
  have nonneg : 0≤∑ i,G i := Finset.sum_nonneg fun i _ => (posG i).le
  refine ⟨total,add_pos_of_pos_of_nonneg zero_lt_one nonneg,?_⟩
  intro geometry ample
  refine ⟨count,O,?_,cover⟩
  intro i
  have le : G i≤∑ k,G k :=
    Finset.single_le_sum (f:=G) (fun k _ => (posG k).le) (Finset.mem_univ i)
  have reserve : G i≤total := le.trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨(funded i).1,low i,high i,cost i,hl i,hh i,hc i,pay i geometry (reserve.trans ample)⟩

/-- Both signs share this geometry budget before choosing either physical
scale or the subsequent polar frame. -/
theorem finite_signed_chart_geometry (closedCore : ∀ i,IsCompact (core₀ i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 → OldAtlas sg) :
    ∃ geometry>0,∀ sg : ℝ,sg=1 ∨ sg= -1 → ChartMenus sg geometry := by
  obtain ⟨plus,hp,plusRoom⟩ :=
    (menus 1 (Or.inl rfl)).with_chart_geometry tensor center core₀ inChart closedCore
  obtain ⟨minus,_,minusRoom⟩ :=
    (menus (-1) (Or.inr rfl)).with_chart_geometry tensor center core₀ inChart closedCore
  refine ⟨max plus minus,hp.trans_le (le_max_left _ _),?_⟩
  intro sg hs
  rcases hs with rfl | rfl
  · exact plusRoom _ (le_max_left _ _)
  · exact minusRoom _ (le_max_right _ _)

end JointFiniteRooms

#print axioms spectral_stress_base
#print axioms MaterialKernelPatch.RawSignedProgram.compact_terminal_geometry
#print axioms PaidGaussianReaderRoom.with_chart_geometry
#print axioms FiniteGaussianReaderRooms.with_chart_geometry
#print axioms finite_signed_chart_geometry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
