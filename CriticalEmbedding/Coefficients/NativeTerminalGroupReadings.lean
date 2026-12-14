import CriticalEmbedding.Coefficients.NativeMeasuredMaterialNodes
import CriticalEmbedding.Coefficients.NativeGaussianFrameJets

/-! # Physical readings for an elected terminal group

Compare the four true matrix contractions, read the elected fast covector
in any later frame, and identify its coefficients by solving the complete
named transpose. Both rows use the same directed derivatives and left tensors.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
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

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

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
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I:=IM) «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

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

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ


/-- At a point in the chosen domain, taking the reading commutes with
the zero extension. No regularity of the extension is needed. -/
private theorem read_on_selected_domain {T U : Type*} [Zero T] [Zero U]
    {active : Prop} [Decidable active] (hp : active) (data : active → T) (read : T → U) :
    read (if h : active then data h else 0) =
      (if h : active then read (data h) else 0) := by
  rw [dif_pos hp,dif_pos hp]

section TerminalReadings

-- All physical rows carry the same dependent signed program.
set_option linter.unusedSectionVars false

open CriticalEmbedding.ThirdBatch06
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv materialPencilRead
  physicalFastCovector originalFourierResidual NativeNormalCoefficients.coefficients
  MaterialKernelPatch.gaussianLeftTensor MaterialKernelPatch.gaussianLeftPrimitive
local notation:max "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a)
  ((P).within_support (materialRawDecode (n:=n) p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)
attribute [local instance] formAddGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable {P : MaterialKernelPatch (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin) (lo:=lo) (hi:=hi) «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B μ}
variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
variable {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)}
variable {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n:=n) q,a) ha) imm)}
variable {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n:=n) q,a) ha) imm).ker} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
variable {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
    (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n:=n) q,a) ha) imm) onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation:max "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "At" w:arg => S P (w).1.1 (w).1.2
local notation:max "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation:max "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {b}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}

/-- The linear map used to store the physical cubic coordinates controls
both tangent bases by the same absolute operator norm. -/
theorem pairStructuredReading_dist_of_contraction_bound {I J : Type*} [Fintype I] [Fintype J]
    (X Y : Fin 2 → Matrix I (Fin 96) ℝ) (X' Y' : Fin 2 → Matrix J (Fin 96) ℝ)
    (fee : ℝ) (nonnegative : 0≤fee)
    (entries : ∀ ν σ i k,‖((X ν).transpose*Y σ) i k-((X' ν).transpose*Y' σ) i k‖≤fee) :
    dist (pairStructuredReading (X,Y)) (pairStructuredReading (X',Y')) ≤
      ‖cubicStructuredReading‖*fee := by
  let A : RawPhysicalCubic := fun ν σ => (X ν).transpose*Y σ
  let B : RawPhysicalCubic := fun ν σ => (X' ν).transpose*Y' σ
  have norm : ‖A-B‖≤fee := by
    apply (pi_norm_le_iff_of_nonneg nonnegative).mpr
    intro ν
    apply (pi_norm_le_iff_of_nonneg nonnegative).mpr
    intro σ
    apply (Matrix.norm_le_iff nonnegative).mpr
    exact entries ν σ
  rw [pairStructuredReading_prod,pairStructuredReading_prod,dist_eq_norm]
  change ‖cubicStructuredReading A-cubicStructuredReading B‖≤_
  rw [←map_sub]
  exact (cubicStructuredReading.le_opNorm (A-B)).trans
    (mul_le_mul_of_nonneg_left norm (norm_nonneg _))

/-- Read just the two compression certificates used by this group.
The remaining witnesses of the physical program include its complete
weak tables, which are independent of the later output coordinates. -/
private theorem terminal_program_compression
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F)
    (w : Z) (within : w∈L.region) (hp : w.1∈P.rawSource) (group : Groups) :
    Surjective (CmpAt w hp) ∧ ∀ k : Fin 2,
      L.right group w k∈SignedPencilScratch.rightAt (Forms P (At w)) (CmpAt w hp) (L.u group w) := by
  have cert := L.physical w within
  have rows := cert.choose_spec.2.2.2.2
  exact ⟨rows.choose,rows.choose_spec.choose group⟩

/-- A Gaussian contraction in the coordinates that bought the room equals
the actual fast covector in any later paid-row order and normal frame. -/
theorem MaterialKernelPatch.RawSignedProgram.product_fast_read
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F) (w : Z) (hw : w∈L.region) (hp : w.1∈P.rawSource)
    (j : Groups) (ν σ : Fin 2) (i k : Fin 96)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (gonto : Surjective (Hold (Mark w)))
    {t r : ℕ} (later : Fin t ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1) :
    let pair := L.gaussianMatrices b P Names (NB imm μ) (TC μ) w j
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let cot := P.cotangentReindex (At w) (P.within_support (materialRawDecode (n:=n) p,x) hp)
    let Y := fun l => P.gaussianLeftTensor b q a ha imm p x hp (L.left j w l)
    let e := P.gaussianNormalRead p x hp later normal (L.u j w) (L.right j w σ)
    (((pair.1 ν).transpose*(pair.2 σ)) i k)=
      physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y k) mark.2
        (materialMarkColumn (f := f) ord radius B mark p) later normal e
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν))) := by
  intro pair p x mark cot Y e
  -- Extend this single appointed isometry by a constant change of its
  -- source coordinates. The common lift is valid on the whole open program.
  let bridge := normal.trans (originalGaussianBasis (f:=f) imm mark.1.1).symm
  let appointed (u : ChartSpace) : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1 :=
    bridge.trans (originalGaussianBasis (f:=f) imm (μ u).1.1)
  have appointedAt : appointed x=normal := by
    apply DFunLike.ext
    intro v
    exact (originalGaussianBasis (f:=f) imm mark.1.1).apply_symm_apply (normal v)
  let initial (hs : w.1∈P.rawSource) :=
    P.movingGaussianMatrices b q a ha imm Names (NB imm μ) (TC μ) p x hs
      (L.u j w) (L.right j w) (L.left j w)
  have elected : (((pair.1 ν).transpose*(pair.2 σ)) i k) =
      L.gaussianProduct Names (NB imm μ) (TC μ) (j,ν,σ,i,k) w :=
    read_on_selected_domain hp initial (fun T => ((T.1 ν).transpose * T.2 σ) i k)
  have reframe := L.gaussianProduct_eqOn_frames Names (NB imm μ) (TC μ)
    later appointed (TC μ) width spray hf (j,ν,σ,i,k) hw
  refine elected.trans (reframe.trans ?_)
  unfold MaterialKernelPatch.RawSignedProgram.gaussianProduct
  refine Eq.trans (dif_pos hp) ?_
  let vector (l : Fin 96) := originalStressTangent mark.1.1 (Y l) (cot (L.right j w ν))
  let covector (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm mark.1.1) (l : Fin 96) :=
    physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y l) mark.2
      (materialMarkColumn (f:=f) ord radius B mark p) later frame
      (P.gaussianNormalRead p x hp later frame (L.u j w) (L.right j w σ))
  exact (position_covector_matrix (originalGaussianTangent b mark.1.1)
    vector (covector (appointed x)) i k).trans
      (congrArg (fun frame => covector frame k (vector i)) appointedAt)

/-- A covector column acts on its position column before any chart
or signed program is specified. -/
private theorem contract_terminal_columns {h : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (coords : Basis (Fin n) ℝ Model) (jet : Model →L[ℝ] H →L[ℝ] CriticalEmbedding.E h)
    (e : Fin h → ℝ) (V : Fin 96 → Model) (U : Fin 96 → H)
    (X Y : Matrix (Fin n) (Fin 96) ℝ) (i k : Fin 96)
    (pos : ∀ a l,X a l=coords.coord a (V l))
    (dual : ∀ a l,Y a l=∑ b,e b*(jet (coords a) (U l)) b) :
    (X.transpose * Y) i k=chartOutputCovector e (jet (V i) (U k)) := by
  let row : Fin 96 → Module.Dual ℝ Model := fun l =>
    (chartOutputCovector e).toLinearMap.comp (jet.flip (U l)).toLinearMap
  have Xeq : X=positionColumns coords V := Matrix.ext pos
  have Yeq : Y=covectorColumns coords row := by
    apply Matrix.ext
    intro a l
    exact (dual a l).trans (chartOutputCovector_apply e (jet (coords a) (U l))).symm
  exact (congrArg₂ (fun A B : Matrix (Fin n) (Fin 96) ℝ => (A.transpose*B) i k) Xeq Yeq).trans
    (position_covector_matrix coords V row i k)

private theorem terminal_cotangent_pull {x c : M} (chart : x∈(extChartAt IM c).source)
    (u : StrongDual ℝ (TangentSpace IM x)) :
    ((originalChartCotangentEquiv chart) u).comp
      (chart_tangent_equiv chart).choose.toContinuousLinearMap=u :=
  ContinuousLinearMap.ext fun v => congrArg u ((chart_tangent_equiv chart).choose.symm_apply_apply v)

/-- The transpose and the high table use the same arbitrary physical
packet. Only the two actual right-kernel equations and their coefficients
are used here. -/
private theorem terminal_packet_transpose {x c : M} (chart : x∈(extChartAt IM c).source)
    {h : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (j : H≃ₗ[ℝ] SymmetricSquare Model) (metric : H≃L[ℝ] StrongDual ℝ H)
    (positive : ∀ Q : H,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (jet : Model→L[ℝ] H→L[ℝ] CriticalEmbedding.E h)
    (packet : Old x →L[ℝ] (Fin h → ℝ)) (cot : Cov ≃ₗ[ℝ] StrongDual ℝ (TangentSpace IM x))
    (Q : Fin 96 → Old x) (angle : Cov) (rights : Fin 2 → Cov) (e : Fin 2 → Fin h → ℝ)
    (ontoShape : Surjective (chartNamedShape j chart packet.toLinearMap)) :
    let change := cot.trans (originalChartCotangentEquiv chart)
    let shape := chartNamedShape j chart packet.toLinearMap
    let t := fun k => namedOriginalJetTable j chart coords jet (change (rights k)) Q (e k)
    let left := fun i => originalChartTensorEquiv j chart (Q i)
    let tab := fun k => fullShapeJetTableFor j metric coords (shape,jet) (change angle) (change (rights k)) left
    (∀ k, mixedStressPencil j shape (change angle) (change (rights k)) = 0 ∧
      metricRowCoefficient metric shape (mixedStressCovector j (change angle) (change (rights k))) =
        chartOutputCovector (e k)) →
    (∀ k,namedMixedStressRow j metric shape (change angle) (change (rights k))=e k) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old x,∑ l,f₁ l*(packet A) l=originalPolarRow x (cot angle) (cot (rights k)) A) ↔
        f₁=e k) ∧
    pairStructuredReading (fun k => (tab k).1,fun k => (tab k).2) =
      cubicStructuredReading (fun ν σ => (t ν).1.transpose*(t σ).2) := by
  intro change shape t left tab reads
  have names_eq (k : Fin 2) :
      namedMixedStressRow j metric shape (change angle) (change (rights k))=e k := by
    funext l
    exact (congrArg (fun row : StrongDual ℝ (CriticalEmbedding.E h) =>
      row ((EuclideanSpace.basisFun (Fin h) ℝ) l)) (reads k).2).trans
        (chartOutputCovector_coordinates (e k) l)
  have back (u : Cov) : (change u).comp (chart_tangent_equiv chart).choose.toContinuousLinearMap=cot u :=
    terminal_cotangent_pull chart (cot u)
  have on_original (A : Old x) (i : Fin h) :
      shape (originalChartTensorEquiv j chart A) i=packet A i :=
    chartNamedShape_apply j chart packet.toLinearMap A i
  have table (k : Fin 2) : tab k=t k := by
    have same := fullShapeJetTableFor_named j chart metric coords shape jet (change angle) (change (rights k)) Q
    exact same.trans (congrArg (namedOriginalJetTable j chart coords jet (change (rights k)) Q) (names_eq k))
  refine ⟨names_eq,?_,?_⟩
  · intro k f₁
    have whole := named_full_transpose_iff j chart metric positive shape ontoShape (change angle)
      (change (rights k)) (reads k).1 f₁
    simpa only [back,on_original,names_eq] using whole
  · rw [pairStructuredReading_prod]
    simp only [table]

/-- The four real matrix contractions for the complete shape jet in a reached
chart. Both matrix bases cancel from each entry, leaving the original named
row applied to the actual chart tensor and the actual tangent. -/
theorem MaterialKernelPatch.RawSignedProgram.terminal_contraction_apply
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F) (w : Z) (hw : w∈L.region) (hp : w.1∈P.rawSource)
    (group : Groups) (ν σ : Fin 2) (i k : Fin 96)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (gonto : Surjective (Hold (Mark w)))
    {t r : ℕ} (later : Fin t ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (j : H ≃ₗ[ℝ] SymmetricSquare Model) (metric : H ≃L[ℝ] StrongDual ℝ H)
    (positive : ∀ Q : H,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    {c : M} (source : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] H →L[ℝ] CriticalEmbedding.E t) :
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let hs := P.within_support (materialRawDecode (n:=n) p,x) hp
    let cot := P.cotangentReindex (At w) hs
    let change := cot.trans (originalChartCotangentEquiv source)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B mark later frame p
    let shape := chartNamedShape j source packet.toLinearMap
    let Y := fun l => P.gaussianLeftTensor b q a ha imm p x hp (L.left group w l)
    let T := originalChartTensorEquiv j source
    let table := fun row => fullShapeJetTableFor j metric coords (shape,jet) (change (L.u group w))
      (change (L.right group w row)) (fun l => T (Y l))
    let e := P.gaussianNormalRead p x hp later frame (L.u group w) (L.right group w σ)
    let v := (chart_tangent_equiv source).choose (originalStressTangent mark.1.1 (Y i) (cot (L.right group w ν)))
    (((table ν).1.transpose*(table σ).2) i k) = chartOutputCovector e (jet v (T (Y k))) := by
  intro p x mark hs cot change packet shape Y T table e v
  have core := terminal_program_compression L w hw hp group
  have readings (row : Fin 2) :=
    P.gaussian_full_shape_tables b width spray p x hp imm core.1 gonto later frame j metric positive source
      (L.u group w) (L.right group w row) (core.2 row) Y coords jet
  let V := fun l : Fin 96 => (chart_tangent_equiv source).choose
    (originalStressTangent mark.1.1 (Y l) (cot (L.right group w ν)))
  exact contract_terminal_columns coords jet e V (fun l => T (Y l)) (table ν).1 (table σ).2 i k
    (readings ν).2.2.1 (readings σ).2.2.2

/-- Extract precisely the two right-kernel equations and the metric readings.
Surjectivity comes directly from the packet onto theorem. No identification
of the two whole kernel subtypes is needed in this step. -/
private theorem terminal_program_transpose_rows
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F) (w : Z) (within : w∈L.region)
    (hp : w.1∈P.rawSource) (group : Groups)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (gonto : Surjective (Hold (Mark w))) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (j : H≃ₗ[ℝ] SymmetricSquare Model) (metric : H≃L[ℝ] StrongDual ℝ H)
    (positive : ∀ Q : H,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model→L[ℝ] H→L[ℝ] CriticalEmbedding.E h) :
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let cot := P.cotangentReindex (At w) (P.within_support (materialRawDecode (n:=n) p,x) hp)
    let change := cot.trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B mark names frame p
    let shape := chartNamedShape j chart packet.toLinearMap
    let Q := fun i => P.gaussianLeftTensor b q a ha imm p x hp (L.left group w i)
    let angle := L.u group w
    let rights := L.right group w
    let e := fun k => P.gaussianNormalRead p x hp names frame angle (rights k)
    Surjective shape ∧ ∀ k, mixedStressPencil j shape (change angle) (change (rights k)) = 0 ∧
      metricRowCoefficient metric shape (mixedStressCovector j (change angle) (change (rights k))) =
        chartOutputCovector (e k) := by
  intro p x mark cot change packet shape Q angle rights e
  have core := terminal_program_compression L w within hp group
  refine ⟨chartNamedShape_onto j chart packet.toLinearMap
    (P.gaussianValuePacket_onto b width spray p x hp imm core.1 gonto names frame),?_⟩
  intro k
  have row := P.gaussian_full_shape_tables b width spray p x hp imm core.1 gonto names frame
    j metric positive chart angle (rights k) (core.2 k) Q coords jet
  exact ⟨row.1,row.2.1⟩

attribute [local irreducible] physicalCubicTarget columnsOfRealImag fullShapeJetTableFor

/-- The stored target uses the real and imaginary columns of these same
two tables. Unfold only their packaging here. -/
private theorem terminal_program_target
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F) (w : Z)
    (hp : w.1∈P.rawSource) (group : Groups)
    {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (j : H≃ₗ[ℝ] SymmetricSquare Model) (metric : H≃L[ℝ] StrongDual ℝ H)
    (coords : Basis (Fin n) ℝ Model)
    {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model→L[ℝ] H→L[ℝ] CriticalEmbedding.E h) :
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let cot := P.cotangentReindex (At w) (P.within_support (materialRawDecode (n:=n) p,x) hp)
    let change := cot.trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B mark names frame p
    let shape := chartNamedShape j chart packet.toLinearMap
    let Q := fun i => P.gaussianLeftTensor b q a ha imm p x hp (L.left group w i)
    let angle := L.u group w
    let rights := L.right group w
    let left := fun i => originalChartTensorEquiv j chart (Q i)
    let tab := fun k => fullShapeJetTableFor j metric coords (shape,jet) (change angle) (change (rights k)) left
    L.terminalGroupTarget w hp group names frame j metric coords chart jet =
      pairStructuredReading (fun k => (tab k).1,fun k => (tab k).2) := rfl

/-- For an actual elected room, the coordinates obtained by solving the full
transpose agree, row by row, with the original Gaussian reader. The four
contractions of the terminal target use these two named readers on all 96
original left tensors and this same complete derivative. -/
theorem MaterialKernelPatch.RawSignedProgram.terminal_group_named_transpose
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign)
      (plane:=plane) (pivot:=originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F) (w : Z) (within : w∈L.region)
    (hp : w.1∈P.rawSource) (group : Groups)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (gonto : Surjective (Hold (Mark w))) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (j : H≃ₗ[ℝ] SymmetricSquare Model) (metric : H≃L[ℝ] StrongDual ℝ H)
    (positive : ∀ Q : H,Q≠0 → 0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model→L[ℝ] H→L[ℝ] CriticalEmbedding.E h) :
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let cot := P.cotangentReindex (At w) (P.within_support (materialRawDecode (n:=n) p,x) hp)
    let change := cot.trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B mark names frame p
    let shape := chartNamedShape j chart packet.toLinearMap
    let Q := fun i => P.gaussianLeftTensor b q a ha imm p x hp (L.left group w i)
    let angle := L.u group w
    let rights := L.right group w
    let e := fun k => P.gaussianNormalRead p x hp names frame angle (rights k)
    let t := fun k => namedOriginalJetTable j chart coords jet (change (rights k)) Q (e k)
    (∀ k,namedMixedStressRow j metric shape (change angle) (change (rights k))=e k) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old mark.1.1,∑ l,f₁ l*(packet A) l=originalPolarRow mark.1.1 (cot angle) (cot (rights k)) A) ↔
        f₁=e k) ∧
    L.terminalGroupTarget w hp group names frame j metric coords chart jet=
      cubicStructuredReading (fun ν σ => (t ν).1.transpose*(t σ).2) := by
  intro p x mark cot change packet shape Q angle rights e t
  have rows := terminal_program_transpose_rows L w within hp group width spray gonto names frame
    j metric positive coords chart jet
  have solved := terminal_packet_transpose chart j metric positive coords jet packet cot Q angle rights e
    rows.1 rows.2
  exact ⟨solved.1,solved.2.1,(terminal_program_target L w hp group names frame j metric coords chart jet).trans
    solved.2.2⟩

end TerminalReadings

#print axioms pairStructuredReading_dist_of_contraction_bound
#print axioms MaterialKernelPatch.RawSignedProgram.product_fast_read
#print axioms MaterialKernelPatch.RawSignedProgram.terminal_contraction_apply
#print axioms MaterialKernelPatch.RawSignedProgram.terminal_group_named_transpose

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
