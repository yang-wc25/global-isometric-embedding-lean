import CriticalEmbedding.Coefficients.NativeGroupReserveReadings
import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas

/-!
# An ordinary interval on the original winning group

Unpacks the flat 1-constructor `OrdinaryReserveWitness` produced by
`MaterialKernelPatch.group_reserve_witness` into `L.ordinaryReserveWhere`,
using `originalOpeningReserve_congr` so the kernel never unfolds
`OriginalOpeningReserve` or `GoodGaussianPair` across modules.
-/

noncomputable section
set_option cleanup.letToHave false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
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
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem norm_ball_of_nhds_zero_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Submodule ℝ (E →L[ℝ] F)) (test : ↥S → Prop → Prop)
    (keep : ∀ᶠ z in 𝓝 (0 : ↥S), ∀ g : Prop, g → test z g) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ↥S, ‖(z : E →L[ℝ] F)‖ < r → ∀ g : Prop, g → test z g := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp keep
  refine ⟨r, hr, fun z hz => hsub ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]
  exact hz

private theorem right_pair_ind_of_reading {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {J : Type*} {read : J × Fin 2 → W} (ind : LinearIndependent ℝ read)
    (j : J) (A : V →ₗ[ℝ] W) (r : Fin 2 → V)
    (same : ∀ i : Fin 2, read (j, i) = A (r i)) : LinearIndependent ℝ r := by
  let idx (i : Fin 2) : J × Fin 2 := (j, i)
  have inj : Injective idx := fun _ _ eq => congrArg Prod.snd eq
  have eq : read ∘ idx = A ∘ r := funext same
  exact LinearIndependent.of_comp A (eq ▸ ind.comp idx inj)

private theorem originalOpeningReserve_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P V P' V' : (ℝ × ℝ) → (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ}
    {b : Fin 2 → Fin 2 → ℝ} {g g' : ℝ × ℝ → Prop} {δ : ℝ}
    (hP : P = P') (hV : V = V') (hkeep : ∀ z, g z → g' z)
    (h : OriginalOpeningReserve P V b g δ) :
    OriginalOpeningReserve P' V' b g' δ :=
  hP ▸ hV ▸ h.map hkeep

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

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs

set_option backward.isDefEq.respectTransparency true
set_option profiler true
set_option profiler.threshold 50
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.gaussianLeftTensor
  MaterialKernelPatch.gaussianNormalRead MaterialKernelPatch.movingGaussianMatrices
  MaterialKernelPatch.openedReadTables originalOpeningRiesz cubicKernelCoordinatesEquiv
  physicalFastCovector OriginalOpeningReserve MaterialKernelPatch.rawSchurGroupAt
  MaterialKernelPatch.groupOpeningAt
attribute [local irreducible] materialCompression originalIntegerHeld
  retainedPlaneExponent originalSquare materialSpray materialCubicForm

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
local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

attribute [local irreducible] phaseRowGram physicalReadingForms columnsOfRealImag GoodGaussianPair

section Program

set_option maxHeartbeats 250000

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)

private theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_plain
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hw : w ∈ L.region) (hx : w.1 ∈ P.rawSource) (j : G)
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    P.groupOpeningAt b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
      (L.u j w) (L.right j w) (L.left j w) := by
  let values : G → Cov := fun i => L.u i w
  let right : G → Fin 2 → Cov := fun i => L.right i w
  let left : G → Fin 96 → CubicKernelCoordinates (C₀).ker := fun i => L.left i w
  have rows := (L.physical w hw).choose_spec
  have group : P.rawSchurGroupAt b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
      values right left := rows.1
  have square₀ : finrank ℝ (C₀).ker = finrank ℝ Cov :=
    RegularSignedGroupFamily.square_at_group
      (X := Cov) (E := Fin (n-1) → ℝ) (J := Label)
      (W := Forms b P (MarkAt q a)) (C := C₀) F j
  have indR : LinearIndependent ℝ (right j) := by
    let A : Cov →ₗ[ℝ] (Fin (finrank ℝ P.domain) → ℝ) :=
      LinearMap.pi fun h => (P.cubicOperator b (mark₀ w) (finBasis ℝ P.domain h) (values j)).toLinearMap
    exact right_pair_ind_of_reading rows.2.1 j A (right j) (fun i => rows.2.2.1 (j, i))
  exact P.groupOpeningAt_of_schur b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
    values right left group j square₀ indR schur

private theorem MaterialKernelPatch.RawSignedProgram.gaussianMatrices_eq_plain
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1 ∈ P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
    L.gaussianMatrices b P names normal basis w j =
      P.movingGaussianMatrices b q a ha imm names normal basis w.1.1 w.1.2 hx
        (L.u j w) (L.right j w) (L.left j w) := by
  unfold MaterialKernelPatch.RawSignedProgram.gaussianMatrices
  exact dite_eq_left hx

set_option linter.unusedVariables false in
/-- Apply the physical opening and the two table identifications to
this mark before restricting the angular neighborhood. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_reserve_from_germ
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (test : ↥Tang → Prop → Prop) (keep : ∀ᶠ v in 𝓝 (0:Tang),∀ g : Prop,g → test v g)
    (good : GoodGaussianPair (L.gaussianMatrices b P names normal basis w j)) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  have hBall := norm_ball_of_nhds_zero_clm Tang test keep
  unfold MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere
  intro u τ' nat cot k K
  have hu : L.u j w = u := rfl
  have hOpen : P.groupOpeningAt b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
      u (L.right j w) (L.left j w) :=
    Eq.mp (congrArg (fun x => P.groupOpeningAt b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
      x (L.right j w) (L.left j w)) hu) (L.ordinary_opening_plain w hw hx j schur)
  have hEq : L.gaussianMatrices b P names normal basis w j =
      P.movingGaussianMatrices b q a ha imm names normal basis w.1.1 w.1.2 hx
        u (L.right j w) (L.left j w) :=
    (L.gaussianMatrices_eq_plain w hx j names normal basis).trans
      (congrArg (fun x => P.movingGaussianMatrices b q a ha imm names normal basis w.1.1 w.1.2 hx
        x (L.right j w) (L.left j w)) hu)
  have hGood : GoodGaussianPair
      (P.movingGaussianMatrices b q a ha imm names normal basis w.1.1 w.1.2 hx
        u (L.right j w) (L.left j w)) :=
    Eq.mp (congrArg GoodGaussianPair hEq) good
  obtain ⟨W⟩ := P.group_reserve_witness b q a ha w.1.1 w.1.2 hx imm w.2 sign plane pivot
    u (L.right j w) (L.left j w) names normal basis hOpen test hBall hGood
  refine ⟨W.ψ, W.r, W.l, W.d₂, W.hd₂,
    fun t => ⟨(W.center t).1, (W.center t).2⟩,
    W.a₀, W.c₀, W.c₁, W.gainRadius, W.gain, W.ind, W.hgr, W.hg, W.low,
    ⟨W.hl, fun y hy =>
      let ⟨b1, b2, b3, b4, b5⟩ := W.hball y hy
      ⟨b1, b2, b3, b4, b5⟩⟩,
    fun α hα => originalOpeningReserve_congr rfl rfl (fun y hy =>
      Eq.mp (congrArg (test (W.ψ y)) (propext
        ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
         fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩)) hy)
      (W.hres α hα)⟩

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_reserve_from_germ

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
