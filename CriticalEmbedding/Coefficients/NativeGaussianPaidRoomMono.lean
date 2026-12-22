import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

/-! Monotonicity of `gaussianCoreReadings` in the lower-bound constant `κ`,
via a zero-context polymorphic combinator matching `NativeOriginalGroupNorms`. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem mono_core_abstract
    {Y U V : Type*} [Norm U] [Norm V]
    (K : Set Y) (valid : Y → Prop)
    (ball : Y → ℝ → Prop)
    (schur1 schur2 : ∀ y, valid y → Prop)
    (bounds : ∀ y, valid y → ℝ → Prop)
    (sur rows : ∀ y, valid y → Prop)
    (energy : ∀ y, valid y → U → ℝ)
    (reading : ∀ y (h : valid y), sur y h → rows y h → V → ℝ)
    {κ a₀ : ℝ} (hle : κ ≤ a₀)
    (hball : ∀ y, ball y a₀ → ball y κ)
    (hmono : ∀ y (h : valid y), bounds y h a₀ → bounds y h κ)
    (hcore : ∀ y ∈ K, ∃ h : valid y,
      ball y a₀ ∧ schur1 y h ∧ schur2 y h ∧ bounds y h a₀ ∧
      (∀ t : U, ‖t‖ = 1 → a₀ ≤ energy y h t) ∧
      ∃ (s : sur y h) (rw : rows y h), ∀ t : V, ‖t‖ = 1 → a₀ ≤ reading y h s rw t) :
    ∀ y ∈ K, ∃ h : valid y,
      ball y κ ∧ schur1 y h ∧ schur2 y h ∧ bounds y h κ ∧
      (∀ t : U, ‖t‖ = 1 → κ ≤ energy y h t) ∧
      ∃ (s : sur y h) (rw : rows y h), ∀ t : V, ‖t‖ = 1 → κ ≤ reading y h s rw t := by
  intro y hy
  obtain ⟨h, hb, s1, s2, fl, en, s, rw, rd⟩ := hcore y hy
  exact ⟨h, hball y hb, s1, s2, hmono y h fl,
    fun t ht => hle.trans (en t ht), s, rw, fun t ht => hle.trans (rd t ht)⟩

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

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

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.nativeStressAtMark MaterialKernelPatch.physicalWeakReading
  MaterialKernelPatch.RawSignedProgram.floorAt
  materialPencilRead
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

theorem gaussianCoreReadings_mono_diag
    {ord : lo ≤ hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
    {q : Parameter} {sign : ℝ}
    {μ : ChartSpace → UnitMark}
    {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
    {a : ChartSpace} {ha : (q,a) ∈ P.rawSource}
    {onto : Surjective (Cmp P q a ha imm)} {τ : (Cmp P q a ha imm).ker}
    {plane : Submodule ℝ (Model →L[ℝ] ℝ)} {piv : Fin (Module.finrank ℝ (Model →L[ℝ] ℝ))}
    {F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) (originalMaterialPivot (X := Model →L[ℝ] ℝ) piv)
      (P.cubicBeta (SiteAt P q a)) (P.cubicMask (SiteAt P q a)) n}
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot (X := Model →L[ℝ] ℝ) piv) F)
    (j : Fin (n / (17 * 96))) (v : Fin 96 → ℝ)
    (K : Set ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker))
    (κ a₀ : ℝ) (le : κ ≤ a₀)
    (hcore : L.gaussianCoreReadings g j v K a₀) :
    L.gaussianCoreReadings g j v K κ := by
  let Z := (Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker
  let Groups := Fin (n / (17 * 96))
  let ball (w : Z) (c : ℝ) : Prop :=
    Metric.closedBall (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left w j) c
      ⊆ gaussianSuccessWindow v
  let schur1 (w : Z) (hx : w.1 ∈ P.rawSource) : Prop :=
    Surjective (intrinsicTerminalSchur (materialCubicHeld (P.cubicOperator b (SiteAt P w.1.1 w.1.2)))
      (plane ⊓ (originalMaterialPivot (X := Model →L[ℝ] ℝ) piv).read.ker)
      (Cmp P w.1.1 w.1.2 hx imm) (L.u j w))
  let schur2 (w : Z) (hx : w.1 ∈ P.rawSource) : Prop :=
    Surjective (intrinsicTerminalSchur (materialCubicHeld (P.cubicOperator b (SiteAt P w.1.1 w.1.2)))
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P w.1.1 w.1.2))))
      (Cmp P w.1.1 w.1.2 hx imm) (L.u j w))
  let sur (w : Z) (hx : w.1 ∈ P.rawSource) : Prop := Surjective (Cmp P w.1.1 w.1.2 hx imm)
  let rows (w : Z) (hx : w.1 ∈ P.rawSource) : Prop :=
    ∀ j' i', L.right j' w i' ∈ rightAt (materialCubicHeld (P.cubicOperator b (SiteAt P w.1.1 w.1.2)))
      (Cmp P w.1.1 w.1.2 hx imm) (L.u j' w)
  let energy (w : Z) (hx : w.1 ∈ P.rawSource) (t : Groups × Fin 96 → ℝ) :=
    let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
    let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
    let frame := fun i : Groups × Fin 96 =>
      (nat (e ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm (L.left i.1 w i.2)))).val
    stressMetricForm g (sprayMark ord (μ w.1.2)).1 (∑ i, t i • frame i) (∑ i, t i • frame i)
  let reading (w : Z) (hx : w.1 ∈ P.rawSource) (s : sur w hx) (rw : rows w hx) (t : Groups × Fin 2 → ℝ) :=
    let hs := P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx
    let weak := fun i : Groups × Fin 2 =>
      P.physicalWeakReading b w.1.1 (SiteAt P w.1.1 w.1.2) hs imm s (L.u i.1 w) ⟨_, rw i.1 i.2⟩
    ‖(∑ i, t i • weak i).toContinuousLinearMap‖
  exact mono_core_abstract (U := Groups × Fin 96 → ℝ) (V := Groups × Fin 2 → ℝ)
    K (fun w => w.1 ∈ P.rawSource) ball schur1 schur2 L.floorAt sur rows energy reading
    le (fun _ hb => (Metric.closedBall_subset_closedBall le).trans hb)
    (fun w hx fl => L.floorAt_mono le fl) hcore

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
