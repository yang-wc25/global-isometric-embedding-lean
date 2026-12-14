import CriticalEmbedding.Coefficients.NativeRawSchurGroupContinuation

/-! Recover the sign and the null spaces before substituting a
particular Gaussian program and its full physical record. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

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
set_option backward.isDefEq.respectTransparency true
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

attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex

theorem MaterialKernelPatch.signed_kernel_at (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (rows : P.rawSchurGroupAt b q a ha p x hx imm v sign plane pivot u r l) :
  let s := MarkAt p x
  let C₁ := AtCompression p x hx imm
  let W₁ := Forms b P s
  let e := P.varyingStressEquiv b q a ha p x hx imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  ∀ j, 0 < sign*kernelForm W₁ C₁ (e (enc.symm v)) (u j) (u j) := by
  intro s C₁ W₁ e enc j
  let k := sprayMark ord (μ x)
  let Q := e (enc.symm v)
  let native := P.intrinsicStressAtMark b p x hx imm
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
  let σ := Stress.referenceNormalSprayStressQuadratic IM M k.1
  have reading := rows.2.1 Q (u j) (u j)
  have diagonal : pencilAt W₁ C₁ (u j) (u j) Q = originalSquare (I := IM) k.1
      (cot (u j)) (native Q).val :=
    reading.trans (HeldPencil.bilinear_diagonal σ (native Q).val (cot (u j)))
  change 0 < sign*pencilAt W₁ C₁ (u j) (u j) Q
  rw [diagonal]
  exact (rows.2.2 j).2.2.1

#print axioms MaterialKernelPatch.signed_kernel_at

/-- A complete ordered basis supplies both ambient independence
and membership, before substituting any material coordinates. -/
private theorem basis_columns {V : Type*} [AddCommGroup V] [Module ℝ V]
    {rank : ℕ} (A : Submodule ℝ V) (f : Fin rank → V) (b : Module.Basis (Fin rank) ℝ A)
    (agree : ∀ i, (b i:V) = f i) :
    LinearIndependent ℝ f ∧ ∀ i, f i ∈ A := by
  have eq : f = A.subtype ∘ b := funext (fun i => (agree i).symm)
  rw [eq]
  exact ⟨b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr A.subtype_injective),
    fun i => (b i).property⟩

theorem MaterialKernelPatch.marked_kernel_rows (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (rows : P.rawSchurGroupAt b q a ha p x hx imm v sign plane pivot u r l) :
  let s := MarkAt p x
  let C₁ := AtCompression p x hx imm
  let W₁ := Forms b P s
  let e := P.varyingStressEquiv b q a ha p x hx imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  ∀ j,
    let left := fun i => e (enc.symm (l j i))
    finrank ℝ (rightAt W₁ C₁ (u j)) = 96 ∧
      (∀ i, r j i ∈ rightAt W₁ C₁ (u j)) ∧
      LinearIndependent ℝ left ∧ ∀ i, left i ∈ leftAt W₁ C₁ (u j) := by
  intro s C₁ W₁ e enc j left
  have root := rows.2.2 j
  have pick := root.2.2.2.2.2
  refine ⟨root.2.2.2.1,root.2.2.2.2.1,?_⟩
  exact basis_columns (leftAt W₁ C₁ (u j)) left pick.choose pick.choose_spec

#print axioms MaterialKernelPatch.marked_kernel_rows

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
