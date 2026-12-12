import CriticalEmbedding.Coefficients.NativeSignedSchurElection
import CriticalEmbedding.Coefficients.NativeElectedMetricHistory

/-! # Original signed groups and the responding history -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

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

section
open MeasureTheory
open scoped MeasureTheory

-- Buy the terminal estimates at the point selected by the original rotation.
private theorem buySchurHistory {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [Zero X] (ν : Measure X) {groups rotation unit reads history : X → Prop}
    (pick : ∀ test : X → Prop, (∀ᵐ x ∂ν, test x) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, test q ∧ groups q ∧ rotation q ∧ unit q ∧ reads q)
    (buy : ∀ q, reads q → history q) :
    ∀ test : X → Prop, (∀ᵐ x ∂ν, test x) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, test q ∧ groups q ∧ rotation q ∧ unit q ∧ history q := by
  intro test pass U op hU
  obtain ⟨q,hq,ok,hgroups,rot,energy,read⟩ := pick test pass U op hU
  exact ⟨q,hq,ok,hgroups,rot,energy,buy q read⟩

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i

open Endpoint CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  {«ι» : Type*} [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (CriticalEmbedding.E n))
  (maximal : ∀ i,chart i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
  (K : «ι» → Set (CriticalEmbedding.E n))
  (compact : ∀ i,IsCompact (K i)) (within : ∀ i,K i⊆(chart i).target)

include maximal compact within in
/-- The horizontal graph, its scalar and derivative readings, and the
positive Hessian and Schur groups share one coupling and rotation.
The desired terminal jet accuracy may still be chosen afterwards. -/
theorem elected_signed_schur_history (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rotations : RotatedSignedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
      ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ q : Parameter,extra q) → ∀ U : Set Parameter, IsOpen U → 0∈U →
          ∃ q∈U,extra q ∧ OriginalSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q ∧
            OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
            FixedRotationGraphProgram (hh := hh) (seed := seed) (spray := spray) (q := q) (chart := chart) (K := K)
              (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
              (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields) := by
  obtain ⟨E,V,B,hV,slab,smooth,norm,compare,spray,pick⟩ := rotations
  refine ⟨E,V,B,hV,slab,smooth,norm,compare,spray,?_⟩
  refine buySchurHistory (X := Parameter) volume pick ?_
  intro q read
  exact buy_fixed_rotation (hh := hh) (seed := seed) (spray := spray) (q := q)
    (chart := chart) (maximal := maximal) (K := K) (compact := compact) (within := within) prices read

include maximal compact within in
/-- The horizontal graph, its scalar and derivative readings, and the
positive Hessian and the parametrized regular Schur groups share
one coupling and rotation.
The desired terminal jet accuracy may still be chosen afterwards. -/
theorem elected_regular_schur_history (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rotations : RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
      ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ q : Parameter,extra q) → ∀ U : Set Parameter, IsOpen U → 0∈U →
          ∃ q∈U,extra q ∧ OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q ∧
            OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
            FixedRotationGraphProgram (hh := hh) (seed := seed) (spray := spray) (q := q) (chart := chart) (K := K)
              (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
              (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields) := by
  obtain ⟨E,V,B,hV,slab,smooth,norm,compare,spray,pick⟩ := rotations
  refine ⟨E,V,B,hV,slab,smooth,norm,compare,spray,?_⟩
  refine buySchurHistory (X := Parameter) volume pick ?_
  intro q read
  exact buy_fixed_rotation (hh := hh) (seed := seed) (spray := spray) (q := q)
    (chart := chart) (maximal := maximal) (K := K) (compact := compact) (within := within) prices read

#print axioms buySchurHistory
#print axioms elected_signed_schur_history
#print axioms elected_regular_schur_history

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
