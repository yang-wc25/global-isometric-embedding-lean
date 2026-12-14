import CriticalEmbedding.Coefficients.NativeMaterialSignedGroups

/-! Common positive coupling interval for the original signed group election. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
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

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

/-- Every coupling in the common interval gives the same positive optional
floor, both signatures, a smooth solution, and the held and complex direction
bounds at every original mark. -/
theorem NativeMainlineWindow.original_signed_group_window
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ t κ : ℝ, 0 < t ∧ 0 < κ ∧ ∀ e ∈ Ioc 0 t,
      OriginalOptionalFloor (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z sf ds m ρ θ d g lo hi δ C code e κ ∧
      originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) e ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds e) ∧
      (∀ k : PaidMark n M lo hi, Surjective (originalIntegerHeld (I := IM) (M := M) (n := n)
        (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C e k)) ∧
      ∀ k : PaidMark n M lo hi, NativeStress.OriginalComplexDirections (I := IM) (n := n)
        (M := M) (pos := pos) «D» b k.1
        (NativeStress.nativeOriginalHeldOperator (I := IM) (n := n) (M := M) (pos := pos)
          (Nmin := Nmin) (lo := lo) (hi := hi) «D» raw z m ρ θ d ds δ C code e k) := by
  have basic := NativeMainlineWindow.basic (I := IM) (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code full
  have exactHeld := NativeBasicRankWindow.exact_held (I := IM) (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨t₀,κ,ht₀,hκ,optional⟩ :=
    NativeExactHeldWindow.original_optional_floor (I := IM) (n := n) (M := M) (pos := pos)
      (Nmin := Nmin) «D» raw z sf ds b m ρ θ d g lo hi δ C code exactHeld
  obtain ⟨t₁,_,ht₁,_,signed⟩ :=
    original_material_signature_window b «D» raw z m ρ sf θ d ds δ C code g full
  obtain ⟨_,_,pay⟩ := full
  obtain ⟨_,_,t₂,_,ht₂,_,_,_,_,_,solve,works⟩ := pay
  refine ⟨min t₀ (min t₁ t₂),κ,lt_min ht₀ (lt_min ht₁ ht₂),hκ,?_⟩
  intro e he
  obtain ⟨h₀,tail⟩ := le_min_iff.mp he.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp tail
  have absE : |e| = e := abs_of_pos he.1
  have paid := works e ⟨he.1,h₂⟩
  refine ⟨optional e (absE.le.trans h₀),(signed e ⟨he.1,h₁⟩).2,
    (solve e (absE.le.trans h₂)).1,?_,?_⟩
  · intro k
    exact ((paid.1.1.1.2.2.2 k).1).1
  · intro k
    exact NativeStress.original_complex_direction_bounds «D» b _ _
      (NativeStress.native_original_products «D» raw hf z m ρ θ d ds δ C code e k) (paid.1.1.2 k)

#print axioms NativeMainlineWindow.original_signed_group_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
