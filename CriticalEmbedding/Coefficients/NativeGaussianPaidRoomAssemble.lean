import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

/-! Combine `L.compact_original_group_norms`, pointwise Schur surjectivity, and the
structured-target success ball into `L.gaussianCoreReadings`. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 100000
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

section AssembleHelpers

private theorem finset_sum_smul_congr {ι V : Type*} {s : Finset ι}
    {m₁ m₂ : AddCommMonoid V} {sm₁ sm₂ : SMul ℝ V}
    (h0 : @Zero.zero V m₁.toZero = @Zero.zero V m₂.toZero)
    (hadd : ∀ x y, @HAdd.hAdd V V V (@instHAdd _ m₁.toAdd) x y =
      @HAdd.hAdd V V V (@instHAdd _ m₂.toAdd) x y)
    (hsmul : ∀ r x, @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₁) r x =
      @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₂) r x)
    (t : ι → ℝ) (v : ι → V) :
    @Finset.sum ι V m₁ s (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₁) (t i) (v i)) =
    @Finset.sum ι V m₂ s (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₂) (t i) (v i)) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]; exact h0
  · intro a s' ha ih
    simp only [Finset.sum_insert ha]
    rw [hadd, hsmul, ih]

private theorem stressMetricForm_sum_le_of_eq {ι V : Type*} [Fintype ι]
    (B : V → V → ℝ) {m₁ m₂ : AddCommMonoid V} {sm₁ sm₂ : SMul ℝ V}
    (h0 : @Zero.zero V m₁.toZero = @Zero.zero V m₂.toZero)
    (hadd : ∀ x y, @HAdd.hAdd V V V (@instHAdd _ m₁.toAdd) x y =
      @HAdd.hAdd V V V (@instHAdd _ m₂.toAdd) x y)
    (hsmul : ∀ r x, @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₁) r x =
      @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₂) r x)
    (t : ι → ℝ) (v : ι → V) {κ a₀ : ℝ} (hle : κ ≤ a₀)
    (h : a₀ ≤ B (@Finset.sum ι V m₁ Finset.univ (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₁) (t i) (v i)))
                (@Finset.sum ι V m₁ Finset.univ (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₁) (t i) (v i)))) :
    κ ≤ B (@Finset.sum ι V m₂ Finset.univ (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₂) (t i) (v i)))
          (@Finset.sum ι V m₂ Finset.univ (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ sm₂) (t i) (v i))) := by
  have heq := finset_sum_smul_congr (s := Finset.univ) h0 hadd hsmul t v
  rw [← heq]
  exact hle.trans h

private theorem clm_norm_le_of_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N₁ N₂ : Norm (E →L[ℝ] F)}
    (hN : ∀ T, @Norm.norm _ N₁ T = @Norm.norm _ N₂ T)
    {κ a₀ : ℝ} (hle : κ ≤ a₀) (T : E →L[ℝ] F)
    (h : a₀ ≤ @Norm.norm _ N₁ T) :
    κ ≤ @Norm.norm _ N₂ T := by
  rw [← hN T]
  exact hle.trans h

end AssembleHelpers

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

section StressFiberNorms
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
end StressFiberNorms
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

attribute [local irreducible]
  MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap
  MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.nativeStressAtMark
  MaterialKernelPatch.physicalWeakReading
  materialPencilRead
  gaussianSuccessWindow
  intrinsicTerminalSchur originalGaussianBasis originalGaussianTangent completeOutputOrder
  cubicKernelCoordinatesEquiv
  MaterialKernelPatch.continuedGaussianTarget
  MaterialKernelPatch.RawSignedProgram.floorAt
  SmallEndpoint.weak
  NativePhysicalSprayAt
  originalIntegerHeld terminalSolvedScalars

theorem paid_room_assemble_core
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
    (hball : ∀ w ∈ K, Metric.closedBall
      (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left w j) κ
      ⊆ gaussianSuccessWindow v)
    (hschur : ∀ w ∈ K, ∃ hx : w.1 ∈ P.rawSource,
      let s'' := SiteAt P w.1.1 w.1.2
      let W'' := materialCubicHeld (P.cubicOperator b s'')
      let C'' := Cmp P w.1.1 w.1.2 hx imm
      Surjective (intrinsicTerminalSchur W'' (plane ⊓ (originalMaterialPivot (X := Model →L[ℝ] ℝ) piv).read.ker) C'' (L.u j w)) ∧
      Surjective (intrinsicTerminalSchur W'' (Submodule.span ℝ (Set.range (P.cubicBeta s''))) C'' (L.u j w)))
    (hbounds : ∀ w ∈ K, ∃ hx : w.1 ∈ P.rawSource,
      let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
      let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
      let frame := fun i : Fin (n / (17 * 96)) × Fin 96 =>
        (nat (e ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm (L.left i.1 w i.2)))).val
      let hs := P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx
      L.floorAt w hx a₀ ∧
        (∀ t : Fin (n / (17 * 96)) × Fin 96 → ℝ, ‖t‖ = 1 →
          a₀ ≤ stressMetricForm g (sprayMark ord (μ w.1.2)).1 (∑ i, t i • frame i) (∑ i, t i • frame i)) ∧
        ∃ (onto' : Surjective (Cmp P w.1.1 w.1.2 hx imm))
          (right : ∀ j' i', L.right j' w i' ∈
            rightAt (materialCubicHeld (P.cubicOperator b (SiteAt P w.1.1 w.1.2)))
              (Cmp P w.1.1 w.1.2 hx imm) (L.u j' w)),
          let weak := fun i : Fin (n / (17 * 96)) × Fin 2 =>
            P.physicalWeakReading b w.1.1 (SiteAt P w.1.1 w.1.2) hs imm onto' (L.u i.1 w) ⟨_, right i.1 i.2⟩
          ∀ t : Fin (n / (17 * 96)) × Fin 2 → ℝ, ‖t‖ = 1 →
            a₀ ≤ ‖(∑ i, t i • weak i).toContinuousLinearMap‖) :
    L.gaussianCoreReadings g j v K κ :=
  fun w hw =>
    Exists.elim (hbounds w hw) fun hx ⟨floor, energy, hweak⟩ =>
    Exists.elim hweak fun sur hright =>
    Exists.elim hright fun right weak =>
    Exists.elim (hschur w hw) fun _ two =>
      ⟨hx, hball w hw, two.1, two.2, L.floorAt_mono le floor,
        fun t ht => stressMetricForm_sum_le_of_eq
          (fun u u' => stressMetricForm g (sprayMark ord (μ w.1.2)).1 u u')
          rfl (fun _ _ => rfl) (fun _ _ => rfl) t _ le (energy t ht),
        sur, right,
        fun t ht => clm_norm_le_of_eq (fun _ => rfl) le _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
