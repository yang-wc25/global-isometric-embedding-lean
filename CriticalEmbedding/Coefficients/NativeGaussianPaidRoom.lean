import CriticalEmbedding.Coefficients.NativeFiniteGaussianRooms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings
import CriticalEmbedding.Coefficients.NativeGaussianSuccessNeighborhood
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreJets

/-! Local compact neighborhoods for a single selected Gaussian neighborhood,
with simultaneous lower group-norm bounds and upper jet prices on the same program. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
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
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section PaidRoomCore

private theorem paid_room_contDiff_core
    {k₁ k₂ k₃ k₄ : ℕ} {M₁ S Y : Type*}
    [NormedAddCommGroup M₁] [NormedSpace ℝ M₁] [LocallyCompactSpace M₁]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [TopologicalSpace Y]
    (s : Set ((Fin k₁ → ℝ) × (M₁ × (ℝ × (Fin k₂ → EuclideanSpace ℝ (Fin 1))))))
    (w0 : s × EuclideanSpace ℝ (Fin k₃))
    (proj : s × EuclideanSpace ℝ (Fin k₃) → Y) (y : Y) (hit : proj w0 = y)
    (hopen : ∀ t ∈ 𝓝 w0, proj '' t ∈ 𝓝 (proj w0))
    (F : (((Fin k₁ → ℝ) × (M₁ × (ℝ × (Fin k₂ → EuclideanSpace ℝ (Fin 1))))) ×
      EuclideanSpace ℝ (Fin k₃)) → Fin k₄ → S)
    (reg : Set (((Fin k₁ → ℝ) × (M₁ × (ℝ × (Fin k₂ → EuclideanSpace ℝ (Fin 1))))) ×
      EuclideanSpace ℝ (Fin k₃)))
    (opReg : IsOpen reg) (h0 : (w0.1.val, w0.2) ∈ reg)
    (hsmooth : ContDiffOn ℝ ∞ F reg) (j : Fin k₄)
    (V : Set (((Fin k₁ → ℝ) × (M₁ × (ℝ × (Fin k₂ → EuclideanSpace ℝ (Fin 1))))) ×
      EuclideanSpace ℝ (Fin k₃)))
    (opV : IsOpen V) (atV : (w0.1.val, w0.2) ∈ V) (inReg : V ⊆ reg)
    {r : ℝ} (hr : 0 < r) :
    ∃ (O : Set Y)
      (K : Set (((Fin k₁ → ℝ) × (M₁ × (ℝ × (Fin k₂ → EuclideanSpace ℝ (Fin 1))))) ×
        EuclideanSpace ℝ (Fin k₃))),
      IsOpen O ∧ y ∈ O ∧ IsCompact K ∧ K ⊆ reg ∧
      (∀ w ∈ K, w ∈ V ∧ dist (F w j) (F (w0.1.val, w0.2) j) < r / 2) ∧
      (∀ y' ∈ O, ∃ w : s × EuclideanSpace ℝ (Fin k₃), (w.1.val, w.2) ∈ K ∧ proj w = y') := by
  let strip : s × EuclideanSpace ℝ (Fin k₃) →
      (((Fin k₁ → ℝ) × (M₁ × (ℝ × (Fin k₂ → EuclideanSpace ℝ (Fin 1))))) ×
        EuclideanSpace ℝ (Fin k₃)) :=
    fun w => (w.1.val, w.2)
  have hstrip : Continuous strip :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let c := strip w0
  have hR : ContinuousAt (fun w => F w j) c :=
    (continuous_apply j).continuousAt.comp (hsmooth.continuousOn.continuousAt (opReg.mem_nhds h0))
  have hnear : V ∩ (fun w => F w j) ⁻¹' Metric.ball (F c j) (r / 2) ∈ 𝓝 c :=
    Filter.inter_mem (opV.mem_nhds atV) (hR (Metric.ball_mem_nhds _ (half_pos hr)))
  obtain ⟨K, hK, inside, kc⟩ := local_compact_nhds hnear
  have ks : K ⊆ reg := fun w hw => inReg (inside hw).1
  have hnb : proj '' (strip ⁻¹' K) ∈ 𝓝 y := by
    have h0' := hopen (strip ⁻¹' K) (hstrip.continuousAt.preimage_mem_nhds hK)
    rwa [hit] at h0'
  obtain ⟨O, sub, op, member⟩ := mem_nhds_iff.mp hnb
  refine ⟨O, K, op, member, kc, ks, fun w hw => inside hw, fun y' hy' => ?_⟩
  obtain ⟨w, mem, atY⟩ := sub hy'
  exact ⟨w, mem, atY⟩

private theorem paid_room_ball_transfer {T : Type*} [PseudoMetricSpace T]
    {Good : T → Prop} {c w : T} {r a₀ : ℝ}
    (all : ∀ u ∈ Metric.closedBall c r, Good u)
    (hw : dist w c < r / 2) :
    ∀ u ∈ Metric.closedBall w (min a₀ (r / 2)), Good u := by
  intro u hu
  apply all
  exact (dist_triangle u w c).trans (by
    have h1 : dist u w ≤ min a₀ (r / 2) := hu
    have h2 : min a₀ (r / 2) ≤ r / 2 := min_le_right _ _
    linarith only [h1, h2, hw])

end PaidRoomCore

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
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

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

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

local notation:max "Room" ord:arg radius:arg B:arg imm:arg q:arg sign:arg order:arg O:arg κ:arg price:arg => PaidGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q sign order O κ price
local notation:max "Stable" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  ord radius B imm q sign y

private theorem paid_room_target_eq
    {ord : lo ≤ hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
    {q : Parameter} {sign : ℝ}
    {μ : ChartSpace → UnitMark}
    {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
    {a : ChartSpace} {ha : (q,a) ∈ P.rawSource}
    {onto : Surjective (Cmp P q a ha imm)}
    {τ : (Cmp P q a ha imm).ker}
    {plane : Submodule ℝ (Model →L[ℝ] ℝ)}
    {piv : CubicWitnessPivot (Model →L[ℝ] ℝ) ℝ}
    {F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) piv (P.cubicBeta (SiteAt P q a))
      (P.cubicMask (SiteAt P q a)) n}
    (L : P.RawSignedProgram b q a ha imm F)
    (w0 : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (j : Fin (n / (17 * 96))) :
    P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left (w0.1.val, w0.2) j =
      physicalCubicTarget
        (columnsOfRealImag ((L.gaussianMatrices b P Names (NB imm μ) (TC μ) (w0.1.val, w0.2) j).1 0)
                           ((L.gaussianMatrices b P Names (NB imm μ) (TC μ) (w0.1.val, w0.2) j).1 1))
        (columnsOfRealImag ((L.gaussianMatrices b P Names (NB imm μ) (TC μ) (w0.1.val, w0.2) j).2 0)
                           ((L.gaussianMatrices b P Names (NB imm μ) (TC μ) (w0.1.val, w0.2) j).2 1)) := by
  unfold MaterialKernelPatch.continuedGaussianTarget MaterialKernelPatch.RawSignedProgram.gaussianMatrices
    pairStructuredReading
  rw [dif_pos w0.1.property]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible]
  MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap
  MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex
  materialPencilRead
  MaterialKernelPatch.RawSignedProgram.gaussianMatrices
  MaterialKernelPatch.continuedGaussianTarget
  MaterialKernelPatch.RawSignedProgram.gaussianProduct
  MaterialKernelPatch.RawSignedProgram.gaussianJetBounds
  MaterialKernelPatch.RawSignedProgram.floorAt
  SmallEndpoint.weak
  NativePhysicalSprayAt
  originalIntegerHeld terminalSolvedScalars

private theorem paid_room_compact_neighborhood
    {ord : lo ≤ hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
    {q : Parameter} {sign : ℝ}
    {μ : ChartSpace → UnitMark}
    {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
    {a : ChartSpace} {ha : (q,a) ∈ P.rawSource}
    {onto : Surjective (Cmp P q a ha imm)}
    {τ : (Cmp P q a ha imm).ker}
    {plane : Submodule ℝ (Model →L[ℝ] ℝ)}
    {piv : CubicWitnessPivot (Model →L[ℝ] ℝ) ℝ}
    {F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) piv (P.cubicBeta (SiteAt P q a))
      (P.cubicMask (SiteAt P q a)) n}
    (L : P.RawSignedProgram b q a ha imm F)
    (w0 : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (h0 : (w0.1.val, w0.2) ∈ L.region)
    (y : Moving radius B) (hit : P.movingStressMarkMap b q a ha imm w0 = y)
    (j : Fin (n / (17 * 96)))
    (smooth : ContDiffOn ℝ ∞
      (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left) L.region)
    (V : Set ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker))
    (opV : IsOpen V) (atV : (w0.1.val, w0.2) ∈ V) (inReg : V ⊆ L.region)
    {r : ℝ} (hr : 0 < r) :
    ∃ (O : Set (Moving radius B))
      (K : Set ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)),
      IsOpen O ∧ y ∈ O ∧ IsCompact K ∧ K ⊆ L.region ∧
      (∀ w ∈ K, w ∈ V ∧
        dist (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left w j)
             (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left (w0.1.val, w0.2) j) < r / 2) ∧
      (∀ y' ∈ O, ∃ w : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker,
        (w.1.val, w.2) ∈ K ∧ P.movingStressMarkMap b q a ha imm w = y') :=
  paid_room_contDiff_core P.rawSource w0
    (P.movingStressMarkMap b q a ha imm) y hit
    (fun s hs => (P.moving_stress_mark_section b q a ha imm w0).image_mem_nhds hs)
    (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left)
    L.region L.opened h0 smooth j V opV atV inReg hr

private theorem paid_room_assemble_readings
    {ord : lo ≤ hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
    {q : Parameter} {sign : ℝ}
    {μ : ChartSpace → UnitMark}
    {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
    {a : ChartSpace} {ha : (q,a) ∈ P.rawSource}
    {onto : Surjective (Cmp P q a ha imm)}
    {τ : (Cmp P q a ha imm).ker}
    {plane : Submodule ℝ (Model →L[ℝ] ℝ)}
    {piv : Fin (Module.finrank ℝ (Model →L[ℝ] ℝ))}
    {F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) (originalMaterialPivot piv)
      (P.cubicBeta (SiteAt P q a)) (P.cubicMask (SiteAt P q a)) n}
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot piv) F)
    (w0 : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (j : Fin (n / (17 * 96))) (v : Fin 96 → ℝ)
    (V K : Set ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker))
    (a₀ r : ℝ)
    (all : Metric.closedBall
      (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left (w0.1.val, w0.2) j) r
      ⊆ gaussianSuccessWindow v)
    (inside : ∀ w ∈ K, w ∈ V ∧
      dist (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left w j)
           (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left (w0.1.val, w0.2) j) < r / 2)
    (schur : ∀ t' ∈ V, ∃ hx : t'.1 ∈ P.rawSource,
      let s'' := SiteAt P t'.1.1 t'.1.2
      let W'' := materialCubicHeld (P.cubicOperator b s'')
      let C'' := Cmp P t'.1.1 t'.1.2 hx imm
      Surjective (intrinsicTerminalSchur W'' (plane ⊓ (originalMaterialPivot (X := Model →L[ℝ] ℝ) piv).read.ker) C'' (L.u j t')) ∧
      Surjective (intrinsicTerminalSchur W'' (Submodule.span ℝ (Set.range (P.cubicBeta s''))) C'' (L.u j t')))
    (bounds : ∀ w ∈ K, ∃ hx : w.1 ∈ P.rawSource,
      let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
      let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
      let frame := fun i : Fin (n / (17 * 96)) × Fin 96 =>
        (nat (e ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm (L.left i.1 w i.2)))).val
      let hs := P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx
      L.floorAt w hx a₀ ∧
      (∀ t : Fin (n / (17 * 96)) × Fin 96 → ℝ, ‖t‖ = 1 →
        a₀ ≤ stressMetricForm g (sprayMark ord (μ w.1.2)).1 (∑ i, t i • frame i) (∑ i, t i • frame i)) ∧
      ∃ (onto' : Surjective (Cmp P w.1.1 w.1.2 hx imm))
        (right : ∀ j' i', L.right j' w i' ∈ rightAt (materialCubicHeld (P.cubicOperator b (SiteAt P w.1.1 w.1.2))) (Cmp P w.1.1 w.1.2 hx imm) (L.u j' w)),
        let weak := fun i : Fin (n / (17 * 96)) × Fin 2 =>
          P.physicalWeakReading b w.1.1 (SiteAt P w.1.1 w.1.2) hs imm onto' (L.u i.1 w) ⟨_, right i.1 i.2⟩
        ∀ t : Fin (n / (17 * 96)) × Fin 2 → ℝ, ‖t‖ = 1 →
          a₀ ≤ ‖(∑ i, t i • weak i).toContinuousLinearMap‖) :
    L.gaussianCoreReadings g j v K (min a₀ (r / 2)) := by
  intro w hw
  obtain ⟨hx, floor, energy, sur, right, weak⟩ := bounds w hw
  obtain ⟨_, two⟩ := schur w (inside w hw).1
  have le : min a₀ (r / 2) ≤ a₀ := min_le_left _ _
  exact ⟨hx, paid_room_ball_transfer all (inside w hw).2, two.1, two.2, L.floorAt_mono le floor,
    fun t ht => le.trans (energy t ht), sur, right, fun t ht => le.trans (weak t ht)⟩

theorem OriginalGaussianNeighborhoodAt.paid_room
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter) (sign : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : Marks,Surjective (Hold k))
    (order : ℕ) (y : Moving radius B) (stable : Stable width.le radius B imm q sign y) :
    ∃ (O : Set (Moving radius B)) (κ price : ℝ),IsOpen O ∧ y∈O ∧ 0<κ ∧ 0<price ∧
      Room width.le radius B imm q sign order O κ price := by
  classical
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w0,h0,hit,j,_,_,rank,ind,⟨V,opV,atV,inReg,schur⟩,_⟩ := stable
  have eq := paid_room_target_eq b «D» raw z m ρ sf θ d ds ε δ C code L w0 j
  obtain ⟨v,r,hr,all⟩ := gaussianSuccessWindow_ball _ _ rank ind
  rw [←eq] at all
  have smooth := L.structured_smooth b P Names (NB imm μ) (TC μ) width spray hf hflag hsite hinner hsol gonto
  obtain ⟨O,K,op,member,kc,ks,inside,cover⟩ := paid_room_compact_neighborhood b «D» raw z m ρ sf θ d ds ε δ C code
    L w0 h0 y hit j smooth V opV atV inReg hr
  obtain ⟨a₀,ha₀,bounds⟩ := L.compact_original_group_norms g width spray hf hflag hsite hinner hsol K kc ks
  obtain ⟨price,hprice,paid⟩ := L.compact_gaussian_jets Names (NB imm μ) (TC μ) width spray hf hflag hsite hinner hsol
    gonto order K kc ks
  exact ⟨O,min a₀ (r/2),price,op,member,lt_min ha₀ (half_pos hr),hprice,
    μ,P,a,ha,onto,τ,plane,piv,dim,F,L,j,v,K,kc,ks,
    paid_room_assemble_readings b «D» raw z m ρ sf θ d ds ε δ C code g L w0 j v V K a₀ r all inside schur bounds,
    paid,cover⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
