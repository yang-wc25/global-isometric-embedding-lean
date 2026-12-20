import CriticalEmbedding.Coefficients.NativeFiniteGaussianRooms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings
import CriticalEmbedding.Coefficients.NativeGaussianSuccessNeighborhood

/-! Opaque chart-neighborhood extraction and target agreement for a single
selected Gaussian neighborhood. -/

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

theorem prod_top_eq_normed {A B : Type*}
    [nA : NormedAddCommGroup A] [nB : NormedAddCommGroup B]
    {tA : TopologicalSpace A} {tB : TopologicalSpace B}
    (hA : tA = nA.toUniformSpace.toTopologicalSpace)
    (hB : tB = nB.toUniformSpace.toTopologicalSpace) :
    @Prod.instTopologicalSpace A B tA tB =
      (Prod.normedAddCommGroup (E := A) (F := B)).toUniformSpace.toTopologicalSpace := by
  subst hA; subst hB; rfl

theorem pi_top_eq_normed {ι : Type*} [Fintype ι] {A : Type*}
    [nA : NormedAddCommGroup A] {tA : TopologicalSpace A}
    (hA : tA = nA.toUniformSpace.toTopologicalSpace) :
    @Pi.topologicalSpace ι (fun _ => A) (fun _ => tA) =
      (@Pi.normedAddCommGroup ι (fun _ => A) _ (fun _ => nA)).toUniformSpace.toTopologicalSpace := by
  subst hA; rfl

theorem paid_room_contDiff_core_eq
    {E S Y W ι : Type*}
    {tE : TopologicalSpace E} (hLC : @LocallyCompactSpace E tE)
    [nE : NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : tE = nE.toUniformSpace.toTopologicalSpace)
    [Fintype ι] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [TopologicalSpace Y] [TopologicalSpace W]
    (strip : W → E) (hstrip : @Continuous W E _ tE strip) (w0 : W)
    (proj : W → Y) (y : Y) (hit : proj w0 = y)
    (hopen : ∀ t ∈ 𝓝 w0, proj '' t ∈ 𝓝 (proj w0))
    (F : E → ι → S) (reg : Set E) (opReg : @IsOpen E tE reg) (h0 : strip w0 ∈ reg)
    (hsmooth : ContDiffOn ℝ ∞ F reg) (j : ι)
    (V : Set E) (opV : @IsOpen E tE V) (atV : strip w0 ∈ V) (inReg : V ⊆ reg)
    {r : ℝ} (hr : 0 < r) :
    ∃ (O : Set Y) (K : Set E),
      IsOpen O ∧ y ∈ O ∧ @IsCompact E tE K ∧ K ⊆ reg ∧
      (∀ w ∈ K, w ∈ V ∧ dist (F w j) (F (strip w0) j) < r / 2) ∧
      (∀ y' ∈ O, ∃ w : W, strip w ∈ K ∧ proj w = y') := by
  subst ht
  letI : LocallyCompactSpace E := hLC
  let c := strip w0
  have hR : ContinuousAt (fun w => F w j) c :=
    (contDiffOn_pi.mp hsmooth j).continuousOn.continuousAt (opReg.mem_nhds h0)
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

theorem paid_room_ball_transfer {T : Type*} [PseudoMetricSpace T]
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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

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

theorem paid_room_target_eq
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

theorem paid_room_compact_neighborhood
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
  paid_room_contDiff_core_eq
    (E := (Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (tE := inferInstance) inferInstance
    (prod_top_eq_normed
      (prod_top_eq_normed (pi_top_eq_normed rfl)
        (prod_top_eq_normed rfl (prod_top_eq_normed rfl (pi_top_eq_normed rfl))))
      rfl)
    (fun w : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker => (w.1.val, w.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    w0
    (P.movingStressMarkMap b q a ha imm) y hit
    (fun s hs => (P.moving_stress_mark_section b q a ha imm w0).image_mem_nhds hs)
    (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left)
    L.region L.opened h0 smooth j V opV atV inReg hr

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
