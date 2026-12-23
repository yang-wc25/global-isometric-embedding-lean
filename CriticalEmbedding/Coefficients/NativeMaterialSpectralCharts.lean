import CriticalEmbedding.Coefficients.NativeNominalStressCoordinates
import CriticalEmbedding.Coefficients.NativeMeasuredMaterialNodes
import CriticalEmbedding.Coefficients.NativeTerminalRadiusPrices
import CriticalEmbedding.Coefficients.NativeUnitKernelTransport
import CriticalEmbedding.Coefficients.NativeGaussianAmbientCoefficients
import CriticalEmbedding.Coefficients.NativeFrozenMaterialRows
import CriticalEmbedding.Coefficients.NativeComparisonPrices
import CriticalEmbedding.Coefficients.NativeSpatialOperatorPrice
import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice
import CriticalEmbedding.Coefficients.NativeReachedPacketObservation
import CriticalEmbedding.Coefficients.NativeGaussianFullShapeGroup
import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import CriticalEmbedding.Coefficients.NativeElectedTerminalDisplacement
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets
import CriticalEmbedding.Convergence.PhysicalAnalyticClass
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.NewBatch08.PacketFamilyJets
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import GlobalEmbedding.Offline.LocalKernelGain
import GlobalEmbedding.Offline.LocalSmoothingEstimates
import GlobalEmbedding.Offline.FixedSmoothingKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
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

namespace SpectralRoomShared
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
@[instance_reducible] def relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
attribute [local instance] relClosed
@[instance_reducible] def sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance] sqNorm
@[instance_reducible] def compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
@[instance_reducible] def oldNorm {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    (x : M) : NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
attribute [local instance] oldNorm
@[instance_reducible] def oldSpace {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    (x : M) : NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
attribute [local instance] oldSpace
@[instance_reducible] def oldFinite {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    (x : M) : FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))
attribute [local instance] NewBatch05.realAngleChartedSpace
@[instance_reducible] def sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
@[instance_reducible] def formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
end SpectralRoomShared


attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  SpectralRoomShared.relClosed SpectralRoomShared.sqNorm SpectralRoomShared.compactAngle
  SpectralRoomShared.oldNorm SpectralRoomShared.oldSpace SpectralRoomShared.oldFinite
  NewBatch05.realAngleChartedSpace SpectralRoomShared.sprayTorusChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "ChartSpace" => (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (CriticalEmbedding.E n →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

section BufferedCore

attribute [local irreducible] MaterialKernelPatch.rawSchurGroupAt MaterialKernelPatch.rawSignedCubic

open CriticalEmbedding.ThirdBatch06
local notation "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)
attribute [local instance] SpectralRoomShared.formAddGroup

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
  {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm).ker}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation "At" w:arg => S P (w).1.1 (w).1.2
local notation "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {b}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}


set_option backward.isDefEq.respectTransparency false in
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

private theorem bddAbove_image_exists {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hs : IsCompact s) (hf : ContinuousOn f s) : ∃ lim : ℝ, ∀ x ∈ s, f x ≤ lim :=
  let ⟨lim, hlim⟩ := hs.bddAbove_image hf
  ⟨lim, fun x hx => hlim ⟨x, hx, rfl⟩⟩

set_option maxHeartbeats 2400000 in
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
      let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hp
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
  let cost (w : K) := (∑ ν : Fin 2,∑ i : Fin 96,‖dv w (tv ν i w)‖)*(∑ i : Fin 96,‖stress i w‖)
  have continuousCost : ContinuousOn cost A₀ := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun w : A₀ =>
      (∑ ν : Fin 2,∑ i : Fin 96,‖dv w.val (tv ν i w.val)‖) * (∑ i : Fin 96,‖stress i w.val‖))
    exact (continuous_finsetSum _ (fun ν _ => continuous_finsetSum _ (fun i _ =>
      (cv.domRestrict.clm_apply ((ctv ν i).comp continuous_subtype_val)).norm))).mul
      (continuous_finsetSum _ (fun i _ => (cstress i).domRestrict.norm))
  refine Exists.elim (bddAbove_image_exists compA continuousCost) fun lim paid => ?_
  refine ⟨max lim 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro w hw base hp hs cot mark source Y
  let t : K := ⟨w,hw⟩
  let h₀ := P.material_source w.1.2 hs
  let e₀ := (chart_tangent_equiv h₀).choose
  let co := originalStressCoordinates b h₀
  have primitive (i : Fin 96) : co.symm (U i w)=Y i :=
    (congrArg co.symm (P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (L.left j w i))).trans
      (co.symm_apply_apply (Y i))
  have tangent (ν : Fin 2) (i : Fin 96) : (chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))=dv t (tv ν i t) :=
    (spectral_tangent_change h₀ source _).trans
      (congrArg (dv t)
        ((congrArg (fun Q => e₀ (originalStressTangent mark.1.1 Q (cot (L.right j w ν))))
          (primitive i).symm).trans
          (P.gaussian_anchor_tangent (b := b) w.1 hs (U i w) (L.right j w ν))))
  have chartStress (i : Fin 96) : originalChartTensorEquiv tensor source (Y i)=stress i t := by
    let v := model.symm (U i w)
    have frame : originalStressFrame b P.anchor mark.1.1 h₀ v=Y i :=
      co.injective ((modelPrimitiveCoordinates_original b h₀ v).symm.trans
        ((model.apply_symm_apply (U i w)).trans
          (P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (L.left j w i))))
    exact (congrArg (originalChartTensorEquiv tensor source) frame.symm).trans
      (spectral_stress_change b tensor h₀ source v)
  have hsum₁ : (∑ ν : Fin 2,∑ i : Fin 96,‖(chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))‖) =
      ∑ ν : Fin 2,∑ i : Fin 96,‖dv t (tv ν i t)‖ :=
    Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun i _ => congrArg norm (tangent ν i)
  have hsum₂ : (∑ k : Fin 96,‖originalChartTensorEquiv tensor source (Y k)‖) =
      ∑ k : Fin 96,‖stress k t‖ :=
    Finset.sum_congr rfl fun k _ => congrArg norm (chartStress k)
  exact (congrArg₂ (· * ·) hsum₁ hsum₂).trans_le ((paid t base).trans (le_max_left _ _))


set_option backward.isDefEq.respectTransparency false in
private theorem gaussianSpeedPacket_lift_reads_material
    (b : Module.Basis (Fin n) ℝ Model) (P : Patch ord radius B μ)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (w1 : Parameter×ChartSpace) (hp : w1∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto' : Surjective (P.cubicCompression b w1.1 (w1.2,(P.rawRead w1).2)
      (P.within_support (materialRawDecode (n := n) w1.1,w1.2) hp) imm))
    (gonto : Surjective (Hold (sprayMark ord (μ w1.2))))
    {t' r' : ℕ} (names : Fin t' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
    (frame : CriticalEmbedding.E r' ≃ₗᵢ[ℝ] Nrm (μ w1.2).1.1) (u rσ rν : Cov)
    (member : rσ ∈ rightAt (materialCubicHeld (P.cubicOperator b (w1.2,(P.rawRead w1).2)))
      (P.cubicCompression b w1.1 (w1.2,(P.rawRead w1).2)
        (P.within_support (materialRawDecode (n := n) w1.1,w1.2) hp) imm) u)
    (Ai Ak Q : Primitives) (hQ : P.gaussianJointPacket b w1 Q = P.gaussianSpeedPacket b w1 Ai Ak rν) :
    let p := w1.1
    let x := w1.2
    let hs := P.within_support (materialRawDecode (n := n) p,x) hp
    let co := originalStressCoordinates b (P.material_source x hs)
    let cot := P.cotangentReindex (x,(P.rawRead (p,x)).2) hs
    let mark := μ x
    let read := P.gaussianNormalRead p x hp names frame u rσ
    physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (co.symm Ak) mark.2
      (materialMarkColumn (f := f) ord radius B mark p) names frame read
      (originalStressTangent mark.1.1 (co.symm Ai) (cot rν)) =
      materialPencilRead b Q u rσ :=
  P.gaussianSpeedPacket_lift_reads b width spray hf w1 hp imm onto' gonto names frame
    u rσ rν member Ai Ak Q hQ

private theorem movingGaussianMatrices_product_entry
    (b₀ : Module.Basis (Fin n) ℝ Model) (P₀ : Patch ord radius B μ)
    (q₀ : Parameter) (a₀ : ChartSpace) (ha₀ : (q₀,a₀)∈P₀.rawSource)
    (imm₀ : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {t' r' : ℕ} (names : Fin t' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r' ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P₀.rawSource)
    (u : Cov) (right : Fin 2 → Cov)
    (left : Fin 96 → CubicKernelCoordinates (P₀.cubicCompression b₀ q₀ (a₀,(P₀.rawRead (q₀,a₀)).2)
      (P₀.within_support (materialRawDecode (n := n) q₀,a₀) ha₀) imm₀).ker)
    (ν σ : Fin 2) (i k : Fin 96) :
    let pair := P₀.movingGaussianMatrices b₀ q₀ a₀ ha₀ imm₀ names basis coords p x hx u right left
    let hs := P₀.within_support (materialRawDecode (n := n) p,x) hx
    let cot := P₀.cotangentReindex (x,(P₀.rawRead (p,x)).2) hs
    let mark := μ x
    let Y := fun l => P₀.gaussianLeftTensor b₀ q₀ a₀ ha₀ imm₀ p x hx (left l)
    let read := P₀.gaussianNormalRead p x hx names (basis x) u (right σ)
    (((pair.1 ν).transpose*(pair.2 σ)) i k) =
      physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y k) mark.2
        (materialMarkColumn (f := f) ord radius B mark p) names (basis x) read
        (originalStressTangent mark.1.1 (Y i) (cot (right ν))) := by
  intro pair hs cot mark Y read
  set_option backward.isDefEq.respectTransparency false in
  exact position_covector_matrix (coords x)
    (fun l => originalStressTangent mark.1.1 (Y l) (cot (right ν)))
    (fun l => physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y l) mark.2
      (materialMarkColumn (f := f) ord radius B mark p) names (basis x) read) i k

set_option maxHeartbeats 2400000 in
theorem MaterialKernelPatch.RawSignedProgram.product_fast_read
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hp : w.1∈P.rawSource)
    (j : Groups) (ν σ : Fin 2) (i k : Fin 96)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (gonto : Surjective (Hold (Mark w)))
    {t r : ℕ} (later : Fin t ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1) :
    let pair := L.gaussianMatrices b P Names (NB imm μ) (TC μ) w j
    let p := w.1.1
    let x := w.1.2
    let mark := μ x
    let cot := P.cotangentReindex (At w) (P.within_support (materialRawDecode p,x) hp)
    let Y := fun l => P.gaussianLeftTensor b q a ha imm p x hp (L.left j w l)
    let e := P.gaussianNormalRead p x hp later normal (L.u j w) (L.right j w σ)
    (((pair.1 ν).transpose*(pair.2 σ)) i k)=
      physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y k) mark.2
        (materialMarkColumn (f := f) ord radius B mark p) later normal e
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν))) := by
  intro pair p x mark cot Y e
  have hphys := L.physical w hw
  have htail := hphys.choose_spec.2.2.2.2
  have onto' := htail.choose
  have members := htail.choose_spec.choose
  let hs := P.within_support (materialRawDecode p,x) hp
  let co := originalStressCoordinates b (P.material_source x hs)
  let A := fun l => P.gaussianLeftPrimitive b q a ha imm w.1 (L.left j w l)
  let speed := P.gaussianSpeedPacket b w.1 (A i) (A k) (L.right j w ν)
  have hmem : speed ∈ (P.gaussianJointPacket b w.1).range :=
    (P.gaussianJointPacket_image b width spray w.1 hp imm onto' gonto speed).mpr
      (P.gaussianSpeedPacket_normal b w.1 (A i) (A k) (L.right j w ν))
  refine Exists.elim (LinearMap.mem_range.mp hmem) fun Q hQ => ?_
  have tensor (l : Fin 96) : co.symm (A l)=Y l :=
    (congrArg co.symm (P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (L.left j w l))).trans
      (co.symm_apply_apply (Y l))
  have sameRead {t' r' : ℕ} (names : Fin t' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
      (frame : CriticalEmbedding.E r' ≃ₗᵢ[ℝ] Nrm mark.1.1) :
      let read := P.gaussianNormalRead p x hp names frame (L.u j w) (L.right j w σ)
      physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y k) mark.2
        (materialMarkColumn (f := f) ord radius B mark p) names frame read
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν))) =
        materialPencilRead b Q (L.u j w) (L.right j w σ) := by
    intro read
    have hlift := gaussianSpeedPacket_lift_reads_material b P width spray hf w.1 hp imm onto' gonto
      names frame (L.u j w) (L.right j w σ) (L.right j w ν) (members j σ) (A i) (A k) Q hQ
    have hsub : physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y k) mark.2
        (materialMarkColumn (f := f) ord radius B mark p) names frame read
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν))) =
        physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (co.symm (A k)) mark.2
          (materialMarkColumn (f := f) ord radius B mark p) names frame read
          (originalStressTangent mark.1.1 (co.symm (A i)) (cot (L.right j w ν))) :=
      congrArg₂ (fun Qk Qi => physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 Qk mark.2
        (materialMarkColumn (f := f) ord radius B mark p) names frame read
        (originalStressTangent mark.1.1 Qi (cot (L.right j w ν)))) (tensor k).symm (tensor i).symm
    exact hsub.trans hlift
  have hpair : pair = P.movingGaussianMatrices b q a ha imm Names (NB imm μ) (TC μ) p x hp
      (L.u j w) (L.right j w) (L.left j w) := dite_eq_left hp
  have hlhs : (((pair.1 ν).transpose*(pair.2 σ)) i k) =
      physicalFastCovector «D» raw z sf d ds δ C code mark.1.1 (Y k) mark.2
        (materialMarkColumn (f := f) ord radius B mark p) Names (originalGaussianBasis (f := f) imm mark.1.1)
        (P.gaussianNormalRead p x hp Names (originalGaussianBasis (f := f) imm mark.1.1) (L.u j w) (L.right j w σ))
        (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν))) :=
    (congrArg (fun M => ((M.1 ν).transpose*(M.2 σ)) i k) hpair).trans
      (movingGaussianMatrices_product_entry b P q a ha imm Names (NB imm μ) (TC μ) p x hp
        (L.u j w) (L.right j w) (L.left j w) ν σ i k)
  exact hlhs.trans ((sameRead Names (originalGaussianBasis (f := f) imm mark.1.1)).trans (sameRead later normal).symm)

set_option maxHeartbeats 2400000 in
/-- The four real matrix contractions for the complete shape jet in a reached
chart. Both matrix bases cancel from each entry, leaving the original named
row applied to the actual chart tensor and the actual tangent. -/
theorem MaterialKernelPatch.RawSignedProgram.terminal_contraction_apply
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hp : w.1∈P.rawSource)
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
    let hs := P.within_support (materialRawDecode p,x) hp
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
  have hphys := L.physical w hw
  have htail := hphys.choose_spec.2.2.2.2
  have onto' := htail.choose
  have members := htail.choose_spec.choose
  have readings (row : Fin 2) :=
    P.gaussian_full_shape_tables b width spray p x hp imm onto' gonto later frame j metric positive source
      (L.u group w) (L.right group w row) (members group row) Y coords jet
  let V := fun l : Fin 96 => (chart_tangent_equiv source).choose
    (originalStressTangent mark.1.1 (Y l) (cot (L.right group w ν)))
  let row : Fin 96 → Module.Dual ℝ Model := fun l =>
    (chartOutputCovector e).toLinearMap.comp (jet.flip (T (Y l))).toLinearMap
  have pos : (table ν).1=positionColumns coords V := by
    ext h l
    exact (readings ν).2.2.1 h l
  have dual : (table σ).2=covectorColumns coords row := by
    ext h l
    change (table σ).2 h l=chartOutputCovector e (jet (coords h) (T (Y l)))
    rw [chartOutputCovector_apply]
    exact (readings σ).2.2.2 h l
  have hmul : ((table ν).1.transpose * (table σ).2) i k =
      ((positionColumns coords V).transpose * covectorColumns coords row) i k := by
    rw [pos, dual]
  exact hmul.trans (position_covector_matrix coords V row i k)


/-- The geometry cost for this particular group in an actual preferred chart
of the material atlas. Empty overlaps require no lower bound on a point. -/
def MaterialKernelPatch.RawSignedProgram.chartGeometryOn
    (L : P.RawSignedProgram b q a ha imm F) (j : Groups) (K : Set Z)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (D₀ : Set M)
    (inChart : D₀⊆(extChartAt IM c).source) (price : ℝ) : Prop :=
  ∀ w∈K,∀ base : (μ w.1.2).1.1∈D₀,∀ hp : w.1∈P.rawSource,
    let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hp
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
attribute [local instance] SpectralRoomShared.formAddGroup

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a) ((P).within_support (materialRawDecode p,a) ha) imm
local notation "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : Type*} [Fintype J] (tensor : H ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (center : J → M)
  (core₀ : J → Set M) (inChart : ∀ i,core₀ i⊆(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (center i)).source)

def PaidGaussianChartRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign : ℝ)
    (order : ℕ) (O : Set (Moving radius B)) (κ price bound geometry : ℝ) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := S P q a
    let cmp := Cmp P q a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot pivot)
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
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {q p : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ} {order : ℕ}
  {r κ price bound sign : ℝ}

local notation "OldAtlas" sg:arg => FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g
  ord radius B imm q p sg order r κ price bound
local notation "OldRoom" sg:arg O:arg low:arg high:arg cap:arg => PaidGaussianReaderRoom b «D» raw z m ρ sf θ d ds ε δ C code g
  ord radius B imm q sg order O low high cap
local notation "ChartRoom" sg:arg O:arg low:arg high:arg cap:arg geom:arg => PaidGaussianChartRoom b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q sg order O low high cap geom
local notation "ChartMenus" sg:arg geom:arg => FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g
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
  refine ⟨total,by dsimp [total]; linarith,?_⟩
  intro geometry ample
  refine ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,jets,reader,?_,hit⟩
  intro i w hw base hp
  have le : G i≤∑ k,G k :=
    Finset.single_le_sum (f:=G) (fun k _ => (positive k).le) (Finset.mem_univ i)
  have reserve : G i≤total := by dsimp [total]; linarith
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
  refine ⟨total,by dsimp [total]; linarith,?_⟩
  intro geometry ample
  refine ⟨count,O,?_,cover⟩
  intro i
  have le : G i≤∑ k,G k :=
    Finset.single_le_sum (f:=G) (fun k _ => (posG k).le) (Finset.mem_univ i)
  have reserve : G i≤total := by dsimp [total]; linarith
  exact ⟨(funded i).1,low i,high i,cost i,hl i,hh i,hc i,pay i geometry (reserve.trans ample)⟩

/-- Both signs share this geometry budget before choosing either physical
scale or the subsequent polar frame. -/
theorem finite_signed_chart_geometry (closedCore : ∀ i,IsCompact (core₀ i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 → OldAtlas sg) :
    ∃ geometry>0,∀ sg : ℝ,sg=1 ∨ sg= -1 → ChartMenus sg geometry := by
  obtain ⟨plus,hp,plusRoom⟩ :=
    (menus 1 (Or.inl rfl)).with_chart_geometry tensor center core₀ inChart closedCore
  obtain ⟨minus,hm,minusRoom⟩ :=
    (menus (-1) (Or.inr rfl)).with_chart_geometry tensor center core₀ inChart closedCore
  refine ⟨max plus minus,hp.trans_le (le_max_left _ _),?_⟩
  intro sg hs
  rcases hs with rfl | rfl
  · exact plusRoom _ (le_max_left _ _)
  · exact minusRoom _ (le_max_right _ _)

end JointFiniteRooms

section EarlySignedHistory

open NativeStress
variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (χ : RetainedSite n («D».beforePulse+1) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation "Reads" spray:arg q:arg => OriginalGaussianReads («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
  (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (χ := χ)
  (weight := weight) (weak := weak) (fields := fields) spray q


local notation "Stable" B₀:arg imm₀:arg q₀:arg sign₀:arg y₀:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B₀ imm₀ q₀ sign₀ y₀
local notation "Signed" B₀:arg imm₀:arg q₀:arg sign₀:arg y₀:arg => SignedGaussianDirection (b := b) (imm := imm₀) (radius := radius₁)
  (B := B₀) (q := q₀) (sign := sign₀) (ord := orderₚ) y₀

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : Type*} [Fintype J] (tensor : H ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (center : J → M)
  (core₀ : J → Set M) (inChart : ∀ i,core₀ i⊆(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (center i)).source)

/-- The full history chooses the two common prices once for this finite material
atlas. The subsequent normal frames and widths are absent from that choice. -/
def BufferedGaussianChartProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
          ∃ q∈U,∃ p∈U,extra p ∧ Regular B p imm ∧ Rotation B p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧ Reads spray p ∧
            MaterialPairRegular z (f := f) orderₚ radius₁ B p ∧
            (∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Stable B imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
              (lo := lowerₚ) (hi := upperₚ) radius₁ B,y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 → Signed B imm q sign y) ∧
            ∀ order : ℕ,∃ r κ cap bound geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<bound ∧ 0<geometry ∧
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor center core₀ inChart orderₚ radius₁ B imm q p sign
                  order r κ cap bound geometry


set_option backward.isDefEq.respectTransparency false in
theorem BufferedGaussianReaderProgram.with_chart_geometry (closedCore : ∀ i,IsCompact (core₀ i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (program : BufferedGaussianReaderProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedGaussianChartProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
      tensor center core₀ inChart imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := program
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU zero
  obtain ⟨q,hq,p,hp,allowed,regular,rotation,energy,reads,pair,stable,signed,menus⟩ := pick extra ae U openU zero
  refine ⟨q,hq,p,hp,allowed,regular,rotation,energy,reads,pair,stable,signed,?_⟩
  intro order
  obtain ⟨r,κ,cap,bound,hr,hκ,hc,hb,original⟩ := menus order
  obtain ⟨geometry,hG,all⟩ := finite_signed_chart_geometry tensor center core₀ inChart closedCore original
  exact ⟨r,κ,cap,bound,geometry,hr,hκ,hc,hb,hG,all⟩

set_option backward.isDefEq.respectTransparency false in
/-- Apply the early chart estimate to the actual preferred chart cutoffs.
The original positive radii and cutoff supports give the compact overlaps
before any scaled terminal chart is selected. -/
theorem BufferedGaussianProgram.with_preferred_chart_prices
    (closedCore : ∀ i,IsCompact (core₀ i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    {base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)} {sw : Fin 2 → M → ℝ}
    {cores supports : Site → Set M} {margin : ℝ}
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw cores supports d ds margin)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedGaussianChartProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
      tensor center core₀ inChart imm := by
  have original := BufferedGaussianProgram.with_original_reader_bound
    b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
    imm href hf hflag sites solved geom program
  exact BufferedGaussianReaderProgram.with_chart_geometry
    b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields
    tensor center core₀ inChart closedCore imm original

end EarlySignedHistory

#print axioms MaterialKernelPatch.RawSignedProgram.compact_terminal_geometry
#print axioms MaterialKernelPatch.RawSignedProgram.product_fast_read
#print axioms MaterialKernelPatch.RawSignedProgram.terminal_contraction_apply
#print axioms FiniteGaussianReaderRooms.with_chart_geometry
#print axioms finite_signed_chart_geometry
#print axioms BufferedGaussianProgram.with_preferred_chart_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
