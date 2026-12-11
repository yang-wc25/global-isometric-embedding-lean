import CriticalEmbedding.SignedPencils.P03.NativeHeldChartCoordinates
import CriticalEmbedding.SignedPencils.P04.RegisteredOriginalHeldTable

/-! # Native held frames on the registered energy charts

A fixed native measuring coupling is chosen before the material marks.
Its complete reference kernel is used throughout the raw chart. At a
physical positive installation scale the carried measured table identifies
that very kernel, through the material chart basis. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances


section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

set_option quotPrecheck false

private local instance nrecTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance nrecTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance nrecTangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin (D.beforePulse+1))

/-- The derivative coordinate chosen for the native measured table is
the tangent trivialization used in the symmetric-square chart. -/
theorem materialChartBasis_eq_nativeHeld (center x : M) (hx : x∈(extChartAt I center).source) :
    materialChartBasis b hx=b.map (nativeHeldTangentChart center x hx).symm.toLinearEquiv := by
  have hc : x∈(chartAt H center).source := by simpa only [extChartAt_source] using hx
  have hTr : (nativeHeldTangentChart center x hx : TangentSpace I x →L[ℝ] E)=mvfderiv I (extChartAt I center) x := by
    change (trivializationAt E (TangentSpace I) center).continuousLinearMapAt ℝ x=_
    exact (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hc).trans (ContinuousLinearMap.ext (fun _ => rfl))
  have he : (chart_tangent_equiv hx).choose = nativeHeldTangentChart center x hx := by
    apply ContinuousLinearEquiv.ext
    intro v
    exact DFunLike.congr_fun ((chart_tangent_equiv hx).choose_spec.trans hTr.symm) v
  unfold materialChartBasis
  rw [he]

/-- Compact source cores are allowed to use their own decoded native
marks. The smooth frame is defined on the open chart around the core.
It has exactly the native measured kernel on all points of that core. -/
theorem native_window_reference_frame_for_registered_core
    (sf : OldLine n → M → ℝ) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (lo hi : ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ t, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d t))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ η>0, ∀ ε∈Ioc 0 η, ∀ (center : D.atlas.centers) (x : M) (hx : x∈(extChartAt I (center : M)).source)
      (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      let y : Marks := (extChartAt I (center : M) x,v,s.val)
      ∃ U : Set Marks, IsOpen U ∧ y∈U ∧ ∃ frame : Marks → Slots →L[ℝ] RawStress, ContDiffOn ℝ ∞ frame U ∧
        ∀ (K : Set Marks), K⊆U →
        ∀ (mark : Marks → PaidMark n M lo hi) (valid : ∀ a∈K, (mark a).1∈(extChartAt I (center : M)).source),
          (∀ a∈K, a.1=extChartAt I (center : M) (mark a).1 ∧
            (fun i => (a.2.1 i : Real.Angle))=(mark a).2.1 ∧ a.2.2=(mark a).2.2.val) →
          ∀ a (ha : a∈K),
            let B := nativeMeasuredTable D raw z m ρ θ d ds (lo := lo) (hi := hi) δ C code ε (mark a)
              (materialChartBasis b (valid a ha)) (nativeMeasuredSlotOrder D)
            (frame a).range=B.ker ∧ Function.Injective (frame a) ∧ Function.Surjective B := by
  obtain ⟨η,hη,ht⟩ := native_window_same_measured_held_frame D raw z b m ρ θ d ds δ C code
    sf metric lo hi hraw hd win
  refine ⟨η,hη,?_⟩
  intro ε hε center x hx v s y
  obtain ⟨U,hU,hy,F,hF,hK⟩ := ht ε hε (center : M) x hx v s
  refine ⟨U,hU,hy,F,hF,?_⟩
  intro K hKU mark valid lift a ha
  obtain ⟨hbase,hangle,hpulse⟩ := lift a ha
  have hloc : (extChartAt I (center : M) (mark a).1,a.2.1,(mark a).2.2.val)=a :=
    Prod.ext hbase.symm (Prod.ext rfl hpulse.symm)
  have hmark : ((mark a).1,(fun i => (a.2.1 i : Real.Angle)),(mark a).2.2)=mark a :=
    Prod.ext rfl (Prod.ext hangle rfl)
  have hcurrent := hK (mark a).1 (valid a ha) a.2.1 (mark a).2.2 (hloc.symm ▸ hKU ha)
  dsimp only at hcurrent ⊢
  rw [hloc,hmark,← materialChartBasis_eq_nativeHeld b (center : M) (mark a).1 (valid a ha)] at hcurrent
  exact hcurrent

end Actual

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_window_reference_frame_for_registered_core
