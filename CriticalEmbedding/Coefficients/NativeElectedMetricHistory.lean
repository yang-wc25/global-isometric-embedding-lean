import CriticalEmbedding.Coefficients.NativeElectedRespondingGraph
import CriticalEmbedding.Coefficients.NativeRespondingMetricJets
import CriticalEmbedding.Coefficients.PhysicalDonorStrength

/-! For the elected Fourier table, the same H2 horizontal placement works
at every incoming pulse reading. Its physical metric, original normal
split and compact-chart bounds remain attached to that placement after
the ordinary widths and the actual pulse speed have been specified. -/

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

private theorem scaleHistoryError {r upper μ : ℝ} (hμ : 0 < μ)
    (bounds : 0 < r ∧ r < upper) : 0 < r/μ^2 ∧ r/μ^2 < upper/μ^2 :=
  ⟨div_pos bounds.1 (sq_pos_of_pos hμ),(div_lt_div_iff_of_pos_right (sq_pos_of_pos hμ)).2 bounds.2⟩

private theorem buyMetricHistory {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [Zero X] (ν : Measure X) {rotation unit reads history : X → Prop}
    (pick : ∀ test : X → Prop, (∀ᵐ x ∂ν, test x) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, test q ∧ rotation q ∧ unit q ∧ reads q)
    (buy : ∀ q, reads q → history q) :
    ∀ test : X → Prop, (∀ᵐ x ∂ν, test x) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, test q ∧ rotation q ∧ unit q ∧ history q := by
  intro test pass U op hU
  obtain ⟨q,hq,ok,rot,energy,read⟩ := pick test pass U op hU
  exact ⟨q,hq,ok,rot,energy,buy q read⟩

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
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

open Endpoint Incidence.ActualCopies CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode (n := n) q) pulse

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

/-- The bilinear map whose native derivatives are controlled by the
jet purchase has exactly the original metric, the realized graph Gram
and the complete Fourier mean in the two inverse-chart slots. -/
theorem mean_original_coordinate_read (read : (∀ τ : M → Time,
        (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
          ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=(H₁).family (n := n) a x v w)) (τ : M → Time)
    (e : OpenPartialHomeomorph M Model) (z v w : Model) :
    let x := e.symm z
    let L := inverseChartDifferential e z
    initialSlowDefectCoordinates g ((H₁).family (n := n) A) physical e z v w =
      g.inner x (L v) (L w)-(Th τ).meanValue H₁ A x (L v) (L w)-
        inducedMetric (I := IM) physical x (L v) (L w) := by
  dsimp only
  rw [(read τ).2.2 A (e.symm z) (inverseChartDifferential e z v) (inverseChartDifferential e z w)] <;> rfl

private abbrev metricHistoryRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => metricHistoryRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

/-- Each allowed later history of these concrete columns has the
physical incoming speed and pulse energy. The original metric error is
evaluated with that speed, even if it varies across the manifold. -/
def PlacedHistoryReadings : Prop :=
  ∀ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (slope : Fin «D».beforePulse → ℝ)
    (pulseWidth : Installation.FiniteInstallationFamily.Scale) (pulseSlope : ℝ),
    let st := realize (n := n) innerData columns initial width slope pulseWidth pulseSlope
    ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (st j).F (st (j+1)).F,
    let prior := st «D».beforePulse
    let carry := realize_carries innerData columns initial width slope pulseWidth pulseSlope valid doors «D».beforePulse
    let speed := incomingPulseMark innerData columns initial prior valid carry pulseWidth
    let τ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x)
    let T := Th τ
    T.RowSeparation H₁ ∧ T.install H₁=H₁ ∧
      (∀ x,sprayPulse lowerₚ upperₚ orderₚ (τ x)=speed x ∧
        (speed x).val∈Ioo lowerₚ upperₚ ∧
        (H₁).pulseEnergy x=PulseCompanion.energy (2*Real.pi) (fun t => pulseK innerData columns prior (x,t))) ∧
      (∀ x (v : TangentSpace IM x),v≠0 →
        let e := (g.inner x v v-inducedMetric (I := IM) initial x v v-T.meanValue H₁ A x v v)/μ^2
        0<e ∧ e<η*g₀.inner x v v/μ^2) ∧
      ∀ (e : OpenPartialHomeomorph M Model) (z v w : Model),
        let x := e.symm z
        let L := inverseChartDifferential e z
        initialSlowDefectCoordinates g ((H₁).family (n := n) A) physical e z v w =
          g.inner x (L v) (L w)-T.meanValue H₁ A x (L v) (L w)-inducedMetric (I := IM) initial x (L v) (L w)

theorem placed_inner_history_reads (hμ : 0<μ) (read : (∀ τ : M → Time,
        (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
          ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=(H₁).family (n := n) a x v w)) :
    PlacedHistoryReadings (hh := hh) (B := B) (spray := spray) (q := q) (seed := seed) (μ := μ) place := by
  intro width slope pulseWidth pulseSlope st doors prior carry speed τ T
  have table := read τ
  refine ⟨table.1,table.2.1,?_,?_,?_⟩
  · intro x
    refine ⟨sprayPulse_physicalPulseCoordinate _ _,(incomingPulseMark_interior innerData columns initial
      prior valid carry pulseWidth x).1,?_⟩
    rw [electedInnerDebit_pulse]
    exact ((pulseEnergy_from_initial innerData columns initial prior valid carry x (2*Real.pi)).trans
      (actualGraph_pulse_energy innerData f u physicalHeight s place.immersive place.door weak member₄ x (2*Real.pi))).symm
  · intro x v hv
    dsimp only
    rw [inventory_graph_tensor «D» h₇ u height s place.smooth hh x v v,table.2.2 A x v v]
    exact scaleHistoryError hμ (place.error x v hv)
  · intro e z v w
    dsimp only
    rw [inventory_graph_tensor «D» h₇ u height s place.smooth hh]
    exact mean_original_coordinate_read (g := g) (h₇ := h₇) (height := height) (s := s) (u := u) (seed := seed) (spray := spray) (q := q) read τ e z v w

variable {«ι» : Type*} [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (CriticalEmbedding.E n))
  (maximal : ∀ i,chart i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
  (K : «ι» → Set (CriticalEmbedding.E n))
  (compact : ∀ i,IsCompact (K i)) (within : ∀ i,K i⊆(chart i).target)

/-- A rotation is frozen first. The amplitude price has no dependency on
the final horizontal map, absolute widths or desired terminal accuracy.
All scalar and native-jet claims concern the same responding placement. -/
def FixedRotationGraphProgram : Prop :=
  ∀ (ratios : Fin «D».beforePulse → ℝ) (rp rt strength : ℝ),0<strength →
    let H := Hdebit ε ratios rp rt strength
    ∃ L A₀ price : ℝ,0<L ∧ 0<A₀ ∧ 0<price ∧
      (∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
        ∀ (τ : M → Time) x v,|(Th τ).meanValue H A x v v|≤L*A^2*g.inner x v v) ∧
      ∀ A∈Ioo 0 A₀,∀ μ tol : ℝ,0<μ → 0<tol →
        ∃ η> (0:ℝ),∃ u : M → Amb,
        ∃ place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H.family (n := n) A) A price η u,
          OriginalMetricJets g (H.family (n := n) A) u chart K μ tol
            (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) ∧
          PlacedHistoryReadings (hh := hh) (B := B) (spray := spray) (q := q) (seed := seed) (μ := μ)
            (ratios := ratios) (rp := rp) (rt := rt) (strength := strength) place

include maximal compact within in
theorem buy_fixed_rotation
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (allReads : ∀ (o : Fin «D».beforePulse → ℝ) (p t c : ℝ) (τ : M → Time),
      let H := Hdebit ε o p t c
      let T := Th τ
      T.RowSeparation H ∧ T.install H=H ∧ ∀ a x (v w : TangentSpace IM x),T.meanValue H a x v w=H.family (n := n) a x v w) :
    FixedRotationGraphProgram (hh := hh) (seed := seed) (spray := spray) (q := q) (chart := chart) (K := K)
      (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
      (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields) := by
  intro ratios rp rt strength amount H
  obtain ⟨_,L,a,C₁,hL,ha,hC,price,response⟩ := prices ratios rp rt strength amount
  have read := allReads ratios rp rt strength
  refine ⟨L,a,C₁,hL,ha,hC,?_,?_⟩
  · intro A
    refine ⟨(price A).1,?_⟩
    intro τ x v
    rw [(read τ).2.2]
    exact (price A).2 x v
  · intro A hA μ tol hμ htol
    obtain ⟨η,hη,u,placed,jets⟩ := responding_graph_at_jet_accuracy (g₀ := g₀) (g := g)
      (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
      (P := f) (debit := H.family (n := n)) (A := A) (price := C₁) (chart := chart) (maximal := maximal) (K := K) (compact := compact)
      (within := within) (μ := μ) (tol := tol) (price A).1 (response A hA) hμ htol
    refine ⟨η,hη,u,placed,jets,?_⟩
    exact placed_inner_history_reads (hh := hh) (place := placed) (seed := seed) (spray := spray)
      (q := q) (μ := μ) hμ read

include maximal compact within in
/-- This is the elected endpoint and all-mark homology comparison of
the material fiber. The same rotation satisfies any prescribed conull
extra test and then serves every allowed subsequent graph history. -/
theorem elected_metric_history (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rotations : RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm)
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
          ∃ q∈U,extra q ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
            FixedRotationGraphProgram (hh := hh) (seed := seed) (spray := spray) (q := q) (chart := chart) (K := K)
              (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
              (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields) := by
  obtain ⟨E,V,B,hV,slab,smooth,norm,compare,spray,pick⟩ := rotations
  refine ⟨E,V,B,hV,slab,smooth,norm,compare,spray,?_⟩
  refine buyMetricHistory (X := Parameter) volume pick ?_
  intro q read
  exact buy_fixed_rotation (hh := hh) (seed := seed) (spray := spray) (q := q)
    (chart := chart) (maximal := maximal) (K := K) (compact := compact) (within := within) prices read

#print axioms scaleHistoryError
#print axioms buyMetricHistory
#print axioms mean_original_coordinate_read
#print axioms PlacedHistoryReadings
#print axioms placed_inner_history_reads
#print axioms FixedRotationGraphProgram
#print axioms buy_fixed_rotation
#print axioms elected_metric_history

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
