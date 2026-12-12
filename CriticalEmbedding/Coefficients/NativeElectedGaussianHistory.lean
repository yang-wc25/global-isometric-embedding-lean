import CriticalEmbedding.Coefficients.NativeGaussianUnitElection
import CriticalEmbedding.Coefficients.NativePersistentRotationElection

/-! A single physical rotation for every unit stress, both signs, and the actual prescribed-metric graph history. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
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

-- Keep the given signed radius and both floor estimates at the center.
-- The conull Gaussian test may then be imposed in a smaller open ball.
private theorem persistentGaussianHistory {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [Zero X] (ν : Measure X) (full pair : X → Prop)
    (floors : X → ℝ → ℝ → Prop) (passed : X → X → Prop)
    (pick : ∀ early : X → Prop, (∀ᵐ p ∂ν, early p) →
      ∀ U : Set X, IsOpen U → 0 ∈ U →
        ∃ q ∈ U, early q ∧ full q ∧ ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ floors q r κ ∧
          ∀ N : Set X, IsOpen N → q ∈ N →
            ∀ late : X → Prop, (∀ᵐ p ∂ν, p ∈ N → late p) →
            ∃ p ∈ N, p ∈ Metric.ball q r ∧ p ∈ U ∧ early p ∧ late p ∧ full p)
    (nearby : ∃ R : Set X, IsOpen R ∧ 0 ∈ R ∧ ∀ p ∈ R, pair p)
    (window : ∀ q, pair q → full q →
      ∃ r : ℝ, 0 < r ∧ ∀ᵐ p ∂ν, p ∈ Metric.closedBall q r → passed q p) :
    ∀ extra : X → Prop, (∀ᵐ p ∂ν, extra p) → ∀ U : Set X, IsOpen U → 0 ∈ U →
      ∃ q ∈ U, ∃ p ∈ U, extra p ∧ full p ∧ pair p ∧
        (∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ p ∈ Metric.ball q r ∧ floors q r κ) ∧ passed q p := by
  obtain ⟨reg,openR,atR,every⟩ := nearby
  intro extra he U openU inU
  obtain ⟨q,hq,_,chosen,r,κ,hr,hκ,hfloors,retain⟩ :=
    pick extra he (U ∩ reg) (openU.inter openR) ⟨inU,atR⟩
  obtain ⟨r',hr',success⟩ := window q (every q hq.2) chosen
  have late : ∀ᵐ p ∂ν, p ∈ Metric.ball q r' → passed q p :=
    success.mono fun _ h hp => h (Metric.ball_subset_closedBall hp)
  obtain ⟨p,_,inside,hp,test,gauss,history⟩ :=
    retain (Metric.ball q r') Metric.isOpen_ball (Metric.mem_ball_self hr') (passed q) late
  exact ⟨q,hq.1,p,hp.1,test,history,every p hp.2,⟨r,κ,hr,hκ,inside,hfloors⟩,gauss⟩

end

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
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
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
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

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
  {«ι» : Type*} [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (CriticalEmbedding.E n))
  (maximal : ∀ i,chart i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
  (K : «ι» → Set (CriticalEmbedding.E n))
  (compact : ∀ i,IsCompact (K i)) (within : ∀ i,K i⊆(chart i).target)

local notation "History" spray:arg q:arg => FixedRotationGraphProgram
  (hh := hh) (seed := seed) (spray := spray) (q := q) (chart := chart) (K := K)
  (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
  (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields)

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q

local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q

local notation "UnitRotation" B:arg q:arg => (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1)

local notation "Full" B:arg spray:arg imm:arg q:arg => (Regular B q imm ∧ Rotation B q imm ∧
  UnitRotation B q ∧ History spray q)

local notation "SignedAtlas" B:arg imm:arg q:arg sign:arg r:arg κ:arg => MovingSignedFloorAtlas b «D» raw z m
  ρ sf θ d ds ε δ C code g orderₚ radius₁ B imm q sign r κ

local notation "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation "Gaussian" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y

include maximal compact within in
theorem elected_gaussian_graph_history
    (hn : 16320≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (sw : Fin 2 → M → ℝ)
    (cores supports : Site → Set M) (margin : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw cores supports d ds margin)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotations : RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
      ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
      ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
        ∃ q∈U,∃ p∈U,extra p ∧ Full B spray imm p ∧ MaterialPairRegular z (f := f) orderₚ radius₁ B p ∧
          (∃ r κ : ℝ,0<r ∧ 0<κ ∧ p∈Metric.ball q r ∧
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedAtlas B imm q sign r κ) ∧
          ∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B imm q sign y := by
  obtain ⟨E,V,B,openV,slab,smooth,norm,compare,spray,pick⟩ :=
    elected_persistent_regular_history (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
      (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
      (seed := seed) (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist)
      (cb := cb) (db := db) (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields)
      (hh := hh) (chart := chart) (maximal := maximal) (K := K) (compact := compact) (within := within)
      imm ((show 17*96 ≤ 16320 by decide).trans hn) hf hflag sites.layout.selector_smooth rotations prices
  refine ⟨E,V,B,openV,slab,smooth,norm,compare,spray,?_⟩
  have gonto (k : PaidMark n M lowerₚ upperₚ) :
      Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ θ d ds δ C ε k) :=
    ((geom.choose_spec.2.2.1 k).1).1.1
  refine persistentGaussianHistory (X := Parameter) volume
    (fun p => Full B spray imm p)
    (fun p => MaterialPairRegular z (f := f) orderₚ radius₁ B p)
    (fun q r κ => ∀ sign : ℝ, sign = 1 ∨ sign = -1 → SignedAtlas B imm q sign r κ)
    (fun q p => ∀ y∈Units B, y.val.1 = p →
      ∀ sign : ℝ, sign = 1 ∨ sign = -1 → Gaussian B imm q sign y)
    pick (materialPairRegular_near «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray) ?_
  intro q regular full
  exact OriginalRegularSignedGroupRotation.ae_gaussian_unit_both b «D» raw z m ρ sf θ d ds
    ε δ C code g hn (materialPulseInterval 4).2.1 radius₁ B spray imm q regular
    hf hflag sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 gonto full.1

#print axioms persistentGaussianHistory
#print axioms elected_gaussian_graph_history

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
