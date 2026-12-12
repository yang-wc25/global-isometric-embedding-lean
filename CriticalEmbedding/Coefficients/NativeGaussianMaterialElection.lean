import CriticalEmbedding.Coefficients.NativeElectedGaussianHistory

/-! Gaussian election in the original inventory, before the finite charts for the terminal history are requested. -/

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
open MeasureTheory TopologicalSpace
open scoped MeasureTheory

-- The chart is centered at q. The final parameter p retains the original
-- conull test and all the earlier readings.
private theorem selectGaussianMaterial {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [SecondCountableTopology X] [Zero X] (ν : Measure X)
    (keep pair : X → Prop) (late : X → X → Prop)
    (pick : ∀ test : X → Prop, (∀ᵐ p ∂ν, test p) →
      ∀ U : Set X, IsOpen U → 0 ∈ U → ∃ p ∈ U, test p ∧ keep p)
    (nearby : ∃ R : Set X, IsOpen R ∧ 0 ∈ R ∧ ∀ p ∈ R, pair p)
    (window : ∀ q, pair q → keep q →
      ∃ r : ℝ, 0 < r ∧ ∀ᵐ p ∂ν, p ∈ Metric.closedBall q r → late q p)
    (extra : X → Prop) (he : ∀ᵐ p ∂ν, extra p)
    (U : Set X) (openU : IsOpen U) (origin : 0 ∈ U) :
    ∃ q ∈ U, ∃ p ∈ U, extra p ∧ keep p ∧ pair p ∧ late q p := by
  obtain ⟨R,openR,zeroR,every⟩ := nearby
  have first (test : X → Prop) (ht : ∀ᵐ p ∂ν, test p) :
      ∃ p ∈ U ∩ R, test p ∧ keep p :=
    pick test ht (U ∩ R) (openU.inter openR) ⟨origin,zeroR⟩
  obtain ⟨q,hq,_,kept,persist⟩ := elect_persistent_material_point ν first he
  obtain ⟨r,hr,pass⟩ := window q (every q hq.2) kept
  have onBall : ∀ᵐ p ∂ν, p ∈ Metric.ball q r → late q p :=
    pass.mono fun _ valid hp => valid (Metric.ball_subset_closedBall hp)
  obtain ⟨p,_,saved,success⟩ := PersistentMaterialPoint.choose_inside ν persist
    (Metric.ball q r) Metric.isOpen_ball (Metric.mem_ball_self hr) (late q) onBall
  exact ⟨q,hq.1,p,saved.1.1,saved.2.1,saved.2.2,every p saved.1.2,success⟩

-- The integer tuple, both prefix tests and the prices remain fixed
-- when the rotation is strengthened at its chosen positive coupling.
private theorem upgradeGaussianCandidate {Z Choices : Type*}
    {member candidate main₀ mixed directions tests : Z → Choices → Prop}
    {solved geometry rotated priced upgraded : Z → Choices → ℝ → Prop}
    (selected : ∃ z m, member z m ∧ candidate z m ∧ main₀ z m ∧ mixed z m ∧ directions z m ∧
      (∀ upper > (0:ℝ), ∃ e ∈ Ioo 0 upper, solved z m e ∧ geometry z m e ∧
        rotated z m e ∧ priced z m e) ∧ tests z m)
    (extendAt : ∀ z m e, solved z m e → geometry z m e → rotated z m e → upgraded z m e) :
    ∃ z m, member z m ∧ candidate z m ∧ main₀ z m ∧ mixed z m ∧ directions z m ∧
      (∀ upper > (0:ℝ), ∃ e ∈ Ioo 0 upper, solved z m e ∧ geometry z m e ∧
        upgraded z m e ∧ priced z m e) ∧ tests z m := by
  obtain ⟨z,m,hz,hc,hm,hx,hd,select,ht⟩ := selected
  refine ⟨z,m,hz,hc,hm,hx,hd,?_,ht⟩
  intro upper positive
  obtain ⟨e,he,sol,geom,rot,prices⟩ := select upper positive
  exact ⟨e,he,sol,geom,extendAt z m e sol geom rot,prices⟩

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

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation "Gaussian" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y

/-- The original installed table may be read at any incoming pulse, without changing the
rotation when terminal derivatives are subsequently requested. -/
def OriginalGaussianReads {B : M×ℝ → Arr}
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B)
    (q : Parameter) : Prop :=
  ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ) (pulse : M → Time),
    let H := Hdebit ε ratios p t cost
    let T := Tread B spray q pulse
    T.RowSeparation H ∧ T.install H=H ∧
      ∀ A x (v w : TangentSpace IM x),T.meanValue H A x v w=H.family (n := n) A x v w

local notation "Reads" spray:arg q:arg => OriginalGaussianReads («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
  (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (χ := χ)
  (weight := weight) (weak := weak) (fields := fields) spray q

def GaussianMaterialProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
          ∃ q∈U,∃ p∈U,extra p ∧ Regular B p imm ∧ Rotation B p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧ Reads spray p ∧
            MaterialPairRegular z (f := f) orderₚ radius₁ B p ∧
            ∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B imm q sign y

theorem RotatedRegularOriginalMean.gaussian_program
    (hn : 16320≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (sw : Fin 2 → M → ℝ)
    (cores supports : Site → Set M) (margin : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw cores supports d ds margin)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotations : RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    GaussianMaterialProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := rotations
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU origin
  let keep (p : Parameter) := Regular B p imm ∧ Rotation B p imm ∧
    (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧ Reads spray p
  let pair (p : Parameter) := MaterialPairRegular z (f := f) orderₚ radius₁ B p
  let passed (q p : Parameter) := ∀ y∈Units B,y.val.1=p →
    ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B imm q sign y
  have gonto (k : PaidMark n M lowerₚ upperₚ) :
      Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ θ d ds δ C ε k) :=
    ((geom.choose_spec.2.2.1 k).1).1.1
  obtain ⟨q,hq,p,hp,test,⟨groups,rotation,unit,reads⟩,regular,gauss⟩ :=
    selectGaussianMaterial (X := Parameter) volume keep pair passed pick
      (materialPairRegular_near «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray)
      (fun q hq kept => OriginalRegularSignedGroupRotation.ae_gaussian_unit_both b «D» raw z m
        ρ sf θ d ds ε δ C code g hn (materialPulseInterval 4).2.1 radius₁ B spray imm q hq
          hf hflag sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 gonto kept.1)
      extra ae U openU origin
  exact ⟨q,hq,p,hp,test,groups,rotation,unit,reads,regular,gauss⟩

variable {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4))))
    (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B}
  {p : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}

/-- All finite terminal chart budgets can be requested after the successful physical rotation. -/
theorem OriginalGaussianReads.terminal_history (reads : Reads spray p)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
    {«ι» : Type*} [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M Model)
    (maximal : ∀ i,chart i∈IsManifold.maximalAtlas IM ∞ M) (K : «ι» → Set Model)
    (compact : ∀ i,IsCompact (K i)) (within : ∀ i,K i⊆(chart i).target) :
    FixedRotationGraphProgram (hh := hh) (seed := seed) (spray := spray) (q := p) (chart := chart) (K := K)
      (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
      (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields) :=
  buy_fixed_rotation (hh := hh) (seed := seed) (spray := spray) (q := p) (chart := chart) (maximal := maximal)
    (K := K) (compact := compact) (within := within) prices reads

def NamedGaussianGraphFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧
    ∃ χ : Site → M → ℝ,
      (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1) ∧
      (∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1}) ∧
      (∀ J : Finset Site,(⋂ i∈J,tsupport (χ i))=∅ ↔ (⋂ i∈J,tsupport (d i))=∅) ∧
    ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            GaussianMaterialProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm ∧
            GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

theorem NamedRegularSchurGraphFiber.with_gaussian_program (hn : 16320≤n)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (num : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedRegularSchurGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    NamedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank num region C weight weak fields
      g₀ h₇ height s dist cb db lim imm := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,margin,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,choose⟩ := fiber
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,margin,sites,copies,χ,reg,inside,nerve,
    code,inCode,detect,?_⟩
  intro δ hδ J opened mem
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  have smooth (i : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i) :=
    (hf₀ i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i)
  refine upgradeGaussianCandidate (Z := NativeInteger n pos Nmin) (Choices := MasterChoices n)
    (choose δ hδ J opened mem) ?_
  intro z m ε sol geometry rot
  exact RotatedRegularOriginalMean.gaussian_program b «D» raw z m ρ sf θ d ds ε δ C code
    seed g χ weight weak fields hn imm smooth prog.switch_smooth _ sw K O margin sites sol geometry rot

def GaussianGraphMaterialData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NamedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields g₀ h₇ height s dist cb db lim imm

theorem RegularSchurGraphMaterialData.gaussian_material (hn : 16320≤n)
    {f : M → Amb} {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RegularSchurGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    GaussianGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim := by
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,choose⟩ := material
  refine ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,support,old,ho,bank,hb,lib,num,t,initial,basic,?_⟩
  intro region hreg
  exact NamedRegularSchurGraphFiber.with_gaussian_program (b := _) («D» := «D») (seed := seed) (C := C) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
    (weight := w) (weak := weak) (fields := fields) hn imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank num region (choose region hreg)

theorem RespondingMaterialData.gaussian_material (large : physicalSchurThreshold≤n)
    {f : M → Amb} (smooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : RespondingMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim) :
    GaussianGraphMaterialData f imm g U Nmin g₀ h₇ height s dist cb db lim := by
  have regular := RespondingMaterialData.with_regular_groups (g := g) (g₀ := g₀) (h₇ := h₇) (height := height)
    (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim) large smooth material
  exact RegularSchurGraphMaterialData.gaussian_material (g := g) (g₀ := g₀) (h₇ := h₇) (height := height) (s := s)
    (dist := dist) (cb := cb) (db := db) (lim := lim) ((show 16320≤1000000000000 by decide).trans
      (physicalSchurThreshold_spec large).1) regular

open CriticalEmbedding.Reference Topology
attribute [local instance 2000] _root_.finiteInstallationRiemannianTangentNorm

theorem elected_gaussian_graphs_for_original_metric (hn : max originalFourThreshold physicalSchurThreshold≤n) (g : Draft.Metric n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
          ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
            (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
            GaussianGraphMaterialData P inj g U Nmin g₀ h₇ height s dist cb db f := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  have four : originalFourThreshold≤n := (le_max_left _ _).trans hn
  have schur : physicalSchurThreshold≤n := (le_max_right _ _).trans hn
  obtain ⟨b₀,smooth,embed,s,spos,g₀,cb,db,reserve,half,margins,elect⟩ :=
    elected_graphs_for_original_metric four g U hU Nmin
  refine ⟨b₀,smooth,embed,s,spos,g₀,cb,db,reserve,half,margins,?_⟩
  intro lim exactGram contract
  obtain ⟨P,a,positive,small,sP,imm,close,diff,program⟩ := elect lim exactGram contract
  exact ⟨P,a,positive,small,sP,imm,close,diff,RespondingMaterialData.gaussian_material (g := g) (g₀ := g₀)
    (h₇ := h₇) (height := _) (s := s) (dist := _) (cb := cb) (db := db) (lim := lim) schur sP program⟩

#print axioms selectGaussianMaterial
#print axioms upgradeGaussianCandidate
#print axioms OriginalGaussianReads
#print axioms GaussianMaterialProgram
#print axioms RotatedRegularOriginalMean.gaussian_program
#print axioms OriginalGaussianReads.terminal_history
#print axioms NamedGaussianGraphFiber
#print axioms NamedRegularSchurGraphFiber.with_gaussian_program
#print axioms GaussianGraphMaterialData
#print axioms RegularSchurGraphMaterialData.gaussian_material
#print axioms RespondingMaterialData.gaussian_material
#print axioms elected_gaussian_graphs_for_original_metric

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
