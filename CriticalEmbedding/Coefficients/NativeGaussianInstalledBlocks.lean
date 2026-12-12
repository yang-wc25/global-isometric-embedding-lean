import CriticalEmbedding.Coefficients.NativeInstalledBlockElection
import CriticalEmbedding.Coefficients.NativeGaussianMaterialElection

/-! The signed Gaussian section and the installed block start are read
on the same successful rotation. The center of the Gaussian chart may
differ from the physical rotation used for the original packet. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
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
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

-- A Gaussian chart can have a different center q from the selected physical
-- parameter p.  Keep both witnesses when extending the readings at p.
private theorem mapGaussianReadings {X : Type*} {U : Set X}
    {extra regular rotation normalized readings pair : X → Prop}
    {src dst : X → X → Prop}
    (selected : ∃ q ∈ U, ∃ p ∈ U, extra p ∧ regular p ∧ rotation p ∧
      normalized p ∧ readings p ∧ pair p ∧ src q p)
    (extendAt : ∀ q p, regular p → src q p → dst q p) :
    ∃ q ∈ U, ∃ p ∈ U, extra p ∧ regular p ∧ rotation p ∧
      normalized p ∧ readings p ∧ pair p ∧ dst q p := by
  obtain ⟨q,hq,p,hp,test,reg,rot,unit,reads,both,h⟩ := selected
  exact ⟨q,hq,p,hp,test,reg,rot,unit,reads,both,extendAt q p reg h⟩

-- Retain the same integer and master choices, including the bounds
-- following the coupling, when changing the program they supply.
private theorem mapGaussianElection {Z : Type*} {C : Type*}
    {member candidate main mixed directions src dst bounds : Z → C → Prop}
    (selected : ∃ z m, member z m ∧ candidate z m ∧ main z m ∧ mixed z m ∧
      directions z m ∧ src z m ∧ bounds z m)
    (extendAt : ∀ z m, candidate z m → src z m → dst z m) :
    ∃ z m, member z m ∧ candidate z m ∧ main z m ∧ mixed z m ∧
      directions z m ∧ dst z m ∧ bounds z m := by
  obtain ⟨z,m,hz,cand,window,mix,dirs,h,rest⟩ := selected
  exact ⟨z,m,hz,cand,window,mix,dirs,extendAt z m cand h,rest⟩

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
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε'


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (le_of_lt (And.left (And.right (materialPulseInterval 4))))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)) (u : M → (ReferenceAmbient n))

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((H₁).family (n := n) A) A price η u
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=(H₁).family (n := n) a x v w)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (rawSmooth : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies

open Convergence Convergence.Smoothing
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (blocks : PhysicalTransferBlocks atlas)
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

local notation "Program" σq:arg xq:arg => OriginalPaidBlockProgram (hh:=hh) (seed:=seed) (spray:=σq) (q:=xq)
  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
  (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation "Gaussian" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y

def GaussianInstalledProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
          ∃ q∈U,∃ p∈U,extra p ∧ Regular B p imm ∧ Rotation B p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
              (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) spray p ∧
            MaterialPairRegular z (f := f) orderₚ radius₁ B p ∧
            (∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B imm q sign y) ∧
            Program spray p

include rawSmooth in
/-- These tests follow from the pulse geometry of the coupling already
used by the installation. The endpoint, rotation and widths are fixed. -/
theorem ElectedPulseGeometry.complex_charts_at_installed_rotation
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {B : M×ℝ → Arr} {p : Parameter} {r : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r)
    (large : 17*96 ≤ n) (regular : Regular B p imm) :
    OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm p := by
  obtain ⟨κ,_,fixed,marks,_,_⟩ := geom
  refine OriginalRegularSignedGroupRotation.complex_charts_at_rotation b «D» raw z m ρ sf θ d ds
    ε δ C code g orderₚ radius₁ B imm p large fixed ?_ regular
  intro k
  exact NativeStress.original_complex_direction_bounds «D» b _ _
    (NativeStress.native_original_products «D» raw rawSmooth z m ρ θ d ds δ C code ε k) (marks k).2.2

def GaussianComplexInstalledProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
          ∃ q∈U,∃ p∈U,extra p ∧ Regular B p imm ∧ Rotation B p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
              (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) spray p ∧
            MaterialPairRegular z (f := f) orderₚ radius₁ B p ∧
            (∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B imm q sign y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm p ∧
            Program spray p

local notation "Rot" => GaussianInstalledProgram (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
  (core:=core) (copies:=copies) (blocks:=blocks) (b:=b) (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height)
  (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)

theorem GaussianMaterialProgram.to_installed_program (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (rotation : GaussianMaterialProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) : Rot imm := by
  obtain ⟨E,V,B,opened,slab,smooth,normalized,compare,spray,pick⟩ := rotation
  refine ⟨E,V,B,opened,slab,smooth,normalized,compare,spray,?_⟩
  intro extra ae W openW origin
  refine mapGaussianReadings (pick extra ae W openW origin) ?_
  intro q p _ gaussian
  refine ⟨gaussian,?_⟩
  exact elect_original_block_program (hh:=hh) (seed:=seed) (spray:=spray) (q:=p)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices

local notation "ComplexRot" => GaussianComplexInstalledProgram (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
  (core:=core) (copies:=copies) (blocks:=blocks) (b:=b) (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height)
  (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)

/-- Add the pencil readings to the existing paid block histories at the
same final parameter. The original pulse means and every selected history
remain proofs on that very spray and parameter. -/
theorem GaussianInstalledProgram.with_complex_charts
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {r : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r)
    (large : 17*96 ≤ n) (program : Rot imm) : ComplexRot imm := by
  obtain ⟨E,V,B,op,slab,sm,norm,comparison,spray,select⟩ := program
  refine ⟨E,V,B,op,slab,sm,norm,comparison,spray,?_⟩
  intro extra good R openR origin
  refine mapGaussianReadings (select extra good R openR origin) ?_
  intro q p regular installed
  have chart := ElectedPulseGeometry.complex_charts_at_installed_rotation
    (rawSmooth := rawSmooth) (B := B) (p := p) imm geom large regular
  exact ⟨installed.1,chart,installed.2⟩

variable («D»)

private def installedFiberWithCharts (charted : Bool) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (blocks : PhysicalTransferBlocks atlas) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ rawSmooth : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j),
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ∃ copies : ClosedCopyPrograms «D».name K d ds,
    ∃ χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ,
      (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1) ∧
      (∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1}) ∧
      (∀ J : Finset (RetainedSite n («D».beforePulse+1)),(⋂ i∈J,tsupport (χ i))=∅ ↔ (⋂ i∈J,tsupport (d i))=∅) ∧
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
            WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) ∧
            (if charted then
            GaussianComplexInstalledProgram (b:=b) («D»:=«D») (seed:=seed) (rawSmooth:=rawSmooth) (hh:=hh)
              (core:=K) (copies:=copies) (blocks:=blocks) (g₀:=g₀) (g:=g) (h₇:=h₇)
              (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (z:=z) (m:=m) (ε:=ε) (δ:=δ)
              (C:=C) (code:=code) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) imm
            else
            GaussianInstalledProgram (b:=b) («D»:=«D») (seed:=seed) (rawSmooth:=rawSmooth) (hh:=hh)
              (core:=K) (copies:=copies) (blocks:=blocks) (g₀:=g₀) (g:=g) (h₇:=h₇)
              (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (z:=z) (m:=m) (ε:=ε) (δ:=δ)
              (C:=C) (code:=code) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) imm)) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

def NamedGaussianInstalledFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (blocks : PhysicalTransferBlocks atlas) : Prop :=
  installedFiberWithCharts «D» false seed r Nmin f₀ t b g old bank w region C weight weak fields
    g₀ h₇ height s dist cb db lim imm hh blocks

def NamedGaussianComplexInstalledFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (blocks : PhysicalTransferBlocks atlas) : Prop :=
  installedFiberWithCharts «D» true seed r Nmin f₀ t b g old bank w region C weight weak fields
    g₀ h₇ height s dist cb db lim imm hh blocks

/-- Attach C04 after the original supplier has chosen its table, coupling
and firsts. The original block program is reused at each retained draw. -/
theorem NamedGaussianInstalledFiber.with_complex_charts
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (blocks : PhysicalTransferBlocks atlas)
    (large : 17*96 ≤ n) (paid : NamedGaussianInstalledFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
    g₀ h₇ height s dist cb db lim imm hh blocks) :
    NamedGaussianComplexInstalledFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
    g₀ h₇ height s dist cb db lim imm hh blocks := by
  delta NamedGaussianComplexInstalledFiber
  delta installedFiberWithCharts
  delta NamedGaussianInstalledFiber at paid
  delta installedFiberWithCharts at paid
  intro raw base
  obtain ⟨hs,ρ,hρ,sf,hsf,θ,hθ,sw,hsw,flag,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,select⟩ := paid
  refine ⟨hs,ρ,hρ,sf,hsf,θ,hθ,sw,hsw,flag,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,?_⟩
  intro δ hδ J opened mem
  refine mapGaussianElection (select δ hδ J opened mem) ?_
  intro z m _ choose upper hu
  obtain ⟨e,he,solved,geom,firsts,program⟩ := choose upper hu
  refine ⟨e,he,solved,geom,(@firsts),?_⟩
  exact GaussianInstalledProgram.with_complex_charts (rawSmooth:=hs) (core:=K) (copies:=copies) (blocks:=blocks)
    imm geom large program


variable {«D»}

theorem NamedGaussianGraphFiber.to_installed_blocks (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    NamedGaussianInstalledFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm hh blocks := by
  classical
  delta NamedGaussianInstalledFiber
  delta installedFiberWithCharts
  intro raw base
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  have rawSmooth (j : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j) :=
    (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  refine ⟨rawSmooth,ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,
    nerve,code,inCode,detect,?_⟩
  intro δ hδ J opened inside
  refine mapGaussianElection (pick δ hδ J opened inside) ?_
  intro z m candidate coupled
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have pay := original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base η lowerₚ upperₚ δ
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  intro upper positive
  obtain ⟨ε,interval,⟨solved,geom,rotation,prices⟩,firsts⟩ := pay upper positive
  refine ⟨ε,interval,solved,geom,(@firsts),?_⟩
  exact GaussianMaterialProgram.to_installed_program (b:=b) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
    (core:=K) (copies:=copies) (blocks:=blocks) href imm inner prog.switch_smooth
    sites.layout.selector_smooth sites.layout.donor_smooth sites.layout.selector_plateau layer
    (@firsts) hn hz solved prices rotation

theorem NamedGaussianGraphFiber.to_complex_installed_blocks (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (large : 17*96 ≤ n) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    NamedGaussianComplexInstalledFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm hh blocks := by
  have paid := NamedGaussianGraphFiber.to_installed_blocks («D»:=«D») (seed:=seed) (C:=C) (b:=b) (g:=g)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=weight) (weak:=weak) (fields:=fields) (hh:=hh) (blocks:=blocks)
    href imm r Nmin f₀ hf₀ t old bank library w region fiber
  exact NamedGaussianInstalledFiber.with_complex_charts «D» seed r Nmin f₀ t b g old bank w region C weight
    weak fields g₀ h₇ height s dist cb db lim imm hh blocks large paid

def GaussianInstalledMaterialData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (blocks : PhysicalTransferBlocks atlas) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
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
          NamedGaussianInstalledFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields g₀ h₇ height s dist cb db lim imm hh blocks


theorem GaussianGraphMaterialData.to_installed_blocks {P : M → Amb}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x)} (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ P)
    {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : GaussianGraphMaterialData P imm g U Nmin g₀ h₇ height s dist cb db lim) :
    GaussianInstalledMaterialData P imm g U Nmin g₀ h₇ height s dist cb db lim hh blocks := by
  delta GaussianInstalledMaterialData
  intro hd
  obtain ⟨seed,weight,weak,fields,r,hr,hpos,«D»,hD,C,minors,distance,old,ho,bank,hb,lib,w,t,initial,basic,every⟩ :=
    material
  refine ⟨seed,weight,weak,fields,r,hr,hpos,«D»,hD,C,minors,distance,old,ho,bank,hb,lib,w,t,initial,basic,?_⟩
  intro region hregion
  exact NamedGaussianGraphFiber.to_installed_blocks («D»:=«D») (seed:=seed) (C:=C) (b:=_) (g:=g)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=weight) (weak:=weak) (fields:=fields) (hh:=hh) (blocks:=blocks)
    href imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t old bank lib w region (every region hregion)

#print axioms mapGaussianReadings
#print axioms mapGaussianElection
#print axioms installedFiberWithCharts
#print axioms GaussianMaterialProgram.to_installed_program
#print axioms NamedGaussianGraphFiber.to_installed_blocks
#print axioms GaussianGraphMaterialData.to_installed_blocks

#print axioms GaussianInstalledProgram
#print axioms ElectedPulseGeometry.complex_charts_at_installed_rotation
#print axioms GaussianComplexInstalledProgram
#print axioms GaussianInstalledProgram.with_complex_charts
#print axioms NamedGaussianInstalledFiber
#print axioms NamedGaussianComplexInstalledFiber
#print axioms NamedGaussianInstalledFiber.with_complex_charts
#print axioms NamedGaussianGraphFiber.to_complex_installed_blocks
#print axioms GaussianInstalledMaterialData

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
