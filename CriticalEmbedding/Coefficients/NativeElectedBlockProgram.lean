import CriticalEmbedding.Coefficients.NativeOriginalInstalledCorrection
import CriticalEmbedding.Coefficients.NativeFixedCopyFirsts
import CriticalEmbedding.Coefficients.NativeSignedGraphElection

/-! A single rotation and a single positive coupling realize the
terminal firsts, the signed primitive and the original installed
correction. The metric cutoff is bought from the incoming metric on
the actual buffered atlas. -/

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
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section
open MeasureTheory Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Convergence Convergence.Smoothing
open scoped MeasureTheory

private theorem blockProgramAllowance {cap : ℝ} (hc : 0 < cap)
    {result : ∀ (request : ℕ → ℝ) (room : ℝ), 0 < room →
      (∀ j, 0 < weightInitialAllowance request cap j) → Prop}
    (supply : ∀ (request : ℕ → ℝ) (room : ℝ) (hg : 0 < room)
      (hp : ∀ j, 0 < weightInitialAllowance request cap j),
      weightInitialAllowance request cap 0 ≤ cap → result request room hg hp) :
    ∀ (request : ℕ → ℝ) (_ : ∀ j, 0 < request j) (room : ℝ) (hg : 0 < room),
      ∃ hp : ∀ j, 0 < weightInitialAllowance request cap j, result request room hg hp := by
  intro request req room hg
  have hp := weightInitialAllowance_pos req hc
  exact ⟨hp,supply request room hg hp (min_le_right _ _)⟩

private theorem blockKeepRotation {X : Type*} [TopologicalSpace X] [MeasureSpace X] [Zero X]
    {rotated energy witness : X → Prop}
    (pick : ∀ (extra : X → Prop), (∀ᵐ x : X, extra x) → ∀ W : Set X, IsOpen W → 0 ∈ W →
      ∃ x ∈ W, extra x ∧ rotated x ∧ energy x ∧ witness x)
    (program₀ : X → Prop) (supply : ∀ x, program₀ x) :
    ∀ (extra : X → Prop), (∀ᵐ x : X, extra x) → ∀ W : Set X, IsOpen W → 0 ∈ W →
      ∃ x ∈ W, extra x ∧ rotated x ∧ energy x ∧ program₀ x := by
  intro extra ae W opened zero
  obtain ⟨x,hx,good,rot,unit,_⟩ := pick extra ae W opened zero
  exact ⟨x,hx,good,rot,unit,supply x⟩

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
local notation "Site" => RetainedSite n («D».beforePulse+1)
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
local notation "bCount" => «D».beforePulse
local notation "ord" t:arg => (fun i : Fin bCount => Installation.FiniteStageMetricBudget.prefixRatio t i.castSucc)
local notation "pulseR" t:arg => Installation.FiniteStageMetricBudget.prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => Installation.FiniteStageMetricBudget.totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

/-- The incoming metric chooses the amplitude cap before the request
sequence. The resulting installed graph can start below every positive
absolute bound. -/
def OriginalPaidBlockProgram : Prop :=
  ∃ metricCap>(0:ℝ),WeightMetricAllowance g atlas metricCap ∧
    ∀ (request : ℕ → ℝ) (requestPos : ∀ j,0<request j) (guard : ℝ) (hg : 0<guard),
    let analytic := weightInitialAllowance request metricCap
    ∃ hpos : ∀ j,0<analytic j,∃ U : PrefixChartCollars atlas bCount,∃ minimum≥(1:ℝ),
      ∀ held≥minimum,∃ τ∈Ioc (0:ℝ) 1,∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧
      ∃ maxA>(0:ℝ),∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalCorrectionHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hpos)
            (guard:=guard) (hg:=hg) U held τ t A fee η u pl

local notation "Program" σq:arg xq:arg => OriginalPaidBlockProgram (hh:=hh) (seed:=seed) (spray:=σq) (q:=xq)
  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
  (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)

theorem elect_original_block_program
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    Program spray q := by
  obtain ⟨mc,hm,_,geom,_⟩ := exists_prepaid_weight_geometry g atlas
  refine ⟨mc,hm,geom,blockProgramAllowance hm ?_⟩
  intro request room hg hp first
  exact elect_original_installed_correction (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=weightInitialAllowance request mc) (hα:=hp) («guard»:=room) (hg:=hg)
    href imm (fun j => (inner j).1) (fun j => (inner j).2)
    hsf hds hd outer layer (@firsts) hn hz solved prices mc geom first

/-- All conull restrictions on the raw rotation may be imposed
simultaneously. The endpoint, homology comparison and actual installed
correction below refer to that same selected rotation. -/
def RotatedBlockProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B,
      ∀ (extra : Parameter → Prop),(∀ᵐ q : Parameter,extra q) → ∀ W : Set Parameter,IsOpen W → 0∈W →
        ∃ q∈W,extra q ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q ∧
          (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧ Program spray q

local notation "Rot" => RotatedBlockProgram (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
  (core:=core) (copies:=copies) (blocks:=blocks) (b:=b) (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height)
  (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)

theorem RotatedOriginalMean.to_block_program (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (rotation : RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) : Rot imm := by
  obtain ⟨E,V,B,op,slab,smooth,norm,compare,spray,pick⟩ := rotation
  refine ⟨E,V,B,op,slab,smooth,norm,compare,spray,?_⟩
  refine blockKeepRotation pick (fun q₀ => Program spray q₀) ?_
  intro q₀
  exact elect_original_block_program (hh:=hh) (seed:=seed) (spray:=spray) (q:=q₀)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices

#print axioms blockProgramAllowance
#print axioms blockKeepRotation
#print axioms elect_original_block_program
#print axioms RotatedOriginalMean.to_block_program
#print axioms OriginalPaidBlockProgram
#print axioms RotatedBlockProgram

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
