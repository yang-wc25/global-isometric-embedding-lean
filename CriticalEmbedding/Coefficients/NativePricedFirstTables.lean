import CriticalEmbedding.Coefficients.NativeReferencedMetricStart

/-! The half-sized high reference table through the next quartic
block grade, tied to the same Gaussian member, metric entrance and
closed embedded representative as the physical installation. -/

noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := materialPulseLower 4) (hi := materialPulseUpper 4) «D» raw z m ρ sf θ d ds ε δ C code
    (f := f) (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh B spray q}
variable (rawSmooth : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies

open Convergence Convergence.Smoothing Installation.FiniteStageMetricBudget
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (blocks : PhysicalTransferBlocks atlas)
local notation "bCount" => «D».beforePulse
local notation:max "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t
local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

open Correction.Phase1 GlobalEmbedding.Offline
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
variable (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j) (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
variable (U : PrefixChartCollars atlas «D».beforePulse)

attribute [local instance 2100] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm
local notation:max "StartAt" F:arg r:arg μ:arg =>
  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
    (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F r μ

/-- The stored prefix and terminal maps in the priced history already
supply the immersed and separated representative of the metric class. -/
theorem OriginalCorrectionFirstTableHistory.embedded_first_table {held τ : ℝ} {t : Fin («D».beforePulse+1) → ℝ}
    {A fee η : ℝ} {u : M → ReferenceAmbient n}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u}
    (hist : OriginalCorrectionFirstTableHistory (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (B:=B) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (f:=f) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
      U held τ t A fee η u pl)
    (bound : ℝ) (positive : 0<bound) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ (last : M → Target) (r₀ : Installation.FiniteInstallationFamily.Scale),(r₀:ℝ)≤bound ∧ StartAt last r₀ (A*(termR τ t)) ∧
      ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers r₀ (1/2) last ∧
        ∀ i j,2≤j → j≤(blocks.block 1).grade → ∀ y∈atlas.observationSet centers r₀ i,
          (entry^(blocks.block 0).ε)^(j-1)*‖iteratedFDeriv ℝ j
            (fderiv ℝ (nativeReferenceMap atlas centers r₀ last i)) y‖≤1/2 := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd
  obtain ⟨base,within,small,rawTable,width,p,e,paid,doors,metric,geometry,reference⟩ := hist bound positive
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := geometry
  obtain ⟨margin,closed⟩ := heightAt hd
  have exactHeight : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨_,e,paid.terminal_below_base.trans within,⟨smooth,closed,margin,?_,metric⟩,
    reference⟩
  rw [← exactHeight]
  exact ⟨installed,len.symm ▸ (by omega : 2≤bCount+2)⟩

/-- All requested absolute bounds are imposed after the initial
amplitude and graph have been selected. -/
def FirstTableBlockStarts {ι₀ : Type*} [Fintype ι₀] {atlas₀ : BufferedScalarAtlas ι₀ n M}
    (B₀ : PhysicalTransferBlocks atlas₀) (g' : Draft.Metric n M)
    (h : 7≤n) (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) : Prop :=
  ∀ cap>(0:ℝ), WeightMetricAllowance g' atlas₀ cap →
    ∀ (request : ℕ → ℝ), (∀ j,0<request j) → ∀ (room : ℝ) (positive : 0<room),
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j,∀ bound>(0:ℝ),∃ (F : M → Target) (r : Installation.FiniteInstallationFamily.Scale) (μ : ℝ),
        (r:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
        EmbeddedMetricStart (g:=g') (h₇:=h) (blocks:=B₀) (analytic:=allow) (hα:=hp)
          (guard:=room) (hg:=positive) height₀ cb₀ db₀ F r μ ∧
        ∀ centers : ι₀ → CriticalEmbedding.E n,NativeReferenceSecondThird atlas₀ centers r (1/2) F ∧
          ∀ i j,2≤j → j≤(B₀.block 1).grade → ∀ y∈atlas₀.observationSet centers r i,
            ((installedQuarticAmplitude atlas₀ B₀ allow room positive)^(B₀.block 0).ε)^(j-1)*
              ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas₀ centers r F i)) y‖≤1/2

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation:max "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation:max "Gaussian" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y

/-- Before requesting any width, fix the complete prefix ratios, the
graph placement and its actual material parameter. The terminal
history contains the next grade on the same installed map. -/
def InstalledFirstTableHistories : Prop :=
  ∀ cap>(0:ℝ),WeightMetricAllowance g atlas cap →
    ∀ request : ℕ → ℝ,(∀ j,0<request j) → ∀ room : ℝ,∀ positive : 0<room,
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j,∃ (collar : PrefixChartCollars atlas bCount) (held τ : ℝ)
        (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb),
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
          ((debit held τ t).family A) A fee η u,
        1≤held ∧ τ∈Ioc (0:ℝ) 1 ∧ (∀ i,t i∈Ioc (0:ℝ) 1) ∧
        0<A ∧ 0<fee ∧ η∈Ioc (0:ℝ) (1/4) ∧ 0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧
        OriginalCorrectionFirstTableHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=allow) (hα:=hp) (guard:=room) (hg:=positive) collar held τ t A fee η u pl

include hh seed spray q rawSmooth in
theorem elect_first_table_histories
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    InstalledFirstTableHistories (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) := by
  classical
  intro mc hm geom request req room positive allow
  have hp := weightInitialAllowance_pos req hm
  obtain ⟨collar,C,one,stages⟩ := elect_original_installed_first_table
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp) (guard:=room) (hg:=positive)
    href imm (fun i => (inner i).1) (fun i => (inner i).2) hsf hds hd outer layer
    (finiteInstallationPaymentFirsts «D» (@firsts)) hn hz solved prices mc geom (min_le_right _ _)
  obtain ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,buy⟩ := stages C le_rfl
  obtain ⟨A,hA,μpos,μunit⟩ := reference_slope_for_installed_ratios hτ ht hmax
  obtain ⟨η,hη,u,pl,history⟩ := buy A hA
  exact ⟨hp,collar,C,τ,t,A,fee,η,u,pl,one,hτ,ht,hA.1,hfee,hη,μpos,μunit,history⟩

theorem InstalledFirstTableHistories.starts
    (prepared : InstalledFirstTableHistories (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  intro mc hm geom request req room positive allow
  obtain ⟨hp,collar,held,τ,t,A,fee,η,u,pl,_,_,_,_,_,_,μpos,μunit,history⟩ :=
    prepared mc hm geom request req room positive
  refine ⟨hp,?_⟩
  intro bound hb
  obtain ⟨F,r,inBound,installed,refs⟩ :=
    OriginalCorrectionFirstTableHistory.embedded_first_table (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp) (guard:=room) (hg:=positive)
      (U:=collar) history bound hb hdist
  exact ⟨F,r,A*(termR τ t),inBound,μpos,μunit,installed,refs⟩

include hh seed spray q rawSmooth in
theorem elect_first_table_block_starts
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  have prepared := elect_first_table_histories (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices
  exact InstalledFirstTableHistories.starts (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) prepared hdist

include hh rawSmooth in
/-- A single pair of Gaussian parameters is chosen before the physical
atlas, the block family and the subsequent cap requests. The actual
Fourier readings and every terminal history use the same second parameter. -/
theorem GaussianMaterialProgram.to_uniform_first_table_histories (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (rotation : GaussianMaterialProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    ∃ (B' : M×ℝ → Arr) (live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B'),
    ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
      ∃ q∈W,∃ p∈W,extra p ∧ Regular B' p imm ∧ Rotation B' p imm ∧
        OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
          (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
        MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
        (∀ y∈Units B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B' imm q sign y) ∧
        ∀ {α : Type*} [Fintype α] {A : BufferedScalarAtlas α n M} (blocks₀ : PhysicalTransferBlocks A),
          InstalledFirstTableHistories (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₀)
            (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
            (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) := by
  obtain ⟨_,_,B',_,_,_,_,_,live,pick⟩ := rotation
  refine ⟨B',live,?_⟩
  intro extra ae W op zero
  obtain ⟨q,hq,p,hit,test,groups,rot,unit,read,pair,gauss⟩ := pick extra ae W op zero
  refine ⟨q,hq,p,hit,test,groups,rot,read,pair,gauss,?_⟩
  intro α inst A blocks₀
  exact elect_first_table_histories (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₀)
    href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices

include hh rawSmooth in
theorem GaussianMaterialProgram.to_first_table_starts (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (rotation : GaussianMaterialProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ∃ (B' : M×ℝ → Arr) (live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B'),
    ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
      ∃ q∈W,∃ p∈W,extra p ∧ Regular B' p imm ∧ Rotation B' p imm ∧
        MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
        (∀ y∈Units B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Gaussian B' imm q sign y) ∧
        FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  obtain ⟨B',live,choose⟩ := GaussianMaterialProgram.to_uniform_first_table_histories
    (b:=b) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices rotation
  refine ⟨B',live,?_⟩
  intro extra ae W op zero
  obtain ⟨q,hq,p,hit,test,groups,rot,_,pair,gauss,prepared⟩ := choose extra ae W op zero
  refine ⟨q,hq,p,hit,test,groups,rot,pair,gauss,?_⟩
  exact InstalledFirstTableHistories.starts (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (prepared (A:=atlas) blocks) hdist

include hh in
/-- Elect the code, integer, cutoff and pair of rotations on the
original graph before the physical atlas and its transfer grades. -/
theorem NamedGaussianGraphFiber.uniform_first_table_starts (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ∀ {α : Type*} [Fintype α] {A : BufferedScalarAtlas α n M} (blocks₀ : PhysicalTransferBlocks A),
      FirstTableBlockStarts blocks₀ g h₇ (fun x => s • height x) cb db := by
  classical
  let raw' : «D».Inputs → M → ℝ := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  have rawSmooth (j : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,rest⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have pay := original_copy_firsts_and_election.{_,0,0} «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ 1
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  obtain ⟨ε,interval,⟨solved,geom,rotation,prices⟩,firsts⟩ := pay 1 zero_lt_one
  obtain ⟨B',live,acquire⟩ := GaussianMaterialProgram.to_uniform_first_table_histories
    (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=rawSmooth) (core:=K) (copies:=copies) href imm inner prog.switch_smooth
    sites.layout.selector_smooth sites.layout.donor_smooth sites.layout.selector_plateau layer
    (@firsts) hn hz solved prices rotation
  obtain ⟨q₀,_,p,_,_,groups,hrot,read,pair,both,prepared⟩ :=
    acquire (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial) univ isOpen_univ (mem_univ _)
  intro α inst A blocks₀
  exact InstalledFirstTableHistories.starts (rawSmooth:=rawSmooth) (core:=K)
    (copies:=copies) (blocks:=blocks₀) (prepared (A:=A) blocks₀) hdist

include hh in
theorem NamedGaussianGraphFiber.first_table_starts (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  exact NamedGaussianGraphFiber.uniform_first_table_starts (b:=b) («D»:=«D») (seed:=seed)
    (C:=C) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
    (cb:=cb) (db:=db) (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (hh:=hh)
    href imm r Nmin f₀ hf₀ t old bank library w region fiber hdist (A:=atlas) blocks

include hh in
/-- Select the inventory and one code region before passing the
resulting named fiber to every physical atlas. -/
theorem GaussianGraphMaterialData.uniform_first_table_starts {F : M → Amb}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) F x)} (sm : ContMDiff IM 𝓘(ℝ,Amb) ∞ F)
    {regions : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : GaussianGraphMaterialData F imm g regions Nmin g₀ h₇ height s dist cb db lim)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ∀ {α : Type*} [Fintype α] {A : BufferedScalarAtlas α n M} (blocks₀ : PhysicalTransferBlocks A),
      FirstTableBlockStarts blocks₀ g h₇ (fun x => s • height x) cb db := by
  classical
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,distance,old,ho,bank,hb,lib,num,t,original,basic,choose⟩ := material
  have room : 0<volume (univ : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  have fiber := choose univ room
  intro α inst A blocks₀
  exact NamedGaussianGraphFiber.uniform_first_table_starts («D»:=«D») (seed:=seed) (C:=C) (b:=_) (g:=g)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=w) (weak:=weak) (fields:=fields) (hh:=hh)
    sm imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t old bank lib num univ fiber hdist (A:=A) blocks₀

include hh in
theorem GaussianGraphMaterialData.first_table_starts {F : M → Amb}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) F x)} (sm : ContMDiff IM 𝓘(ℝ,Amb) ∞ F)
    {regions : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : GaussianGraphMaterialData F imm g regions Nmin g₀ h₇ height s dist cb db lim)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  exact GaussianGraphMaterialData.uniform_first_table_starts (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (hh:=hh) (F:=F) (imm:=imm) (regions:=regions) (Nmin:=Nmin) sm material hdist (A:=atlas) blocks

#print axioms OriginalCorrectionFirstTableHistory.embedded_first_table
#print axioms FirstTableBlockStarts
#print axioms InstalledFirstTableHistories
#print axioms elect_first_table_histories
#print axioms InstalledFirstTableHistories.starts
#print axioms GaussianMaterialProgram.to_uniform_first_table_histories
#print axioms elect_first_table_block_starts
#print axioms GaussianMaterialProgram.to_first_table_starts
#print axioms NamedGaussianGraphFiber.uniform_first_table_starts
#print axioms NamedGaussianGraphFiber.first_table_starts
#print axioms GaussianGraphMaterialData.uniform_first_table_starts
#print axioms GaussianGraphMaterialData.first_table_starts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
