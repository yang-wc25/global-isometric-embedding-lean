import CriticalEmbedding.Coefficients.NativeEmbeddedMetricStart
import CriticalEmbedding.Coefficients.NativeNamedAnalyticWindow

/-! The embedded initial correction state with the two absolute
reference rows at its attained radius. The successful Gaussian
parameter is retained through the physical window election. -/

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
local notation "grade" => (blocks.block 0).grade
variable (U : PrefixChartCollars atlas «D».beforePulse)

attribute [local instance 2100] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm
local notation:max "StartAt" F:arg r:arg μ:arg =>
  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
    (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F r μ

/-- The stored prefix and terminal maps in the priced history already
supply the immersed and separated representative of the metric class. -/
theorem OriginalCorrectionReferenceHistory.embedded_reference_start {held τ : ℝ} {t : Fin («D».beforePulse+1) → ℝ}
    {A fee η : ℝ} {u : M → ReferenceAmbient n}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u}
    (hist : OriginalCorrectionReferenceHistory (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (B:=B) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (f:=f) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
      U held τ t A fee η u pl)
    (gradePaid : 2≤grade) (bound : ℝ) (positive : 0<bound) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ (last : M → Target) (r₀ : Installation.FiniteInstallationFamily.Scale),(r₀:ℝ)≤bound ∧ StartAt last r₀ (A*(termR τ t)) ∧
      ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers r₀ (1/2) last := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd
  obtain ⟨base,within,small,rawTable,width,p,e,paid,doors,metric,geometry,reference⟩ := hist bound positive
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := geometry
  obtain ⟨margin,closed⟩ := heightAt hd
  have exactHeight : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨_,e,paid.terminal_below_base.trans within,⟨smooth,closed,margin,?_,metric⟩,
    reference gradePaid⟩
  rw [← exactHeight]
  exact ⟨installed,len.symm ▸ (by omega : 2≤bCount+2)⟩

/-- All requested absolute bounds are imposed after the initial
amplitude and graph have been selected. -/
def ReferencedBlockStarts {ι₀ : Type*} [Fintype ι₀] {atlas₀ : BufferedScalarAtlas ι₀ n M}
    (B₀ : PhysicalTransferBlocks atlas₀) (g' : Draft.Metric n M)
    (h : 7≤n) (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) : Prop :=
  ∀ cap>(0:ℝ), WeightMetricAllowance g' atlas₀ cap →
    ∀ (request : ℕ → ℝ), (∀ j,0<request j) → ∀ (room : ℝ) (positive : 0<room),
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j,∀ bound>(0:ℝ),∃ (F : M → Target) (r : Installation.FiniteInstallationFamily.Scale) (μ : ℝ),
        (r:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
        EmbeddedMetricStart (g:=g') (h₇:=h) (blocks:=B₀) (analytic:=allow) (hα:=hp)
          (guard:=room) (hg:=positive) height₀ cb₀ db₀ F r μ ∧
        ∀ centers : ι₀ → CriticalEmbedding.E n,NativeReferenceSecondThird atlas₀ centers r (1/2) F

local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation:max "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation:max "Gaussian" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y

/-- Fix the amplitude before the graph and the requested terminal bound.
The physical slope uses the entire product of the elected prefix ratios. -/
theorem reference_slope_for_installed_ratios {m : ℕ} {τ limit : ℝ} {t : Fin m → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ i, t i ∈ Ioc (0:ℝ) 1) (hl : 0 < limit) :
    ∃ A ∈ Ioo (0:ℝ) limit, 0 < A * totalRatio τ t ∧ A * totalRatio τ t ≤ 1 := by
  have hmin : 0 < min limit (1:ℝ) := lt_min hl zero_lt_one
  obtain ⟨A,hA,short⟩ := exists_between hmin
  have positive : 0 < totalRatio τ t :=
    mul_pos hτ.1 (Finset.prod_pos fun i _ => (ht i).1)
  have unit : totalRatio τ t ≤ 1 :=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2
  exact ⟨A,⟨hA,short.trans_le (min_le_left _ _)⟩,mul_pos hA positive,
    (mul_le_of_le_one_right hA.le unit).trans (short.le.trans (min_le_right _ _))⟩

include hh seed spray q rawSmooth in
theorem elect_referenced_block_starts (gradePaid : 2≤grade)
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
    ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  intro mc hm geom request req room positive allow
  have hp := weightInitialAllowance_pos req hm
  obtain ⟨collar,C,one,stages⟩ := elect_original_installed_correction_with_reference
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp) (guard:=room) (hg:=positive)
    href imm (fun i => (inner i).1) (fun i => (inner i).2) hsf hds hd outer layer
    (finiteInstallationPaymentFirsts «D» (@firsts)) hn hz solved prices mc geom (min_le_right _ _)
  obtain ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,buy⟩ := stages C le_rfl
  obtain ⟨A,hA,μpos,μunit⟩ := reference_slope_for_installed_ratios hτ ht hmax
  obtain ⟨η,hη,u,pl,history⟩ := buy A hA
  refine ⟨hp,?_⟩
  intro bound hb
  obtain ⟨F,r,inBound,installed,refs⟩ :=
    OriginalCorrectionReferenceHistory.embedded_reference_start (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp) (guard:=room) (hg:=positive)
      (U:=collar) history gradePaid bound hb hdist
  exact ⟨F,r,A*(termR τ t),inBound,μpos,μunit,installed,refs⟩

include hh rawSmooth in
theorem GaussianMaterialProgram.to_referenced_starts (gradePaid : 2≤grade) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
        ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  obtain ⟨_,_,B',_,_,_,_,_,live,pick⟩ := rotation
  refine ⟨B',live,?_⟩
  intro extra ae W op zero
  obtain ⟨q,hq,p,hit,test,groups,rot,unit,read,pair,gauss⟩ := pick extra ae W op zero
  refine ⟨q,hq,p,hit,test,groups,rot,pair,gauss,?_⟩
  exact elect_referenced_block_starts (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    gradePaid href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices hdist

include hh in
theorem NamedGaussianGraphFiber.referenced_starts (gradePaid : 2≤grade) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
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
    ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  let raw' : «D».Inputs → M → ℝ := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  have rawSmooth (j : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial,stalls⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have pay := original_copy_firsts_and_election.{_,0,0} «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ 1
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  obtain ⟨ε,interval,⟨solved,geom,rotation,prices⟩,firsts⟩ := pay 1 zero_lt_one
  obtain ⟨B',live,acquire⟩ := GaussianMaterialProgram.to_referenced_starts (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=rawSmooth) (core:=K) (copies:=copies) (blocks:=blocks) gradePaid href imm inner prog.switch_smooth
    sites.layout.selector_smooth sites.layout.donor_smooth sites.layout.selector_plateau layer
    (@firsts) hn hz solved prices rotation hdist
  obtain ⟨q₀,_,p,_,_,groups,hrot,pair,both,starts⟩ :=
    acquire (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial) univ isOpen_univ (mem_univ _)
  exact starts

include hh in
theorem GaussianGraphMaterialData.referenced_starts (gradePaid : 2≤grade) {F : M → Amb}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) F x)} (sm : ContMDiff IM 𝓘(ℝ,Amb) ∞ F)
    {regions : M → Set M} {Nmin : Fin 2 → ℕ}
    (material : GaussianGraphMaterialData F imm g regions Nmin g₀ h₇ height s dist cb db lim)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  obtain ⟨seed,w,weak,fields,r,hr,pos,«D»,hD,C,minor,distance,old,ho,bank,hb,lib,num,t,original,basic,choose⟩ := material
  have room : 0<volume (univ : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  exact NamedGaussianGraphFiber.referenced_starts («D»:=«D») (seed:=seed) (C:=C) (b:=_) (g:=g)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=w) (weak:=weak) (fields:=fields) (hh:=hh) (blocks:=blocks)
    gradePaid sm imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t old bank lib num univ (choose univ room) hdist

#print axioms OriginalCorrectionReferenceHistory.embedded_reference_start
#print axioms ReferencedBlockStarts
#print axioms reference_slope_for_installed_ratios
#print axioms elect_referenced_block_starts
#print axioms GaussianMaterialProgram.to_referenced_starts
#print axioms NamedGaussianGraphFiber.referenced_starts
#print axioms GaussianGraphMaterialData.referenced_starts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
