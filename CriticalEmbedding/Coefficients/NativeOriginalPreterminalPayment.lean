import CriticalEmbedding.Coefficients.NativePreterminalGramElection
import CriticalEmbedding.Coefficients.NativeOriginalPrefixStarts
import CriticalEmbedding.Coefficients.NativeCappedHorizontalResponse
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders

/-! Pay the complete physical prefix in the original H2 response. The
ordinary/pulse ratios are fixed before the amplitude and responding
map. The raw horizontal table, actual projection doors and signed
ordinary/pulse Gram error then use a single absolute radius. -/

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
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
local notation "Angles" => (Fin (n/20) → Real.Angle)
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
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev preterminalRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => HistoryCoordinates.innerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable {energySpray}
private abbrev preterminalRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => preterminalRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
open Installation.NativeAccelerationJets Installation.PolarGap Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget
  Convergence Convergence.Smoothing
local notation "Target" => CriticalEmbedding.E (criticalDim n)
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last «D».beforePulse)
local notation "termR" τ:arg t:arg => totalRatio τ t
local notation "Hfixed" τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) strength
local notation "bankOf" v:arg p:arg => criticalHistoryColumns «D» h₇
  (actualGraphColumns innerData f v physicalHeight s (OriginalGraphAt.immersive p) (OriginalGraphAt.door p) weak member₄)
local notation "Fcrit" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "origCols" v:arg p:arg => (actualGraphColumns innerData f v physicalHeight s (OriginalGraphAt.immersive p) (OriginalGraphAt.door p) weak member₄)
local notation "origMap" v:arg => referenceGraph v physicalHeight s

/-- The horizontal map, original columns and chosen radii of a single
prefix. The final width and its Gram tensor use the target tolerance
at the terminal slope of this very choice. -/
def OriginalPaidPrefixAt (J : ℕ) (t : Fin («D».beforePulse+1) → ℝ) (τ target rawTol A fee η : ℝ)
    (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u) : Prop :=
  HistoryCoordinates.PlacedHistoryReadings (hh := hh) (seed := seed) (spray := spray) (q := q) (μ := A*(termR τ t))
    (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := strength) pl ∧
  ∀ cap> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤cap ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((Hfixed τ t).family A) u (A*(termR τ t)) rawTol J base ∧
    ∃ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      NativePrefixPayment U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p e ∧
      let run := realize (n := n) innerData (origCols u pl) (origMap u) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (run j).F (run (j+1)).F

/-- The purchased chart prices are shared across every horizontal
witness and absolute cutoff. -/
def OriginalPricedPrefixAt (upper lower stages column error : ℝ) (J : ℕ) (t : Fin («D».beforePulse+1) → ℝ) (τ target rawTol A fee η : ℝ)
    (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u) : Prop :=
  HistoryCoordinates.PlacedHistoryReadings (hh := hh) (seed := seed) (spray := spray) (q := q) (μ := A*(termR τ t))
    (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := strength) pl ∧
  ∀ cap> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤cap ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((Hfixed τ t).family A) u (A*(termR τ t)) rawTol J base ∧
    ∃ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      NativePrefixPayment U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p e ∧
      FixedPrefixChartPrices U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p upper lower stages column error ∧
      let run := realize (n := n) innerData (origCols u pl) (origMap u) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (run j).F (run (j+1)).F

theorem OriginalPricedPrefixAt.paid {J : ℕ} {t : Fin («D».beforePulse+1) → ℝ} {τ target rawTol A fee η : ℝ}
    {upper lower stages column error : ℝ} {u : M → Amb}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u}
    (profile : OriginalPricedPrefixAt (seed := seed) (q := q) (spray := spray) (hh := hh)
      U upper lower stages column error J t τ target rawTol A fee η u pl) :
    OriginalPaidPrefixAt (seed := seed) (q := q) (spray := spray) (hh := hh)
      U J t τ target rawTol A fee η u pl := by
  refine ⟨profile.1,?_⟩
  intro cap hcap
  obtain ⟨base,bc,bu,rawTable,width,p,e,payment,_,doors⟩ := profile.2 cap hcap
  exact ⟨base,bc,bu,rawTable,width,p,e,payment,doors⟩

/-- The height budget is fixed before the horizontal placement. The
local chart lower bound and half-metric estimate use its actual raw graph. -/
def OriginalHeightPricedPrefixAt (upper lower stages column movePrice error : ℝ) (J : ℕ) (t : Fin («D».beforePulse+1) → ℝ) (τ target rawTol A fee η : ℝ)
    (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u) : Prop :=
  HistoryCoordinates.PlacedHistoryReadings (hh := hh) (seed := seed) (spray := spray) (q := q) (μ := A*(termR τ t))
    (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := strength) pl ∧
  (∀ x (v : TangentSpace IM x), |originalResidual g (Fcrit u) x v v|≤(1/2:ℝ)*g.inner x v v) ∧
  ∀ cap> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤cap ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((Hfixed τ t).family A) u (A*(termR τ t)) rawTol J base ∧
    ∃ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      NativePrefixPayment U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p e ∧
      FixedPrefixChartPrices U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p upper lower stages column error ∧
      PrefixC1Displacement U innerData (bankOf u pl) (Fcrit u) t A base width p movePrice ∧
      (∀ i y,y∈U.patch i → ∀ v : Model,
        lower*‖v‖≤‖fderiv ℝ ((Fcrit u) ∘ ((atlas.chart i).symm : Model → M)) y v‖) ∧
      let run := realize (n := n) innerData (origCols u pl) (origMap u) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (run j).F (run (j+1)).F

/-- The original weighted star bank and the initial ordinary shape
error at the very radius used for every subsequent pulse reading. -/
def OriginalSeedPricedPrefixAt (initialPrice upper lower stages column movePrice error : ℝ) (J : ℕ) (t : Fin («D».beforePulse+1) → ℝ) (τ target rawTol A fee η : ℝ)
    (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u) : Prop :=
  HistoryCoordinates.PlacedHistoryReadings (hh := hh) (seed := seed) (spray := spray) (q := q) (μ := A*(termR τ t))
    (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := strength) pl ∧
  (∀ x (v : TangentSpace IM x), |originalResidual g (Fcrit u) x v v|≤(1/2:ℝ)*g.inner x v v) ∧
  ∀ cap> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤cap ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((Hfixed τ t).family A) u (A*(termR τ t)) rawTol J base ∧
    ∃ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      NativePrefixPayment U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p e ∧
      PrefixInitialData U innerData (bankOf u pl) (Fcrit u) J A base upper lower initialPrice error ∧
      FixedPrefixChartPrices U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p upper lower stages column error ∧
      PrefixC1Displacement U innerData (bankOf u pl) (Fcrit u) t A base width p movePrice ∧
      (∀ i y,y∈U.patch i → ∀ v : Model,
        lower*‖v‖≤‖fderiv ℝ ((Fcrit u) ∘ ((atlas.chart i).symm : Model → M)) y v‖) ∧
      let run := realize (n := n) innerData (origCols u pl) (origMap u) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (run j).F (run (j+1)).F

/-- Fix the ordinary and pulse chart prices before choosing the
target tolerances and the terminal ratio. Every material price is
realized by the same responding graph as the raw horizontal tables. -/
theorem original_preterminal_seed_height (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    ∃ initialPrice≥(2:ℝ),∃ upper> (0:ℝ),∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∃ movePrice>(0:ℝ),∀ target>(0:ℝ),∀ τ∈Ioc (0:ℝ) 1,∀ rawTol>(0:ℝ),
      ∃ t : Fin («D».beforePulse+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ error>(0:ℝ),∃ amax> (0:ℝ),∃ fee> (0:ℝ),
      ∀ A∈Ioo (0:ℝ) amax,0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧ ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u,
          OriginalSeedPricedPrefixAt (seed := seed) (q := q) (spray := spray) (hh := hh)
            U initialPrice upper lower stages column movePrice error J t τ target rawTol A fee η u pl := by
  classical
  obtain ⟨R,hR,upper,hU,lower,hL,starts⟩ := original_prefix_start_prices («D» := «D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g₀ := g₀) (g := g)
    (h₇ := h₇) (hh := hh) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
    (fields := fields) (atlas := atlas) (K := U.initial) (compact := U.initial_compact) (inside := U.initial_target)
    J refSmooth refImm regular ranged hs solved
  have floor : 2≤max upper R+1 := by linarith only [hR,le_max_right upper R]
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨stage,hstage,column,hcolumn,Kpre,hKpre,scaleMax,hmax,earlyRatios⟩ :=
    elect_native_preterminal_early_height U innerData J (fun j => φ j.castSucc) (φ (Fin.last «D».beforePulse))
      upper lower (max upper R+1) hL (by linarith only [floor])
  obtain ⟨weightMax,hwm,_,weights⟩ := U.pulse_weight_prices weight fields.1
    (fun j x => (fields.2.1 j x).2) (J+3)
  refine ⟨max upper R+1,floor,upper,hU,lower,hL,stage,hstage,column,hcolumn,Kpre,hKpre,?_⟩
  intro target goal τ tau rawTol rawGoal
  obtain ⟨t,ht,err,herr,pay⟩ := earlyRatios target goal τ tau
  obtain ⟨_,L,a,fee,hpos,ha,hfee,bound,buy⟩ := prices (ord t) (pulseR t) (termR τ t) strength hs
  obtain ⟨early,hearly,amplitude⟩ := capped_metric_start_amplitude L a hpos ha
  have totalPos : 0<termR τ t := mul_pos tau.1 (Finset.prod_pos fun i _ => (ht i).1)
  have totalOne : termR τ t≤1 :=
    (mul_le_of_le_one_right tau.1.le (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans tau.2
  refine ⟨t,ht,err,herr,min early scaleMax,lt_min hearly.1 hmax,fee,hfee,?_⟩
  intro A hA
  have small : A∈Ioo (0:ℝ) early := ⟨hA.1,hA.2.trans_le (min_le_left _ _)⟩
  have old : A∈Ioo (0:ℝ) a := ⟨hA.1,small.2.trans_le hearly.2⟩
  obtain ⟨unit,_,el⟩ := amplitude A small
  have paidA : A∈Ioc (0:ℝ) (min 1 scaleMax) := ⟨hA.1,le_min unit (hA.2.le.trans (min_le_right _ _))⟩
  have hμ := mul_pos hA.1 totalPos
  obtain ⟨η,hη,u,pl,tables⟩ := capped_horizontal_response (h := rawTol) atlas
    ((Hfixed τ t).family (n := n)) (bound A).1 (buy A old) hμ rawGoal (1/4) (by norm_num)
  refine ⟨hμ,(mul_le_of_le_one_right hA.1.le totalOne).trans unit,η,hη,u,pl,?_,?_,?_⟩
  · exact HistoryCoordinates.placed_inner_history_reads (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=strength)
      (A:=A) (μ:=A*(termR τ t)) (hh := hh) (place := pl) (seed := seed) (q := q) (spray := spray) hμ hn hz
  · apply NativeEllipticity.original_residual_half_bound_of_debit g g (Fcrit u) ((Hfixed τ t).family A)
      (L*A^2) η (el η hη) (fun _ _ => le_rfl) (bound A).2
    intro x v hv
    obtain ⟨lo,hi⟩ := pl.error x v hv
    exact ⟨lo,hi.trans_le (mul_le_mul_of_nonneg_left (original_graph_reserve_le_metric (hh:=hh) pl x v) hη.1.le)⟩
  · intro cap hcap
    obtain ⟨startMax,hstart,_,start⟩ := starts (ord t) (pulseR t) (termR τ t) A fee η u pl (L*A^2) err
      hA.1 hη.1.le herr (el η hη) (bound A).2
    obtain ⟨base,smallBase,unitBase,rawTable⟩ := tables J (min cap (min startMax weightMax))
      (lt_min hcap (lt_min hstart hwm))
    have sec := smallBase.trans (min_le_right _ _)
    have st := start base (sec.trans (min_le_left _ _))
    have wg := weights base (sec.trans (min_le_right _ _))
    have initialBound : PrefixInitialData U innerData (bankOf u pl) (Fcrit u) J A base upper lower (max upper R+1) err := by
      intro i
      have reads := wg i (max upper R+1) floor
      exact ⟨st i (U.domain i 0) (U.domain_open i 0) (U.starts_inside i),
        reads.1,contDiffOn_const,reads.2,fun x _ => fields.2.2.1 _⟩
    have validOriginal := actualGraphColumns_valid innerData f u physicalHeight s pl.smooth (inventoryHeight_smooth «D» hh)
      pl.immersive pl.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    have validCritical := (critical_history_valid «D» h₇ innerData (origCols u pl) u height s).mpr validOriginal
    obtain ⟨width,p,e,payment,chartPrices,cost⟩ := pay A paidA (bankOf u pl) (Fcrit u) validCritical base unitBase initialBound
    refine ⟨base,smallBase.trans (min_le_left _ _),unitBase,rawTable,width,p,e,payment,initialBound,chartPrices,cost,?_,?_⟩
    · intro i y hy v
      exact ((initialBound i).1.first y (U.patch_subset_domain i (Nat.zero_le _) hy)).2 v
    exact (critical_history_doors «D» h₇ innerData (origCols u pl) u height s width
      (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))).mp payment.doors

/-- Project the initial array away when only the prefix and cumulative
height estimates are read. -/
theorem original_preterminal_early_height (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    ∃ upper> (0:ℝ),∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∃ movePrice>(0:ℝ),∀ target>(0:ℝ),∀ τ∈Ioc (0:ℝ) 1,∀ rawTol>(0:ℝ),
      ∃ t : Fin («D».beforePulse+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ error>(0:ℝ),∃ amax> (0:ℝ),∃ fee> (0:ℝ),
      ∀ A∈Ioo (0:ℝ) amax,0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧ ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u,
          OriginalHeightPricedPrefixAt (seed := seed) (q := q) (spray := spray) (hh := hh)
            U upper lower stages column movePrice error J t τ target rawTol A fee η u pl := by
  obtain ⟨initialPrice,_,upper,hu,lower,hl,stages,hst,column,hcol,move,hm,buy⟩ :=
    original_preterminal_seed_height (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      U J refSmooth refImm regular ranged hs solved prices hn hz
  refine ⟨upper,hu,lower,hl,stages,hst,column,hcol,move,hm,?_⟩
  intro target htarget τ hτ tol htol
  obtain ⟨t,ratios,err,herr,maxA,hmax,fee,hfee,response⟩ := buy target htarget τ hτ tol htol
  refine ⟨t,ratios,err,herr,maxA,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨positive,one,η,hη,u,pl,mean,elliptic,pay⟩ := response A hA
  refine ⟨positive,one,η,hη,u,pl,mean,elliptic,?_⟩
  intro cap hcap
  obtain ⟨r,small,unit,tables,width,p,e,pricedPayment,_,stage,height,floor,doors⟩ := pay cap hcap
  exact ⟨r,small,unit,tables,width,p,e,pricedPayment,stage,height,floor,doors⟩

/-- Retain the chart and Gram prices of the same installation. -/
theorem original_preterminal_early (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    ∃ upper> (0:ℝ),∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∀ target>(0:ℝ),∀ τ∈Ioc (0:ℝ) 1,∀ rawTol>(0:ℝ),
      ∃ t : Fin («D».beforePulse+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ error>(0:ℝ),∃ amax> (0:ℝ),∃ fee> (0:ℝ),
      ∀ A∈Ioo (0:ℝ) amax,0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧ ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u,
          OriginalPricedPrefixAt (seed := seed) (q := q) (spray := spray) (hh := hh)
            U upper lower stages column error J t τ target rawTol A fee η u pl := by
  obtain ⟨upper,hu,lower,hl,P,hP,C,hC,K,hK,early⟩ :=
    original_preterminal_early_height (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      U J refSmooth refImm regular ranged hs solved prices hn hz
  refine ⟨upper,hu,lower,hl,P,hP,C,hC,?_⟩
  intro target goal τ hτ tol htol
  obtain ⟨t,ratios,err,herr,maxA,hmax,fee,hfee,pick⟩ := early target goal τ hτ tol htol
  refine ⟨t,ratios,err,herr,maxA,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨pos,unit,η,hη,u,pl,reads,half,paid⟩ := pick A hA
  refine ⟨pos,unit,η,hη,u,pl,reads,?_⟩
  intro cap hc
  obtain ⟨base,small,short,tables,width,p,e,payment,fixed,cost,floor,doors⟩ := paid cap hc
  exact ⟨base,small,short,tables,width,p,e,payment,fixed,doors⟩

/-- For each original gate and positive terminal/pulse ratio, fix all
the remaining successive ratios first. Every sufficiently small
positive amplitude has one responding map and one Fourier reading at
each incoming pulse mark. All absolute radius caps remain available. -/
theorem original_preterminal_payment (J : ℕ) (τ target rawTol : ℝ)
    (tau : τ∈Ioc (0:ℝ) 1) (goal : 0<target) (rawGoal : 0<rawTol)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    ∃ t : Fin («D».beforePulse+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ amax> (0:ℝ),∃ fee> (0:ℝ),
      ∀ A∈Ioo (0:ℝ) amax,0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧ ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u,
          OriginalPaidPrefixAt (seed := seed) (q := q) (spray := spray) (hh := hh)
            U J t τ target rawTol A fee η u pl := by
  obtain ⟨up,hup,lo,hlo,P,hP,column,hc,early⟩ := original_preterminal_early
    (hh := hh) (seed := seed) (spray := spray) (q := q) U J refSmooth refImm regular ranged hs solved prices hn hz
  obtain ⟨t,ht,err,he,maxA,hmax,fee,hfee,get⟩ := early target goal τ tau rawTol rawGoal
  refine ⟨t,ht,maxA,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨positive,unit,η,hη,u,pl,profile⟩ := get A hA
  exact ⟨positive,unit,η,hη,u,pl,OriginalPricedPrefixAt.paid U profile⟩

def OriginalPaidPrefixAtOfEnergy (J : ℕ) (t : Fin («D».beforePulse+1) → ℝ) (τ target rawTol A fee η : ℝ)
    (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u) : Prop :=
  HistoryCoordinates.PlacedHistoryReadingsOfEnergy (hh := hh) (seed := seed) (energySpray := energySpray) (q := q) (μ := A*(termR τ t))
    (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := strength) pl ∧
  ∀ cap> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤cap ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((Hfixed τ t).family A) u (A*(termR τ t)) rawTol J base ∧
    ∃ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      NativePrefixPayment U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p e ∧
      let run := realize (n := n) innerData (origCols u pl) (origMap u) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (run j).F (run (j+1)).F

/-- The purchased chart prices are shared across every horizontal
witness and absolute cutoff. -/
def OriginalPricedPrefixAtOfEnergy (upper lower stages column error : ℝ) (J : ℕ) (t : Fin («D».beforePulse+1) → ℝ) (τ target rawTol A fee η : ℝ)
    (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u) : Prop :=
  HistoryCoordinates.PlacedHistoryReadingsOfEnergy (hh := hh) (seed := seed) (energySpray := energySpray) (q := q) (μ := A*(termR τ t))
    (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := strength) pl ∧
  ∀ cap> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤cap ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((Hfixed τ t).family A) u (A*(termR τ t)) rawTol J base ∧
    ∃ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      NativePrefixPayment U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p e ∧
      FixedPrefixChartPrices U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p upper lower stages column error ∧
      let run := realize (n := n) innerData (origCols u pl) (origMap u) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (run j).F (run (j+1)).F

theorem OriginalPricedPrefixAtOfEnergy.paid {J : ℕ} {t : Fin («D».beforePulse+1) → ℝ} {τ target rawTol A fee η : ℝ}
    {upper lower stages column error : ℝ} {u : M → Amb}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u}
    (profile : OriginalPricedPrefixAtOfEnergy (seed := seed) (q := q) (energySpray := energySpray) (hh := hh)
      U upper lower stages column error J t τ target rawTol A fee η u pl) :
    OriginalPaidPrefixAtOfEnergy (seed := seed) (q := q) (energySpray := energySpray) (hh := hh)
      U J t τ target rawTol A fee η u pl := by
  refine ⟨profile.1,?_⟩
  intro cap hcap
  obtain ⟨base,bc,bu,rawTable,width,p,e,payment,_,doors⟩ := profile.2 cap hcap
  exact ⟨base,bc,bu,rawTable,width,p,e,payment,doors⟩

/-- The height budget is fixed before the horizontal placement. The
local chart lower bound and half-metric estimate use its actual raw graph. -/
def OriginalHeightPricedPrefixAtOfEnergy (upper lower stages column movePrice error : ℝ) (J : ℕ) (t : Fin («D».beforePulse+1) → ℝ) (τ target rawTol A fee η : ℝ)
    (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u) : Prop :=
  HistoryCoordinates.PlacedHistoryReadingsOfEnergy (hh := hh) (seed := seed) (energySpray := energySpray) (q := q) (μ := A*(termR τ t))
    (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := strength) pl ∧
  (∀ x (v : TangentSpace IM x), |originalResidual g (Fcrit u) x v v|≤(1/2:ℝ)*g.inner x v v) ∧
  ∀ cap> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤cap ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((Hfixed τ t).family A) u (A*(termR τ t)) rawTol J base ∧
    ∃ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      NativePrefixPayment U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p e ∧
      FixedPrefixChartPrices U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p upper lower stages column error ∧
      PrefixC1Displacement U innerData (bankOf u pl) (Fcrit u) t A base width p movePrice ∧
      (∀ i y,y∈U.patch i → ∀ v : Model,
        lower*‖v‖≤‖fderiv ℝ ((Fcrit u) ∘ ((atlas.chart i).symm : Model → M)) y v‖) ∧
      let run := realize (n := n) innerData (origCols u pl) (origMap u) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (run j).F (run (j+1)).F

/-- The original weighted star bank and the initial ordinary shape
error at the very radius used for every subsequent pulse reading. -/
def OriginalSeedPricedPrefixAtOfEnergy (initialPrice upper lower stages column movePrice error : ℝ) (J : ℕ) (t : Fin («D».beforePulse+1) → ℝ) (τ target rawTol A fee η : ℝ)
    (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u) : Prop :=
  HistoryCoordinates.PlacedHistoryReadingsOfEnergy (hh := hh) (seed := seed) (energySpray := energySpray) (q := q) (μ := A*(termR τ t))
    (ratios := ord t) (rp := pulseR t) (rt := termR τ t) (strength := strength) pl ∧
  (∀ x (v : TangentSpace IM x), |originalResidual g (Fcrit u) x v v|≤(1/2:ℝ)*g.inner x v v) ∧
  ∀ cap> (0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤cap ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((Hfixed τ t).family A) u (A*(termR τ t)) rawTol J base ∧
    ∃ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      NativePrefixPayment U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p e ∧
      PrefixInitialData U innerData (bankOf u pl) (Fcrit u) J A base upper lower initialPrice error ∧
      FixedPrefixChartPrices U innerData (bankOf u pl) (Fcrit u) J t τ target A base width p upper lower stages column error ∧
      PrefixC1Displacement U innerData (bankOf u pl) (Fcrit u) t A base width p movePrice ∧
      (∀ i y,y∈U.patch i → ∀ v : Model,
        lower*‖v‖≤‖fderiv ℝ ((Fcrit u) ∘ ((atlas.chart i).symm : Model → M)) y v‖) ∧
      let run := realize (n := n) innerData (origCols u pl) (origMap u) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (run j).F (run (j+1)).F

/-- Fix the ordinary and pulse chart prices before choosing the
target tolerances and the terminal ratio. Every material price is
realized by the same responding graph as the raw horizontal tables. -/
theorem original_preterminal_seed_heightOfEnergy (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    ∃ initialPrice≥(2:ℝ),∃ upper> (0:ℝ),∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∃ movePrice>(0:ℝ),∀ target>(0:ℝ),∀ τ∈Ioc (0:ℝ) 1,∀ rawTol>(0:ℝ),
      ∃ t : Fin («D».beforePulse+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ error>(0:ℝ),∃ amax> (0:ℝ),∃ fee> (0:ℝ),
      ∀ A∈Ioo (0:ℝ) amax,0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧ ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u,
          OriginalSeedPricedPrefixAtOfEnergy (seed := seed) (q := q) (energySpray := energySpray) (hh := hh)
            U initialPrice upper lower stages column movePrice error J t τ target rawTol A fee η u pl := by
  classical
  obtain ⟨R,hR,upper,hU,lower,hL,starts⟩ := original_prefix_start_prices («D» := «D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g₀ := g₀) (g := g)
    (h₇ := h₇) (hh := hh) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
    (fields := fields) (atlas := atlas) (K := U.initial) (compact := U.initial_compact) (inside := U.initial_target)
    J refSmooth refImm regular ranged hs solved
  have floor : 2≤max upper R+1 := by linarith only [hR,le_max_right upper R]
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨stage,hstage,column,hcolumn,Kpre,hKpre,scaleMax,hmax,earlyRatios⟩ :=
    elect_native_preterminal_early_height U innerData J (fun j => φ j.castSucc) (φ (Fin.last «D».beforePulse))
      upper lower (max upper R+1) hL (by linarith only [floor])
  obtain ⟨weightMax,hwm,_,weights⟩ := U.pulse_weight_prices weight fields.1
    (fun j x => (fields.2.1 j x).2) (J+3)
  refine ⟨max upper R+1,floor,upper,hU,lower,hL,stage,hstage,column,hcolumn,Kpre,hKpre,?_⟩
  intro target goal τ tau rawTol rawGoal
  obtain ⟨t,ht,err,herr,pay⟩ := earlyRatios target goal τ tau
  obtain ⟨_,L,a,fee,hpos,ha,hfee,bound,buy⟩ := prices (ord t) (pulseR t) (termR τ t) strength hs
  obtain ⟨early,hearly,amplitude⟩ := capped_metric_start_amplitude L a hpos ha
  have totalPos : 0<termR τ t := mul_pos tau.1 (Finset.prod_pos fun i _ => (ht i).1)
  have totalOne : termR τ t≤1 :=
    (mul_le_of_le_one_right tau.1.le (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans tau.2
  refine ⟨t,ht,err,herr,min early scaleMax,lt_min hearly.1 hmax,fee,hfee,?_⟩
  intro A hA
  have small : A∈Ioo (0:ℝ) early := ⟨hA.1,hA.2.trans_le (min_le_left _ _)⟩
  have old : A∈Ioo (0:ℝ) a := ⟨hA.1,small.2.trans_le hearly.2⟩
  obtain ⟨unit,_,el⟩ := amplitude A small
  have paidA : A∈Ioc (0:ℝ) (min 1 scaleMax) := ⟨hA.1,le_min unit (hA.2.le.trans (min_le_right _ _))⟩
  have hμ := mul_pos hA.1 totalPos
  obtain ⟨η,hη,u,pl,tables⟩ := capped_horizontal_response (h := rawTol) atlas
    ((Hfixed τ t).family (n := n)) (bound A).1 (buy A old) hμ rawGoal (1/4) (by norm_num)
  refine ⟨hμ,(mul_le_of_le_one_right hA.1.le totalOne).trans unit,η,hη,u,pl,?_,?_,?_⟩
  · exact HistoryCoordinates.placed_inner_history_readsOfEnergy (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=strength)
      (A:=A) (μ:=A*(termR τ t)) (hh := hh) (place := pl) (seed := seed) (q := q) (energySpray := energySpray) hμ hn hz
  · apply NativeEllipticity.original_residual_half_bound_of_debit g g (Fcrit u) ((Hfixed τ t).family A)
      (L*A^2) η (el η hη) (fun _ _ => le_rfl) (bound A).2
    intro x v hv
    obtain ⟨lo,hi⟩ := pl.error x v hv
    exact ⟨lo,hi.trans_le (mul_le_mul_of_nonneg_left (original_graph_reserve_le_metric (hh:=hh) pl x v) hη.1.le)⟩
  · intro cap hcap
    obtain ⟨startMax,hstart,_,start⟩ := starts (ord t) (pulseR t) (termR τ t) A fee η u pl (L*A^2) err
      hA.1 hη.1.le herr (el η hη) (bound A).2
    obtain ⟨base,smallBase,unitBase,rawTable⟩ := tables J (min cap (min startMax weightMax))
      (lt_min hcap (lt_min hstart hwm))
    have sec := smallBase.trans (min_le_right _ _)
    have st := start base (sec.trans (min_le_left _ _))
    have wg := weights base (sec.trans (min_le_right _ _))
    have initialBound : PrefixInitialData U innerData (bankOf u pl) (Fcrit u) J A base upper lower (max upper R+1) err := by
      intro i
      have reads := wg i (max upper R+1) floor
      exact ⟨st i (U.domain i 0) (U.domain_open i 0) (U.starts_inside i),
        reads.1,contDiffOn_const,reads.2,fun x _ => fields.2.2.1 _⟩
    have validOriginal := actualGraphColumns_valid innerData f u physicalHeight s pl.smooth (inventoryHeight_smooth «D» hh)
      pl.immersive pl.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    have validCritical := (critical_history_valid «D» h₇ innerData (origCols u pl) u height s).mpr validOriginal
    obtain ⟨width,p,e,payment,chartPrices,cost⟩ := pay A paidA (bankOf u pl) (Fcrit u) validCritical base unitBase initialBound
    refine ⟨base,smallBase.trans (min_le_left _ _),unitBase,rawTable,width,p,e,payment,initialBound,chartPrices,cost,?_,?_⟩
    · intro i y hy v
      exact ((initialBound i).1.first y (U.patch_subset_domain i (Nat.zero_le _) hy)).2 v
    exact (critical_history_doors «D» h₇ innerData (origCols u pl) u height s width
      (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))).mp payment.doors

/-- Project the initial array away when only the prefix and cumulative
height estimates are read. -/
theorem original_preterminal_early_heightOfEnergy (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    ∃ upper> (0:ℝ),∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∃ movePrice>(0:ℝ),∀ target>(0:ℝ),∀ τ∈Ioc (0:ℝ) 1,∀ rawTol>(0:ℝ),
      ∃ t : Fin («D».beforePulse+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ error>(0:ℝ),∃ amax> (0:ℝ),∃ fee> (0:ℝ),
      ∀ A∈Ioo (0:ℝ) amax,0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧ ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u,
          OriginalHeightPricedPrefixAtOfEnergy (seed := seed) (q := q) (energySpray := energySpray) (hh := hh)
            U upper lower stages column movePrice error J t τ target rawTol A fee η u pl := by
  obtain ⟨initialPrice,_,upper,hu,lower,hl,stages,hst,column,hcol,move,hm,buy⟩ :=
    original_preterminal_seed_heightOfEnergy (hh:=hh) (seed:=seed) (energySpray:=energySpray) (q:=q)
      U J refSmooth refImm regular ranged hs solved prices hn hz
  refine ⟨upper,hu,lower,hl,stages,hst,column,hcol,move,hm,?_⟩
  intro target htarget τ hτ tol htol
  obtain ⟨t,ratios,err,herr,maxA,hmax,fee,hfee,response⟩ := buy target htarget τ hτ tol htol
  refine ⟨t,ratios,err,herr,maxA,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨positive,one,η,hη,u,pl,mean,elliptic,pay⟩ := response A hA
  refine ⟨positive,one,η,hη,u,pl,mean,elliptic,?_⟩
  intro cap hcap
  obtain ⟨r,small,unit,tables,width,p,e,pricedPayment,_,stage,height,floor,doors⟩ := pay cap hcap
  exact ⟨r,small,unit,tables,width,p,e,pricedPayment,stage,height,floor,doors⟩

/-- Retain the chart and Gram prices of the same installation. -/
theorem original_preterminal_earlyOfEnergy (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    ∃ upper> (0:ℝ),∃ lower>(0:ℝ),∃ stages>(0:ℝ),∃ column>(0:ℝ),∀ target>(0:ℝ),∀ τ∈Ioc (0:ℝ) 1,∀ rawTol>(0:ℝ),
      ∃ t : Fin («D».beforePulse+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ error>(0:ℝ),∃ amax> (0:ℝ),∃ fee> (0:ℝ),
      ∀ A∈Ioo (0:ℝ) amax,0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧ ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u,
          OriginalPricedPrefixAtOfEnergy (seed := seed) (q := q) (energySpray := energySpray) (hh := hh)
            U upper lower stages column error J t τ target rawTol A fee η u pl := by
  obtain ⟨upper,hu,lower,hl,P,hP,C,hC,K,hK,early⟩ :=
    original_preterminal_early_heightOfEnergy (hh:=hh) (seed:=seed) (energySpray:=energySpray) (q:=q)
      U J refSmooth refImm regular ranged hs solved prices hn hz
  refine ⟨upper,hu,lower,hl,P,hP,C,hC,?_⟩
  intro target goal τ hτ tol htol
  obtain ⟨t,ratios,err,herr,maxA,hmax,fee,hfee,pick⟩ := early target goal τ hτ tol htol
  refine ⟨t,ratios,err,herr,maxA,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨pos,unit,η,hη,u,pl,reads,half,paid⟩ := pick A hA
  refine ⟨pos,unit,η,hη,u,pl,reads,?_⟩
  intro cap hc
  obtain ⟨base,small,short,tables,width,p,e,payment,fixed,cost,floor,doors⟩ := paid cap hc
  exact ⟨base,small,short,tables,width,p,e,payment,fixed,doors⟩

/-- For each original gate and positive terminal/pulse ratio, fix all
the remaining successive ratios first. Every sufficiently small
positive amplitude has one responding map and one Fourier reading at
each incoming pulse mark. All absolute radius caps remain available. -/
theorem original_preterminal_paymentOfEnergy (J : ℕ) (τ target rawTol : ℝ)
    (tau : τ∈Ioc (0:ℝ) 1) (goal : 0<target) (rawGoal : 0<rawTol)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    ∃ t : Fin («D».beforePulse+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ amax> (0:ℝ),∃ fee> (0:ℝ),
      ∀ A∈Ioo (0:ℝ) amax,0<A*(termR τ t) ∧ A*(termR τ t)≤1 ∧ ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
        ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hfixed τ t).family A) A fee η u,
          OriginalPaidPrefixAtOfEnergy (seed := seed) (q := q) (energySpray := energySpray) (hh := hh)
            U J t τ target rawTol A fee η u pl := by
  obtain ⟨up,hup,lo,hlo,P,hP,column,hc,early⟩ := original_preterminal_earlyOfEnergy
    (hh := hh) (seed := seed) (energySpray := energySpray) (q := q) U J refSmooth refImm regular ranged hs solved prices hn hz
  obtain ⟨t,ht,err,he,maxA,hmax,fee,hfee,get⟩ := early target goal τ tau rawTol rawGoal
  refine ⟨t,ht,maxA,hmax,fee,hfee,?_⟩
  intro A hA
  obtain ⟨positive,unit,η,hη,u,pl,profile⟩ := get A hA
  exact ⟨positive,unit,η,hη,u,pl,OriginalPricedPrefixAtOfEnergy.paid U profile⟩

#print axioms original_preterminal_early
#print axioms original_preterminal_payment
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
