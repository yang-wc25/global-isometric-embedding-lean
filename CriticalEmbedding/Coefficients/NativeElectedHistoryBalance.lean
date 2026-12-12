import CriticalEmbedding.Coefficients.NativeElectedPulseMean
import CriticalEmbedding.Coefficients.NativeInvoiceGluing
import CriticalEmbedding.Coefficients.NativeRespondingMetricJets
import CriticalEmbedding.Coefficients.PhysicalDonorStrength

/-! Read the physical debit, the entire prefix and the funded terminal
map on the same chosen graph. The inner update changes only the ordinary
weights; the installed Fourier data retain both true harmonic pairs. -/

noncomputable section
set_option maxHeartbeats 2400000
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

namespace HistoryCoordinates

open GlobalEmbedding.NormalPolar Installation.FiniteInstallationFamily CriticalEmbedding.Reference
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.NewBatch09
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Width" => FiniteInstallationFamily.Scale

local instance {p : ℕ} (S : Submodule ℝ (Eu p)) : CompleteSpace S :=
  FiniteDimensional.complete ℝ S

section Splitting

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- The graph polar gives both parts of the initial normal in one map.
The target is the normal of the actual graph, before the first corrugation. -/
def terminalGraphSeed (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (x : M) :
    WithLp 2 (Eu (m+1) × normalSpace (I:=IM) P x) →ₗᵢ[ℝ]
      normalSpace (I:=IM) (Reference.referenceGraph u b δ) x :=
  let L := graphSplitReader (actualGraphSlope u b δ hi x) (horizontalPolarReader P u door x)
  let into := L.toLinearMap.codRestrict (normalSpace (I:=IM) (Reference.referenceGraph u b δ) x)
    (fun z => by
      rw [actualGraphNormal_eq u b δ hu hb hi x]
      exact graphSplitReader_mem _ _ z)
  into.isometryOfInner (fun z t => L.inner_map_map z t)

/-- This reader uses the last state of the very recursion for which the
adjacent normal projection doors were bought. -/
def realizedTerminalSplit (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Width) (μ : Fin m → ℝ) (rp : Width) (up : ℝ)
    (doors : let cols := actualGraphColumns data P u b δ hi door weak hw
      let st := realize (n:=n) data cols (Reference.referenceGraph u b δ) r μ rp up
      ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F) (x : M) :
    WithLp 2 (Eu (m+1) × normalSpace (I:=IM) P x) →ₗᵢ[ℝ] Eu (d+(m+1)) :=
  let cols := actualGraphColumns data P u b δ hi door weak hw
  let valid := actualGraphColumns_valid data P u b δ hu hb hi door weak hw weight unit
  let carry := realize_carries data cols (Reference.referenceGraph u b δ) r μ rp up valid doors (m+1)
  (carry.normalIsometry x).comp (terminalGraphSeed P u b δ hu hb hi door x)

end Splitting

end HistoryCoordinates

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
private abbrev historyRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open Endpoint Incidence.ActualCopies CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

namespace HistoryCoordinates

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (r : OldLine n → M → ℝ) (ratios : Fin «D».beforePulse → ℝ) (rp rt strength : ℝ)

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "energy₀" => materialReferencePulseEnergy «D» raw z m ρ θ ds ε weight weak fields strength
local notation "outer₀" => materialEnergyDebit «D» raw z m ρ sf θ d ds ε δ C code r ratios rp rt strength
  (fun _ => 1) energy₀
local notation "left₀" => (fun i : Fin «D».beforePulse => physicalDonorWeight σ target₀ strength (Fin.castSucc i))

/-- The debit of the installed inner donor recipe, with independent
prescribed material energies at all residual labels. -/
abbrev innerDebit :
    SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M :=
  {outer₀ with ordinaryWeight := left₀}

local notation "H₀" => innerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields r ratios rp rt strength
local notation "radii" => (fun (i : OldLine n) (y : M×ℝ) => r i (Prod.fst y))

/-- The physical recipe's pulse averaging is insensitive to the donor
amplitude update. This is an identity of the actual normalized weak
vectors in the original split reference normal. -/
theorem innerDebit_pulse (x : M) :
    (H₀).pulseEnergy x =
      referencePulseEnergy
        ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
          amplitude := fun i => physicalDonorWeight σ target₀ strength i.castSucc } :
          Recipe M «D».beforePulse 4) f weak
        (fun i y _ => fields.2.2.2.1 i y) x (2*Real.pi) := rfl

variable (ord : lo≤hi) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord
    (fun (i : OldLine n) (y : M×ℝ) => r i (Prod.fst y)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord
    (fun (i : OldLine n) (y : M×ℝ) => r i (Prod.fst y)) B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (pulse : M → Icc (0:ℝ) 1)

local notation "T₀" => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray q pulse
local notation "T₀Energy" => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B energySpray q pulse

theorem innerDebit_mean (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    (T₀).RowSeparation H₀ ∧ (T₀).install H₀=H₀ ∧
      ∀ A x (u v : TangentSpace IM x),(T₀).meanValue H₀ A x u v=(H₀).family A x u v := by
  have sep : (T₀).RowSeparation H₀ := elected_integer_row_separation hn z hz T₀ H₀
    upperSiteLabel d (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  have outer : (T₀).install outer₀=outer₀ :=
    SliceCoordinates.electedSlowDebit_closed «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray
      ratios rp rt strength (fun _ => 1) energy₀ q pulse
  have installed : (T₀).install H₀=H₀ :=
    congrArg (fun H : SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M => {H with ordinaryWeight := left₀}) outer
  refine ⟨sep,installed,?_⟩
  intro A x u v
  rw [←(T₀).family_apply_eq_meanValue H₀ sep,installed]

theorem innerDebit_meanOfEnergy (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    (T₀Energy).RowSeparation H₀ ∧ (T₀Energy).install H₀=H₀ ∧
      ∀ A x (u v : TangentSpace IM x),(T₀Energy).meanValue H₀ A x u v=(H₀).family A x u v := by
  have sep : (T₀Energy).RowSeparation H₀ := elected_integer_row_separation hn z hz T₀Energy H₀
    upperSiteLabel d (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  have outer : (T₀Energy).install outer₀=outer₀ :=
    SliceCoordinates.electedSlowDebit_closedOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B energySpray
      ratios rp rt strength (fun _ => 1) energy₀ q pulse
  have installed : (T₀Energy).install H₀=H₀ :=
    congrArg (fun H : SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M => {H with ordinaryWeight := left₀}) outer
  refine ⟨sep,installed,?_⟩
  intro A x u v
  rw [←(T₀Energy).family_apply_eq_meanValue H₀ sep,installed]

end HistoryCoordinates

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => HistoryCoordinates.innerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (historyRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (historyRawDecode (n := n) q) pulse

/-- Uniform response prices at the inner debit, before fixing a
rotation. The response includes all height, immersion and splitting
requirements of the actual horizontal placement. -/
abbrev HistoryCoordinates.GraphDebitPrices : Prop :=
  ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ),0<cost →
    let H := Hdebit ε ratios p t cost
    H.Smooth (n := n) ∧ ∃ K A₀ price : ℝ,0<K ∧ 0<A₀ ∧ 0<price ∧
      (∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
        ∀ x v,|H.family A x v v|≤K*A^2*g.inner x v v) ∧
      ∀ A∈Ioo 0 A₀,∀ η : ℝ,0<η →
        metricJetResponse g₀ g h₇ height s dist cb db lim f (H.family (n := n)) A η price

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "ThEnergy" t:arg => TreadEnergy B energySpray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable {energySpray}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((HistoryCoordinates.innerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev balancedHistoryRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => balancedHistoryRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

namespace HistoryCoordinates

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
      (∀ x,SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ (τ x)=speed x ∧
        (speed x).val∈Ioo lowerₚ upperₚ ∧
        (H₁).pulseEnergy x=PulseCompanion.energy (2*Real.pi) (fun t => pulseK innerData columns prior (x,t))) ∧
      (∀ x (v : TangentSpace IM x),v≠0 →
        let e := (g.inner x v v-inducedMetric (I := IM) initial x v v-T.meanValue H₁ A x v v)/μ^2
        0<e ∧ e<η*g₀.inner x v v/μ^2) ∧
      ∀ (e : OpenPartialHomeomorph M Model) (z v w : Model),
        let x := e.symm z
        let L := inverseChartDifferential e z
        initialSlowDefectCoordinates g ((H₁).family A) physical e z v w =
          g.inner x (L v) (L w)-T.meanValue H₁ A x (L v) (L w)-inducedMetric (I := IM) initial x (L v) (L w)

/-- Obtain every reading from row separation and the placement, with no
extra hypothesis about an elected mean or an incoming speed. -/
theorem placed_inner_history_reads (hμ : 0<μ) (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    PlacedHistoryReadings (hh := hh) (B := B) (spray := spray) (q := q) (seed := seed) (μ := μ) place := by
  intro width slope pulseWidth pulseSlope st doors prior carry speed τ T
  have table := innerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength orderₚ B spray (historyRawDecode (n := n) q) τ hn hz
  refine ⟨table.1,table.2.1,?_,?_,?_⟩
  · intro x
    refine ⟨sprayPulse_physicalPulseCoordinate _ _,(incomingPulseMark_interior innerData columns initial
      prior valid carry pulseWidth x).1,?_⟩
    rw [innerDebit_pulse]
    exact ((pulseEnergy_from_initial innerData columns initial prior valid carry x (2*Real.pi)).trans
      (actualGraph_pulse_energy innerData f u physicalHeight s place.immersive place.door weak member₄ x (2*Real.pi))).symm
  · intro x v hv
    dsimp only
    rw [inventory_graph_tensor «D» h₇ u height s place.smooth hh x v v,table.2.2 A x v v]
    have h := place.error x v hv
    exact ⟨div_pos h.1 (sq_pos_of_pos hμ),(div_lt_div_iff_of_pos_right (sq_pos_of_pos hμ)).2 h.2⟩
  · intro e z v w
    dsimp only
    rw [inventory_graph_tensor «D» h₇ u height s place.smooth hh]
    rw [table.2.2 A (e.symm z) (inverseChartDifferential e z v) (inverseChartDifferential e z w)] <;> rfl

def PlacedHistoryReadingsOfEnergy : Prop :=
  ∀ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (slope : Fin «D».beforePulse → ℝ)
    (pulseWidth : Installation.FiniteInstallationFamily.Scale) (pulseSlope : ℝ),
    let st := realize (n := n) innerData columns initial width slope pulseWidth pulseSlope
    ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (st j).F (st (j+1)).F,
    let prior := st «D».beforePulse
    let carry := realize_carries innerData columns initial width slope pulseWidth pulseSlope valid doors «D».beforePulse
    let speed := incomingPulseMark innerData columns initial prior valid carry pulseWidth
    let τ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x)
    let T := ThEnergy τ
    T.RowSeparation H₁ ∧ T.install H₁=H₁ ∧
      (∀ x,SliceCoordinates.sprayPulse lowerₚ upperₚ orderₚ (τ x)=speed x ∧
        (speed x).val∈Ioo lowerₚ upperₚ ∧
        (H₁).pulseEnergy x=PulseCompanion.energy (2*Real.pi) (fun t => pulseK innerData columns prior (x,t))) ∧
      (∀ x (v : TangentSpace IM x),v≠0 →
        let e := (g.inner x v v-inducedMetric (I := IM) initial x v v-T.meanValue H₁ A x v v)/μ^2
        0<e ∧ e<η*g₀.inner x v v/μ^2) ∧
      ∀ (e : OpenPartialHomeomorph M Model) (z v w : Model),
        let x := e.symm z
        let L := inverseChartDifferential e z
        initialSlowDefectCoordinates g ((H₁).family A) physical e z v w =
          g.inner x (L v) (L w)-T.meanValue H₁ A x (L v) (L w)-inducedMetric (I := IM) initial x (L v) (L w)

/-- Obtain every reading from row separation and the placement, with no
extra hypothesis about an elected mean or an incoming speed. -/
theorem placed_inner_history_readsOfEnergy (hμ : 0<μ) (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    PlacedHistoryReadingsOfEnergy (hh := hh) (B := B) (energySpray := energySpray) (q := q) (seed := seed) (μ := μ) place := by
  intro width slope pulseWidth pulseSlope st doors prior carry speed τ T
  have tableEnergy := innerDebit_meanOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength orderₚ B energySpray (historyRawDecode (n := n) q) τ hn hz
  refine ⟨tableEnergy.1,tableEnergy.2.1,?_,?_,?_⟩
  · intro x
    refine ⟨sprayPulse_physicalPulseCoordinate _ _,(incomingPulseMark_interior innerData columns initial
      prior valid carry pulseWidth x).1,?_⟩
    rw [innerDebit_pulse]
    exact ((pulseEnergy_from_initial innerData columns initial prior valid carry x (2*Real.pi)).trans
      (actualGraph_pulse_energy innerData f u physicalHeight s place.immersive place.door weak member₄ x (2*Real.pi))).symm
  · intro x v hv
    dsimp only
    rw [inventory_graph_tensor «D» h₇ u height s place.smooth hh x v v,tableEnergy.2.2 A x v v]
    have h := place.error x v hv
    exact ⟨div_pos h.1 (sq_pos_of_pos hμ),(div_lt_div_iff_of_pos_right (sq_pos_of_pos hμ)).2 h.2⟩
  · intro e z v w
    dsimp only
    rw [inventory_graph_tensor «D» h₇ u height s place.smooth hh]
    rw [tableEnergy.2.2 A (e.symm z) (inverseChartDifferential e z v) (inverseChartDifferential e z w)] <;> rfl

end HistoryCoordinates

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "rows" => historyDebit (n := n) innerData columns initial width α pulseWidth αp
local notation "slope" => historySlope α αp
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "tableEnergy" => ThEnergy time
local notation "zeroValue" x:arg v:arg w:arg => (formalTrigMean (TerminalFourierData.residualGram table H₁ A x v w) +
  ∑ i ∈ SlowDebit.FourPartData.axes H₁,formalTrigMean (TerminalFourierData.masterGram table H₁ A i x v w))
local notation "zeroValueEnergy" x:arg v:arg w:arg => (formalTrigMean (TerminalFourierData.residualGram tableEnergy H₁ A x v w) +
  ∑ i ∈ SlowDebit.FourPartData.axes H₁,formalTrigMean (TerminalFourierData.masterGram tableEnergy H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ State.F (st j))
local notation "errs" => ActualMetricHistory.stageError moves rows slope

private theorem ordinary_paid (x : M) (v w : TangentSpace IM x) (i : Fin «D».beforePulse) :
    rows i.val x v w=A^2*(ratios i ^ 2 * ((H₁).ordinaryWeight i x)^2 *
      (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w)) := by
  rw [(history_ordinary (n := n) innerData columns initial width α pulseWidth αp i).2.2]
  change ((A*ratios i)^2 * ((H₁).ordinaryWeight i x)^2) *
    (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w) = _
  ring

include hh doors in
private theorem pulse_paid (x : M) (v w : TangentSpace IM x) :
    rows bCount x v w=A^2 * (rp^2 * ((H₁).pulseAmplitude x)^2 * (H₁).pulseEnergy x *
      (mvfderiv IM (H₁).pulsePhase x v * mvfderiv IM (H₁).pulsePhase x w)) := by
  rw [(history_pulse (n := n) innerData columns initial width α pulseWidth αp).2.2]
  have he : PulseCompanion.energy (2*Real.pi)
      (fun t => pulseK innerData columns prior (x,t)) = (H₁).pulseEnergy x := by
    rw [HistoryCoordinates.innerDebit_pulse]
    exact (pulseEnergy_from_initial innerData columns initial prior valid carry x (2*Real.pi)).trans
      (actualGraph_pulse_energy innerData f u physicalHeight s place.immersive place.door weak member₄ x (2*Real.pi))
  change ((A*rp)^2 * (((H₁).pulseAmplitude x)^2 *
    PulseCompanion.energy (2*Real.pi) (fun t => pulseK innerData columns prior (x,t)))) *
    (mvfderiv IM (H₁).pulsePhase x v * mvfderiv IM (H₁).pulsePhase x w) = _
  rw [he]
  ring

/-- At any scalar rotation, with exactly the installed speed and slopes,
subtracting the complete true history from H5 leaves the residual zero
character and the master zero character on every axis. -/
theorem original_elected_terminal_means (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (x : M) (v w : TangentSpace IM x) :
    (H₁).family A x v w-(∑ j∈Finset.range (bCount+1),rows j x v w)=zeroValue x v w := by
  let coeff (i : Fin bCount) := ratios i ^ 2 * ((H₁).ordinaryWeight i x)^2 *
    (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w)
  have prefixValue : (∑ j∈Finset.range bCount,rows j x v w)=A^2*∑ i,coeff i := by
    rw [←Fin.sum_univ_eq_sum_range (fun j => rows j x v w) bCount,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ordinary_paid (place := place) width pulseWidth x v w i)
  have endValue := pulse_paid (hh := hh) (place := place) width pulseWidth doors x v w
  have mean := (HistoryCoordinates.innerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength orderₚ B spray (historyRawDecode (n := n) q) time hn hz).2.2 A x v w
  rw [←mean,Finset.sum_range_succ,prefixValue,endValue]
  have full : (H₁).ordinary=Finset.univ := rfl
  simp only [TerminalFourierData.meanValue,full,coeff]
  change A^2*((∑ i : Fin bCount,ratios i ^ 2 * ((H₁).ordinaryWeight i x)^2 *
    (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w)) +
    rp^2 * ((H₁).pulseAmplitude x)^2 * (H₁).pulseEnergy x *
    (mvfderiv IM (H₁).pulsePhase x v * mvfderiv IM (H₁).pulsePhase x w)) + _ + _ - _ = _
  ring

theorem original_elected_terminal_meansOfEnergy (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (x : M) (v w : TangentSpace IM x) :
    (H₁).family A x v w-(∑ j∈Finset.range (bCount+1),rows j x v w)=zeroValueEnergy x v w := by
  let coeff (i : Fin bCount) := ratios i ^ 2 * ((H₁).ordinaryWeight i x)^2 *
    (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w)
  have prefixValue : (∑ j∈Finset.range bCount,rows j x v w)=A^2*∑ i,coeff i := by
    rw [←Fin.sum_univ_eq_sum_range (fun j => rows j x v w) bCount,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ordinary_paid (place := place) width pulseWidth x v w i)
  have endValue := pulse_paid (hh := hh) (place := place) width pulseWidth doors x v w
  have mean := (HistoryCoordinates.innerDebit_meanOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength orderₚ B energySpray (historyRawDecode (n := n) q) time hn hz).2.2 A x v w
  rw [←mean,Finset.sum_range_succ,prefixValue,endValue]
  have full : (H₁).ordinary=Finset.univ := rfl
  simp only [TerminalFourierData.meanValue,full,coeff]
  change A^2*((∑ i : Fin bCount,ratios i ^ 2 * ((H₁).ordinaryWeight i x)^2 *
    (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w)) +
    rp^2 * ((H₁).pulseAmplitude x)^2 * (H₁).pulseEnergy x *
    (mvfderiv IM (H₁).pulsePhase x v * mvfderiv IM (H₁).pulsePhase x w)) + _ + _ - _ = _
  ring

private theorem moves_zero : moves 0=physical := by
  funext x
  change inventoryGraphCoordinates «D» h₇ ((st 0).F x)=_
  rw [realize_zero]
  exact inventoryGraphCoordinates_graph «D» h₇ u height s x

/-- This exact identity is on the original manifold, for each pair of
tangent vectors. The terminal sum uses the two zero characters of this
same rotation, and each earlier Gram error uses its own positive slope. -/
theorem original_elected_prefix_balance (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    (originalResidual g (moves (bCount+1)) x v w-zeroValue x v w)/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        ∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w := by
  have hs (i : ℕ) (hi : i<bCount+1) : 0<slope i := by
    by_cases h : i<bCount
    · simpa only [historySlope,dif_pos h] using mul_pos hA (hord ⟨i,h⟩)
    · have e : i=bCount := by omega
      subst i
      simpa [historySlope] using mul_pos hA hp
  have balance := ActualMetricHistory.normalized_original_residual g moves rows slope (bCount+1) αt
    (mul_pos hA ht) hs x v w
  have remaining := original_elected_terminal_means (hh := hh) (place := place)
    (seed := seed) (spray := spray) (q := q) width pulseWidth doors hn hz x v w
  have initialValue : originalResidual g (moves 0) x v w=g₀.inner x v w-inducedMetric (I := IM) u x v w := by
    rw [moves_zero (place := place) width pulseWidth]
    exact place.tensor x v w
  rw [initialValue] at balance
  calc
    _ = originalResidual g (moves (bCount+1)) x v w/αt^2-(zeroValue x v w)/αt^2 := sub_div _ _ _
    _ = _ := by rw [balance,←remaining]; ring

/-- The scaled error identity depends only on the Gram increment from the last map. -/
theorem original_terminal_balance_for_map (terminalMap : M → CriticalEmbedding.E (criticalDim n))
    (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    let err := (inducedMetric (I := IM) terminalMap x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-
      zeroValue x v w)/αt^2
    originalResidual g terminalMap x v w/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        (∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w)-err := by
  intro err
  have h := original_elected_prefix_balance (hh := hh) (place := place) (seed := seed)
    (spray := spray) (q := q) width pulseWidth doors hn hz hA hord hp ht x v w
  rw [←h]
  change (g.inner x v w-inducedMetric (I := IM) terminalMap x v w)/αt^2 =
    ((g.inner x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w)-_) / αt^2 -
      (inducedMetric (I := IM) terminalMap x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-_) / αt^2
  ring

theorem original_elected_prefix_balanceOfEnergy (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    (originalResidual g (moves (bCount+1)) x v w-zeroValueEnergy x v w)/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        ∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w := by
  have hs (i : ℕ) (hi : i<bCount+1) : 0<slope i := by
    by_cases h : i<bCount
    · simpa only [historySlope,dif_pos h] using mul_pos hA (hord ⟨i,h⟩)
    · have e : i=bCount := by omega
      subst i
      simpa [historySlope] using mul_pos hA hp
  have balance := ActualMetricHistory.normalized_original_residual g moves rows slope (bCount+1) αt
    (mul_pos hA ht) hs x v w
  have remaining := original_elected_terminal_meansOfEnergy (hh := hh) (place := place)
    (seed := seed) (energySpray := energySpray) (q := q) width pulseWidth doors hn hz x v w
  have initialValue : originalResidual g (moves 0) x v w=g₀.inner x v w-inducedMetric (I := IM) u x v w := by
    rw [moves_zero (place := place) width pulseWidth]
    exact place.tensor x v w
  rw [initialValue] at balance
  calc
    _ = originalResidual g (moves (bCount+1)) x v w/αt^2-(zeroValueEnergy x v w)/αt^2 := sub_div _ _ _
    _ = _ := by rw [balance,←remaining]; ring

/-- The scaled error identity depends only on the Gram increment from the last map. -/
theorem original_terminal_balance_for_mapOfEnergy (terminalMap : M → CriticalEmbedding.E (criticalDim n))
    (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    let err := (inducedMetric (I := IM) terminalMap x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-
      zeroValueEnergy x v w)/αt^2
    originalResidual g terminalMap x v w/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        (∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w)-err := by
  intro err
  have h := original_elected_prefix_balanceOfEnergy (hh := hh) (place := place) (seed := seed)
    (energySpray := energySpray) (q := q) width pulseWidth doors hn hz hA hord hp ht x v w
  rw [←h]
  change (g.inner x v w-inducedMetric (I := IM) terminalMap x v w)/αt^2 =
    ((g.inner x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w)-_) / αt^2 -
      (inducedMetric (I := IM) terminalMap x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-_) / αt^2
  ring

local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.TerminalMetricBudget.Scale)

def originalPaidCopyWeight (g : Group) (c : Fin 2) (x : M) : ℝ :=
  ((ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies).choose g c) x

/-- The two factors used in the invoice are the fixed protected partition
of the original selected core. Their product with each active scalar
sums to that scalar on the whole manifold. -/
theorem originalPaidCopyWeight_reads (g : Group) (k : M → ℝ) (hk : ContMDiff IM 𝓘(ℝ,ℝ) ∞ k)
    (hs : support k⊆typeSites (fun j => tsupport (ds j)) upperSiteLabel (fundedReceiver «D».name) g.1) :
    (∀ c,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => originalPaidCopyWeight core copies g c x • k x) ∧
      tsupport (fun x => originalPaidCopyWeight core copies g c x • k x)⊆
        goodCopy (fun j => tsupport (ds j)) upperSiteLabel «D».name g c) ∧
    ∀ x,∑ c,originalPaidCopyWeight core copies g c x • k x=k x := by
  let h := ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies
  have piece := (h.choose_spec g).2 k hk hs
  exact ⟨piece.1,piece.2.1⟩

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => (fun i : Fin (bCount+1) => Fin.lastCases (fun x => Subtype.val (speed x))
  (fun j : Fin bCount => physicalDonorWeight χ upperSiteLabel strength (Fin.castSucc j)) i)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength
local notation "invoiceEnergy" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  tableEnergy lastLift paidPhase paidStrength
local notation "lastFunded" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice (moves (bCount+1)) terminalWidth αt strength
local notation "lastFundedEnergy" => terminalInstalledMap tableEnergy H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoiceEnergy (moves (bCount+1)) terminalWidth αt strength

/-- The physical terminal update contains the actual carried main
columns, the installed funded copies and the tangent primitive on the
same preterminal map. Its error uses the terminal slope square. -/
theorem original_funded_terminal_balance (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    let err := (inducedMetric (I := IM) lastFunded x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-
      zeroValue x v w)/αt^2
    originalResidual g lastFunded x v w/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        (∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w)-err := by
  exact original_terminal_balance_for_map (hh := hh) (place := place) (seed := seed)
    (spray := spray) (q := q) width pulseWidth doors lastFunded hn hz hA hord hp ht x v w

theorem original_funded_terminal_balanceOfEnergy (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    let err := (inducedMetric (I := IM) lastFundedEnergy x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-
      zeroValueEnergy x v w)/αt^2
    originalResidual g lastFundedEnergy x v w/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        (∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w)-err := by
  exact original_terminal_balance_for_mapOfEnergy (hh := hh) (place := place) (seed := seed)
    (energySpray := energySpray) (q := q) width pulseWidth doors lastFundedEnergy hn hz hA hord hp ht x v w

#print axioms original_elected_terminal_means
#print axioms original_elected_prefix_balance
#print axioms original_funded_terminal_balance
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
