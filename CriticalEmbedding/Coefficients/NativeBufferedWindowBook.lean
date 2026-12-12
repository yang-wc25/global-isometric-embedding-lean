import CriticalEmbedding.Coefficients.NativeElectedWholeWindow
import CriticalEmbedding.Coefficients.NativeCarriedHarmonicElection
import CriticalEmbedding.Coefficients.NativeHarmonicIndexTransport
import CriticalEmbedding.Coefficients.NativeFundedCovectorPrices
import CriticalEmbedding.Coefficients.NativeElectedInitialCharge
import CriticalEmbedding.Coefficients.NativeFundedPrefixElection

/-! A single terminal price book on the whole buffered atlas. The
pointwise copy bound precedes the held strength. Derivative prices
then precede the three frequency ratios. After the horizontal graph is
known, its allowed initial width can be made arbitrarily small. -/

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

open Stress NativeStress
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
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
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

section
open Convergence.Smoothing
open Installation.PolarGap Installation.FiniteInstallationFamily Installation.NativeAccelerationJets
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
local notation "Target" => CriticalEmbedding.E (criticalDim n)

-- The width recursion needs only the nesting inequalities.
private theorem bufferedPreviousWidth {m : ℕ}
    (base₀ : Installation.FiniteInstallationFamily.Scale)
    (r₀ : Fin m → Installation.FiniteInstallationFamily.Scale)
    (nest : ∀ i, (r₀ i : ℝ) ≤ previousWidth base₀ r₀ i.val)
    (j : ℕ) (hj : j ≤ m) : (previousWidth base₀ r₀ j : ℝ) ≤ base₀ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let i : Fin m := ⟨j,hj⟩
    rw [show j+1=i.val+1 from rfl,previousWidth_succ]
    exact (nest i).trans (ih (Nat.le_of_lt i.isLt))

-- Transport a slot bill without rewriting under the concrete chart reader.
private theorem bufferedReadAtMark {X Z : Type*} {a b : X}
    (slotAt : X → Z) (same : a = b) {P Q : Z → Prop}
    (slotEquiv : ∀ z, P z ↔ Q z) (bound : P (slotAt a)) : Q (slotAt b) :=
  (slotEquiv (slotAt b)).mp ((congrArg (fun x => P (slotAt x)) same).mp bound)

private theorem bufferedCutBounds {b₀ pulse₀ term₀ slotMax feeMax covMax : ℝ}
    (small : b₀ ≤ min slotMax (min feeMax covMax)) (slotOne : slotMax ≤ 1)
    (pulseBase : pulse₀ ≤ b₀) (termPulse : term₀ ≤ pulse₀) :
    (b₀ ≤ slotMax ∧ b₀ ≤ feeMax ∧ b₀ ≤ covMax) ∧ pulse₀ ≤ 1 ∧ term₀ ≤ 1 := by
  have hs : b₀ ≤ slotMax := small.trans (min_le_left _ _)
  have hv : b₀ ≤ min feeMax covMax := small.trans (min_le_right _ _)
  have hp : pulse₀ ≤ 1 := pulseBase.trans (hs.trans slotOne)
  exact ⟨⟨hs,hv.trans (min_le_left _ _),hv.trans (min_le_right _ _)⟩,hp,termPulse.trans hp⟩

private theorem bufferedPrefixTransfer {m k : ℕ} (U : PrefixChartCollars atlas m)
    (recipe₀ : Recipe M m k) (bank₀ bank₁ : InitialColumns M (criticalDim n) m k)
    (init₀ init₁ : M → Target) (hb : bank₀ = bank₁) (hg : init₀ = init₁)
    {J : ℕ} {t : Fin (m+1) → ℝ} {τ target A : ℝ}
    {base : Installation.FiniteInstallationFamily.Scale}
    {width : Fin m → Installation.FiniteInstallationFamily.Scale}
    {p e : Installation.FiniteInstallationFamily.Scale} {upper lower stages price err : ℝ}
    (hp : NativePrefixPayment U recipe₀ bank₁ init₁ J t τ target A base width p e)
    (hf : FixedPrefixChartPrices U recipe₀ bank₁ init₁ J t τ target A base width p upper lower stages price err) :
    NativePrefixPayment U recipe₀ bank₀ init₀ J t τ target A base width p e ∧
    FixedPrefixChartPrices U recipe₀ bank₀ init₀ J t τ target A base width p upper lower stages price err := by
  cases hb
  cases hg
  exact ⟨hp,hf⟩

end

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily
open Endpoint Endpoint.InvoicePrimitives Incidence.ActualCopies DirectedMasterFunding
open SliceCoordinates CriticalEmbedding.NewBatch09

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin («D».beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "zeroTime" => (fun _ : M => (⟨0,by simp⟩ : Pulse))

variable (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Table" t:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "TableEnergy" t:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B energySpray q t
local notation "Debit" o:arg p:arg t:arg s:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "anchor" => Table zeroTime
local notation "reference" => Debit (fun _ => 1) 1 1 1


local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Split" => (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
local notation "Point" => Icc (materialPulseLower 4) (materialPulseUpper 4)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels reference) (criticalDim n)

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype


variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}
variable {energySpray}

local notation "N" => criticalDim n
local notation "Rows" => physicalTerminalLabels reference
local notation "Win" => Window (Register n) Rows (Fin «D».beforePulse) (Fin 2) n N N


open CriticalEmbedding.Reference Installation.PolarGap Installation.FirstJetClass
open Installation.TerminalMetricBudget.InstalledPacket Installation.FiniteStageMetricBudget
open GlobalEmbedding.NormalPolar

local notation "siteTarget" => (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name siteTarget (paidSiteColor (n := n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

private abbrev bufferedPaymentRecipe (c : ℝ) : Recipe M «D».beforePulse 4 := ({ (originalPulseRecipe «D» raw z m ρ θ ds ε c weight) with
  amplitude := fun i => physicalDonorWeight σ siteTarget c i.castSucc } : Recipe M «D».beforePulse 4)

local notation "windowRecipe" c:arg => (bufferedPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m)
  (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (weight:=weight) (σ:=σ) c)
local notation "memWeak" => (fun (j : Fin 4) (x : M) _ => fields.2.2.2.1 j x)
local notation "bounded" => (fun i x => (fields.2.1 i x).2)
local notation "unitWeak" => fields.2.2.2.2.1

local notation "room" => inventory_target_size «D»
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
local notation "collar" => PrefixChartCollars atlas «D».beforePulse
local notation "K₀" i:arg => tsupport (atlas.cutoff i)

private theorem indexed_jet_budget {a b : ℕ} (h : a=b) {J : ℕ} {p : Installation.FiniteInstallationFamily.Scale} {U K : Set Model}
    {fieldMap : Model → CriticalEmbedding.E a} {A : ℝ} (bound : JetBudget J p U K fieldMap A) :
    JetBudget J p U K (fun y => blockIndexIsometry h (fieldMap y)) A := by
  subst b
  exact bound

private theorem actual_pulse_below_base {m k : ℕ} (U : PrefixChartCollars atlas m)
    (recipe₀ : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k) (fieldMap : M → Target)
    (J : ℕ) (t : Fin (m+1) → ℝ) (τ target A : ℝ) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin m → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale)
    (h : NativePrefixPayment U recipe₀ bank fieldMap J t τ target A base width p e) : (p:ℝ)≤base := by
  exact h.pulse_nesting.trans (bufferedPreviousWidth base width h.ordinary_nesting m le_rfl)

-- Choose a chart history and fee together, before the graph and its widths.
private theorem bufferedChartElim {I H F : Type*}
    {P : I → H → F → Prop} {Q : (I → H) → (I → F) → Prop}
    (book : ∀ i, ∃ h f, P i h f)
    (step : ∀ h f, (∀ i, P i (h i) (f i)) → Q h f) :
    ∃ h f, Q h f := by
  let h := fun i => (book i).choose
  let f := fun i => (book i).choose_spec.choose
  exact ⟨h, f, step h f (fun i => (book i).choose_spec.choose_spec)⟩

/-- For the actual closed copy program the whole atlas has a common
early charge. All four kinds of estimates used to prove window
validity are produced on the same responding graph and pulse. -/
theorem elected_buffered_component_book (h₇ : 7≤n) (U : collar) (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hr : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (inner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i)⊆Icc 0 1)
    (layer : ∀ i,tsupport (d i)⊆interior {x | σ i x=1} ∧ tsupport (σ i)⊆interior {x | ds i x=1})
    (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight core copies) ε Φ)
    (smoothΦ : ∀ i : Ax,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => Φ x i)) :
    ∃ initial> (0:ℝ),∀ held≥(1:ℝ),∀ (upper lower stages price : ℝ),0<lower → 0≤stages → 0≤price →
    ∃ fund> (0:ℝ),∃ hist : «ι» → HistoryPrices, ∃ fees : «ι» → FundedShapeCaps,
    ∀ (u : M → Amb) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hv : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u),
      let recipe₀ := windowRecipe held
      let v₀ := inventoryHeight «D» height
      let cols₀ := actualGraphColumns recipe₀ f u v₀ s hi door weak memWeak
      let F₀ := referenceGraph u v₀ s
      let physical₀ := (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
      let paid₀ := criticalHistoryColumns «D» h₇ cols₀
      ContMDiff IM 𝓘(ℝ,Target) ∞ physical₀ → ∃ limit>(0:ℝ),∀ (base : Installation.FiniteInstallationFamily.Scale),(base:ℝ)≤limit →
      ∀ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) (t : Fin («D».beforePulse+1) → ℝ)
        (τ target A err : ℝ), NativePrefixPayment U recipe₀ paid₀ physical₀ J t τ target A base width p e →
        FixedPrefixChartPrices U recipe₀ paid₀ physical₀ J t τ target A base width p upper lower stages price err →
        let slope := A/(base:ℝ)
        let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
        let up₀ := slope*(p:ℝ)
        let run₀ := realize (n:=n) recipe₀ cols₀ F₀ width α₀ p up₀
        ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n:=n) (run₀ j).F (run₀ (j+1)).F,
        ∀ cap : ℝ,(∀ l,PrefixChartReadings recipe₀ paid₀ physical₀ (atlas.chart l) (U.patch l) J width p α₀ up₀
          slope upper lower price cap) →
          (e:ℝ)/(p:ℝ)≤(1+fund)⁻¹ → slope*(e:ℝ)≤1 → 0<slope →
          ∀ (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (l : «ι») (center : Model),
            ElectedShapeChartInstallation («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
              (chart:=atlas.chart l) (K:=K₀ l) (U:=U.patch l) (J:=J) (fund:=fund) (e:=e) (cap:=cap)
              (held:=held) (h₇:=h₇) (hu:=hu) (hv:=hv) (hi:=hi) (door:=door)
              (width:=width) (p:=p) (s:=s) (slope:=slope) (σ:=σ)
              (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) (fees l) o pr tr initial (hist l) center := by
  classical
  let regularK (i : «ι») : IsCompact (K₀ i) := (U.pulse_compact i).of_isClosed_subset
    (isClosed_tsupport _) ((U.observes i).trans (U.patch_pulse i))
  have initialOffer := elected_initial_copy_charge («D»:=«D») (σ:=σ) (seed:=seed) (B:=B) (spray:=spray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) core copies hsf hds hd (fun i => (layer i).1)
  let initial := initialOffer.choose
  have heights := initialOffer.choose_spec.2
  refine ⟨initial,initialOffer.choose_spec.1,?_⟩
  intro held hheld upper lower stages price low nonnegP nonnegC
  let funded₀ := windowRecipe held
  have po (i : Fin «D».beforePulse) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((funded₀).phase i) := smoothΦ i.castSucc
  have pp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (funded₀).pulsePhase := smoothΦ (Fin.last «D».beforePulse)
  have occurrenceOffer := elected_occurrence_jet_prices («D»:=«D») (σ:=σ) (seed:=seed) (B:=B)
    (spray:=spray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) core copies (J+1) atlas.chart atlas.smoothChart
    (fun l => K₀ l) U.patch regularK U.patch_open U.observes U.patch_target (funded₀).pulsePhase pp
    hsf hds hd (fun i => (layer i).1)
  let fund := occurrenceOffer.choose
  have hfund := occurrenceOffer.choose_spec.1
  have occurrenceCut := occurrenceOffer.choose_spec.2
  let limF := occurrenceCut.choose
  have hlF := occurrenceCut.choose_spec.1
  have occurs := occurrenceCut.choose_spec.2.2
  have covectorOffer := elected_covector_jet_prices («D»:=«D») (σ:=σ) (seed:=seed) (B:=B)
    (spray:=spray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) core copies hr (fun i x => Φ x i) smoothΦ
    (J+1) atlas.chart atlas.smoothChart (fun l => K₀ l) U.patch regularK U.patch_open U.observes U.patch_target
    (funded₀).pulsePhase pp hsf hds hd (fun i => (layer i).1)
  let cov := covectorOffer.choose
  have covectorCut := covectorOffer.choose_spec.2
  let limV := covectorCut.choose
  have hlV := covectorCut.choose_spec.1
  have costs := covectorCut.choose_spec.2.2
  have harmonicOffer := elected_carried_harmonic_slots «D» raw z m ρ sf θ d ds ε δ C code seed
    ord₄ Radius B spray U funded₀ J h₇ q upper lower stages price refSmooth inj po pp fields.1 bounded
    low nonnegP nonnegC
  let slot := harmonicOffer.choose
  have moving := harmonicOffer.choose_spec.2
  -- Both chart prices must be fixed before choosing the responding graph.
  have book (l : «ι») := elected_chart_component_book («D»:=«D») (seed:=seed) (B:=B)
    (spray:=spray) (q:=q) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) h₇ (atlas.chart l) (atlas.smoothChart l) (U.patch l) (K₀ l)
    (regularK l) (U.patch_open l) (U.observes l) (U.patch_target l) J hr inj hsf hds hd outer inner layer
    core copies (@firsts) held hheld po pp upper lower price fund (slot l) low nonnegC hfund (cov l)
  refine ⟨fund,hfund,bufferedChartElim book ?_⟩
  intro hist fees useBook
  intro u height s hu hv hi door recipe₀ v₀ cols₀ F₀ physical₀ paid₀ smooth
  have same := critical_heightGraph_original «D» h₇ u height s
  have sm₀ : ContMDiff IM 𝓘(ℝ,Target) ∞ (initialHeightGraph room s u v₀) :=
    (congrArg (fun g₀ : M → Target => ContMDiff IM 𝓘(ℝ,Target) ∞ g₀) same).mpr smooth
  have harmonicCut := moving u v₀ s hu hi (inventoryHeight_smooth «D» hv) door weak memWeak unitWeak sm₀
  let limS := harmonicCut.choose
  have hlS := harmonicCut.choose_spec.1
  have slim := harmonicCut.choose_spec.2.1
  have slots := harmonicCut.choose_spec.2.2
  refine ⟨min limS (min limF limV),lt_min hlS (lt_min hlF hlV),?_⟩
  intro base hbase width p e t τ target A err pay fixed slope α₀ up₀ run₀ doors cap reads ratio amp slopePos o pr tr l center
  let prior₀ := run₀ «D».beforePulse
  let valid₀ := actualGraphColumns_valid recipe₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak memWeak bounded unitWeak
  let carry₀ := realize_carries recipe₀ cols₀ F₀ width α₀ p up₀ valid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark recipe₀ cols₀ F₀ prior₀ valid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let split₀ := fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (HistoryCoordinates.realizedTerminalSplit recipe₀ f u v₀ s hu (inventoryHeight_smooth «D» hv)
      hi door weak memWeak bounded unitWeak width α₀ p up₀ doors x)
  have pbase := actual_pulse_below_base U recipe₀ paid₀ physical₀ J t τ target A base width p e pay
  have cuts := bufferedCutBounds hbase slim pbase pay.terminal_below_pulse
  refine useBook l o pr tr initial u height s hu hv hi door width p e
    slope cap cuts.2.1 slopePos doors (reads l) ?_ ratio
    pay.terminal_below_pulse cuts.2.2 amp center
  have occ := occurs base p cuts.1.2.1 pbase
    recipe₀ rfl rfl cols₀ F₀ prior₀ valid₀ carry₀ o pr tr held split₀ l
  have covar := costs base p cuts.1.2.2 pbase
    recipe₀ rfl rfl cols₀ F₀ prior₀ valid₀ carry₀ o pr tr held split₀ l
  have val := heights o pr tr held time₀ speed₀ ((atlas.chart l).symm : Model → M) split₀
  refine ⟨occ,fun j y _ => val j y,?_,covar⟩
  let bank := actualHeightColumns room recipe₀ f u v₀ s hi door weak memWeak
  let init := initialHeightGraph room s u v₀
  have aligned := bufferedPrefixTransfer U recipe₀ bank paid₀ init physical₀ rfl same pay fixed
  obtain ⟨ds',harm⟩ := slots base cuts.1.1 width p e t τ target A err aligned.1 aligned.2
  let vld := actualHeightColumns_valid room recipe₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak memWeak bounded unitWeak
  let car := realize_carries recipe₀ bank init width α₀ p up₀ vld ds' «D».beforePulse
  have mark := heightGraph_incoming_eq room recipe₀ f u v₀ s hi door weak memWeak width α₀ p up₀ valid₀ carry₀ vld car
  intro i tag
  let pull₀ := ((atlas.chart l).symm : Model → M)
  let slotAt (pulse₀ : M → Point) (y : Model) : Nrm (pull₀ y) :=
    let T₀ := terminalFourierChartData
      (Table (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₀ x))) pull₀
    if tag.1 then T₀.sinAccel i y tag.2 else T₀.cosAccel i y tag.2
  have unc := bufferedReadAtMark slotAt mark
    (original_slot_budget_iff room recipe₀ f u v₀ s hi door weak memWeak (atlas.chart l) width α₀ p up₀
      (J+1) (U.patch l) (K₀ l) (slot l))
    (harm l (K₀ l) (U.observes l) i tag).1
  exact indexed_jet_budget room unc


/-- Recover the earlier metric budget by forgetting the seven component
bounds on each of the very same physical₀ windows. -/
theorem elected_buffered_window_book (h₇ : 7≤n) (U : collar) (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hr : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (inner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i)⊆Icc 0 1)
    (layer : ∀ i,tsupport (d i)⊆interior {x | σ i x=1} ∧ tsupport (σ i)⊆interior {x | ds i x=1})
    (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight core copies) ε Φ)
    (smoothΦ : ∀ i : Ax,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => Φ x i)) :
    ∃ initial> (0:ℝ),∀ held≥(1:ℝ),∀ (upper lower stages price : ℝ),0<lower → 0≤stages → 0≤price →
    ∃ fund> (0:ℝ),∃ hist : «ι» → HistoryPrices,
    ∀ (u : M → Amb) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hv : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u),
      let recipe₀ := windowRecipe held
      let v₀ := inventoryHeight «D» height
      let cols₀ := actualGraphColumns recipe₀ f u v₀ s hi door weak memWeak
      let F₀ := referenceGraph u v₀ s
      let physical₀ := (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
      let paid₀ := criticalHistoryColumns «D» h₇ cols₀
      ContMDiff IM 𝓘(ℝ,Target) ∞ physical₀ → ∃ limit>(0:ℝ),∀ (base : Installation.FiniteInstallationFamily.Scale),(base:ℝ)≤limit →
      ∀ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) (t : Fin («D».beforePulse+1) → ℝ)
        (τ target A err : ℝ), NativePrefixPayment U recipe₀ paid₀ physical₀ J t τ target A base width p e →
        FixedPrefixChartPrices U recipe₀ paid₀ physical₀ J t τ target A base width p upper lower stages price err →
        let slope := A/(base:ℝ)
        let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
        let up₀ := slope*(p:ℝ)
        let run₀ := realize (n:=n) recipe₀ cols₀ F₀ width α₀ p up₀
        ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n:=n) (run₀ j).F (run₀ (j+1)).F,
        ∀ cap : ℝ,(∀ l,PrefixChartReadings recipe₀ paid₀ physical₀ (atlas.chart l) (U.patch l) J width p α₀ up₀
          slope upper lower price cap) →
          (e:ℝ)/(p:ℝ)≤(1+fund)⁻¹ → slope*(e:ℝ)≤1 → 0<slope →
          ∀ (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (l : «ι») (center : Model),
            ElectedChartInstallation («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
              (chart:=atlas.chart l) (K:=K₀ l) (U:=U.patch l) (J:=J) (fund:=fund) (e:=e) (cap:=cap)
              (held:=held) (h₇:=h₇) (hu:=hu) (hv:=hv) (hi:=hi) (door:=door)
              (width:=width) (p:=p) (s:=s) (slope:=slope) (σ:=σ)
              (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) o pr tr initial (hist l) center := by
  have offer := elected_buffered_component_book («D»:=«D») (seed:=seed) (B:=B)
    (spray:=spray) (q:=q) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) h₇ U J refSmooth inj hr hsf hds hd outer inner layer
    core copies (@firsts) smoothΦ
  refine ⟨offer.choose,offer.choose_spec.1,?_⟩
  intro held hheld upper lower stages price pos nonneg hprice
  have priced := offer.choose_spec.2 held hheld upper lower stages price pos nonneg hprice
  have histories := priced.choose_spec.2
  refine ⟨priced.choose,priced.choose_spec.1,histories.choose,?_⟩
  intro u height s hu hv hi door recipe₀ v₀ cols₀ F₀ physical₀ paid₀ smooth
  have onGraph := histories.choose_spec.choose_spec u height s hu hv hi door smooth
  refine ⟨onGraph.choose,onGraph.choose_spec.1,?_⟩
  intro base hb width p e t τ target A err pay prices slope α₀ up₀ run₀ doors cap reads ratio amp hL o pr tr l center
  have installed := onGraph.choose_spec.2 base hb width p e t τ target A err pay prices doors cap reads
    ratio amp hL o pr tr l center
  have supplied := Exists.choose_spec installed
  exact ⟨Exists.choose installed,supplied.1,supplied.2.1⟩

theorem elected_buffered_component_bookOfEnergy (h₇ : 7≤n) (U : collar) (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hr : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (inner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i)⊆Icc 0 1)
    (layer : ∀ i,tsupport (d i)⊆interior {x | σ i x=1} ∧ tsupport (σ i)⊆interior {x | ds i x=1})
    (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight core copies) ε Φ)
    (smoothΦ : ∀ i : Ax,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => Φ x i)) :
    ∃ initial> (0:ℝ),∀ held≥(1:ℝ),∀ (upper lower stages price : ℝ),0<lower → 0≤stages → 0≤price →
    ∃ fund> (0:ℝ),∃ hist : «ι» → HistoryPrices, ∃ fees : «ι» → FundedShapeCaps,
    ∀ (u : M → Amb) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hv : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u),
      let recipe₀ := windowRecipe held
      let v₀ := inventoryHeight «D» height
      let cols₀ := actualGraphColumns recipe₀ f u v₀ s hi door weak memWeak
      let F₀ := referenceGraph u v₀ s
      let physical₀ := (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
      let paid₀ := criticalHistoryColumns «D» h₇ cols₀
      ContMDiff IM 𝓘(ℝ,Target) ∞ physical₀ → ∃ limit>(0:ℝ),∀ (base : Installation.FiniteInstallationFamily.Scale),(base:ℝ)≤limit →
      ∀ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) (t : Fin («D».beforePulse+1) → ℝ)
        (τ target A err : ℝ), NativePrefixPayment U recipe₀ paid₀ physical₀ J t τ target A base width p e →
        FixedPrefixChartPrices U recipe₀ paid₀ physical₀ J t τ target A base width p upper lower stages price err →
        let slope := A/(base:ℝ)
        let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
        let up₀ := slope*(p:ℝ)
        let run₀ := realize (n:=n) recipe₀ cols₀ F₀ width α₀ p up₀
        ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n:=n) (run₀ j).F (run₀ (j+1)).F,
        ∀ cap : ℝ,(∀ l,PrefixChartReadings recipe₀ paid₀ physical₀ (atlas.chart l) (U.patch l) J width p α₀ up₀
          slope upper lower price cap) →
          (e:ℝ)/(p:ℝ)≤(1+fund)⁻¹ → slope*(e:ℝ)≤1 → 0<slope →
          ∀ (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (l : «ι») (center : Model),
            ElectedShapeChartInstallationOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q) (core:=core) (copies:=copies)
              (chart:=atlas.chart l) (K:=K₀ l) (U:=U.patch l) (J:=J) (fund:=fund) (e:=e) (cap:=cap)
              (held:=held) (h₇:=h₇) (hu:=hu) (hv:=hv) (hi:=hi) (door:=door)
              (width:=width) (p:=p) (s:=s) (slope:=slope) (σ:=σ)
              (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) (fees l) o pr tr initial (hist l) center := by
  classical
  let regularK (i : «ι») : IsCompact (K₀ i) := (U.pulse_compact i).of_isClosed_subset
    (isClosed_tsupport _) ((U.observes i).trans (U.patch_pulse i))
  have initialOffer := elected_initial_copy_chargeOfEnergy («D»:=«D») (σ:=σ) (seed:=seed) (B:=B) (energySpray:=energySpray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) core copies hsf hds hd (fun i => (layer i).1)
  let initial := initialOffer.choose
  have heights := initialOffer.choose_spec.2
  refine ⟨initial,initialOffer.choose_spec.1,?_⟩
  intro held hheld upper lower stages price low nonnegP nonnegC
  let funded₀ := windowRecipe held
  have po (i : Fin «D».beforePulse) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((funded₀).phase i) := smoothΦ i.castSucc
  have pp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (funded₀).pulsePhase := smoothΦ (Fin.last «D».beforePulse)
  have occurrenceOffer := elected_occurrence_jet_pricesOfEnergy («D»:=«D») (σ:=σ) (seed:=seed) (B:=B)
    (energySpray:=energySpray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) core copies (J+1) atlas.chart atlas.smoothChart
    (fun l => K₀ l) U.patch regularK U.patch_open U.observes U.patch_target (funded₀).pulsePhase pp
    hsf hds hd (fun i => (layer i).1)
  let fund := occurrenceOffer.choose
  have hfund := occurrenceOffer.choose_spec.1
  have occurrenceCut := occurrenceOffer.choose_spec.2
  let limF := occurrenceCut.choose
  have hlF := occurrenceCut.choose_spec.1
  have occurs := occurrenceCut.choose_spec.2.2
  have covectorOffer := elected_covector_jet_pricesOfEnergy («D»:=«D») (σ:=σ) (seed:=seed) (B:=B)
    (energySpray:=energySpray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) core copies hr (fun i x => Φ x i) smoothΦ
    (J+1) atlas.chart atlas.smoothChart (fun l => K₀ l) U.patch regularK U.patch_open U.observes U.patch_target
    (funded₀).pulsePhase pp hsf hds hd (fun i => (layer i).1)
  let cov := covectorOffer.choose
  have covectorCut := covectorOffer.choose_spec.2
  let limV := covectorCut.choose
  have hlV := covectorCut.choose_spec.1
  have costs := covectorCut.choose_spec.2.2
  have harmonicOffer := elected_carried_harmonic_slotsOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed
    ord₄ Radius B energySpray U funded₀ J h₇ q upper lower stages price refSmooth inj po pp fields.1 bounded
    low nonnegP nonnegC
  let slot := harmonicOffer.choose
  have moving := harmonicOffer.choose_spec.2
  -- Both chart prices must be fixed before choosing the responding graph.
  have book (l : «ι») := elected_chart_component_bookOfEnergy («D»:=«D») (seed:=seed) (B:=B)
    (energySpray:=energySpray) (q:=q) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) h₇ (atlas.chart l) (atlas.smoothChart l) (U.patch l) (K₀ l)
    (regularK l) (U.patch_open l) (U.observes l) (U.patch_target l) J hr inj hsf hds hd outer inner layer
    core copies (@firsts) held hheld po pp upper lower price fund (slot l) low nonnegC hfund (cov l)
  refine ⟨fund,hfund,bufferedChartElim book ?_⟩
  intro hist fees useBook
  intro u height s hu hv hi door recipe₀ v₀ cols₀ F₀ physical₀ paid₀ smooth
  have same := critical_heightGraph_original «D» h₇ u height s
  have sm₀ : ContMDiff IM 𝓘(ℝ,Target) ∞ (initialHeightGraph room s u v₀) :=
    (congrArg (fun g₀ : M → Target => ContMDiff IM 𝓘(ℝ,Target) ∞ g₀) same).mpr smooth
  have harmonicCut := moving u v₀ s hu hi (inventoryHeight_smooth «D» hv) door weak memWeak unitWeak sm₀
  let limS := harmonicCut.choose
  have hlS := harmonicCut.choose_spec.1
  have slim := harmonicCut.choose_spec.2.1
  have slots := harmonicCut.choose_spec.2.2
  refine ⟨min limS (min limF limV),lt_min hlS (lt_min hlF hlV),?_⟩
  intro base hbase width p e t τ target A err pay fixed slope α₀ up₀ run₀ doors cap reads ratio amp slopePos o pr tr l center
  let prior₀ := run₀ «D».beforePulse
  let valid₀ := actualGraphColumns_valid recipe₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak memWeak bounded unitWeak
  let carry₀ := realize_carries recipe₀ cols₀ F₀ width α₀ p up₀ valid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark recipe₀ cols₀ F₀ prior₀ valid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let split₀ := fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (HistoryCoordinates.realizedTerminalSplit recipe₀ f u v₀ s hu (inventoryHeight_smooth «D» hv)
      hi door weak memWeak bounded unitWeak width α₀ p up₀ doors x)
  have pbase := actual_pulse_below_base U recipe₀ paid₀ physical₀ J t τ target A base width p e pay
  have cuts := bufferedCutBounds hbase slim pbase pay.terminal_below_pulse
  refine useBook l o pr tr initial u height s hu hv hi door width p e
    slope cap cuts.2.1 slopePos doors (reads l) ?_ ratio
    pay.terminal_below_pulse cuts.2.2 amp center
  have occ := occurs base p cuts.1.2.1 pbase
    recipe₀ rfl rfl cols₀ F₀ prior₀ valid₀ carry₀ o pr tr held split₀ l
  have covar := costs base p cuts.1.2.2 pbase
    recipe₀ rfl rfl cols₀ F₀ prior₀ valid₀ carry₀ o pr tr held split₀ l
  have val := heights o pr tr held time₀ speed₀ ((atlas.chart l).symm : Model → M) split₀
  refine ⟨occ,fun j y _ => val j y,?_,covar⟩
  let bank := actualHeightColumns room recipe₀ f u v₀ s hi door weak memWeak
  let init := initialHeightGraph room s u v₀
  have aligned := bufferedPrefixTransfer U recipe₀ bank paid₀ init physical₀ rfl same pay fixed
  obtain ⟨ds',harm⟩ := slots base cuts.1.1 width p e t τ target A err aligned.1 aligned.2
  let vld := actualHeightColumns_valid room recipe₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak memWeak bounded unitWeak
  let car := realize_carries recipe₀ bank init width α₀ p up₀ vld ds' «D».beforePulse
  have mark := heightGraph_incoming_eq room recipe₀ f u v₀ s hi door weak memWeak width α₀ p up₀ valid₀ carry₀ vld car
  intro i tag
  let pull₀ := ((atlas.chart l).symm : Model → M)
  let slotAt (pulse₀ : M → Point) (y : Model) : Nrm (pull₀ y) :=
    let T₀ := terminalFourierChartData
      (TableEnergy (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₀ x))) pull₀
    if tag.1 then T₀.sinAccel i y tag.2 else T₀.cosAccel i y tag.2
  have unc := bufferedReadAtMark slotAt mark
    (original_slot_budget_iff room recipe₀ f u v₀ s hi door weak memWeak (atlas.chart l) width α₀ p up₀
      (J+1) (U.patch l) (K₀ l) (slot l))
    (harm l (K₀ l) (U.observes l) i tag).1
  exact indexed_jet_budget room unc


/-- Recover the earlier metric budget by forgetting the seven component
bounds on each of the very same physical₀ windows. -/
theorem elected_buffered_window_bookOfEnergy (h₇ : 7≤n) (U : collar) (J : ℕ)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hr : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (inner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i)⊆Icc 0 1)
    (layer : ∀ i,tsupport (d i)⊆interior {x | σ i x=1} ∧ tsupport (σ i)⊆interior {x | ds i x=1})
    (core : Site → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight core copies) ε Φ)
    (smoothΦ : ∀ i : Ax,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => Φ x i)) :
    ∃ initial> (0:ℝ),∀ held≥(1:ℝ),∀ (upper lower stages price : ℝ),0<lower → 0≤stages → 0≤price →
    ∃ fund> (0:ℝ),∃ hist : «ι» → HistoryPrices,
    ∀ (u : M → Amb) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hv : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u),
      let recipe₀ := windowRecipe held
      let v₀ := inventoryHeight «D» height
      let cols₀ := actualGraphColumns recipe₀ f u v₀ s hi door weak memWeak
      let F₀ := referenceGraph u v₀ s
      let physical₀ := (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
      let paid₀ := criticalHistoryColumns «D» h₇ cols₀
      ContMDiff IM 𝓘(ℝ,Target) ∞ physical₀ → ∃ limit>(0:ℝ),∀ (base : Installation.FiniteInstallationFamily.Scale),(base:ℝ)≤limit →
      ∀ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) (t : Fin («D».beforePulse+1) → ℝ)
        (τ target A err : ℝ), NativePrefixPayment U recipe₀ paid₀ physical₀ J t τ target A base width p e →
        FixedPrefixChartPrices U recipe₀ paid₀ physical₀ J t τ target A base width p upper lower stages price err →
        let slope := A/(base:ℝ)
        let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
        let up₀ := slope*(p:ℝ)
        let run₀ := realize (n:=n) recipe₀ cols₀ F₀ width α₀ p up₀
        ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n:=n) (run₀ j).F (run₀ (j+1)).F,
        ∀ cap : ℝ,(∀ l,PrefixChartReadings recipe₀ paid₀ physical₀ (atlas.chart l) (U.patch l) J width p α₀ up₀
          slope upper lower price cap) →
          (e:ℝ)/(p:ℝ)≤(1+fund)⁻¹ → slope*(e:ℝ)≤1 → 0<slope →
          ∀ (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (l : «ι») (center : Model),
            ElectedChartInstallationOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q) (core:=core) (copies:=copies)
              (chart:=atlas.chart l) (K:=K₀ l) (U:=U.patch l) (J:=J) (fund:=fund) (e:=e) (cap:=cap)
              (held:=held) (h₇:=h₇) (hu:=hu) (hv:=hv) (hi:=hi) (door:=door)
              (width:=width) (p:=p) (s:=s) (slope:=slope) (σ:=σ)
              (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) o pr tr initial (hist l) center := by
  have offer := elected_buffered_component_bookOfEnergy («D»:=«D») (seed:=seed) (B:=B)
    (energySpray:=energySpray) (q:=q) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) h₇ U J refSmooth inj hr hsf hds hd outer inner layer
    core copies (@firsts) smoothΦ
  refine ⟨offer.choose,offer.choose_spec.1,?_⟩
  intro held hheld upper lower stages price pos nonneg hprice
  have priced := offer.choose_spec.2 held hheld upper lower stages price pos nonneg hprice
  have histories := priced.choose_spec.2
  refine ⟨priced.choose,priced.choose_spec.1,histories.choose,?_⟩
  intro u height s hu hv hi door recipe₀ v₀ cols₀ F₀ physical₀ paid₀ smooth
  have onGraph := histories.choose_spec.choose_spec u height s hu hv hi door smooth
  refine ⟨onGraph.choose,onGraph.choose_spec.1,?_⟩
  intro base hb width p e t τ target A err pay prices slope α₀ up₀ run₀ doors cap reads ratio amp hL o pr tr l center
  have installed := onGraph.choose_spec.2 base hb width p e t τ target A err pay prices doors cap reads
    ratio amp hL o pr tr l center
  have supplied := Exists.choose_spec installed
  exact ⟨Exists.choose installed,supplied.1,supplied.2.1⟩

#print axioms indexed_jet_budget
#print axioms actual_pulse_below_base
#print axioms bufferedPreviousWidth
#print axioms bufferedReadAtMark
#print axioms bufferedCutBounds
#print axioms bufferedPrefixTransfer
#print axioms elected_buffered_window_book
#print axioms elected_buffered_component_book

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
