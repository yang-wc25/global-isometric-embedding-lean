import CriticalEmbedding.Coefficients.NativeElectedPulseMean
import CriticalEmbedding.Coefficients.PhysicalDonorStrength
import CriticalEmbedding.Coefficients.NativeInvoiceEventBounds
import CriticalEmbedding.Installation.FiniteInstallationFamily
import CriticalEmbedding.Convergence.ManifoldScalarSmoothing

/-! A terminal metric receipt for the elected rotation. The price uses the
zero-time Fourier table of the original spray. The material point and the
pulse time in every resulting debit are those of the realized history. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances


open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  Installation.TerminalMetricBudget.InstalledPacket

section ReceiptPullbacks

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n m N : ℕ} {Reg Ord Res Ax Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]
local notation "Src" => Eu n
local notation "Dst" => Eu N

private def receiptCarriedWindow (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (phase : Fin (m+1) → Src → ℝ) (strength : Fin (m+1) → Src → ℝ)
    (physical : Src → Dst) (w : Window Reg (Label data) Donor Copy n N N) :
    Window Reg (Label data) Donor Copy n N N :=
  {w with
    main := fundedCarriedMainPacket T data L receive
    old := nativePosition physical w.center w.scale
    receiverSize := receivingScale data (fun a x => fundedTerminalNamedAxis (L x) (receive a))
      (fun a => strength (receive a))
    receiverFirst := receivingFirst data (fun a => fderiv ℝ (phase (receive a)))
    donorPhase := fun j => phase (pay j).castSucc
    donorStrength := fun j y => strength (pay j).castSucc (w.point y)
    donorColumn := fun j y => fundedTerminalNamedAxis (L (w.point y)) (pay j).castSucc}

end ReceiptPullbacks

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory (𝓘(ℝ,(CriticalEmbedding.E n))) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,(CriticalEmbedding.E n))) ∞ (CriticalEmbedding.E n) (TangentSpace (𝓘(ℝ,(CriticalEmbedding.E n))) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily


local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

section ReceiptIngredients

variable (r : OldLine n → M → ℝ) (ratios : Fin «D».beforePulse → ℝ) (rp rt strength : ℝ)

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "energy₀" => materialReferencePulseEnergy «D» raw z m ρ θ ds ε weight weak fields strength
local notation "outer₀" => materialEnergyDebit «D» raw z m ρ sf θ d ds ε δ C code r ratios rp rt strength
  (fun _ => 1) energy₀
local notation "left₀" => (fun i : Fin «D».beforePulse => physicalDonorWeight σ target₀ strength (Fin.castSucc i))

/-- The debit of the installed inner donor recipe, with independent
prescribed material energies at all residual labels. -/
def receiptInnerDebit :
    SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M :=
  {outer₀ with ordinaryWeight := left₀}

end ReceiptIngredients

open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin («D».beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "zeroTime" => (fun _ : M => (⟨0,by simp⟩ : Pulse))

variable (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) ((fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) ((fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))) B) (q : ((Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))))
local notation "Table" t:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "Debit" o:arg p:arg t:arg s:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "anchor" => Table zeroTime
local notation "reference" => Debit (fun _ => 1) 1 1 1

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
private abbrev receiptChartInverse (a : «ι») : Model → M := (atlas.chart a).symm
local notation "invAt" a:arg => receiptChartInverse atlas a
local notation "atTable" a:arg t:arg => terminalFourierChartData (Table t) (invAt a)
local notation "atDebit" a:arg o:arg p:arg t:arg s:arg => terminalDebitChartData (Debit o p t s) (invAt a)
local notation "base" a:arg => terminalDebitChartData reference (invAt a)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "WindowAt" a:arg => Window (Register n) (Installation.TerminalMetricBudget.InstalledPacket.Label (base a))
  (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "EventAt" a:arg => MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label (base a)) (criticalDim n)


variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q atlas}

/-- The actual two Fourier coefficients in each harmonic have the same
weighted energy at any two times. Both sides use the identical material
point and the same original parameter. -/
theorem elected_chart_preserves_energy (a : «ι») (t t' : M → Pulse) :
    (atTable a t).PreservesEnergy (atTable a t').cosAccel (atTable a t').sinAccel := by
  intro i y
  let x : M := (atlas.chart a).symm y
  let energy (τ : M → Pulse) := ∑ j : Fin 2,
    (‖(Table τ).cosAccel i x j‖^2+‖(Table τ).sinAccel i x j‖^2)/
      (TerminalFourierData.harmonicOrder j : ℝ)^2
  have unit (τ : M → Pulse) : (1/2:ℝ)*energy τ=(1:ℝ)^2 :=
    SliceCoordinates.electedSliceColumn_energy «D» raw z m ρ sf θ d ds ε δ C code ord₄ Radius B spray q τ i x
  change energy t'=energy t
  linarith only [unit t',unit t]

private theorem chart_rows (a : «ι») (t : M → Pulse) (o : Fin «D».beforePulse → ℝ) (p r s : ℝ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    (atTable a t).RowSeparation (atDebit a o p r s) := by
  have sep : (Table t).RowSeparation (Debit o p r s) :=
    elected_integer_row_separation hn z hz (Table t) (Debit o p r s) upperSiteLabel d
      (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  exact ⟨sep.master,sep.masterOpp,sep.residual,sep.residualOpp⟩

/-- The weighted four-slot identity gives equality of the actual
two-slot chart debits, including at points outside the residual mask. -/
theorem elected_chart_terminal_debit (a : «ι») (t t' : M → Pulse) (o : Fin «D».beforePulse → ℝ) (p r s : ℝ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (A : ℝ) (y v w : Model) :
    terminalDebit (atTable a t') (atDebit a o p r s) A y v w=
      terminalDebit (atTable a t) (atDebit a o p r s) A y v w := by
  have sep : (atTable a t).RowSeparation (atDebit a o p r s) := chart_rows a t o p r s hn hz
  have energy : (atTable a t).PreservesEnergy (atTable a t').cosAccel (atTable a t').sinAccel :=
    elected_chart_preserves_energy a t t'
  have eqn : (atTable a t').meanValue (atDebit a o p r s) A y v w=
      (atTable a t).meanValue (atDebit a o p r s) A y v w :=
    (atTable a t).meanValue_eq_of_preserved_energy (atDebit a o p r s) sep
      (atTable a t').cosAccel (atTable a t').sinAccel energy A y v w
  unfold terminalDebit
  rw [eqn]

theorem chart_reading_smooth (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (a : «ι»)
    (k : Register n → ℤ) (U : Set Model) (chart : U⊆(atlas.chart a).target) :
    ContDiffOn ℝ ∞ (fun y => (atTable a zeroTime).physicalReading 1 y k) U := by
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (anchor).slow :=
    masterSlowMap_smooth (fundedTorusAxis n) raw hf
  have coord (j : Register n) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => (anchor).slow x j) :=
    (contMDiff_pi_module_iff.mp slow) j
  have rd : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((anchor).read k) :=
    by
      change ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => ∑ j : Register n, (k j : ℝ) * (anchor).slow x j)
      apply ContMDiff.sum
      intro j _
      exact (show ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun _ : M => (k j : ℝ)) from contMDiff_const).mul (coord j)
  have readOn : ContDiffOn ℝ ∞ ((anchor).read k ∘ invAt a) U :=
    ((rd.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart a))).contDiffOn).mono chart
  change ContDiffOn ℝ ∞ (fun y => (anchor).read k ((atlas.chart a).symm y)/1) U
  simp only [div_one]
  exact readOn

/-- The conclusion can be used after filling the other fields of the
working window, including its inverse tangent lift. The scope of all
quantified history inputs is after both stages of pricing. -/
def ElectedTerminalReceiptAt (a : «ι») (J : ℕ) (U : Set Model)
    (initial : EventAt a → ℝ) (history : HistoryPrices) (lead tail held : ℝ) : Prop :=
  ∀ (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (A : ℝ)
    (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (phase size : Ax → M → ℝ) (w : WindowAt a),
    let T := atTable a t
    let H := atDebit a o up rt strength
    let Q := fun y => fundedTerminalWeakReader (L ((atlas.chart a).symm y))
    let axes := fun i y => fundedTerminalNamedAxis (L ((atlas.chart a).symm y)) i
    w.main=packet T H Q axes →
    w.receiverSize=receivingScale H axes (fun i => size i ∘ invAt a) →
    w.receiverFirst=receivingFirst H (fun i => fderiv ℝ (phase i ∘ invAt a)) →
    w.C=held → w.μ=A*rt → w.Valid J (tsupport (atlas.cutoff a)) U initial → history.Covers w →
    JetBudget J nativeScale w.domain w.observations w.residual (lead/held^2+tail*(w.eOld+w.t+w.μ)) ∧
      ∀ y∈w.domain,∀ v v',w.μ^2*w.main.mean (w.point y) v v'=terminalDebit T H A (w.point y) v v'

local notation "Receipt" a:arg J:arg U:arg initial:arg history:arg lead:arg tail:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := σ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := q)
    (atlas := atlas) a J U initial history lead tail held

/-- The compact cutoff of one actual atlas chart has a terminal price
uniform over all amplitude ratios, held pulse fields and later graphs. -/
theorem elected_terminal_chart_receipt (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (a : «ι») (J : ℕ) (U : Set Model) (opened : IsOpen U)
    (inside : tsupport (atlas.cutoff a)⊆U) (chart : U⊆(atlas.chart a).target)
    (initial : EventAt a → ℝ) (nn : ∀ e,0 ≤ initial e) :
    ∃ K₀>(0:ℝ),∀ held≥(1:ℝ),∀ history : HistoryPrices,∃ KC>(0:ℝ),Receipt a J U initial history K₀ KC held := by
  have sep : (atTable a zeroTime).RowSeparation (base a) := chart_rows a zeroTime (fun _ => 1) 1 1 1 hn hz
  have ph (i) : ContDiffOn ℝ ∞ (materialPhase (atTable a zeroTime) (base a) i) U :=
    chart_reading_smooth hf a (baseRow (atTable a zeroTime) (base a) i) U chart
  have ang (e) : ContDiffOn ℝ ∞ (materialEventPhase (atTable a zeroTime) (base a) e) U := by
    unfold materialEventPhase
    exact chart_reading_smooth hf a _ U chart
  obtain ⟨K₀,hK,buy⟩ := exists_four_part_terminal_metric_budget_uniform_ratios.{_, _, _, _, _, _, _, _, _, 0} (κ := Fin «D».beforePulse) (G := Fin 2)
    J (atTable a zeroTime) (base a) sep initial (tsupport (atlas.cutoff a)) U
    (atlas.compactCutoff a) opened inside ph ang nn
  refine ⟨K₀,hK,?_⟩
  intro held ge history
  obtain ⟨KC,hKC,estimate⟩ := buy held ge history
  refine ⟨KC,hKC,?_⟩
  intro o up rt strength t A L phase size w T H Q axes main sized first wh wa valid covered
  have energy : (atTable a zeroTime).PreservesEnergy T.cosAccel T.sinAccel :=
    elected_chart_preserves_energy a zeroTime t
  have result := estimate H.ordinaryWeight H.pulseAmplitude H.pulseEnergy o up rt w A
    T.cosAccel T.sinAccel Q axes (fun i => size i ∘ invAt a) (fun i => phase i ∘ invAt a)
    energy main sized first wh wa
    (fun y _ => by
      apply orthonormal_iff_ite.mpr
      intro i j
      simp only [axes, fundedTerminalNamedAxis_inner, Subtype.val_injective.eq_iff])
    (fun y _ i v => funded_terminal_weak_named (L ((atlas.chart a).symm y)) v i.val) valid covered
  refine ⟨result.1,?_⟩
  intro y hy v v'
  have idents := result.2.2.1 y hy v v'
  exact (idents.1.trans idents.2).trans
    (elected_chart_terminal_debit a zeroTime t o up rt strength hn hz A (w.point y) v v').symm

private theorem receipt_mono {a : «ι»} {J : ℕ} {U : Set Model} {initial : EventAt a → ℝ}
    {hist : HistoryPrices} {k₁ k₂ c₁ c₂ held : ℝ}
    (old : Receipt a J U initial hist k₁ c₁ held) (hk : k₁≤k₂) (hc : c₁≤c₂) :
    Receipt a J U initial hist k₂ c₂ held := by
  intro o up rt strength t A L phase size w T H Q axes main sized first wh wa valid covered
  have pair := old o up rt strength t A L phase size w main sized first wh wa valid covered
  have positive : 0≤w.eOld+w.t+w.μ := add_nonneg (add_nonneg valid.oldError_nonneg valid.t_nonneg) valid.μ_pos.le
  exact ⟨JetBudget.le pair.1 (add_le_add (div_le_div_of_nonneg_right hk (sq_nonneg held))
    (mul_le_mul_of_nonneg_right hc positive)),pair.2⟩

private theorem positive_finite_price {κ : Type*} [Fintype κ] (k : κ → ℝ) (pos : ∀ i,0<k i) :
    ∃ b>(0:ℝ),∀ i,k i≤b := by
  classical
  have sum : 0≤∑ i,k i := Finset.sum_nonneg (fun i _ => (pos i).le)
  exact ⟨1+∑ i,k i,by linarith,fun i =>
    (Finset.single_le_sum (f := k) (fun j _ => (pos j).le) (Finset.mem_univ i)).trans
      (by linarith)⟩

/-- One leading price for the entire finite atlas. Each later chart can
use its own covered history and keeps both its own cutoff and its own
actual inverse chart in the metric identity. -/
theorem elected_terminal_atlas_receipt (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (J : ℕ) (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a))
    (inside : ∀ a,tsupport (atlas.cutoff a)⊆U a) (chart : ∀ a,U a⊆(atlas.chart a).target)
    (initial : ∀ a,EventAt a → ℝ) (nn : ∀ a e,0 ≤ initial a e) :
    ∃ K₀>(0:ℝ),∀ held≥(1:ℝ),∀ history : «ι» → HistoryPrices,∃ KC>(0:ℝ),
      ∀ a,Receipt a J (U a) (initial a) (history a) K₀ KC held := by
  classical
  have localPrice (a : «ι») :
      ∃ k>(0:ℝ),∀ h≥(1:ℝ),∀ hist : HistoryPrices,∃ l>(0:ℝ),Receipt a J (U a) (initial a) hist k l h :=
    elected_terminal_chart_receipt hf hn hz a J (U a) (opened a) (inside a) (chart a) (initial a) (nn a)
  choose k kpos before using localPrice
  obtain ⟨K₀,hK,dom⟩ := positive_finite_price k kpos
  refine ⟨K₀,hK,?_⟩
  intro held ge hist
  have late (a : «ι») := before a held ge (hist a)
  choose cost posCost paid using late
  obtain ⟨KC,hKC,all⟩ := positive_finite_price cost posCost
  exact ⟨KC,hKC,fun a => receipt_mono (paid a) (dom a) (all a)⟩

/-- Insert exactly the same material split, phase, strengths and old map
as the funded terminal window. The ticket includes the old position
identity on the entire native chart domain. -/
theorem elected_carried_terminal_receipt {a : «ι»} {J : ℕ} {U : Set Model}
    {initial : EventAt a → ℝ} {history : HistoryPrices} {lead tail held : ℝ}
    (paid : Receipt a J U initial history lead tail held)
    (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (A : ℝ)
    (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (phase size : Ax → M → ℝ) (old : M → Target) (starting : WindowAt a) :
    let T := atTable a t
    let H := atDebit a o up rt strength
    let w := receiptCarriedWindow T H (fun y => L ((atlas.chart a).symm y)) id id
      (fun i => phase i ∘ invAt a) (fun i => size i ∘ invAt a) (old ∘ invAt a) starting
    starting.C=held → starting.μ=A*rt → w.Valid J (tsupport (atlas.cutoff a)) U initial → history.Covers w →
    w.old=nativePosition (old ∘ invAt a) w.center w.scale ∧
      JetBudget J nativeScale w.domain w.observations w.residual (lead/held^2+tail*(w.eOld+w.t+w.μ)) ∧
      ∀ y∈w.domain,∀ v v',w.μ^2*w.main.mean (w.point y) v v'=terminalDebit T H A (w.point y) v v' := by
  intro T H w wh wa valid covered
  exact ⟨rfl,paid o up rt strength t A L phase size w rfl rfl rfl wh wa valid covered⟩

section EnergyJets
variable {energySpray}
local notation "TableEnergy" t:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B energySpray q t
local notation "anchorEnergy" => TableEnergy zeroTime
local notation "atTableEnergy" a:arg t:arg => terminalFourierChartData (TableEnergy t) (invAt a)

/-- The actual two Fourier coefficients in each harmonic have the same
weighted energy at any two times. Both sides use the identical material
point and the same original parameter. -/
theorem elected_chart_preserves_energyOfEnergy (a : «ι») (t t' : M → Pulse) :
    (atTableEnergy a t).PreservesEnergy (atTableEnergy a t').cosAccel (atTableEnergy a t').sinAccel := by
  intro i y
  let x : M := (atlas.chart a).symm y
  let energy (τ : M → Pulse) := ∑ j : Fin 2,
    (‖(TableEnergy τ).cosAccel i x j‖^2+‖(TableEnergy τ).sinAccel i x j‖^2)/
      (TerminalFourierData.harmonicOrder j : ℝ)^2
  have unit (τ : M → Pulse) : (1/2:ℝ)*energy τ=(1:ℝ)^2 :=
    SliceCoordinates.electedSliceColumn_energyOfEnergy «D» raw z m ρ sf θ d ds ε δ C code ord₄ Radius B energySpray q τ i x
  change energy t'=energy t
  linarith only [unit t',unit t]

private theorem chart_rowsOfEnergy (a : «ι») (t : M → Pulse) (o : Fin «D».beforePulse → ℝ) (p r s : ℝ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    (atTableEnergy a t).RowSeparation (atDebit a o p r s) := by
  have sep : (TableEnergy t).RowSeparation (Debit o p r s) :=
    elected_integer_row_separation hn z hz (TableEnergy t) (Debit o p r s) upperSiteLabel d
      (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  exact ⟨sep.master,sep.masterOpp,sep.residual,sep.residualOpp⟩

/-- The weighted four-slot identity gives equality of the actual
two-slot chart debits, including at points outside the residual mask. -/
theorem elected_chart_terminal_debitOfEnergy (a : «ι») (t t' : M → Pulse) (o : Fin «D».beforePulse → ℝ) (p r s : ℝ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (A : ℝ) (y v w : Model) :
    terminalDebit (atTableEnergy a t') (atDebit a o p r s) A y v w=
      terminalDebit (atTableEnergy a t) (atDebit a o p r s) A y v w := by
  have sep : (atTableEnergy a t).RowSeparation (atDebit a o p r s) := chart_rowsOfEnergy a t o p r s hn hz
  have energy : (atTableEnergy a t).PreservesEnergy (atTableEnergy a t').cosAccel (atTableEnergy a t').sinAccel :=
    elected_chart_preserves_energyOfEnergy a t t'
  have eqn : (atTableEnergy a t').meanValue (atDebit a o p r s) A y v w=
      (atTableEnergy a t).meanValue (atDebit a o p r s) A y v w :=
    (atTableEnergy a t).meanValue_eq_of_preserved_energy (atDebit a o p r s) sep
      (atTableEnergy a t').cosAccel (atTableEnergy a t').sinAccel energy A y v w
  unfold terminalDebit
  rw [eqn]

theorem chart_reading_smoothOfEnergy (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (a : «ι»)
    (k : Register n → ℤ) (U : Set Model) (chart : U⊆(atlas.chart a).target) :
    ContDiffOn ℝ ∞ (fun y => (atTableEnergy a zeroTime).physicalReading 1 y k) U := by
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (anchorEnergy).slow :=
    masterSlowMap_smooth (fundedTorusAxis n) raw hf
  have coord (j : Register n) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => (anchorEnergy).slow x j) :=
    (contMDiff_pi_module_iff.mp slow) j
  have rd : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((anchorEnergy).read k) :=
    by
      change ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => ∑ j : Register n, (k j : ℝ) * (anchorEnergy).slow x j)
      apply ContMDiff.sum
      intro j _
      exact (show ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun _ : M => (k j : ℝ)) from contMDiff_const).mul (coord j)
  have readOn : ContDiffOn ℝ ∞ ((anchorEnergy).read k ∘ invAt a) U :=
    ((rd.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart a))).contDiffOn).mono chart
  change ContDiffOn ℝ ∞ (fun y => (anchorEnergy).read k ((atlas.chart a).symm y)/1) U
  simp only [div_one]
  exact readOn

/-- The conclusion can be used after filling the other fields of the
working window, including its inverse tangent lift. The scope of all
quantified history inputs is after both stages of pricing. -/
def ElectedTerminalReceiptAtOfEnergy (a : «ι») (J : ℕ) (U : Set Model)
    (initial : EventAt a → ℝ) (history : HistoryPrices) (lead tail held : ℝ) : Prop :=
  ∀ (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (A : ℝ)
    (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (phase size : Ax → M → ℝ) (w : WindowAt a),
    let T := atTableEnergy a t
    let H := atDebit a o up rt strength
    let Q := fun y => fundedTerminalWeakReader (L ((atlas.chart a).symm y))
    let axes := fun i y => fundedTerminalNamedAxis (L ((atlas.chart a).symm y)) i
    w.main=packet T H Q axes →
    w.receiverSize=receivingScale H axes (fun i => size i ∘ invAt a) →
    w.receiverFirst=receivingFirst H (fun i => fderiv ℝ (phase i ∘ invAt a)) →
    w.C=held → w.μ=A*rt → w.Valid J (tsupport (atlas.cutoff a)) U initial → history.Covers w →
    JetBudget J nativeScale w.domain w.observations w.residual (lead/held^2+tail*(w.eOld+w.t+w.μ)) ∧
      ∀ y∈w.domain,∀ v v',w.μ^2*w.main.mean (w.point y) v v'=terminalDebit T H A (w.point y) v v'

local notation "ReceiptEnergy" a:arg J:arg U:arg initial:arg history:arg lead:arg tail:arg held:arg =>
  ElectedTerminalReceiptAtOfEnergy («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := σ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (energySpray := energySpray) (q := q)
    (atlas := atlas) a J U initial history lead tail held

/-- The compact cutoff of one actual atlas chart has a terminal price
uniform over all amplitude ratios, held pulse fields and later graphs. -/
theorem elected_terminal_chart_receiptOfEnergy (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (a : «ι») (J : ℕ) (U : Set Model) (opened : IsOpen U)
    (inside : tsupport (atlas.cutoff a)⊆U) (chart : U⊆(atlas.chart a).target)
    (initial : EventAt a → ℝ) (nn : ∀ e,0 ≤ initial e) :
    ∃ K₀>(0:ℝ),∀ held≥(1:ℝ),∀ history : HistoryPrices,∃ KC>(0:ℝ),ReceiptEnergy a J U initial history K₀ KC held := by
  have sep : (atTableEnergy a zeroTime).RowSeparation (base a) := chart_rowsOfEnergy a zeroTime (fun _ => 1) 1 1 1 hn hz
  have ph (i) : ContDiffOn ℝ ∞ (materialPhase (atTableEnergy a zeroTime) (base a) i) U :=
    chart_reading_smoothOfEnergy hf a (baseRow (atTableEnergy a zeroTime) (base a) i) U chart
  have ang (e) : ContDiffOn ℝ ∞ (materialEventPhase (atTableEnergy a zeroTime) (base a) e) U := by
    unfold materialEventPhase
    exact chart_reading_smoothOfEnergy hf a _ U chart
  obtain ⟨K₀,hK,buy⟩ := exists_four_part_terminal_metric_budget_uniform_ratios.{_, _, _, _, _, _, _, _, _, 0} (κ := Fin «D».beforePulse) (G := Fin 2)
    J (atTableEnergy a zeroTime) (base a) sep initial (tsupport (atlas.cutoff a)) U
    (atlas.compactCutoff a) opened inside ph ang nn
  refine ⟨K₀,hK,?_⟩
  intro held ge history
  obtain ⟨KC,hKC,estimate⟩ := buy held ge history
  refine ⟨KC,hKC,?_⟩
  intro o up rt strength t A L phase size w T H Q axes main sized first wh wa valid covered
  have energy : (atTableEnergy a zeroTime).PreservesEnergy T.cosAccel T.sinAccel :=
    elected_chart_preserves_energyOfEnergy a zeroTime t
  have result := estimate H.ordinaryWeight H.pulseAmplitude H.pulseEnergy o up rt w A
    T.cosAccel T.sinAccel Q axes (fun i => size i ∘ invAt a) (fun i => phase i ∘ invAt a)
    energy main sized first wh wa
    (fun y _ => by
      apply orthonormal_iff_ite.mpr
      intro i j
      simp only [axes, fundedTerminalNamedAxis_inner, Subtype.val_injective.eq_iff])
    (fun y _ i v => funded_terminal_weak_named (L ((atlas.chart a).symm y)) v i.val) valid covered
  refine ⟨result.1,?_⟩
  intro y hy v v'
  have idents := result.2.2.1 y hy v v'
  exact (idents.1.trans idents.2).trans
    (elected_chart_terminal_debitOfEnergy a zeroTime t o up rt strength hn hz A (w.point y) v v').symm

private theorem receipt_monoOfEnergy {a : «ι»} {J : ℕ} {U : Set Model} {initial : EventAt a → ℝ}
    {hist : HistoryPrices} {k₁ k₂ c₁ c₂ held : ℝ}
    (old : ReceiptEnergy a J U initial hist k₁ c₁ held) (hk : k₁≤k₂) (hc : c₁≤c₂) :
    ReceiptEnergy a J U initial hist k₂ c₂ held := by
  intro o up rt strength t A L phase size w T H Q axes main sized first wh wa valid covered
  have pair := old o up rt strength t A L phase size w main sized first wh wa valid covered
  have positive : 0≤w.eOld+w.t+w.μ := add_nonneg (add_nonneg valid.oldError_nonneg valid.t_nonneg) valid.μ_pos.le
  exact ⟨JetBudget.le pair.1 (add_le_add (div_le_div_of_nonneg_right hk (sq_nonneg held))
    (mul_le_mul_of_nonneg_right hc positive)),pair.2⟩

private theorem positive_finite_priceOfEnergy {κ : Type*} [Fintype κ] (k : κ → ℝ) (pos : ∀ i,0<k i) :
    ∃ b>(0:ℝ),∀ i,k i≤b := by
  classical
  have sum : 0≤∑ i,k i := Finset.sum_nonneg (fun i _ => (pos i).le)
  exact ⟨1+∑ i,k i,by linarith,fun i =>
    (Finset.single_le_sum (f := k) (fun j _ => (pos j).le) (Finset.mem_univ i)).trans
      (by linarith)⟩

/-- One leading price for the entire finite atlas. Each later chart can
use its own covered history and keeps both its own cutoff and its own
actual inverse chart in the metric identity. -/
theorem elected_terminal_atlas_receiptOfEnergy (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (J : ℕ) (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a))
    (inside : ∀ a,tsupport (atlas.cutoff a)⊆U a) (chart : ∀ a,U a⊆(atlas.chart a).target)
    (initial : ∀ a,EventAt a → ℝ) (nn : ∀ a e,0 ≤ initial a e) :
    ∃ K₀>(0:ℝ),∀ held≥(1:ℝ),∀ history : «ι» → HistoryPrices,∃ KC>(0:ℝ),
      ∀ a,ReceiptEnergy a J (U a) (initial a) (history a) K₀ KC held := by
  classical
  have localPrice (a : «ι») :
      ∃ k>(0:ℝ),∀ h≥(1:ℝ),∀ hist : HistoryPrices,∃ l>(0:ℝ),ReceiptEnergy a J (U a) (initial a) hist k l h :=
    elected_terminal_chart_receiptOfEnergy hf hn hz a J (U a) (opened a) (inside a) (chart a) (initial a) (nn a)
  choose k kpos before using localPrice
  obtain ⟨K₀,hK,dom⟩ := positive_finite_priceOfEnergy k kpos
  refine ⟨K₀,hK,?_⟩
  intro held ge hist
  have late (a : «ι») := before a held ge (hist a)
  choose cost posCost paid using late
  obtain ⟨KC,hKC,all⟩ := positive_finite_priceOfEnergy cost posCost
  exact ⟨KC,hKC,fun a => receipt_monoOfEnergy (paid a) (dom a) (all a)⟩

/-- Insert exactly the same material split, phase, strengths and old map
as the funded terminal window. The ticket includes the old position
identity on the entire native chart domain. -/
theorem elected_carried_terminal_receiptOfEnergy {a : «ι»} {J : ℕ} {U : Set Model}
    {initial : EventAt a → ℝ} {history : HistoryPrices} {lead tail held : ℝ}
    (paid : ReceiptEnergy a J U initial history lead tail held)
    (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (t : M → Pulse) (A : ℝ)
    (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (phase size : Ax → M → ℝ) (old : M → Target) (starting : WindowAt a) :
    let T := atTableEnergy a t
    let H := atDebit a o up rt strength
    let w := receiptCarriedWindow T H (fun y => L ((atlas.chart a).symm y)) id id
      (fun i => phase i ∘ invAt a) (fun i => size i ∘ invAt a) (old ∘ invAt a) starting
    starting.C=held → starting.μ=A*rt → w.Valid J (tsupport (atlas.cutoff a)) U initial → history.Covers w →
    w.old=nativePosition (old ∘ invAt a) w.center w.scale ∧
      JetBudget J nativeScale w.domain w.observations w.residual (lead/held^2+tail*(w.eOld+w.t+w.μ)) ∧
      ∀ y∈w.domain,∀ v v',w.μ^2*w.main.mean (w.point y) v v'=terminalDebit T H A (w.point y) v v' := by
  intro T H w wh wa valid covered
  exact ⟨rfl,paid o up rt strength t A L phase size w rfl rfl rfl wh wa valid covered⟩

end EnergyJets

/-- A single positive old-error allowance suffices after the leading
strength has been fixed. There are no later choices in the bound on
the leading strength. -/
theorem terminal_receipt_error_allowance (K₀ h : ℝ) (hh : 0<h) :
    ∃ C₀≥(1:ℝ),∀ C ≥ C₀, ∀ KC > (0:ℝ), ∃ error > (0:ℝ), ∀ e ≤ error, K₀/C ^ 2+KC*e ≤ h/4 := by
  let C₀ := max (1:ℝ) (8*K₀/h)
  refine ⟨C₀,le_max_left _ _,?_⟩
  intro C ge KC hp
  have unit : 1≤C := (le_max_left _ _).trans ge
  have cpos : 0<C := zero_lt_one.trans_le unit
  have budget : 8*K₀≤C*h := (div_le_iff₀ hh).mp ((le_max_right _ _).trans ge)
  have square : C≤C ^ 2 := by nlinarith only [mul_nonneg cpos.le (sub_nonneg.mpr unit)]
  have lead : K₀/C ^ 2≤ h/8 := by
    apply (div_le_iff₀ (pow_pos cpos 2)).mpr
    nlinarith only [budget,mul_le_mul_of_nonneg_right square hh.le]
  refine ⟨(h/8)/KC,div_pos (by positivity) hp,?_⟩
  intro e he
  have tail : e*KC≤ h/8 := (le_div_iff₀ hp).mp he
  have tail' : KC*e≤ h/8 := by simpa only [mul_comm KC e] using tail
  linarith only [lead,tail']

#print axioms elected_chart_terminal_debit
#print axioms elected_terminal_atlas_receipt
#print axioms elected_carried_terminal_receipt
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
