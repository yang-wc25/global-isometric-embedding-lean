import CriticalEmbedding.Coefficients.NativeElectedWindowCoordinates
import CriticalEmbedding.Coefficients.NativeFundedShapePrices
import CriticalEmbedding.Coefficients.NativeCriticalWindowValidity
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance
import CriticalEmbedding.Coefficients.NativeRegisteredCorrectionEntrance

/-! The chart ledger for the elected integer and its four physical
columns. Its six entries can be purchased before the graph, the
ordinary ratios and both late widths. The conclusion is validity of
the actual registered window on the original graph and its coverage by
that same ledger. -/

noncomputable section
set_option maxHeartbeats 800000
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
open Installation.FiniteInstallationFamily
open Endpoint Endpoint.InvoicePrimitives Incidence.ActualCopies DirectedMasterFunding
open SliceCoordinates CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Reference Installation.PolarGap Installation.FirstJetClass
open Installation.FiniteStageMetricBudget
open GlobalEmbedding.NormalPolar
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

private abbrev IME (n : ℕ) := 𝓘(ℝ, CriticalEmbedding.E n)

section Helpers

private theorem shrink_observations {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {r : Installation.FiniteInstallationFamily.Scale} {U K S : Set (CriticalEmbedding.E n)}
    {f : CriticalEmbedding.E n → Y} {C : ℝ} (small : S ⊆ K) (h : JetBudget J r U K f C) :
    JetBudget J r U S f C := ⟨h.1, h.2.1, fun i hi y hy => h.2.2 i hi y (small hy)⟩

private abbrev chartBillsAt {n N m : ℕ} {Ord Res Mode Site : Type*}
    {W : CriticalEmbedding.E n → Type*} [∀ y, NormedAddCommGroup (W y)]
    [∀ y, InnerProductSpace ℝ (W y)] [∀ y, CompleteSpace (W y)]
    (U K : Set (CriticalEmbedding.E n)) (J : ℕ) (p : Installation.FiniteInstallationFamily.Scale)
    (T : TerminalFourierData (Register n) Res Mode (CriticalEmbedding.E n) W)
    (D' : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (CriticalEmbedding.E n))
    (P' : CopyPlan (MainPacket.Event (Label D') N) (Fin m) (Fin 2) n)
    (L : ∀ y : CriticalEmbedding.E n, WithLp 2 (CriticalEmbedding.E (m+1) × W y) →ₗᵢ[ℝ] CriticalEmbedding.E N)
    (size : Fin (m+1) → CriticalEmbedding.E n → ℝ) (Φ : Fin (m+1) → CriticalEmbedding.E n → ℝ)
    (accelRead : Res → Bool × Fin 2 → CriticalEmbedding.E n → CriticalEmbedding.E N)
    (fund slot : ℝ) (cov : MainPacket.Event (Label D') N → ℝ) (initial : ℝ) : Prop :=
  let packet := carriedMainPacket T D' L id
  let axes := fun i y => terminalNamedAxis (L y) i
  let sizes := receivingScale D' axes size
  let recv := receivingFirst D' (fun i => fderiv ℝ (Φ i))
  (∀ i : P'.Entry, JetBudget (J+1) p U K (P'.slowCharge (packet.amplitude sizes) i) fund) ∧
  (∀ i : P'.Entry, ∀ y ∈ K, |P'.slowCharge (packet.amplitude sizes) i y| ≤ initial) ∧
  (∀ (i : Res) (tag : Bool × Fin 2), JetBudget (J+1) p U K (accelRead i tag) slot) ∧
  ∀ i, JetBudget (J+1) p U K (packet.paidCovector P' sizes recv i) (cov i)

private abbrev chartInstallWindowAt {n N m : ℕ} {Ord Res Mode Site : Type*}
    {W : CriticalEmbedding.E n → Type*} [∀ y, NormedAddCommGroup (W y)]
    [∀ y, InnerProductSpace ℝ (W y)] [∀ y, CompleteSpace (W y)]
    (T : TerminalFourierData (Register n) Res Mode (CriticalEmbedding.E n) W)
    (D' : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (CriticalEmbedding.E n))
    (L : ∀ y : CriticalEmbedding.E n, WithLp 2 (CriticalEmbedding.E (m+1) × W y) →ₗᵢ[ℝ] CriticalEmbedding.E N)
    (phase size : Fin (m+1) → CriticalEmbedding.E n → ℝ) (phys : CriticalEmbedding.E n → CriticalEmbedding.E N)
    (register : Window (Register n) (Label D') (Fin m) (Fin 2) n N N) :
    Window (Register n) (Label D') (Fin m) (Fin 2) n N N :=
  withNativeTangentLift (carriedTerminalWindow T D' L id id phase size phys register)

private theorem transport_bills {n d N : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Copy]
    {J : ℕ} {p : Installation.FiniteInstallationFamily.Scale} {U K : Set (CriticalEmbedding.E n)}
    {fund initial : ℝ} {cov : MainPacket.Event Lab N → ℝ}
    {P₁ P₂ : CopyPlan (MainPacket.Event Lab N) Donor Copy n}
    {M₁ M₂ : MainPacket Reg Lab n d N}
    {V₁ V₂ : Lab × Fin d → EuclideanSpace ℝ (Fin n) → ℝ}
    {R₁ R₂ : Lab → CriticalEmbedding.E n → StrongDual ℝ (CriticalEmbedding.E n)}
    (hP : P₁ = P₂) (hM : M₁ = M₂) (hV : V₁ = V₂) (hR : R₁ = R₂)
    (h1 : ∀ i : P₁.Entry, JetBudget (J+1) p U K (P₁.slowCharge (M₁.amplitude V₁) i) fund)
    (h2 : ∀ i : P₁.Entry, ∀ y ∈ K, |P₁.slowCharge (M₁.amplitude V₁) i y| ≤ initial)
    (h4 : ∀ i, JetBudget (J+1) p U K (M₁.paidCovector P₁ V₁ R₁ i) (cov i)) :
    (∀ i : P₂.Entry, JetBudget (J+1) p U K (P₂.slowCharge (M₂.amplitude V₂) i) fund) ∧
    (∀ i : P₂.Entry, ∀ y ∈ K, |P₂.slowCharge (M₂.amplitude V₂) i y| ≤ initial) ∧
    (∀ i, JetBudget (J+1) p U K (M₂.paidCovector P₂ V₂ R₂ i) (cov i)) := by
  cases hP; cases hM; cases hV; cases hR
  exact ⟨h1, h2, h4⟩

private theorem transport_window_props {n d N : ℕ} {Reg Lab Donor Copy : Type*}
    [Fintype Reg] [Fintype Lab] [Fintype Donor] [Fintype Copy]
    {J : ℕ} {K U : Set (CriticalEmbedding.E n)} {initial : MainPacket.Event Lab N → ℝ} {hist : HistoryPrices}
    {w₁ w₂ : Window Reg Lab Donor Copy n d N} (hw : w₁ = w₂)
    (h : w₂.Valid J K U initial ∧ hist.Covers w₂) :
    w₁.Valid J K U initial ∧ hist.Covers w₁ := by
  cases hw; exact h

private theorem carriedMainPacket_ratios {n N m : ℕ} {Reg Ord Res Mode Site : Type*} [Fintype Reg]
    {W : CriticalEmbedding.E n → Type*} [∀ y, NormedAddCommGroup (W y)]
    [∀ y, InnerProductSpace ℝ (W y)] [∀ y, CompleteSpace (W y)]
    (T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (CriticalEmbedding.E n))
    (o : Ord → ℝ) (pr tr : ℝ)
    (L : ∀ y : CriticalEmbedding.E n, WithLp 2 (CriticalEmbedding.E (m+1) × W y) →ₗᵢ[ℝ] CriticalEmbedding.E N) :
    carriedMainPacket T {H with ordinaryRatio := o, pulseRatio := pr, terminalRatio := tr} L id =
      carriedMainPacket T H L id := by
  unfold carriedMainPacket packet
  congr 1 <;> funext i <;> cases i <;> rfl

private theorem receivingScale_ratios {n d m : ℕ} {Ord Res Mode Site : Type*}
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (CriticalEmbedding.E n))
    (o : Ord → ℝ) (pr tr : ℝ)
    (axes : Fin (m+1) → CriticalEmbedding.E n → CriticalEmbedding.E d)
    (size : Fin (m+1) → CriticalEmbedding.E n → ℝ) :
    receivingScale {H with ordinaryRatio := o, pulseRatio := pr, terminalRatio := tr} axes size =
      receivingScale H axes size := by
  funext a y; rcases a with ⟨i, k⟩; cases i <;> rfl

private theorem receivingFirst_ratios {n m : ℕ} {Ord Res Mode Site : Type*}
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (CriticalEmbedding.E n))
    (o : Ord → ℝ) (pr tr : ℝ)
    (firsts : Fin (m+1) → CriticalEmbedding.E n → StrongDual ℝ (CriticalEmbedding.E n)) :
    receivingFirst {H with ordinaryRatio := o, pulseRatio := pr, terminalRatio := tr} firsts =
      receivingFirst H firsts := by
  funext i y; cases i <;> rfl

private theorem carriedTerminalWindow_congr {n N m : ℕ} {Reg Ord Res Mode Site Copy : Type*}
    [Fintype Reg] [Fintype Copy]
    {W : CriticalEmbedding.E n → Type*} [∀ y, NormedAddCommGroup (W y)]
    [∀ y, InnerProductSpace ℝ (W y)] [∀ y, CompleteSpace (W y)]
    (T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (CriticalEmbedding.E n))
    (o : Ord → ℝ) (pr tr : ℝ)
    {L₁ L₂ : ∀ y : CriticalEmbedding.E n, WithLp 2 (CriticalEmbedding.E (m+1) × W y) →ₗᵢ[ℝ] CriticalEmbedding.E N}
    {phase₁ phase₂ size₁ size₂ : Fin (m+1) → CriticalEmbedding.E n → ℝ}
    {phys₁ phys₂ : CriticalEmbedding.E n → CriticalEmbedding.E N}
    {w₁ w₂ : Window Reg (Label H) (Fin m) Copy n N N}
    (hL : L₁ = L₂) (hph : phase₁ = phase₂) (hsz : size₁ = size₂) (hpy : phys₁ = phys₂) (hw : w₁ = w₂) :
    withNativeTangentLift (carriedTerminalWindow T {H with ordinaryRatio := o, pulseRatio := pr, terminalRatio := tr}
      L₁ id id phase₁ size₁ phys₁ w₁) =
    withNativeTangentLift (carriedTerminalWindow T H L₂ id id phase₂ size₂ phys₂ w₂) := by
  cases hL; cases hph; cases hsz; cases hpy; cases hw
  apply congrArg withNativeTangentLift
  unfold carriedTerminalWindow
  rw [carriedMainPacket_ratios, receivingScale_ratios, receivingFirst_ratios]

end Helpers

section Main

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

variable {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
  {Nmin : Fin 2 → ℕ} {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin}
  {m : MasterChoices n} {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n («D».beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((«D».beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f}
  {σ : RetainedSite n («D».beforePulse+1) → M → ℝ}
  {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f := f) weight weak}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B}
  {spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B}
  {q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n}

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := IME n) f x) :=
  FiniteDimensional.complete ℝ _

private abbrev chartPaymentRecipe (held : ℝ) : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε held weight) with
    amplitude := fun i => physicalDonorWeight σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) held i.castSucc } : Recipe M «D».beforePulse 4)

private abbrev chartDebit (o : Fin «D».beforePulse → ℝ) (pr tr held : ℝ) :=
  receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields (fun _ _ => 1) o pr tr held

private abbrev chartRef := chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
  (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields)
  (fun _ => 1) 1 1 1

private abbrev chartEv := MainPacket.Event (physicalTerminalLabels (chartRef («D»:=«D») (raw:=raw) (z:=z)
  (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
  (weight:=weight) (weak:=weak) (fields:=fields))) (criticalDim n)

private abbrev chartWin := Window (Register n) (physicalTerminalLabels (chartRef («D»:=«D») (raw:=raw) (z:=z)
  (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
  (weight:=weight) (weak:=weak) (fields:=fields))) (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)

private abbrev chartPhi := solvedScalarFamily
  (CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n)))
  ds (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

private abbrev chartRun (held : ℝ) (u : M → ReferenceAmbient n)
    (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
    (hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n:=n) f u)
    (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
    (p : Installation.FiniteInstallationFamily.Scale) (slope : ℝ) :=
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  realize (n:=n) data₀ cols₀ (referenceGraph u v₀ s) width (fun j => slope*(width j:ℝ)) p (slope*(p:ℝ))

/-- Test the three genuine derivative bills on the fixed chart
support. All receiver sizes and covectors use the same nonconstant
pulse mark as the actual graph. -/
def ElectedChartBills
    {core : RetainedSite n («D».beforePulse+1) → Set M} {copies : ClosedCopyPrograms «D».name core d ds}
    {held : ℝ} {h₇ : 7≤n} {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    {U K : Set (CriticalEmbedding.E n)} {J : ℕ} {fund : ℝ}
    {u : M → ReferenceAmbient n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ}
    {hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u}
    {hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)}
    {door : ProjectionDoor (n:=n) f u}
    {width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale}
    {p : Installation.FiniteInstallationFamily.Scale} {slope : ℝ}
    {doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F}
    (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ)
    (slot : ℝ)
    (cov : chartEv («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) → ℝ)
    (initial : ℝ) : Prop :=
  let pull := (chart.symm : CriticalEmbedding.E n → M)
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  let F₀ := referenceGraph u v₀ s
  let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
  let up₀ := slope*(p:ℝ)
  let run₀ := realize (n:=n) data₀ cols₀ F₀ width α₀ p up₀
  let prior₀ := run₀ «D».beforePulse
  let hvalid₀ := actualGraphColumns_valid data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
    (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  let carry₀ := realize_carries data₀ cols₀ F₀ width α₀ p up₀ hvalid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark data₀ cols₀ F₀ prior₀ hvalid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let T₀ := terminalFourierChartData
    (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed
      (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B spray q time₀) pull
  let L₀ := fun y : CriticalEmbedding.E n => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let size₀ := fun i : Fin («D».beforePulse+1) => paidHistoryStrength «D» σ held (fun x => (speed₀ x).val) i ∘ pull
  let pre₀ := ordinaryPrefix (n:=n) (data₀.inChart chart) (cols₀.inChart chart) (F₀ ∘ pull) width α₀ «D».beforePulse
  let post₀ := pulseStep (n:=n) (data₀.inChart chart) (cols₀.inChart chart) pre₀ p up₀
  let D' := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held) pull
  let P' := Endpoint.nativeInvoicePlan («N»:=criticalDim n) «D» z m raw pull ε (originalPaidCopyWeight core copies) D'
  let Φ₀ := chartPhi («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)
  chartBillsAt U K J p T₀ D' P' L₀ size₀ (fun i => (fun x => Φ₀ x i) ∘ pull)
    (fun i tag y => blockIndexIsometry (inventory_target_size «D») (post₀.read (fun x => graphHorizontalReader («D».beforePulse+1)
      (horizontalPolarReader f u door (pull x)) (if tag.1 then T₀.sinAccel i x tag.2 else T₀.cosAccel i x tag.2)) y))
    fund slot cov initial

/-- A single starting window records the price fields before alignment
at the chosen center. Its installed version uses the true late
Fourier table and the complete original funded invoice. -/
def ElectedChartInstallation
    {core : RetainedSite n («D».beforePulse+1) → Set M} {copies : ClosedCopyPrograms «D».name core d ds}
    {held : ℝ} {h₇ : 7≤n} {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    {U K : Set (CriticalEmbedding.E n)} {J : ℕ} {fund : ℝ}
    {u : M → ReferenceAmbient n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ}
    {hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u}
    {hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)}
    {door : ProjectionDoor (n:=n) f u}
    {width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale}
    {p e : Installation.FiniteInstallationFamily.Scale} {slope cap : ℝ}
    {doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F}
    (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : CriticalEmbedding.E n) : Prop :=
  let pull := (chart.symm : CriticalEmbedding.E n → M)
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  let F₀ := referenceGraph u v₀ s
  let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
  let up₀ := slope*(p:ℝ)
  let run₀ := realize (n:=n) data₀ cols₀ F₀ width α₀ p up₀
  let prior₀ := run₀ «D».beforePulse
  let hvalid₀ := actualGraphColumns_valid data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
    (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  let carry₀ := realize_carries data₀ cols₀ F₀ width α₀ p up₀ hvalid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark data₀ cols₀ F₀ prior₀ hvalid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let T₀ := terminalFourierChartData
    (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed
      (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B spray q time₀) pull
  let L₀ := fun y : CriticalEmbedding.E n => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let axisPhase₀ := fun i : Fin («D».beforePulse+1) => Fin.lastCases data₀.pulsePhase data₀.phase i ∘ pull
  let size₀ := fun i : Fin («D».beforePulse+1) => paidHistoryStrength «D» σ held (fun x => (speed₀ x).val) i ∘ pull
  let physical₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let paid₀ := criticalHistoryColumns «D» h₇ cols₀
  let lastMap₀ := historyMap (n:=n) data₀ paid₀ physical₀ width α₀ p up₀ («D».beforePulse+1) ∘ pull
  let D' := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held) pull
  ∃ start : chartWin («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields),
    let equipped := {start with t:=(e:ℝ)/(p:ℝ), eOld:=cap}
    let aligned := alignNativeWindow equipped center e (slope*(e:ℝ)) held U K
    let register := withRegisteredNativeInvoice («N»:=criticalDim n) «D»
      (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held)
      z m raw ε (originalPaidCopyWeight core copies) pull aligned (fun _ => fund) (fun _ => p)
    let w := chartInstallWindowAt T₀ D' L₀ axisPhase₀ size₀ lastMap₀ register
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w

/-- Retain the seven physical packet bounds on the same installed starting window. -/
def ElectedShapeChartInstallation
    {core : RetainedSite n («D».beforePulse+1) → Set M} {copies : ClosedCopyPrograms «D».name core d ds}
    {held : ℝ} {h₇ : 7≤n} {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    {U K : Set (CriticalEmbedding.E n)} {J : ℕ} {fund : ℝ}
    {u : M → ReferenceAmbient n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ}
    {hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u}
    {hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)}
    {door : ProjectionDoor (n:=n) f u}
    {width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale}
    {p e : Installation.FiniteInstallationFamily.Scale} {slope cap : ℝ}
    {doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F}
    (fees : FundedShapeCaps) (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : CriticalEmbedding.E n) : Prop :=
  let pull := (chart.symm : CriticalEmbedding.E n → M)
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  let F₀ := referenceGraph u v₀ s
  let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
  let up₀ := slope*(p:ℝ)
  let run₀ := realize (n:=n) data₀ cols₀ F₀ width α₀ p up₀
  let prior₀ := run₀ «D».beforePulse
  let hvalid₀ := actualGraphColumns_valid data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
    (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  let carry₀ := realize_carries data₀ cols₀ F₀ width α₀ p up₀ hvalid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark data₀ cols₀ F₀ prior₀ hvalid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let T₀ := terminalFourierChartData
    (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed
      (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B spray q time₀) pull
  let L₀ := fun y : CriticalEmbedding.E n => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let axisPhase₀ := fun i : Fin («D».beforePulse+1) => Fin.lastCases data₀.pulsePhase data₀.phase i ∘ pull
  let size₀ := fun i : Fin («D».beforePulse+1) => paidHistoryStrength «D» σ held (fun x => (speed₀ x).val) i ∘ pull
  let physical₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let paid₀ := criticalHistoryColumns «D» h₇ cols₀
  let lastMap₀ := historyMap (n:=n) data₀ paid₀ physical₀ width α₀ p up₀ («D».beforePulse+1) ∘ pull
  let D' := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held) pull
  ∃ start : chartWin («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields),
    let equipped := {start with t:=(e:ℝ)/(p:ℝ), eOld:=cap}
    let aligned := alignNativeWindow equipped center e (slope*(e:ℝ)) held U K
    let register := withRegisteredNativeInvoice («N»:=criticalDim n) «D»
      (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held)
      z m raw ε (originalPaidCopyWeight core copies) pull aligned (fun _ => fund) (fun _ => p)
    let w := chartInstallWindowAt T₀ D' L₀ axisPhase₀ size₀ lastMap₀ register
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w ∧ fees.Holds w

/-- Purchase the six history prices before all three frequency ratios,
the responding graph, any chart center and all widths. The supplied
jet estimates are for the physical functions on the original chart. -/
theorem elected_chart_component_book (h₇ : 7≤n) (chart : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (he : chart ∈ IsManifold.maximalAtlas (IME n) ∞ M) (U K : Set (CriticalEmbedding.E n)) (compact : IsCompact K)
    (opened : IsOpen U) (obs : K ⊆ U) (into : U ⊆ chart.target) (J : ℕ)
    (hr : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (raw i)) (inj : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hsf : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (inner : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i) ⊆ Icc 0 1)
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | σ i x = 1} ∧ tsupport (σ i) ⊆ interior {x | ds i x = 1})
    (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight core copies) ε
      (chartPhi («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)))
    (held : ℝ) (hheld : 1 ≤ held)
    (phase : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ ((chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held).phase i))
    (pulse : ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held).pulsePhase)
    (upper lower price fund slot : ℝ) (positive : 0 < lower) (priced : 0 ≤ price) (pf : 0 < fund)
    (cov : chartEv («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) → ℝ) :
    ∃ hist : HistoryPrices, ∃ fees : FundedShapeCaps, ∀ (o : Fin «D».beforePulse → ℝ) (pr tr initial : ℝ)
      (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
      (hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n:=n) f u)
      (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (p e : Installation.FiniteInstallationFamily.Scale) (slope cap : ℝ), (p:ℝ) ≤ 1 → 0 < slope →
      ∀ doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
        ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
        ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F,
        PrefixChartReadings (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held)
          (criticalHistoryColumns «D» h₇ (actualGraphColumns (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held) f u (inventoryHeight «D» height) s hi door weak (fun j x _ => fields.2.2.2.1 j x)))
          (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) chart U J width p (fun j => slope*(width j:ℝ)) (slope*(p:ℝ)) slope upper lower price cap →
        ElectedChartBills («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
          (held:=held) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (h₇:=h₇)
          (hu:=hu) (hv:=hv) (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (slope:=slope)
          (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) o pr tr slot cov initial →
        (e:ℝ)/(p:ℝ) ≤ (1+fund)⁻¹ → (e:ℝ) ≤ p → (e:ℝ) ≤ 1 → slope*(e:ℝ) ≤ 1 →
        ∀ center : CriticalEmbedding.E n,
          ElectedShapeChartInstallation («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
            (held:=held) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (e:=e) (cap:=cap) (h₇:=h₇)
            (hu:=hu) (hv:=hv) (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (slope:=slope)
            (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) fees o pr tr initial hist center := by
  classical
  let pull := (chart.symm : CriticalEmbedding.E n → M)
  let room := inventory_target_size «D»
  let H₀ := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (fun _ => 1) 1 1 held) pull
  let invRate := 2^(J+1)*price*GlobalEmbedding.Continuation.slowInverseMajorant
    ((ordinaryReserves upper lower («D».beforePulse+1)).2^2)⁻¹ (2^(J+1)*((price : ℝ)^2)) (J+1)
  let program := ClosedCopyPrograms.partitions (I:=IME n) «D».name core d ds copies
  have available := indexed_funded_chart_window «D» room z m raw hr ρ sf θ d ds σ
    hsf hds hd outer inner layer program.choose (fun i => (program.choose_spec i).1) code C ε held hheld
    weight f inj weak (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    chart he K U compact opened obs into H₀ J upper lower price positive priced
    (@firsts) phase pulse (fun _ => fund) (fun _ => pf)
  let coef := Exists.choose available
  have coefSpec := Exists.choose_spec available
  let proj := Exists.choose coefSpec.2
  have projSpec := Exists.choose_spec coefSpec.2
  let mask := Exists.choose projSpec.2
  have act := Exists.choose_spec projSpec.2
  let slots := fun (_ : ↥H₀.residual) (_ : Bool × Fin 2) => slot
  let hist := explicitWindowPrices H₀ J «D».beforePulse (criticalDim n) mask coef proj price invRate slots cov
  let fees := FundedShapeCaps.ofNative H₀ J «D».beforePulse (criticalDim n) mask proj price invRate slots cov
  refine ⟨hist,fees,?_⟩
  intro o pr tr initial u height s hu hv hi door width p e slope cap hp hs doors chartPaid bill ratio below narrow heightSmall center
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  let F₀ := referenceGraph u v₀ s
  let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
  let up₀ := slope*(p:ℝ)
  let run₀ := realize (n:=n) data₀ cols₀ F₀ width α₀ p up₀
  let prior₀ := run₀ «D».beforePulse
  let hvalid₀ := actualGraphColumns_valid data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
    (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  let carry₀ := realize_carries data₀ cols₀ F₀ width α₀ p up₀ hvalid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark data₀ cols₀ F₀ prior₀ hvalid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let T₀ := terminalFourierChartData
    (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed
      (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B spray q time₀) pull
  let L_act := fun y : CriticalEmbedding.E n => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let L₀ := fun y : CriticalEmbedding.E n => (blockIndexIsometry room).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let axisPhase₀ := fun i : Fin («D».beforePulse+1) => Fin.lastCases data₀.pulsePhase data₀.phase i ∘ pull
  let size₀ := fun i : Fin («D».beforePulse+1) => paidHistoryStrength «D» σ held (fun x => (speed₀ x).val) i ∘ pull
  let physical₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let paid₀ := criticalHistoryColumns «D» h₇ cols₀
  let lastMap₀ := historyMap (n:=n) data₀ paid₀ physical₀ width α₀ p up₀ («D».beforePulse+1) ∘ pull
  let D' := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held) pull
  let P_D' := Endpoint.nativeInvoicePlan («N»:=criticalDim n) «D» z m raw pull ε (originalPaidCopyWeight core copies) D'
  let P' := Endpoint.nativeInvoicePlan («N»:=criticalDim n) «D» z m raw pull ε (originalPaidCopyWeight core copies) H₀
  let mainPrice := nativeMainPrices H₀ p mask slots price proj J (criticalDim n) «D».beforePulse
  let base : chartWin («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) :=
    fundedChartWindow (Reg:=Register n) P' center e U K
      (slope*(e:ℝ)) ((e:ℝ)/(p:ℝ)) held cap price mainPrice
      (nativeTangentPrices (n:=n) p cov invRate) coef (fun _ => fund) p J
  have read := (critical_prefix_chart_readings «D» h₇ data₀ cols₀ u height s chart U J width p α₀ up₀ slope upper lower price cap).mp chartPaid
  have hsize := inner_history_chart_fields («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
    (ε:=ε) (ds:=ds) (σ:=σ) (weight:=weight) held pull cols₀ F₀ prior₀ p hvalid₀ carry₀
  let Φ₀ := chartPhi («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)
  have hPhase : axisPhase₀ = terminalHistoryPhase data₀ pull := by
    funext i y
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [axisPhase₀, terminalHistoryPhase, Function.comp_apply, Fin.lastCases_last]
    · simp only [axisPhase₀, terminalHistoryPhase, Function.comp_apply, Fin.lastCases_castSucc]
  have hPhi : (fun i : Fin («D».beforePulse+1) => (fun x => Φ₀ x i) ∘ pull) = terminalHistoryPhase data₀ pull :=
    hsize.1
  have hSize : size₀ = terminalHistoryStrength data₀ cols₀ prior₀ p pull := hsize.2
  have pl : L_act = L₀ := funext fun y =>
    congrArg (fun E => E.toLinearIsometry.comp
      (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
        (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y)))
      (inventoryGraphCoordinates_index «D» h₇)
  have old : lastMap₀ = fun y => blockIndexIsometry room ((run₀ («D».beforePulse+1)).F (pull y)) :=
    critical_chart_last_physical («D»:=«D») h₇ data₀ cols₀ u height s width α₀ p up₀ pull
  have hPlan : P_D' = P' := elected_chart_plan («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) pull (originalPaidCopyWeight core copies) o pr tr held
  have hMain1 : carriedMainPacket T₀ D' L_act id = carriedMainPacket T₀ H₀ L_act id :=
    carriedMainPacket_ratios T₀ H₀ o pr tr L_act
  have hMain : carriedMainPacket T₀ D' L_act id = carriedMainPacket T₀ H₀ L₀ id :=
    hMain1.trans (congrArg (fun Lx => carriedMainPacket T₀ H₀ Lx id) pl)
  have hScale1 : receivingScale D' (fun i y => terminalNamedAxis (L_act y) i) size₀ =
      receivingScale H₀ (fun i y => terminalNamedAxis (L_act y) i) size₀ :=
    receivingScale_ratios H₀ o pr tr (fun i y => terminalNamedAxis (L_act y) i) size₀
  have hScale : receivingScale D' (fun i y => terminalNamedAxis (L_act y) i) size₀ =
      receivingScale H₀ (fun i y => terminalNamedAxis (L₀ y) i) (terminalHistoryStrength data₀ cols₀ prior₀ p pull) := by
    refine hScale1.trans ?_
    rw [pl, hSize]
  have hFirst1 : receivingFirst D' (fun i => fderiv ℝ ((fun x => Φ₀ x i) ∘ pull)) =
      receivingFirst H₀ (fun i => fderiv ℝ ((fun x => Φ₀ x i) ∘ pull)) :=
    receivingFirst_ratios H₀ o pr tr (fun i => fderiv ℝ ((fun x => Φ₀ x i) ∘ pull))
  have hFirst : receivingFirst D' (fun i => fderiv ℝ ((fun x => Φ₀ x i) ∘ pull)) =
      receivingFirst H₀ (fun i => fderiv ℝ (terminalHistoryPhase data₀ pull i)) :=
    hFirst1.trans (congrArg (fun g => receivingFirst H₀ (fun i => fderiv ℝ (g i))) hPhi)
  have tbill := transport_bills hPlan hMain hScale hFirst bill.1 bill.2.1 bill.2.2.2
  have done := act slots cov (fun _ => initial) u v₀ s hu (inventoryHeight_smooth «D» hv) hi door T₀
    width p slope cap hp hs doors read tbill.1 tbill.2.1 center e (fun _ => ratio) below narrow heightSmall
  let equipped := {base with t:=(e:ℝ)/(p:ℝ), eOld:=cap}
  let aligned := alignNativeWindow equipped center e (slope*(e:ℝ)) held U K
  let register := withRegisteredNativeInvoice («N»:=criticalDim n) «D»
    (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held)
    z m raw ε (originalPaidCopyWeight core copies) pull aligned (fun _ => fund) (fun _ => p)
  have hReg : register = base := by
    change {aligned with plan := P_D', amplitudePrice := fun _ => fund, amplitudeWidth := fun _ => p} = base
    rw [hPlan]
    rfl
  let w_act := withNativeTangentLift (carriedTerminalWindow T₀ H₀ L₀ id id
    (terminalHistoryPhase data₀ pull) (terminalHistoryStrength data₀ cols₀ prior₀ p pull)
    (fun y => blockIndexIsometry room ((run₀ («D».beforePulse+1)).F (pull y))) base)
  let w_res := chartInstallWindowAt T₀ D' L_act axisPhase₀ size₀ lastMap₀ register
  have hWin : w_res = w_act :=
    carriedTerminalWindow_congr T₀ H₀ o pr tr pl hPhase hSize old hReg
  have obsK : ∀ y ∈ w_act.point '' w_act.observations, y ∈ K := by
    rintro _ ⟨y,hy,rfl⟩; exact hy
  have pairAct : w_act.Valid J K U (fun _ => initial) ∧ hist.Covers w_act := by
    apply done
    · intro i tag
      exact shrink_observations obsK (bill.2.2.1 i.val tag)
    · intro i
      exact shrink_observations obsK (tbill.2.2 i)
  have pair : w_res.Valid J K U (fun _ => initial) ∧ hist.Covers w_res :=
    transport_window_props hWin pairAct
  have covered : fees.Holds w_res :=
    FundedShapeCaps.ofNative_holds H₀ J «D».beforePulse (criticalDim n) mask proj price invRate
      slots cov p w_res rfl rfl (fun _ => rfl)
  exact ⟨base,pair.1,pair.2,covered⟩

/-- The metric-only form of the same chart election. -/
theorem elected_chart_installation_book (h₇ : 7≤n) (chart : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (he : chart ∈ IsManifold.maximalAtlas (IME n) ∞ M) (U K : Set (CriticalEmbedding.E n)) (compact : IsCompact K)
    (opened : IsOpen U) (obs : K ⊆ U) (into : U ⊆ chart.target) (J : ℕ)
    (hr : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (raw i)) (inj : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hsf : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (inner : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i) ⊆ Icc 0 1)
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | σ i x = 1} ∧ tsupport (σ i) ⊆ interior {x | ds i x = 1})
    (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight core copies) ε
      (chartPhi («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)))
    (held : ℝ) (hheld : 1 ≤ held)
    (phase : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ ((chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held).phase i))
    (pulse : ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held).pulsePhase)
    (upper lower price fund slot : ℝ) (positive : 0 < lower) (priced : 0 ≤ price) (pf : 0 < fund)
    (cov : chartEv («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) → ℝ) :
    ∃ hist : HistoryPrices, ∀ (o : Fin «D».beforePulse → ℝ) (pr tr initial : ℝ)
      (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
      (hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n:=n) f u)
      (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (p e : Installation.FiniteInstallationFamily.Scale) (slope cap : ℝ), (p:ℝ) ≤ 1 → 0 < slope →
      ∀ doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
        ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
        ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F,
        PrefixChartReadings (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held)
          (criticalHistoryColumns «D» h₇ (actualGraphColumns (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held) f u (inventoryHeight «D» height) s hi door weak (fun j x _ => fields.2.2.2.1 j x)))
          (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) chart U J width p (fun j => slope*(width j:ℝ)) (slope*(p:ℝ)) slope upper lower price cap →
        ElectedChartBills («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
          (held:=held) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (h₇:=h₇)
          (hu:=hu) (hv:=hv) (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (slope:=slope)
          (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) o pr tr slot cov initial →
        (e:ℝ)/(p:ℝ) ≤ (1+fund)⁻¹ → (e:ℝ) ≤ p → (e:ℝ) ≤ 1 → slope*(e:ℝ) ≤ 1 →
        ∀ center : CriticalEmbedding.E n,
          ElectedChartInstallation («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) (core:=core) (copies:=copies)
            (held:=held) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (e:=e) (cap:=cap) (h₇:=h₇)
            (hu:=hu) (hv:=hv) (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (slope:=slope)
            (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) o pr tr initial hist center := by
  have offer := elected_chart_component_book («D»:=«D») (seed:=seed) (B:=B) (spray:=spray) (q:=q)
    (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) h₇ chart he U K compact opened obs into J hr inj
    hsf hds hd outer inner layer core copies (@firsts) held hheld phase pulse upper lower price fund slot
    positive priced pf cov
  let hist := Exists.choose offer
  have offer1 := Exists.choose_spec offer
  let _fees := Exists.choose offer1
  have buy := Exists.choose_spec offer1
  refine ⟨hist,?_⟩
  intro o pr tr initial u height s hu hv hi door width p e slope cap hp hs doors chartPaid bill ratio below narrow small center
  have inst := buy o pr tr initial u height s hu hv hi door width p e slope cap hp hs
    doors chartPaid bill ratio below narrow small center
  let start := Exists.choose inst
  have hinst := Exists.choose_spec inst
  exact ⟨start,hinst.1,hinst.2.1⟩

def ElectedChartBillsOfEnergy
    {core : RetainedSite n («D».beforePulse+1) → Set M} {copies : ClosedCopyPrograms «D».name core d ds}
    {held : ℝ} {h₇ : 7≤n} {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    {U K : Set (CriticalEmbedding.E n)} {J : ℕ} {fund : ℝ}
    {u : M → ReferenceAmbient n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ}
    {hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u}
    {hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)}
    {door : ProjectionDoor (n:=n) f u}
    {width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale}
    {p : Installation.FiniteInstallationFamily.Scale} {slope : ℝ}
    {doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F}
    (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ)
    (slot : ℝ)
    (cov : chartEv («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) → ℝ)
    (initial : ℝ) : Prop :=
  let pull := (chart.symm : CriticalEmbedding.E n → M)
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  let F₀ := referenceGraph u v₀ s
  let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
  let up₀ := slope*(p:ℝ)
  let run₀ := realize (n:=n) data₀ cols₀ F₀ width α₀ p up₀
  let prior₀ := run₀ «D».beforePulse
  let hvalid₀ := actualGraphColumns_valid data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
    (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  let carry₀ := realize_carries data₀ cols₀ F₀ width α₀ p up₀ hvalid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark data₀ cols₀ F₀ prior₀ hvalid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let T₀ := terminalFourierChartData
    (SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed
      (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B energySpray q time₀) pull
  let L₀ := fun y : CriticalEmbedding.E n => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let size₀ := fun i : Fin («D».beforePulse+1) => paidHistoryStrength «D» σ held (fun x => (speed₀ x).val) i ∘ pull
  let pre₀ := ordinaryPrefix (n:=n) (data₀.inChart chart) (cols₀.inChart chart) (F₀ ∘ pull) width α₀ «D».beforePulse
  let post₀ := pulseStep (n:=n) (data₀.inChart chart) (cols₀.inChart chart) pre₀ p up₀
  let D' := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held) pull
  let P' := Endpoint.nativeInvoicePlan («N»:=criticalDim n) «D» z m raw pull ε (originalPaidCopyWeight core copies) D'
  let Φ₀ := chartPhi («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)
  chartBillsAt U K J p T₀ D' P' L₀ size₀ (fun i => (fun x => Φ₀ x i) ∘ pull)
    (fun i tag y => blockIndexIsometry (inventory_target_size «D») (post₀.read (fun x => graphHorizontalReader («D».beforePulse+1)
      (horizontalPolarReader f u door (pull x)) (if tag.1 then T₀.sinAccel i x tag.2 else T₀.cosAccel i x tag.2)) y))
    fund slot cov initial

/-- A single starting window records the price fields before alignment
at the chosen center. Its installed version uses the true late
Fourier table and the complete original funded invoice. -/
def ElectedChartInstallationOfEnergy
    {core : RetainedSite n («D».beforePulse+1) → Set M} {copies : ClosedCopyPrograms «D».name core d ds}
    {held : ℝ} {h₇ : 7≤n} {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    {U K : Set (CriticalEmbedding.E n)} {J : ℕ} {fund : ℝ}
    {u : M → ReferenceAmbient n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ}
    {hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u}
    {hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)}
    {door : ProjectionDoor (n:=n) f u}
    {width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale}
    {p e : Installation.FiniteInstallationFamily.Scale} {slope cap : ℝ}
    {doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F}
    (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : CriticalEmbedding.E n) : Prop :=
  let pull := (chart.symm : CriticalEmbedding.E n → M)
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  let F₀ := referenceGraph u v₀ s
  let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
  let up₀ := slope*(p:ℝ)
  let run₀ := realize (n:=n) data₀ cols₀ F₀ width α₀ p up₀
  let prior₀ := run₀ «D».beforePulse
  let hvalid₀ := actualGraphColumns_valid data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
    (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  let carry₀ := realize_carries data₀ cols₀ F₀ width α₀ p up₀ hvalid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark data₀ cols₀ F₀ prior₀ hvalid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let T₀ := terminalFourierChartData
    (SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed
      (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B energySpray q time₀) pull
  let L₀ := fun y : CriticalEmbedding.E n => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let axisPhase₀ := fun i : Fin («D».beforePulse+1) => Fin.lastCases data₀.pulsePhase data₀.phase i ∘ pull
  let size₀ := fun i : Fin («D».beforePulse+1) => paidHistoryStrength «D» σ held (fun x => (speed₀ x).val) i ∘ pull
  let physical₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let paid₀ := criticalHistoryColumns «D» h₇ cols₀
  let lastMap₀ := historyMap (n:=n) data₀ paid₀ physical₀ width α₀ p up₀ («D».beforePulse+1) ∘ pull
  let D' := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held) pull
  ∃ start : chartWin («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields),
    let equipped := {start with t:=(e:ℝ)/(p:ℝ), eOld:=cap}
    let aligned := alignNativeWindow equipped center e (slope*(e:ℝ)) held U K
    let register := withRegisteredNativeInvoice («N»:=criticalDim n) «D»
      (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held)
      z m raw ε (originalPaidCopyWeight core copies) pull aligned (fun _ => fund) (fun _ => p)
    let w := chartInstallWindowAt T₀ D' L₀ axisPhase₀ size₀ lastMap₀ register
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w

/-- Retain the seven physical packet bounds on the same installed starting window. -/
def ElectedShapeChartInstallationOfEnergy
    {core : RetainedSite n («D».beforePulse+1) → Set M} {copies : ClosedCopyPrograms «D».name core d ds}
    {held : ℝ} {h₇ : 7≤n} {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    {U K : Set (CriticalEmbedding.E n)} {J : ℕ} {fund : ℝ}
    {u : M → ReferenceAmbient n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ}
    {hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u}
    {hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)}
    {door : ProjectionDoor (n:=n) f u}
    {width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale}
    {p e : Installation.FiniteInstallationFamily.Scale} {slope cap : ℝ}
    {doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
      ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F}
    (fees : FundedShapeCaps) (o : Fin «D».beforePulse → ℝ) (pr tr : ℝ) (initial : ℝ) (hist : HistoryPrices)
    (center : CriticalEmbedding.E n) : Prop :=
  let pull := (chart.symm : CriticalEmbedding.E n → M)
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  let F₀ := referenceGraph u v₀ s
  let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
  let up₀ := slope*(p:ℝ)
  let run₀ := realize (n:=n) data₀ cols₀ F₀ width α₀ p up₀
  let prior₀ := run₀ «D».beforePulse
  let hvalid₀ := actualGraphColumns_valid data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
    (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  let carry₀ := realize_carries data₀ cols₀ F₀ width α₀ p up₀ hvalid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark data₀ cols₀ F₀ prior₀ hvalid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let T₀ := terminalFourierChartData
    (SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed
      (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B energySpray q time₀) pull
  let L₀ := fun y : CriticalEmbedding.E n => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let axisPhase₀ := fun i : Fin («D».beforePulse+1) => Fin.lastCases data₀.pulsePhase data₀.phase i ∘ pull
  let size₀ := fun i : Fin («D».beforePulse+1) => paidHistoryStrength «D» σ held (fun x => (speed₀ x).val) i ∘ pull
  let physical₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let paid₀ := criticalHistoryColumns «D» h₇ cols₀
  let lastMap₀ := historyMap (n:=n) data₀ paid₀ physical₀ width α₀ p up₀ («D».beforePulse+1) ∘ pull
  let D' := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held) pull
  ∃ start : chartWin («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields),
    let equipped := {start with t:=(e:ℝ)/(p:ℝ), eOld:=cap}
    let aligned := alignNativeWindow equipped center e (slope*(e:ℝ)) held U K
    let register := withRegisteredNativeInvoice («N»:=criticalDim n) «D»
      (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held)
      z m raw ε (originalPaidCopyWeight core copies) pull aligned (fun _ => fund) (fun _ => p)
    let w := chartInstallWindowAt T₀ D' L₀ axisPhase₀ size₀ lastMap₀ register
    w.Valid J K U (fun _ => initial) ∧ hist.Covers w ∧ fees.Holds w

/-- Purchase the six history prices before all three frequency ratios,
the responding graph, any chart center and all widths. The supplied
jet estimates are for the physical functions on the original chart. -/
theorem elected_chart_component_bookOfEnergy (h₇ : 7≤n) (chart : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (he : chart ∈ IsManifold.maximalAtlas (IME n) ∞ M) (U K : Set (CriticalEmbedding.E n)) (compact : IsCompact K)
    (opened : IsOpen U) (obs : K ⊆ U) (into : U ⊆ chart.target) (J : ℕ)
    (hr : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (raw i)) (inj : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hsf : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (inner : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i) ⊆ Icc 0 1)
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | σ i x = 1} ∧ tsupport (σ i) ⊆ interior {x | ds i x = 1})
    (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight core copies) ε
      (chartPhi («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)))
    (held : ℝ) (hheld : 1 ≤ held)
    (phase : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ ((chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held).phase i))
    (pulse : ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held).pulsePhase)
    (upper lower price fund slot : ℝ) (positive : 0 < lower) (priced : 0 ≤ price) (pf : 0 < fund)
    (cov : chartEv («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) → ℝ) :
    ∃ hist : HistoryPrices, ∃ fees : FundedShapeCaps, ∀ (o : Fin «D».beforePulse → ℝ) (pr tr initial : ℝ)
      (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
      (hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n:=n) f u)
      (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (p e : Installation.FiniteInstallationFamily.Scale) (slope cap : ℝ), (p:ℝ) ≤ 1 → 0 < slope →
      ∀ doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
        ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
        ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F,
        PrefixChartReadings (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held)
          (criticalHistoryColumns «D» h₇ (actualGraphColumns (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held) f u (inventoryHeight «D» height) s hi door weak (fun j x _ => fields.2.2.2.1 j x)))
          (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) chart U J width p (fun j => slope*(width j:ℝ)) (slope*(p:ℝ)) slope upper lower price cap →
        ElectedChartBillsOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q) (core:=core) (copies:=copies)
          (held:=held) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (h₇:=h₇)
          (hu:=hu) (hv:=hv) (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (slope:=slope)
          (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) o pr tr slot cov initial →
        (e:ℝ)/(p:ℝ) ≤ (1+fund)⁻¹ → (e:ℝ) ≤ p → (e:ℝ) ≤ 1 → slope*(e:ℝ) ≤ 1 →
        ∀ center : CriticalEmbedding.E n,
          ElectedShapeChartInstallationOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q) (core:=core) (copies:=copies)
            (held:=held) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (e:=e) (cap:=cap) (h₇:=h₇)
            (hu:=hu) (hv:=hv) (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (slope:=slope)
            (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) fees o pr tr initial hist center := by
  classical
  let pull := (chart.symm : CriticalEmbedding.E n → M)
  let room := inventory_target_size «D»
  let H₀ := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (fun _ => 1) 1 1 held) pull
  let invRate := 2^(J+1)*price*GlobalEmbedding.Continuation.slowInverseMajorant
    ((ordinaryReserves upper lower («D».beforePulse+1)).2^2)⁻¹ (2^(J+1)*((price : ℝ)^2)) (J+1)
  let program := ClosedCopyPrograms.partitions (I:=IME n) «D».name core d ds copies
  have available := indexed_funded_chart_window «D» room z m raw hr ρ sf θ d ds σ
    hsf hds hd outer inner layer program.choose (fun i => (program.choose_spec i).1) code C ε held hheld
    weight f inj weak (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    chart he K U compact opened obs into H₀ J upper lower price positive priced
    (@firsts) phase pulse (fun _ => fund) (fun _ => pf)
  let coef := Exists.choose available
  have coefSpec := Exists.choose_spec available
  let proj := Exists.choose coefSpec.2
  have projSpec := Exists.choose_spec coefSpec.2
  let mask := Exists.choose projSpec.2
  have act := Exists.choose_spec projSpec.2
  let slots := fun (_ : ↥H₀.residual) (_ : Bool × Fin 2) => slot
  let hist := explicitWindowPrices H₀ J «D».beforePulse (criticalDim n) mask coef proj price invRate slots cov
  let fees := FundedShapeCaps.ofNative H₀ J «D».beforePulse (criticalDim n) mask proj price invRate slots cov
  refine ⟨hist,fees,?_⟩
  intro o pr tr initial u height s hu hv hi door width p e slope cap hp hs doors chartPaid bill ratio below narrow heightSmall center
  let data₀ := chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held
  let v₀ := inventoryHeight «D» height
  let cols₀ := actualGraphColumns data₀ f u v₀ s hi door weak (fun j x _ => fields.2.2.2.1 j x)
  let F₀ := referenceGraph u v₀ s
  let α₀ := fun j : Fin «D».beforePulse => slope*(width j:ℝ)
  let up₀ := slope*(p:ℝ)
  let run₀ := realize (n:=n) data₀ cols₀ F₀ width α₀ p up₀
  let prior₀ := run₀ «D».beforePulse
  let hvalid₀ := actualGraphColumns_valid data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
    (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  let carry₀ := realize_carries data₀ cols₀ F₀ width α₀ p up₀ hvalid₀ doors «D».beforePulse
  let speed₀ := incomingPulseMark data₀ cols₀ F₀ prior₀ hvalid₀ carry₀ p
  let time₀ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed₀ x)
  let T₀ := terminalFourierChartData
    (SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed
      (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B energySpray q time₀) pull
  let L_act := fun y : CriticalEmbedding.E n => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let L₀ := fun y : CriticalEmbedding.E n => (blockIndexIsometry room).toLinearIsometry.comp
    (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
      (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y))
  let axisPhase₀ := fun i : Fin («D».beforePulse+1) => Fin.lastCases data₀.pulsePhase data₀.phase i ∘ pull
  let size₀ := fun i : Fin («D».beforePulse+1) => paidHistoryStrength «D» σ held (fun x => (speed₀ x).val) i ∘ pull
  let physical₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
  let paid₀ := criticalHistoryColumns «D» h₇ cols₀
  let lastMap₀ := historyMap (n:=n) data₀ paid₀ physical₀ width α₀ p up₀ («D».beforePulse+1) ∘ pull
  let D' := terminalDebitChartData (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held) pull
  let P_D' := Endpoint.nativeInvoicePlan («N»:=criticalDim n) «D» z m raw pull ε (originalPaidCopyWeight core copies) D'
  let P' := Endpoint.nativeInvoicePlan («N»:=criticalDim n) «D» z m raw pull ε (originalPaidCopyWeight core copies) H₀
  let mainPrice := nativeMainPrices H₀ p mask slots price proj J (criticalDim n) «D».beforePulse
  let base : chartWin («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) :=
    fundedChartWindow (Reg:=Register n) P' center e U K
      (slope*(e:ℝ)) ((e:ℝ)/(p:ℝ)) held cap price mainPrice
      (nativeTangentPrices (n:=n) p cov invRate) coef (fun _ => fund) p J
  have read := (critical_prefix_chart_readings «D» h₇ data₀ cols₀ u height s chart U J width p α₀ up₀ slope upper lower price cap).mp chartPaid
  have hsize := inner_history_chart_fields («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
    (ε:=ε) (ds:=ds) (σ:=σ) (weight:=weight) held pull cols₀ F₀ prior₀ p hvalid₀ carry₀
  let Φ₀ := chartPhi («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)
  have hPhase : axisPhase₀ = terminalHistoryPhase data₀ pull := by
    funext i y
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [axisPhase₀, terminalHistoryPhase, Function.comp_apply, Fin.lastCases_last]
    · simp only [axisPhase₀, terminalHistoryPhase, Function.comp_apply, Fin.lastCases_castSucc]
  have hPhi : (fun i : Fin («D».beforePulse+1) => (fun x => Φ₀ x i) ∘ pull) = terminalHistoryPhase data₀ pull :=
    hsize.1
  have hSize : size₀ = terminalHistoryStrength data₀ cols₀ prior₀ p pull := hsize.2
  have pl : L_act = L₀ := funext fun y =>
    congrArg (fun E => E.toLinearIsometry.comp
      (realizedTerminalSplit data₀ f u v₀ s hu (inventoryHeight_smooth «D» hv) hi door weak
        (fun j x _ => fields.2.2.2.1 j x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width α₀ p up₀ doors (pull y)))
      (inventoryGraphCoordinates_index «D» h₇)
  have old : lastMap₀ = fun y => blockIndexIsometry room ((run₀ («D».beforePulse+1)).F (pull y)) :=
    critical_chart_last_physical («D»:=«D») h₇ data₀ cols₀ u height s width α₀ p up₀ pull
  have hPlan : P_D' = P' := elected_chart_plan («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) pull (originalPaidCopyWeight core copies) o pr tr held
  have hMain1 : carriedMainPacket T₀ D' L_act id = carriedMainPacket T₀ H₀ L_act id :=
    carriedMainPacket_ratios T₀ H₀ o pr tr L_act
  have hMain : carriedMainPacket T₀ D' L_act id = carriedMainPacket T₀ H₀ L₀ id :=
    hMain1.trans (congrArg (fun Lx => carriedMainPacket T₀ H₀ Lx id) pl)
  have hScale1 : receivingScale D' (fun i y => terminalNamedAxis (L_act y) i) size₀ =
      receivingScale H₀ (fun i y => terminalNamedAxis (L_act y) i) size₀ :=
    receivingScale_ratios H₀ o pr tr (fun i y => terminalNamedAxis (L_act y) i) size₀
  have hScale : receivingScale D' (fun i y => terminalNamedAxis (L_act y) i) size₀ =
      receivingScale H₀ (fun i y => terminalNamedAxis (L₀ y) i) (terminalHistoryStrength data₀ cols₀ prior₀ p pull) := by
    refine hScale1.trans ?_
    rw [pl, hSize]
  have hFirst1 : receivingFirst D' (fun i => fderiv ℝ ((fun x => Φ₀ x i) ∘ pull)) =
      receivingFirst H₀ (fun i => fderiv ℝ ((fun x => Φ₀ x i) ∘ pull)) :=
    receivingFirst_ratios H₀ o pr tr (fun i => fderiv ℝ ((fun x => Φ₀ x i) ∘ pull))
  have hFirst : receivingFirst D' (fun i => fderiv ℝ ((fun x => Φ₀ x i) ∘ pull)) =
      receivingFirst H₀ (fun i => fderiv ℝ (terminalHistoryPhase data₀ pull i)) :=
    hFirst1.trans (congrArg (fun g => receivingFirst H₀ (fun i => fderiv ℝ (g i))) hPhi)
  have tbill := transport_bills hPlan hMain hScale hFirst bill.1 bill.2.1 bill.2.2.2
  have done := act slots cov (fun _ => initial) u v₀ s hu (inventoryHeight_smooth «D» hv) hi door T₀
    width p slope cap hp hs doors read tbill.1 tbill.2.1 center e (fun _ => ratio) below narrow heightSmall
  let equipped := {base with t:=(e:ℝ)/(p:ℝ), eOld:=cap}
  let aligned := alignNativeWindow equipped center e (slope*(e:ℝ)) held U K
  let register := withRegisteredNativeInvoice («N»:=criticalDim n) «D»
    (chartDebit («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) o pr tr held)
    z m raw ε (originalPaidCopyWeight core copies) pull aligned (fun _ => fund) (fun _ => p)
  have hReg : register = base := by
    change {aligned with plan := P_D', amplitudePrice := fun _ => fund, amplitudeWidth := fun _ => p} = base
    rw [hPlan]
    rfl
  let w_act := withNativeTangentLift (carriedTerminalWindow T₀ H₀ L₀ id id
    (terminalHistoryPhase data₀ pull) (terminalHistoryStrength data₀ cols₀ prior₀ p pull)
    (fun y => blockIndexIsometry room ((run₀ («D».beforePulse+1)).F (pull y))) base)
  let w_res := chartInstallWindowAt T₀ D' L_act axisPhase₀ size₀ lastMap₀ register
  have hWin : w_res = w_act :=
    carriedTerminalWindow_congr T₀ H₀ o pr tr pl hPhase hSize old hReg
  have obsK : ∀ y ∈ w_act.point '' w_act.observations, y ∈ K := by
    rintro _ ⟨y,hy,rfl⟩; exact hy
  have pairAct : w_act.Valid J K U (fun _ => initial) ∧ hist.Covers w_act := by
    apply done
    · intro i tag
      exact shrink_observations obsK (bill.2.2.1 i.val tag)
    · intro i
      exact shrink_observations obsK (tbill.2.2 i)
  have pair : w_res.Valid J K U (fun _ => initial) ∧ hist.Covers w_res :=
    transport_window_props hWin pairAct
  have covered : fees.Holds w_res :=
    FundedShapeCaps.ofNative_holds H₀ J «D».beforePulse (criticalDim n) mask proj price invRate
      slots cov p w_res rfl rfl (fun _ => rfl)
  exact ⟨base,pair.1,pair.2,covered⟩

/-- The metric-only form of the same chart election. -/
theorem elected_chart_installation_bookOfEnergy (h₇ : 7≤n) (chart : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (he : chart ∈ IsManifold.maximalAtlas (IME n) ∞ M) (U K : Set (CriticalEmbedding.E n)) (compact : IsCompact K)
    (opened : IsOpen U) (obs : K ⊆ U) (into : U ⊆ chart.target) (J : ℕ)
    (hr : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (raw i)) (inj : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hsf : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x = 1})
    (inner : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (σ i) ∧ range (σ i) ⊆ Icc 0 1)
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | σ i x = 1} ∧ tsupport (σ i) ⊆ interior {x | ds i x = 1})
    (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code (originalPaidCopyWeight core copies) ε
      (chartPhi («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)))
    (held : ℝ) (hheld : 1 ≤ held)
    (phase : ∀ i, ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ ((chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held).phase i))
    (pulse : ContMDiff (IME n) 𝓘(ℝ,ℝ) ∞ (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held).pulsePhase)
    (upper lower price fund slot : ℝ) (positive : 0 < lower) (priced : 0 ≤ price) (pf : 0 < fund)
    (cov : chartEv («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) → ℝ) :
    ∃ hist : HistoryPrices, ∀ (o : Fin «D».beforePulse → ℝ) (pr tr initial : ℝ)
      (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
      (hu : ContMDiff (IME n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
      (hv : ContMDiff (IME n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
      (hi : ∀ x, Injective (mfderiv (IME n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n:=n) f u)
      (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (p e : Installation.FiniteInstallationFamily.Scale) (slope cap : ℝ), (p:ℝ) ≤ 1 → 0 < slope →
      ∀ doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n)
        ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) j).F
        ((chartRun («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) held u height s hi door width p slope) (j+1)).F,
        PrefixChartReadings (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held)
          (criticalHistoryColumns «D» h₇ (actualGraphColumns (chartPaymentRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (σ:=σ) (weight:=weight) held) f u (inventoryHeight «D» height) s hi door weak (fun j x _ => fields.2.2.2.1 j x)))
          (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) chart U J width p (fun j => slope*(width j:ℝ)) (slope*(p:ℝ)) slope upper lower price cap →
        ElectedChartBillsOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q) (core:=core) (copies:=copies)
          (held:=held) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (h₇:=h₇)
          (hu:=hu) (hv:=hv) (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (slope:=slope)
          (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) o pr tr slot cov initial →
        (e:ℝ)/(p:ℝ) ≤ (1+fund)⁻¹ → (e:ℝ) ≤ p → (e:ℝ) ≤ 1 → slope*(e:ℝ) ≤ 1 →
        ∀ center : CriticalEmbedding.E n,
          ElectedChartInstallationOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q) (core:=core) (copies:=copies)
            (held:=held) (chart:=chart) (K:=K) (U:=U) (J:=J) (fund:=fund) (e:=e) (cap:=cap) (h₇:=h₇)
            (hu:=hu) (hv:=hv) (hi:=hi) (door:=door) (width:=width) (p:=p) (s:=s) (slope:=slope)
            (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (doors:=doors) o pr tr initial hist center := by
  have offer := elected_chart_component_bookOfEnergy («D»:=«D») (seed:=seed) (B:=B) (energySpray:=energySpray) (q:=q)
    (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) h₇ chart he U K compact opened obs into J hr inj
    hsf hds hd outer inner layer core copies (@firsts) held hheld phase pulse upper lower price fund slot
    positive priced pf cov
  let hist := Exists.choose offer
  have offer1 := Exists.choose_spec offer
  let _fees := Exists.choose offer1
  have buy := Exists.choose_spec offer1
  refine ⟨hist,?_⟩
  intro o pr tr initial u height s hu hv hi door width p e slope cap hp hs doors chartPaid bill ratio below narrow small center
  have inst := buy o pr tr initial u height s hu hv hi door width p e slope cap hp hs
    doors chartPaid bill ratio below narrow small center
  let start := Exists.choose inst
  have hinst := Exists.choose_spec inst
  exact ⟨start,hinst.1,hinst.2.1⟩

end Main

#print axioms elected_chart_component_book
#print axioms elected_chart_installation_book
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
