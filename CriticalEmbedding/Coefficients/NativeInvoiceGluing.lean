import CriticalEmbedding.Endpoint.NativeFinalMaterialAssembly

/-!
# The original funded invoice as one global material table

The combinatorial funding and partition below use exactly the old-pair,
master-pair and receiver entries of the installed invoice.  The private
potentials are selected once before any chart.  Their chart derivatives
read the original plan, so the resulting global terminal correction and
every local installed window use the same coefficients.

All indexing depends only on the original finite debit sets.  No point
of the manifold is required by the definitions.  The proof that the
global private potentials exist treats the empty manifold explicitly.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace CriticalEmbedding.Endpoint

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper
open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget.InstalledPacket Installation.ElectedHarmonics Stress
open Convergence Convergence.Smoothing
open scoped Classical ContDiff BigOperators Topology AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

attribute [local instance] Coefficients.FlagStarRows.rewrittenPlaneFintype
  Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [IsManifold (IM n) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos) {Ord : Type*} {Nmin : Fin 2 → ℕ}

local notation "Axis" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "Debit" => SlowDebit.FourPartData Ord (OldLabel n) Axis (PublicMode n) Site M

/-- The funding recipe of the literal installed plan, before choosing a
material chart.  A diagonal keeps its tangent contribution and has no
paid occurrences; a mixed old/master pair uses the unused recipe. -/
def nativeFundedScheme (H : Debit) (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (ε : ℝ) : MainPacket.Event (physicalTerminalLabels H) N → Fin 2 → Funding (Fin «D».beforePulse)
  | .inl (((.inl a,h),(.inl b,k)),ch), _ =>
      residualScheme «D» z a.val b.val (leftHarmonic h) (rightHarmonic k ch)
  | .inl (((.inr a,h),(.inr b,k)),ch), c =>
      primaryPairFunding «D» choices a.2.2.1.val.1
        (primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2))
        (primaryEquiv (count n) (b.2.2.1.val.2,b.2.2.2))
        (leftHarmonic h) (rightHarmonic k ch) c
  | .inl _, _ => .unused
  | .inr ((.inl _,_),_), _ => .unused
  | .inr ((.inr a,_),_), c =>
      .measuring ε (receiverFiveNames «D» a.2.1.val
        (primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2)) c)

/-- Each event retains the two pieces of its original paid group.  The
old pair and the diagonal use their designated sole copy. -/
def nativeFundedPartition (H : Debit) (pieces : Group → Fin 2 → M → ℝ) :
    MainPacket.Event (physicalTerminalLabels H) N → Fin 2 → M → ℝ
  | .inl (((.inl _,_),(.inl _,_)),_), c => fun _ => if c=0 then 1 else 0
  | .inl (((.inr a,_),(.inr b,_)),_), c => fun x =>
      primaryPairPartition a.2.2.1.val.1
        (primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2))
        (primaryEquiv (count n) (b.2.2.1.val.2,b.2.2.2)) c
        (fun bank j copy => pieces (bank,.inr j) copy x)
  | .inl _, _ => fun _ => 0
  | .inr ((.inl _,_),_), _ => fun _ => 0
  | .inr ((.inr a,_),_), c =>
      pieces (fundedReceiver «D».name (retainedTerminalTarget «D» a.2.1.val),
        .inl (primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2),paidSiteColor a.2.1.val)) c

/-- Equality is with the actual charted invoice.  Both the funding
recipe and its partition are independent of the chosen pullback. -/
theorem native_invoice_global_entries (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) (pull : Eu n → M) :
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
    plan.scheme=nativeFundedScheme (N:=N) «D» H z choices ε ∧
      ∀ o c, plan.partition o c=nativeFundedPartition (N:=N) «D» H pieces o c ∘ pull := by
  intro plan
  constructor
  · funext o c
    cases o with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
      cases a <;> cases b <;> rfl
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> rfl
  · intro o c
    funext x
    cases o with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
      cases a <;> cases b <;> rfl
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> rfl

/-- Smoothness of every original copy follows from smoothness of the
fixed two-copy partition.  No condition on an event being active is
needed, so this also covers support transitions and diagonal copies. -/
theorem native_funded_partition_regular (H : Debit) (pieces : Group → Fin 2 → M → ℝ)
    (smooth : ∀ g c, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (pieces g c))
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (nativeFundedPartition (N:=N) «D» H pieces o c) := by
  cases o with
  | inr p =>
    rcases p with ⟨⟨a,h⟩,tag⟩
    cases a with
    | inl a => exact contMDiff_const
    | inr a => exact smooth _ _
  | inl p =>
    rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
    cases a with
    | inl a =>
      cases b <;> exact contMDiff_const
    | inr a =>
      cases b with
      | inl b => exact contMDiff_const
      | inr b =>
        let i := primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2)
        let j := primaryEquiv (count n) (b.2.2.1.val.2,b.2.2.2)
        change ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun x =>
          primaryPairPartition a.2.2.1.val.1 i j c (fun bank t copy => pieces (bank,.inr t) copy x))
        by_cases lt : i < j
        · simp only [primaryPairPartition, dif_pos lt]
          exact smooth (a.2.2.1.val.1, .inr ⟨(i,j),lt⟩) c
        by_cases gt : j < i
        · simp only [primaryPairPartition, dif_neg lt, dif_pos gt]
          exact smooth (a.2.2.1.val.1, .inr ⟨(j,i),gt⟩) c
        · simp only [primaryPairPartition, dif_neg lt, dif_neg gt]
          exact contMDiff_const

/-- Direct consumer of the protected partitions selected before the
later coefficient fields.  The covered sets may be empty. -/
theorem native_funded_partition_smooth (H : Debit) (U : Group → Set M)
    (pieces : ∀ g, SmoothPartitionOfUnity (Fin 2) (IM n) M (U g))
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞
      (nativeFundedPartition (N:=N) «D» H (fun g d x => pieces g d x) o c) :=
  native_funded_partition_regular «D» H _ (fun g d => (pieces g d).contMDiff) o c

/-- Select the original private scalar potentials once for all charts.
Only the finite labels of the debit enter the existing registered-copy
construction.  The empty case is handled without choosing a base point. -/
theorem native_global_copy_potentials (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) :
    ∀ (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2),
      ∃ shift step : M → ℝ,
        ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ shift ∧ ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ step ∧
        ∀ (pull : Eu n → M) (x : Eu n),
          let plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
          plan.shiftFirst o c x=fderiv ℝ (shift ∘ pull) x ∧
            plan.stepFirst o c x=fderiv ℝ (step ∘ pull) x := by
  classical
  by_cases inhabited : Nonempty M
  · let fixed : Eu n → M := fun _ => Classical.choice inhabited
    exact native_registered_copy_potentials «D» z choices raw smooth (terminalDebitChartData H fixed) ε pieces
  · intro o c
    refine ⟨fun _ => 0,fun _ => 0,contMDiff_const,contMDiff_const,?_⟩
    intro pull x
    exact (inhabited ⟨pull x⟩).elim

/-- First private potential of the original funded invoice.  The choice
is shared by every local material chart. -/
def nativeFundedShift (H : Debit) (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε : ℝ) (pieces : Group → Fin 2 → M → ℝ)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) : M → ℝ :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose

/-- Private step of the same event and copy, paired with its previously
selected shift potential. -/
def nativeFundedStep (H : Debit) (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε : ℝ) (pieces : Group → Fin 2 → M → ℝ)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) : M → ℝ :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose_spec.choose

theorem native_funded_shift_smooth (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (nativeFundedShift (N:=N) «D» H z choices raw smooth ε pieces o c) :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose_spec.choose_spec.1

theorem native_funded_step_smooth (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (nativeFundedStep (N:=N) «D» H z choices raw smooth ε pieces o c) :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose_spec.choose_spec.2.1

/-- Both private rows are the chart derivatives of the same selected
global potentials, including in inactive and zero-length entries. -/
theorem native_funded_private_read (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) (pull : Eu n → M)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) (x : Eu n) :
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
    plan.shiftFirst o c x=fderiv ℝ (nativeFundedShift (N:=N) «D» H z choices raw smooth ε pieces o c ∘ pull) x ∧
      plan.stepFirst o c x=fderiv ℝ (nativeFundedStep (N:=N) «D» H z choices raw smooth ε pieces o c ∘ pull) x :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose_spec.choose_spec.2.2 pull x

variable {W : M → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The global table used by the final installed map: actual event
amplitudes and angles, true donor columns, and the globally selected
private potentials of the original native plan. -/
def nativeFundedMaterials (H : Debit) (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε : ℝ) (pieces : Group → Fin 2 → M → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M W)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (phase strength : Axis → M → ℝ) :
    TerminalReceiverMaterials (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) M n N N :=
  terminalCarriedMaterials T H L id id phase strength
    (nativeFundedScheme (N:=N) «D» H z choices ε) (nativeFundedPartition (N:=N) «D» H pieces)
    (nativeFundedShift (N:=N) «D» H z choices raw smooth ε pieces)
    (nativeFundedStep (N:=N) «D» H z choices raw smooth ε pieces)

/-- Register the original invoice in an existing window.  The dependent
occurrence prices are supplied for exactly this plan and no other one. -/
def withRegisteredNativeInvoice (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) (pull : Eu n → M)
    (start : Window (Register n) (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) n N N)
    (payScale : (nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)).Entry → ℝ)
    (payWidth : (nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)).Entry → Installation.TerminalMetricBudget.Scale) :
    Window (Register n) (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) n N N :=
  { start with
    plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
    amplitudePrice := payScale
    amplitudeWidth := payWidth }

/-- The global funded table reads the literal carried window in the
chosen chart.  Its old map and receiver columns are installed once;
the funding, partition, event rows and private firsts all agree. -/
theorem native_funded_materials_read (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M W)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (phase strength : Axis → M → ℝ)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Register n → ℝ) ∞ T.slow)
    (ph : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (phase i))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (inside : U⊆e.target) (F : M → Eu N)
    (start : Window (Register n) (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) n N N)
    (payScale : (nativeInvoicePlan (N:=N) «D» z choices raw (e.symm : Eu n → M) ε pieces
      (terminalDebitChartData H (e.symm : Eu n → M))).Entry → ℝ)
    (payWidth : (nativeInvoicePlan (N:=N) «D» z choices raw (e.symm : Eu n → M) ε pieces
      (terminalDebitChartData H (e.symm : Eu n → M))).Entry → Installation.TerminalMetricBudget.Scale) :
    let pull := (e.symm : Eu n → M)
    let registered := withRegisteredNativeInvoice (N:=N) «D» H z choices raw ε pieces pull start payScale payWidth
    let w := withNativeTangentLift (carriedTerminalWindow (terminalFourierChartData T pull)
      (terminalDebitChartData H pull) (fun x => L (pull x)) id id
      (fun i => phase i ∘ pull) (fun i => strength i ∘ pull) (F ∘ pull) registered)
    (nativeFundedMaterials (N:=N) «D» H z choices raw smooth ε pieces T L phase strength).Reads w e U := by
  intro pull registered w
  apply terminal_carried_material_reads T H L id id phase strength
    (nativeFundedScheme (N:=N) «D» H z choices ε) (nativeFundedPartition (N:=N) «D» H pieces)
    (nativeFundedShift (N:=N) «D» H z choices raw smooth ε pieces)
    (nativeFundedStep (N:=N) «D» H z choices raw smooth ε pieces) slow ph
    (native_funded_shift_smooth «D» H z choices raw smooth ε pieces)
    (native_funded_step_smooth «D» H z choices raw smooth ε pieces) e he U inside F registered
  · exact (native_invoice_global_entries (N:=N) «D» H z choices raw ε pieces pull).1
  · intro o c x hx
    exact congrFun ((native_invoice_global_entries (N:=N) «D» H z choices raw ε pieces pull).2 o c) x
  · intro o c x hx
    exact (native_funded_private_read (N:=N) «D» H z choices raw smooth ε pieces pull o c x).1
  · intro o c x hx
    exact (native_funded_private_read (N:=N) «D» H z choices raw smooth ε pieces pull o c x).2

#print axioms native_invoice_global_entries
#print axioms native_funded_partition_smooth
#print axioms native_global_copy_potentials
#print axioms native_funded_materials_read

end CriticalEmbedding.Endpoint
