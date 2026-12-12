import CriticalEmbedding.Coefficients.NativeElectedEventJets
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance

/-! The full normalized derivative fee of every individual occurrence
in the installed copy plan. All chart, event, copy and payer indices
share a bound before the graph and terminal ratio are chosen. -/

noncomputable section
set_option maxHeartbeats 3200000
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
open Installation.FiniteInstallationFamily Endpoint Endpoint.InvoicePrimitives
open Incidence.ActualCopies DirectedMasterFunding


local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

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


local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Site" => RetainedSite n («D».beforePulse+1)

local notation "Point" => Icc (materialPulseLower 4) (materialPulseUpper 4)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels reference) (criticalDim n)


private local instance (j : ℕ) : Fintype (RetainedPlanePoint j) := Fintype.ofFinite _
private local instance (j : ℕ) (pj : 0<j) : Fintype (RetainedFlag (RetainedPlanePoint j) (oldRetainedLines j pj)) :=
  Fintype.ofFinite _

local notation "Scheme" => nativeFundedScheme (N := criticalDim n) «D» reference z m ε
variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}
variable {«ι» : Type*} [Finite «ι»]

variable (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "pieces" => originalPaidCopyWeight core copies
local notation "Share" => nativeFundedPartition (N := criticalDim n) «D» reference pieces

/-- A positive ceiling for a finite family, including an empty family. -/
private def finiteFee {A : Type*} [Fintype A] (f : A → ℝ) := 1+∑ i,|f i|

private theorem finiteFee_pos {A : Type*} [Fintype A] (f : A → ℝ) : 0<finiteFee f :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem abs_le_finiteFee {A : Type*} [Fintype A] (f : A → ℝ) (i : A) : |f i|≤finiteFee f :=
  (Finset.single_le_sum (s:=Finset.univ) (f:=fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- One strictly positive derivative fee for all the actual copies on
the selected numerical and material data. Its zero-order analogue is
the separate pre-held initial charge. -/
theorem elected_occurrence_jet_prices (J : ℕ) (e : «ι» → OpenPartialHomeomorph M Model)
    (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (K U : «ι» → Set Model) (hc : ∀ l,IsCompact (K l)) (ho : ∀ l,IsOpen (U l))
    (sub : ∀ l,K l⊆U l) (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ fund>(0:ℝ),∃ limit>(0:ℝ),limit≤1 ∧
    ∀ (base rp : Installation.FiniteInstallationFamily.Scale),(base:ℝ)≤limit → (rp:ℝ)≤base →
    ∀ {N m' : ℕ} (data : Recipe M m' 4),data.weight=weight → data.pulsePhase=φ →
    ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
      (valid : cols.Valid (n:=n) data F) (carry : Carries (n:=n) F st)
      (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (L : (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)) (l : «ι»),
    let p := incomingPulseMark data cols F st valid carry rp
    let pull := ((e l).symm : Model → M)
    let T := terminalFourierChartData (Table (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (p x))) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => jetHistoryStrength «D» σ strength (fun x => (p x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    let plan := nativeInvoicePlan (N:=criticalDim n) «D» z m raw pull ε pieces H
    ∀ i : plan.Entry,JetBudget J rp (U l) (K l)
      (plan.slowCharge (packet₀.amplitude (receivingScale H axes size)) i) fund := by
  classical
  letI := Fintype.ofFinite «ι»
  obtain ⟨A,posA,limit,hlim,hlim₁,events⟩ := elected_event_jet_prices (seed:=seed) (B:=B) (spray:=spray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) J e he K U hc ho sub chart φ hφ hsf hds hd marked
  let share := fun (j : Ev × Fin 2) (x : M) => (Share) j.1 j.2 x
  let read (l : «ι») (j : Ev × Fin 2) := share j ∘ ((e l).symm : Model → M)
  have smooth (j : Ev × Fin 2) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (share j) := by
    let program := ClosedCopyPrograms.partitions (I:=IM) «D».name core d ds copies
    exact native_funded_partition_smooth (N:=criticalDim n) «D» reference _ program.choose j.1 j.2
  have reg (l : «ι») (j : Ev × Fin 2) : ContDiffOn ℝ ∞ (read l j) (U l) :=
    ((smooth j).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
  choose price nn paid using fun l => jet_fixed_field_prices (read l) (K l) (U l) (hc l) (ho l) (sub l) (reg l) J
  let part (l : «ι») := finiteFee (price l)
  let coeff (j : (Σ o : Ev,Σ c : Fin 2,Fin ((Scheme) o c).count)) := ((Scheme) j.1 j.2.1).weight j.2.2
  let V := finiteFee coeff
  let fees (l : «ι») := V*((2:ℝ)^J*part l*A l)
  refine ⟨finiteFee fees,finiteFee_pos _,limit,hlim,hlim₁,?_⟩
  intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L l
    p foot T H axes size packet₀ plan i
  -- A change of ratios and pulse amplitude leaves both the payer names
  -- and the partition unchanged. Reduce the two dependent matches together.
  have agree := native_invoice_global_entries (N := criticalDim n) «D» (Debit o up rt strength) z m raw ε pieces foot
  -- The funded labels have the same indices at both debits. Expose the
  -- event constructors before comparing the two dependent match expressions.
  have fixed (v : Ev) (c : Fin 2) :
      nativeFundedScheme (N := criticalDim n) «D» (Debit o up rt strength) z m ε v c = (Scheme) v c ∧
      nativeFundedPartition (N := criticalDim n) «D» (Debit o up rt strength) pieces v c = (Share) v c := by
    cases v with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
      cases a <;> cases b <;> exact ⟨rfl,rfl⟩
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> exact ⟨rfl,rfl⟩
  have scheme (v : Ev) (k : Fin 2) : plan.scheme v k=(Scheme) v k :=
    (congrFun (congrFun agree.1 v) k).trans (fixed v k).1
  have sameScheme : plan.scheme i.1 i.2.1=(Scheme) i.1 i.2.1 := scheme i.1 i.2.1
  have walk (Z : Funding (Fin «D».beforePulse)) (h : Z=(Scheme) i.1 i.2.1) :
      ∀ k : Fin Z.count, |Z.weight k|≤V := by
    subst Z
    intro k
    exact abs_le_finiteFee coeff ⟨i.1,i.2.1,k⟩
  have hpart (evt : Ev) (c : Fin 2) : JetBudget J rp (U l) (K l) (plan.partition evt c) (part l) := by
    have name : plan.partition evt c=read l (evt,c) := by
      funext x
      exact (congrFun (agree.2 evt c) x).trans (congrFun (fixed evt c).2 (foot x))
    rw [name]
    exact (paid l rp (below.trans (narrow.trans hlim₁)) (U l) (K l) Subset.rfl Subset.rfl (evt,c)).le
      ((le_abs_self _).trans (abs_le_finiteFee (price l) (evt,c)))
  have amp := events base rp narrow below data hw ph cols F st valid carry o up rt strength L l
  have cost := (funded_occurrence_jet_price plan (packet₀.amplitude (receivingScale H axes size))
    (part l) (A l) (ho l) (sub l) hpart amp i).1
  have nnPrice : 0≤(2:ℝ)^J*part l*A l :=
    mul_nonneg (mul_nonneg (by positivity) (finiteFee_pos _).le) (posA l).le
  exact cost.le ((mul_le_mul_of_nonneg_right (walk _ sameScheme i.2.2) nnPrice).trans
    ((le_abs_self (fees l)).trans (abs_le_finiteFee fees l)))

section EnergyJets
variable {energySpray}
local notation "TableEnergy" t:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B energySpray q t
local notation "anchorEnergy" => TableEnergy zeroTime

/-- One strictly positive derivative fee for all the actual copies on
the selected numerical and material data. Its zero-order analogue is
the separate pre-held initial charge. -/
theorem elected_occurrence_jet_pricesOfEnergy (J : ℕ) (e : «ι» → OpenPartialHomeomorph M Model)
    (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (K U : «ι» → Set Model) (hc : ∀ l,IsCompact (K l)) (ho : ∀ l,IsOpen (U l))
    (sub : ∀ l,K l⊆U l) (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | σ j x=1}) :
    ∃ fund>(0:ℝ),∃ limit>(0:ℝ),limit≤1 ∧
    ∀ (base rp : Installation.FiniteInstallationFamily.Scale),(base:ℝ)≤limit → (rp:ℝ)≤base →
    ∀ {N m' : ℕ} (data : Recipe M m' 4),data.weight=weight → data.pulsePhase=φ →
    ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
      (valid : cols.Valid (n:=n) data F) (carry : Carries (n:=n) F st)
      (o : Fin «D».beforePulse → ℝ) (up rt strength : ℝ) (L : (∀ x : M,WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)) (l : «ι»),
    let p := incomingPulseMark data cols F st valid carry rp
    let pull := ((e l).symm : Model → M)
    let T := terminalFourierChartData (TableEnergy (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (p x))) pull
    let H := terminalDebitChartData (Debit o up rt strength) pull
    let axes := fun a y => fundedTerminalNamedAxis (L (pull y)) a
    let size := fun a y => jetHistoryStrength «D» σ strength (fun x => (p x).val) a (pull y)
    let packet₀ := fundedCarriedMainPacket T H (fun y => L (pull y)) id
    let plan := nativeInvoicePlan (N:=criticalDim n) «D» z m raw pull ε pieces H
    ∀ i : plan.Entry,JetBudget J rp (U l) (K l)
      (plan.slowCharge (packet₀.amplitude (receivingScale H axes size)) i) fund := by
  classical
  letI := Fintype.ofFinite «ι»
  obtain ⟨A,posA,limit,hlim,hlim₁,events⟩ := elected_event_jet_pricesOfEnergy (seed:=seed) (B:=B) (energySpray:=energySpray) (q:=q)
    (weight:=weight) (weak:=weak) (fields:=fields) J e he K U hc ho sub chart φ hφ hsf hds hd marked
  let share := fun (j : Ev × Fin 2) (x : M) => (Share) j.1 j.2 x
  let read (l : «ι») (j : Ev × Fin 2) := share j ∘ ((e l).symm : Model → M)
  have smooth (j : Ev × Fin 2) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (share j) := by
    let program := ClosedCopyPrograms.partitions (I:=IM) «D».name core d ds copies
    exact native_funded_partition_smooth (N:=criticalDim n) «D» reference _ program.choose j.1 j.2
  have reg (l : «ι») (j : Ev × Fin 2) : ContDiffOn ℝ ∞ (read l j) (U l) :=
    ((smooth j).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
  choose price nn paid using fun l => jet_fixed_field_prices (read l) (K l) (U l) (hc l) (ho l) (sub l) (reg l) J
  let part (l : «ι») := finiteFee (price l)
  let coeff (j : (Σ o : Ev,Σ c : Fin 2,Fin ((Scheme) o c).count)) := ((Scheme) j.1 j.2.1).weight j.2.2
  let V := finiteFee coeff
  let fees (l : «ι») := V*((2:ℝ)^J*part l*A l)
  refine ⟨finiteFee fees,finiteFee_pos _,limit,hlim,hlim₁,?_⟩
  intro base rp narrow below N m' data hw ph cols F st valid carry o up rt strength L l
    p foot T H axes size packet₀ plan i
  -- A change of ratios and pulse amplitude leaves both the payer names
  -- and the partition unchanged. Reduce the two dependent matches together.
  have agree := native_invoice_global_entries (N := criticalDim n) «D» (Debit o up rt strength) z m raw ε pieces foot
  -- The funded labels have the same indices at both debits. Expose the
  -- event constructors before comparing the two dependent match expressions.
  have fixed (v : Ev) (c : Fin 2) :
      nativeFundedScheme (N := criticalDim n) «D» (Debit o up rt strength) z m ε v c = (Scheme) v c ∧
      nativeFundedPartition (N := criticalDim n) «D» (Debit o up rt strength) pieces v c = (Share) v c := by
    cases v with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
      cases a <;> cases b <;> exact ⟨rfl,rfl⟩
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> exact ⟨rfl,rfl⟩
  have scheme (v : Ev) (k : Fin 2) : plan.scheme v k=(Scheme) v k :=
    (congrFun (congrFun agree.1 v) k).trans (fixed v k).1
  have sameScheme : plan.scheme i.1 i.2.1=(Scheme) i.1 i.2.1 := scheme i.1 i.2.1
  have walk (Z : Funding (Fin «D».beforePulse)) (h : Z=(Scheme) i.1 i.2.1) :
      ∀ k : Fin Z.count, |Z.weight k|≤V := by
    subst Z
    intro k
    exact abs_le_finiteFee coeff ⟨i.1,i.2.1,k⟩
  have hpart (evt : Ev) (c : Fin 2) : JetBudget J rp (U l) (K l) (plan.partition evt c) (part l) := by
    have name : plan.partition evt c=read l (evt,c) := by
      funext x
      exact (congrFun (agree.2 evt c) x).trans (congrFun (fixed evt c).2 (foot x))
    rw [name]
    exact (paid l rp (below.trans (narrow.trans hlim₁)) (U l) (K l) Subset.rfl Subset.rfl (evt,c)).le
      ((le_abs_self _).trans (abs_le_finiteFee (price l) (evt,c)))
  have amp := events base rp narrow below data hw ph cols F st valid carry o up rt strength L l
  have cost := (funded_occurrence_jet_price plan (packet₀.amplitude (receivingScale H axes size))
    (part l) (A l) (ho l) (sub l) hpart amp i).1
  have nnPrice : 0≤(2:ℝ)^J*part l*A l :=
    mul_nonneg (mul_nonneg (by positivity) (finiteFee_pos _).le) (posA l).le
  exact cost.le ((mul_le_mul_of_nonneg_right (walk _ sameScheme i.2.2) nnPrice).trans
    ((le_abs_self (fees l)).trans (abs_le_finiteFee fees l)))

end EnergyJets

#print axioms elected_occurrence_jet_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
