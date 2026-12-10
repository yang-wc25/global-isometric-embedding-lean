import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt
import CriticalEmbedding.Coefficients.NativeInvoiceGluing
import CriticalEmbedding.Coefficients.NativeCriticalGraphColumns

/-! Identify the early menu, integer rows, pulse readings and price data
with the terminal window of the responding graph. The ordinary and pulse
ratios may be chosen after the prices. -/

noncomputable section
set_option maxHeartbeats 2400000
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
open Endpoint Endpoint.InvoicePrimitives Incidence.ActualCopies DirectedMasterFunding

section ChartPrices

open Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.NewBatch09
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n d N : ℕ} {Ord Res Ax Mode Site Lab : Type*}

/- The two tables here are the unit-width tables in FundedShapeCaps.
The chart comparison concerns their actual six charges. -/
private abbrev Slots (N : ℕ) := (Fin 2 → Eu N) × (Fin 2 → Eu N)

private abbrev shapeSlotInsertion (side : Bool) (h : Fin 2) : Eu N →L[ℝ] Slots N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun (v : Eu N) => if side then (0,fun k => if h=k then v else 0) else (fun k => if h=k then v else 0,0)
    map_add' := by
      intro u v
      cases side <;> apply Prod.ext <;> funext k <;> by_cases eqn : h=k <;> simp [eqn]
    map_smul' := by
      intro c v
      cases side <;> apply Prod.ext <;> funext k <;> by_cases eqn : h=k <;> simp [eqn] }

private abbrev shapeHalfSlot (sine : Bool) : StrongDual ℝ (Eu n) →L[ℝ] Slots n :=
  let sharp := (InnerProductSpace.toDual ℝ (Eu n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  if sine then (-(2:ℝ)⁻¹) • (shapeSlotInsertion false 0).comp sharp
  else ((2:ℝ)⁻¹) • (shapeSlotInsertion true 0).comp sharp

private abbrev expandedMainPrices (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (r : {t : ℝ // 0<t})
    (mask : Label H → ℝ) (weakSlot : ↥H.residual → Bool × Fin 2 → ℝ) (C P : ℝ) (J N m : ℕ) :
    PacketPrices (Label H) where
  mask := mask
  transport :=
    let amt := (2:ℝ)^(J+1)*C*C
    Sum.elim (fun _ => P+((m+1:ℕ):ℝ)*amt) (fun _ => amt)
  accel := fun i => ∑ c : Bool × Fin 2, ‖shapeSlotInsertion (N:=N) c.1 c.2‖*
    Sum.elim weakSlot (fun (j : MasterEntry H) (c : Bool × Fin 2) => if c.1=false ∧ c.2=0 then
      |-(H.masterAmplitude*H.code j.1 j.2.2.1)| * C else 0) i c
  rMask := fun _ => r
  rTransport := fun _ => r
  rAccel := fun _ => r

private abbrev expandedTangentPrices (r : {t : ℝ // 0<t}) (R : MainPacket.Event Lab d → ℝ) (L : ℝ) :
    PacketPrices (MainPacket.Event Lab d) where
  mask := fun _ => 1
  transport := fun _ => L
  accel := fun o => ‖shapeHalfSlot (n:=n) (MainPacket.eventSine o)‖*R o
  rMask := fun _ => r
  rTransport := fun _ => r
  rAccel := fun _ => r

private abbrev coordinatePrices
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask coef : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ) :
    HistoryPrices :=
  let one : {t : ℝ // 0<t} := ⟨1,zero_lt_one⟩
  let main := expandedMainPrices H one mask slots C proj J N m
  let tang := expandedTangentPrices (n:=n) (d:=N) (Lab:=Label H) one cov inversePrice
  { main := ⟨max main.total 0,le_max_right _ _⟩
    tangent := ⟨max tang.total 0,le_max_right _ _⟩
    oldFirst := ⟨max C 0,le_max_right _ _⟩
    columnPositive := ⟨max C 0,le_max_right _ _⟩
    mainError := ⟨max (∑ i : Label H × Fin N,
      (coef i.1*main.mask i.1*main.accel i.1)*((2:ℝ)^J*main.transport i.1)) 0,le_max_right _ _⟩
    donorError := ⟨max ((2:ℝ)^J*C) 0,le_max_right _ _⟩ }

end ChartPrices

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
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

open CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin («D».beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "zeroTime" => (fun _ : M => (⟨0,by simp⟩ : Pulse))

variable (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Table" t:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "Debit" o:arg p:arg t:arg s:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "anchor" => Table zeroTime
local notation "reference" => Debit (fun _ => 1) 1 1 1
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Point" => Icc (materialPulseLower 4) (materialPulseUpper 4)
local notation "Ev" => MainPacket.Event (physicalTerminalLabels reference) (criticalDim n)

variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q}

local notation "N" => criticalDim n
local notation "Rows" => physicalTerminalLabels reference
local notation "Win" => Window (Register n) Rows (Fin «D».beforePulse) (Fin 2) n N N

/-- Only the three frequency ratios vary. In particular this
identifies the two finite label types, including their private copies. -/
theorem elected_chart_ratios (pull : Model → M) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ) :
    terminalDebitChartData (Debit o p t s) pull =
      {terminalDebitChartData (Debit (fun _ => 1) 1 1 s) pull with
        ordinaryRatio := o, pulseRatio := p, terminalRatio := t} := rfl

/-- The same material amplitudes and codes are used by the native
payment program and the Fourier debit. -/
theorem elected_chart_menu (pull : Model → M) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ) :
    let H := terminalDebitChartData (Debit o p t s) pull
    SiteCodeMenu.fromCode {H with residualMask := fun i => installedOptionalMask «D» sf ds i ∘ pull}
      (retainedTerminalTarget «D») (fun j => d j ∘ pull) (fundedReceiver «D».name) C
      (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))=H := rfl

/-- Registering the already elected Fourier table retains the original
four moved acceleration slots and all additive integer characters. -/
theorem elected_chart_rows (pull : Model → M) (pulse : M → Pulse) :
    let T := terminalFourierChartData (Table pulse) pull
    withElectedRows {T with slow := fun x => masterSlowMap (fundedTorusAxis n) raw (pull x)}
      Sigma.fst (@firstPublic n) (@secondPublic n) Installation.MasterSeparationWindow.register z.oldRows
      z.elementary = T := rfl

private theorem copy_plan_by_event {U V W : Type*} {d' : ℕ} (P Q : CopyPlan U V W d')
    (each : ∀ v c, P.scheme v c = Q.scheme v c ∧ P.partition v c = Q.partition v c ∧
      P.shiftFirst v c = Q.shiftFirst v c ∧ P.baseFirst v c = Q.baseFirst v c ∧
      P.stepFirst v c = Q.stepFirst v c) : P = Q := by
  have h₁ : P.scheme = Q.scheme := funext fun v => funext fun c => (each v c).1
  have h₂ : P.partition = Q.partition := funext fun v => funext fun c => (each v c).2.1
  have h₃ : P.shiftFirst = Q.shiftFirst := funext fun v => funext fun c => (each v c).2.2.1
  have h₄ : P.baseFirst = Q.baseFirst := funext fun v => funext fun c => (each v c).2.2.2.1
  have h₅ : P.stepFirst = Q.stepFirst := funext fun v => funext fun c => (each v c).2.2.2.2
  cases P
  cases Q
  dsimp only at h₁ h₂ h₃ h₄ h₅
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  cases h₅
  rfl

/-- Insertion of the actual terminal ratio does not change the charged
event or its copy partition. -/
theorem elected_chart_plan (pull : Model → M) (ψ : Group → Fin 2 → M → ℝ)
    (o : Fin «D».beforePulse → ℝ) (p t s : ℝ) :
    nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ (terminalDebitChartData (Debit o p t s) pull)=
      nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ (terminalDebitChartData (Debit (fun _ => 1) 1 1 s) pull) := by
  apply copy_plan_by_event
  intro v c
  cases v with
  | inl pair =>
    rcases pair with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,tag⟩
    cases i <;> cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | inr recvr =>
    rcases recvr with ⟨⟨i,h⟩,tag⟩
    cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The actual whole window, including tangent position and all donor
columns, reads the early mask, named coordinates and integer phases.
The starting window carries the displayed ratios in either expression. -/
theorem elected_chart_working_window (pull : Model → M) (pulse : M → Pulse)
    (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (phase size : Ax → M → ℝ) (physical : M → Target)
    (ψ : Group → Fin 2 → M → ℝ) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ)
    (fund : ℝ) (r : Installation.FiniteInstallationFamily.Scale) (start : Win) :
    let Ha := terminalDebitChartData (Debit (fun _ => 1) 1 1 s) pull
    let H := terminalDebitChartData (Debit o p t s) pull
    let T := terminalFourierChartData (Table pulse) pull
    let plan := nativeInvoicePlan («N»:=N) «D» z m raw pull ε ψ Ha
    let base := {start with plan:=plan,amplitudePrice:=fun _ => fund,amplitudeWidth:=fun _ => r}
    let actual := withRegisteredNativeInvoice («N»:=N) «D» (Debit o p t s) z m raw ε ψ pull start
      (fun _ => fund) (fun _ => r)
    jetWithNativeTangentLift (receiptCarriedWindow T H (fun y => L (pull y)) id id
      (fun i => phase i ∘ pull) (fun i => size i ∘ pull) (physical ∘ pull) actual)=
    jetWithNativeTangentLift (receiptCarriedWindow T Ha (fun y => L (pull y)) id id
      (fun i => phase i ∘ pull) (fun i => size i ∘ pull) (physical ∘ pull) base) := by
  intro Ha H T plan base actual
  let put : CopyPlan Ev (Fin «D».beforePulse) (Fin 2) n → Win :=
    fun P => {start with plan := P, amplitudePrice := fun _ => fund, amplitudeWidth := fun _ => r}
  have fixed : actual = base :=
    congrArg put (elected_chart_plan («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=σ)
      (weight:=weight) (weak:=weak) (fields:=fields) pull ψ o p t s)
  let R := fun y => L (pull y)
  let axes := fun (i : Ax) (y : Model) => fundedTerminalNamedAxis (R y) (id i)
  have mainEq : fundedCarriedMainPacket T H R id = fundedCarriedMainPacket T Ha R id := by
    unfold fundedCarriedMainPacket packet
    congr 1 <;> funext i <;> cases i <;> rfl
  have sizeEq : receivingScale H axes (fun i => size (id i) ∘ pull) =
      receivingScale Ha axes (fun i => size (id i) ∘ pull) := by
    funext a y
    rcases a with ⟨i,k⟩
    cases i <;> rfl
  have firstEq : receivingFirst H (fun i => fderiv ℝ (phase (id i) ∘ pull)) =
      receivingFirst Ha (fun i => fderiv ℝ (phase (id i) ∘ pull)) := by
    funext i y
    cases i <;> rfl
  rw [fixed]
  apply congrArg jetWithNativeTangentLift
  unfold receiptCarriedWindow
  rw [mainEq, sizeEq, firstEq]

/-- The six scalar prices charged to the history are fixed before
either the pulse or the terminal width is taken. -/
theorem elected_chart_price_book (pull : Model → M) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ)
    (J : ℕ) (mask coef : Rows → ℝ) (proj price inverse : ℝ)
    (slot : ↥(reference).residual → Bool × Fin 2 → ℝ) (cov : Ev → ℝ) :
    coordinatePrices (terminalDebitChartData (Debit o p t s) pull) J «D».beforePulse N
        mask coef proj price inverse slot cov =
      coordinatePrices (terminalDebitChartData (Debit (fun _ => 1) 1 1 s) pull) J «D».beforePulse N
        mask coef proj price inverse slot cov := rfl

local notation "siteTarget" => (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
private abbrev chartRecipe (c : ℝ) : Recipe M «D».beforePulse 4 := ({ (originalPulseRecipe «D» raw z m ρ θ ds ε c weight) with
  amplitude := fun i => physicalDonorWeight σ siteTarget c i.castSucc } : Recipe M «D».beforePulse 4)

local notation "heldData" c:arg => chartRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m)
  (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε) (weight:=weight) (σ:=σ) c

/-- On an arbitrary realized graph the normalized radial value appearing
in each selected event is the last entry of the actual history strength. -/
theorem inner_history_chart_fields {horizontal : ℕ} (strength : ℝ) (pull : Model → M)
    (cols : InitialColumns M (horizontal+(«D».beforePulse+1)) «D».beforePulse 4)
    (F : M → CriticalEmbedding.E (horizontal+(«D».beforePulse+1)))
    (st : State M (horizontal+(«D».beforePulse+1))) (rp : Installation.FiniteInstallationFamily.Scale)
    (valid : cols.Valid (n:=n) (heldData strength) F)
    (carry : Carries (n:=n) F st) :
    let data := heldData strength
    let speed := incomingPulseMark data cols F st valid carry rp
    let Φ := solvedScalarFamily (CoupledQuint.measuring pos «D».name siteTarget (paidSiteColor (n := n))) ds (fun x i =>
      restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
    (fun i : Ax => (fun x => Φ x i) ∘ pull) =
      (fun i : Ax => Fin.lastCases (data.pulsePhase ∘ pull) (fun j => data.phase j ∘ pull) i) ∧
    (fun i : Ax => (Fin.lastCases (fun x => (speed x).val)
       (fun j : Fin «D».beforePulse => physicalDonorWeight σ siteTarget strength j.castSucc) i : M → ℝ) ∘ pull) =
      (fun i : Ax => Fin.lastCases (fun y => data.pulseAmplitude (pull y) *
        ‖pulseK data cols st (pull y,(rp:ℝ)⁻¹ * data.pulsePhase (pull y))‖)
        (fun j => data.amplitude j ∘ pull) i) := by
  intro data speed Φ
  constructor
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last] <;> rfl
    · simp only [Fin.lastCases_castSucc] <;> rfl
  · funext i y
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last,Function.comp_apply]
      change (speed (pull y)).val=1*(speed (pull y)).val
      rw [one_mul]
    · simp only [Fin.lastCases_castSucc,Function.comp_apply] <;> rfl

/-- The last physical field in the price theorem is the literal old map
accepted by the native critical-dimensional correction entrance. -/
theorem critical_chart_last_physical (h₇ : 7≤n) {k : ℕ} (data : Recipe M «D».beforePulse k)
    (cols : InitialColumns M ((2*n-1)+(«D».beforePulse+1)) «D».beforePulse k)
    (u : M → Amb) (v : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
    (r : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (α : Fin «D».beforePulse → ℝ) (rp : Installation.FiniteInstallationFamily.Scale) (a : ℝ) (pull : Model → M) :
    let paid := criticalHistoryColumns «D» h₇ cols
    let old := Reference.referenceGraph u (inventoryHeight «D» v) s
    let actual := Reference.criticalGraphCoordinates n h₇ ∘ Reference.referenceGraph u v s
    let j := «D».beforePulse+1
    (historyMap (n:=n) data paid actual r α rp a j ∘ pull)=
      fun y => blockIndexIsometry (inventory_target_size (M:=M) (n:=n) (pos:=pos) «D») ((realize (n:=n) data cols old r α rp a j).F (pull y)) := by
  intro paid old actual j
  funext y
  have step := congrFun (critical_history_map «D» h₇ data cols u v s r α rp a j) (pull y)
  rw [inventoryGraphCoordinates_index «D» h₇] at step
  exact step

#print axioms elected_chart_working_window
#print axioms inner_history_chart_fields
#print axioms critical_chart_last_physical

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
