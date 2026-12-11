import CriticalEmbedding.Coefficients.NativeFundedShapeJetWindow
import CriticalEmbedding.Coefficients.NativeElectedWindowCoordinates
import CriticalEmbedding.Coefficients.NativeFundedWindowPosition
import CriticalEmbedding.SignedPencils.P04.NativeSampledStressWindow

/-! A fixed zero-pulse table prices the original chosen Fourier family
on a material chart. All later present pulse slices have the same weighted
two-mode energy. The final map in the estimate is the literal installed
sum with its registered invoice. -/

noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096
set_option Elab.async false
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

open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
open CriticalEmbedding.Reference NewBatch01 NewBatch06 NewBatch09 Correction.Phase1
  Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance electedJetEuMapNorm {n q : ℕ} : NormedAddCommGroup (Eu n →L[ℝ] Eu q) := inferInstance
private local instance electedJetEuMapSpace {n q : ℕ} : NormedSpace ℝ (Eu n →L[ℝ] Eu q) := inferInstance
private local instance electedJetHeldShapeNorm {n q : ℕ} : NormedAddCommGroup (HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance electedJetHeldShapeSpace {n q : ℕ} : NormedSpace ℝ (HeldShapeTensor n q) := inferInstance
private local instance electedJetStressMapNorm {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (S →L[ℝ] Eu q) := inferInstance
private local instance electedJetStressMapSpace {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (S →L[ℝ] Eu q) := inferInstance
private local instance electedJetReadOpNorm {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (HeldShapeTensor n q →L[ℝ] S →L[ℝ] Eu q) :=
  ContinuousLinearMap.toNormedAddCommGroup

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

variable {h : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))
private abbrev shapeJetChartPull (u : OpenPartialHomeomorph M (CriticalEmbedding.E n)) : CriticalEmbedding.E n → M := u.symm
local notation "pull" => shapeJetChartPull e
local notation "T₀" => terminalFourierChartData anchor pull
local notation "H₀" => terminalDebitChartData reference pull
local notation "H" o:arg p:arg t:arg c:arg => Debit o p t c
local notation "localT" φ:arg => terminalFourierChartData (Table φ) pull
local notation "localH" o:arg p:arg t:arg c:arg => terminalDebitChartData (H o p t c) pull
local notation "Shape" => S →L[ℝ] CriticalEmbedding.E h

/-- One smooth material slow map pays all integer combinations,
including the signed pair rows in the tangent and donor corrections. -/
theorem funded_shape_reference_phases (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (he : e∈IsManifold.maximalAtlas IM ∞ M) (U : Set Model) (target : U⊆e.target) :
    (∀ i,ContDiffOn ℝ ∞ (materialPhase T₀ H₀ i) U) ∧
      ∀ evt,ContDiffOn ℝ ∞ (materialEventPhase T₀ H₀ evt) U := by
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (anchor).slow :=
    masterSlowMap_smooth (fundedTorusAxis n) raw hf
  have row (k : Register n → ℤ) :
      ContDiffOn ℝ ∞ (fun y => (T₀).physicalReading 1 y k) U := by
    have coord (j : Register n) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => (anchor).slow x j) :=
      (contMDiff_pi_module_iff.mp slow) j
    have rd : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((anchor).read k) :=
      by
        change ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => ∑ j : Register n, (k j : ℝ) * (anchor).slow x j)
        apply ContMDiff.sum
        intro j _
        exact (show ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun _ : M => (k j : ℝ)) from contMDiff_const).mul (coord j)
    have readOn : ContDiffOn ℝ ∞ ((anchor).read k ∘ pull) U :=
      ((rd.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono target
    change ContDiffOn ℝ ∞ (fun y => (anchor).read k (pull y)/1) U
    simp only [div_one]
    exact readOn
  refine ⟨fun i => row (baseRow T₀ H₀ i),?_⟩
  intro evt
  unfold materialEventPhase
  exact row _

/-- The raw normal parameter is unchanged. Its four physical
accelerations have the anchor energy at every material point for
every reading of the actual pulse. -/
theorem funded_shape_anchor_energy (time : M→Pulse) :
    (T₀).PreservesEnergy (localT time).cosAccel (localT time).sinAccel := by
  intro l y
  let energy (v : M→Pulse) := ∑ i : Fin 2,
    (‖(localT v).cosAccel l y i‖^2+‖(localT v).sinAccel l y i‖^2)/(TerminalFourierData.harmonicOrder i : ℝ)^2
  have unit (v : M→Pulse) : (1/2:ℝ)*energy v=(1:ℝ)^2 :=
    SliceCoordinates.electedSliceColumn_energy «D» raw z m ρ sf θ d ds ε δ C code ord₄ Radius B spray q v l (pull y)
  change energy time=energy zeroTime
  linarith only [unit time,unit zeroTime]

variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))

/-- Cash a common chart receipt on the same registered window as the
physical map and its complete old frame. The received chart phases,
menu, slow fields and displacements are recomputed from the chosen
raw and the original four-part installation. -/
def ElectedShapeChartRoom (J : ℕ) (K U : Set Model) (init radius held : ℝ)
    (hist : ShapePrices) (η δlate : ℝ) : Prop :=
  ∀ (o : Fin «D».beforePulse→ℝ) (pr tr : ℝ) (time : M→Pulse) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
    (phase strength : Ax→M→ℝ) (pieces : Group→Fin 2→M→ℝ) (pre : M→Target),
  let T := Table time
  let data := H o pr tr held
  let plan := nativeInvoicePlan («N»:=N) «D» z m raw pull ε pieces (localH o pr tr held)
  let materials := nativeFundedMaterials («N»:=N) «D» data z m raw rawSmooth ε pieces T L phase strength
  ∀ (start : Win) (fund : plan.Entry→ℝ) (width : plan.Entry→Installation.TerminalMetricBudget.Scale) (V obs : Set Model),
  let paid := withRegisteredNativeInvoice («N»:=N) «D» data z m raw ε pieces pull start fund width
  let w := workingShapeWindow (jetWithNativeTangentLift (receiptCarriedWindow
    (localT time) (localH o pr tr held) (fun y => L (pull y)) id id
    (fun i => phase i ∘ pull) (fun i => strength i ∘ pull) (pre ∘ pull) paid)) V obs
  ∀ (frame : OldFrame n N h) (A : ℝ),
    w.C=held → w.μ=A*tr → w.μ≤η → w.eOld+w.t+w.μ≤δlate →
    ShapeInputs J K U (fun _ => init) hist w frame →
    ContMDiff IM 𝓘(ℝ,Target) ∞ pre → (∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) pre x)) →
    (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (phase i)) →
    IsOpen start.domain → MapsTo start.point start.domain e.target → V⊆start.domain →
    let Fout := terminalInstalledMap T data (fun x => fundedTerminalWeakReader (L x))
      (fun i x => fundedTerminalNamedAxis (L x) i) materials pre w.scale w.μ held
    let f := nativePosition (Fout ∘ pull) w.center w.scale
    let shape := physicalMaterialShapeRow j w.μ f (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
    let model := terminalModelShape j w frame
    ∀ y∈obs, DifferentiableAt ℝ shape y ∧ DifferentiableAt ℝ model y ∧
      dist (physicalShapeJetAt shape y) (physicalShapeJetAt model y)<radius/2 ∧
      ∀ ref : (Shape) × (Model →L[ℝ] (Shape)),dist (physicalShapeJetAt model y) ref ≤ radius/4 →
        dist (physicalShapeJetAt shape y) ref < 3*radius/4

local notation "Room" J:arg K:arg U:arg init:arg radius:arg c:arg hist:arg η:arg late:arg => ElectedShapeChartRoom
  («D»:=«D») (spray:=spray) (q:=q) (seed:=seed) (σ:=σ) (weight:=weight) (weak:=weak)
  (fields:=fields) (h:=h) j e rawSmooth J K U init radius c hist η late

/-- The strength threshold is selected before the local frame prices,
incoming speed and graph. Fixed ratios and the graph are absent from
the two reference phase hypotheses and the equal-energy argument. -/
theorem exists_elected_shape_chart_room (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (J : ℕ) (hJ : 1≤J) (K U : Set Model) (compact : IsCompact K) (opened : IsOpen U)
    (sub : K⊆U) (target : U⊆e.target) (init radius : ℝ) (hi : 0 ≤ init) (hr : 0<radius) :
    ∃ cmin≥(1:ℝ), ∀ held≥cmin, ∀ hist : ShapePrices, ∃ η>(0:ℝ), ∃ δlate>(0:ℝ),
      Room J K U init radius held hist η δlate := by
  have reg := funded_shape_reference_phases (seed:=seed) (spray:=spray) (q:=q) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) e rawSmooth he U target
  obtain ⟨cmin,one,buy⟩ := exists_funded_realized_jet_room (m:=«D».beforePulse) (q:=h)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) J hJ j T₀ H₀ (fun _ => init)
    K U compact opened sub reg.1 reg.2 (fun _ => hi) radius hr
  refine ⟨cmin,one,?_⟩
  intro held large hist
  obtain ⟨η,hη,δlate,hδ,run⟩ := buy held large hist
  refine ⟨η,hη,δlate,hδ,?_⟩
  intro o pr tr time L phase strength pieces pre T data plan materials start fund width V obs paid w
    frame A same amount small late inputs smooth imm phases startOpen starts inside Fout f shape model
  let Hc := localH o pr tr held
  let Tc := localT time
  have preserve := funded_shape_anchor_energy («D»:=«D») (seed:=seed) (spray:=spray) (q:=q) e time
  have fromWindow := run Hc.ordinaryWeight Hc.pulseAmplitude Hc.pulseEnergy o pr tr
    Tc.cosAccel Tc.sinAccel preserve paid (fun y => L (pull y)) id id (fun i => phase i ∘ pull)
    (fun i => strength i ∘ pull) (pre ∘ pull) V obs frame A same amount small late inputs
  let shift := (w.scale:ℝ)⁻¹ • (Fout-pre) (pull w.center)
  have pos := funded_window_position («N»:=N) (W:=fun x : M => Nrm x) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ε:=ε)
    data T rawSmooth L phase strength pieces pre e start fund width he e.target e.open_target
    Subset.rfl smooth imm (masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth) phases
    w.scale w.μ held rfl rfl same startOpen starts
  exact fromWindow f shift (fun y hy => pos.2.2 (inside hy))

theorem ElectedShapeChartRoom.shrink {J : ℕ} {K U : Set Model} {init radius held : ℝ}
    {hist : ShapePrices} {η δlate η' δ' : ℝ} (given : Room J K U init radius held hist η δlate)
    (ampCap : η'≤η) (lateCap : δ'≤δlate) : Room J K U init radius held hist η' δ' := by
  intro o pr tr time L phase strength pieces pre T data plan materials start fund width V obs paid w
    frame A same amount small late
  exact given o pr tr time L phase strength pieces pre start fund width V obs frame A
    same amount (small.trans ampCap) (late.trans lateCap)

private theorem electedJetPositiveFloor {α : Type*} (a : α → ℝ) (ha : ∀ i,0 < a i)
    (u : Finset α) : ∃ c > (0:ℝ), ∀ i ∈ u,c ≤ a i := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i u _ ih =>
    obtain ⟨c,hc,le⟩ := ih
    refine ⟨min (a i) c,lt_min (ha i) hc,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (le k h)

local notation "atlasRoom" e:arg J:arg K:arg U:arg init:arg radius:arg held:arg hist:arg η:arg late:arg => ElectedShapeChartRoom
  («D»:=«D») (spray:=spray) (q:=q) (seed:=seed) (σ:=σ) (weight:=weight) (weak:=weak)
  (fields:=fields) (h:=h) j e rawSmooth J K U init radius held hist η late

/-- Choose one strength for the entire original finite atlas. The
subsequent two bounds are common to every chart and its entire
observation set, even if the atlas is empty. -/
theorem exists_elected_shape_atlas_room {«ι» : Type*} [Fintype «ι»]
    (chart : «ι»→OpenPartialHomeomorph M Model) (he : ∀ i,chart i∈IsManifold.maximalAtlas IM ∞ M)
    (J : ℕ) (hJ : 1≤J) (K U : «ι»→Set Model) (compact : ∀ i,IsCompact (K i))
    (opened : ∀ i,IsOpen (U i)) (sub : ∀ i,K i⊆U i) (target : ∀ i,U i⊆(chart i).target)
    (init radius : «ι»→ℝ) (hi : ∀ i, 0 ≤ init i) (hr : ∀ i,0<radius i) :
    ∃ Cmin≥(1:ℝ), ∀ held≥Cmin, ∀ hist : «ι»→ShapePrices, ∃ η>(0:ℝ), ∃ δlate>(0:ℝ),
      ∀ i,atlasRoom (chart i) J (K i) (U i) (init i) (radius i) held (hist i) η δlate := by
  classical
  choose c one fit using fun i => exists_elected_shape_chart_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=q) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (h:=h)
    j (chart i) rawSmooth (he i) J hJ (K i) (U i) (compact i) (opened i) (sub i) (target i)
    (init i) (radius i) (hi i) (hr i)
  have nn (i : «ι») : 0≤c i := zero_le_one.trans (one i)
  have sumNonneg : 0≤∑ i,c i := Finset.sum_nonneg (fun i _ => nn i)
  refine ⟨1+∑ i,c i,by linarith only [sumNonneg],?_⟩
  intro held large hist
  have cover (i : «ι») : c i≤held := by
    have leSum : c i ≤ ∑ k,c k := Finset.single_le_sum (fun k _ => nn k) (Finset.mem_univ i)
    linarith only [leSum,large]
  choose a posa t post cash using fun i => fit i held (cover i) (hist i)
  obtain ⟨η,positive,pa⟩ := electedJetPositiveFloor a posa Finset.univ
  obtain ⟨δlate,slack,pt⟩ := electedJetPositiveFloor t post Finset.univ
  exact ⟨η,positive,δlate,slack,fun i => ElectedShapeChartRoom.shrink j (chart i) rawSmooth
    (cash i) (pa i (Finset.mem_univ i)) (pt i (Finset.mem_univ i))⟩

#print axioms exists_elected_shape_atlas_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
