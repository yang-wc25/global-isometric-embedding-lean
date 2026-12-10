import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import CriticalEmbedding.Endpoint.MaterialTaylorTube
import CriticalEmbedding.SignedPencils.Mainline
import CriticalEmbedding.Installation.FiniteInstallationFamily
import CriticalEmbedding.Coefficients.CompactSparseElection
import CriticalEmbedding.Incidence.FiniteJetFamily
import CriticalEmbedding.Incidence.RegisteredFundingFrame
import CriticalEmbedding.Endpoint.ManifoldCases

/-!
# Ordinary phases in the finite installation and the complete terminal model

The ordinary coordinates are the subtype of the actual old frame. Their
observation is installed by the finite recipe and read in the terminal
material chart from that same scalar. A small measuring coupling moves
all ordinary squares, including those outside payer supports, continuously
in the norm of the complete shape and its spatial derivative.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open Coefficients.AffineFundedStall Coefficients.FundedPrefixInventory Coefficients.MaterialDirection
open Coefficients Coefficients.Continuation Incidence Installation Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.MasterGroup
open Convergence Convergence.Smoothing Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Installation.DonorGramJets CriticalEmbedding.NewBatch09 Correction.Phase1 Correction.IntegerCarriers
open scoped ContDiff Topology BigOperators Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance opaLineNorm {n q : ℕ} : NormedAddCommGroup (E n →L[ℝ] E q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance opaLineSpace {n q : ℕ} : NormedSpace ℝ (E n →L[ℝ] E q) := inferInstance
private local instance opaHeldTensorNorm {n q : ℕ} : NormedAddCommGroup (HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance opaHeldTensorSpace {n q : ℕ} : NormedSpace ℝ (HeldShapeTensor n q) := inferInstance
private local instance opaShapeNorm {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (S →L[ℝ] E q) := ContinuousLinearMap.toNormedAddCommGroup
private local instance opaShapeSpace {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (S →L[ℝ] E q) := inferInstance
private local instance opaJetShapeNorm {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (E n →L[ℝ] S →L[ℝ] E q) := ContinuousLinearMap.toNormedAddCommGroup
private local instance opaJetShapeSpace {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (E n →L[ℝ] S →L[ℝ] E q) := inferInstance

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

section Recipe

variable {m k n p q : ℕ} {M : Type*}

/-- Elect phases at the entrance to the real finite recursion, before
the ordinary rotations, pulse conversion and installation widths. -/
def ordinaryObservationRecipe (base : Recipe M m k) (phase : Fin m → M → ℝ) : Recipe M m k :=
  {base with phase := phase}

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

theorem ordinaryObservation_native [IsManifold 𝓘(ℝ,Eu n) ∞ M] (base : Recipe M m k) (phase : Fin m → M → ℝ)
    (cols : InitialColumns M p m k) (state : State M p) (i : Fin m) (r : FiniteInstallationFamily.Scale) (μ : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (c y : Eu n) :
    let data := ordinaryObservationRecipe base phase
    let point := fun z : Eu n => e.symm (c+(r:ℝ) • z)
    let applied := NativeCircleStage.circlePosition (base.amplitude i ∘ point)
      (nativePhase (phase i ∘ (e.symm : Eu n → M)) c r)
      (state.read (cols.measured i) ∘ point) (state.read cols.spare ∘ point) 1
    nativePosition ((ordinaryStep (n := n) data cols state i r μ).F ∘ (e.symm : Eu n → M)) c r y =
      (nativePosition (state.F ∘ (e.symm : Eu n → M)) c r + μ • applied) y - μ • applied 0 := by
  intro data point applied
  exact ordinaryStep_native data cols state i r μ e c y

abbrev OrdinaryFramePosition (f : OldFrame n p q) := {i : Fin q // f.kind i = .ordinary}

/-- Fill every ordinary position using its index in the actual finite
recipe. Nonordinary positions retain their original physical phase. -/
def frameFromOrdinaryRecipe (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (data : Recipe M m k) (e : OpenPartialHomeomorph M (Eu n)) : OldFrame n p q :=
  {f with phase := fun i => if h : f.kind i = .ordinary then data.phase (rows ⟨i,h⟩) ∘ e.symm else f.phase i}

theorem frameFromOrdinaryRecipe_reads (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (data : Recipe M m k) (e : OpenPartialHomeomorph M (Eu n)) (i : OrdinaryFramePosition f) :
    (frameFromOrdinaryRecipe f rows data e).phase i = data.phase (rows i) ∘ e.symm := by
  simp [frameFromOrdinaryRecipe,i.property]

theorem frameFromOrdinaryRecipe_other (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (data : Recipe M m k) (e : OpenPartialHomeomorph M (Eu n)) (i : Fin q) (hi : f.kind i ≠ .ordinary) :
    (frameFromOrdinaryRecipe f rows data e).phase i = f.phase i := by simp [frameFromOrdinaryRecipe,hi]

/-- For a native observation, first and Hessian are those of the
installed scalar at the material point for every ordinary frame position. -/
theorem frameFromOrdinaryRecipe_twoJets (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (data : Recipe M m k) (e : OpenPartialHomeomorph M (Eu n)) (i : OrdinaryFramePosition f) (x : Eu n) :
    let actual := (frameFromOrdinaryRecipe f rows data e).phase i
    let native := data.phase (rows i) ∘ (e.symm : Eu n → M)
    fderiv ℝ actual x = fderiv ℝ native x ∧ fderiv ℝ (fderiv ℝ actual) x = fderiv ℝ (fderiv ℝ native) x := by
  intro actual native
  have eq : actual=native := frameFromOrdinaryRecipe_reads f rows data e i
  rw [eq] <;> exact ⟨rfl,rfl⟩

end Recipe

section Registered

open Incidence.OldClassification Incidence.OldRows Incidence.BaselineBlocks

variable {n q v m k : ℕ} {W N L R U M Site Color : Type*}
  [Fintype W] [Fintype L] [Fintype R] [Fintype U] [Fintype Site]
private local instance opa_fintype_inst1 (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance opa_fintype_inst2 (n : ℕ) (h : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _

/-- The unchanged numerical-register order, complete funded first,
and elementary affine fields supply every baseline measurement. -/
def fundedBaselineFields {hpos : 0<n} (ord : Fin v ≃ PhysicalRegisterNames n W) (w : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (G : N → M → ℝ)
    (mark : PhysicalRegister.Mark n q hpos W) (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) :
    M → Fin q → ℝ :=
  fun x i => completeRegisteredPotential ord w input G
    (completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)) i x

def namedCoupledOrdinaryRecipe (base : Recipe M m k) (slots : Fin m → Fin q) (layout : MeasuringLayout Site Color (Fin q))
    (η : Site → M → ℝ) (F : M → Fin q → ℝ) (ε : ℝ) : Recipe M m k :=
  ordinaryObservationRecipe base (fun i x => couplingInverse (layout.operator η) (ε,x) (F x) (slots i))

theorem namedCoupledOrdinaryRecipe_zero (base : Recipe M m k) (slots : Fin m → Fin q)
    (layout : MeasuringLayout Site Color (Fin q)) (η : Site → M → ℝ) (F : M → Fin q → ℝ)
    (i : Fin m) (x : M) : (namedCoupledOrdinaryRecipe base slots layout η F 0).phase i x = F x (slots i) := by
  simp [namedCoupledOrdinaryRecipe,ordinaryObservationRecipe,couplingInverse,couplingOperator]

theorem namedCoupledOrdinaryRecipe_registered {hpos : 0<n} (base : Recipe M m k) (slots : Fin m → Fin q)
    (ord : Fin v ≃ PhysicalRegisterNames n W) (w : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (G : N → M → ℝ) (mark : PhysicalRegister.Mark n q hpos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (color : Site → Color) (target : Site → Fin q) (assign : Fin 2 → Quints n → Option Color) (η : Site → M → ℝ) :
    let F := fundedBaselineFields ord w input G mark banks
    let layout := fullPositionMeasuringLayout mark.name color target assign
    ∀ i x, (namedCoupledOrdinaryRecipe base slots layout η F 0).phase i x =
      ∑ t, registeredFirstWeights ord w
        (completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord) (slots i)) t * G (input t) x := by
  intro F layout i x
  rw [namedCoupledOrdinaryRecipe_zero] <;> rfl

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {p : ℕ}

/-- Pulling the selectors and baseline through the same material chart
commutes with the finite inverse. No separate chart table is chosen. -/
theorem namedCoupledOrdinaryRecipe_chart (base : Recipe M m k) (slots : Fin m → Fin q)
    (layout : MeasuringLayout Site Color (Fin q)) (η : Site → M → ℝ) (F : M → Fin q → ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (ε : ℝ) (i : Fin m) :
    (namedCoupledOrdinaryRecipe base slots layout η F ε).phase i ∘ e.symm =
      fun x => couplingInverse (layout.operator (fun a => η a ∘ e.symm)) (ε,x) (F (e.symm x)) (slots i) := by
  funext x
  have op : layout.operator η (e.symm x) = layout.operator (fun a => η a ∘ e.symm) x := by
    ext u j
    simp only [MeasuringLayout.operator_apply,Function.comp_apply]
  change Ring.inverse (1-ε • layout.operator η (e.symm x)) (F (e.symm x)) (slots i) = _
  rw [op] <;> rfl

end Registered

section Spatial

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Differentiate only in the material variable of the true joint
coupling map, retaining the parameter when forming the spatial jet. -/
def materialSpatialDerivative (F : ℝ × X → Y) (z : ℝ × X) : X →L[ℝ] Y :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ X)

theorem materialSpatialDerivative_eq (F : ℝ × X → Y) (ε : ℝ) (x : X) (reg : DifferentiableAt ℝ F (ε,x)) :
    materialSpatialDerivative F (ε,x) = fderiv ℝ (fun y => F (ε,y)) x := by
  have inc : HasFDerivAt (fun y : X => (ε,y)) (ContinuousLinearMap.inr ℝ ℝ X) x := by
    exact hasFDerivAt_prodMk_right ε x
  exact (reg.hasFDerivAt.comp x inc).fderiv.symm

theorem materialSpatialDerivative_smooth (F : ℝ × X → Y) (O : Set (ℝ × X)) (hO : IsOpen O)
    (reg : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (materialSpatialDerivative F) O := by
  exact (reg.fderiv_of_isOpen hO (by simp)).clm_comp contDiffOn_const

/-- Compactness makes spatial first jets close uniformly for a single
small coupling. Both derivatives are classical derivatives of the actual
sections on their own open domains. -/
theorem materialSpatialJet_uniform (F : ℝ × X → Y) (O : Set (ℝ × X)) (hO : IsOpen O)
    (reg : ContDiffOn ℝ ∞ F O) (K : Set X) (compact : IsCompact K)
    (inside : ∀ x ∈ K, ((0:ℝ),x) ∈ O) (δ : ℝ) (positive : 0<δ) :
    ∃ r>0, ∀ ε : ℝ, |ε| ≤ r → ∀ x ∈ K,
      (ε,x) ∈ O ∧
      dist ((F (ε,x),fderiv ℝ (fun y => F (ε,y)) x) : Y × (X →L[ℝ] Y))
        (F (0,x),fderiv ℝ (fun y => F (0,y)) x) < δ := by
  let jet := fun z => (F z,materialSpatialDerivative F z)
  have smooth := reg.prodMk (materialSpatialDerivative_smooth F O hO reg)
  let cost (z : ℝ × X) := dist (jet z) (jet (0,z.2))
  have cont (x : X) (hx : x ∈ K) : ContinuousAt cost (0,x) := by
    have h := smooth.continuousOn.continuousAt (hO.mem_nhds (inside x hx))
    have hc : ContinuousAt (fun z : ℝ × X => ((0 : ℝ), z.2)) ((0 : ℝ), x) := continuousAt_const.prodMk continuousAt_snd
    have h2 : ContinuousAt (jet ∘ fun z : ℝ × X => ((0 : ℝ), z.2)) ((0 : ℝ), x) :=
      ContinuousAt.comp (g := jet) (f := fun z : ℝ × X => ((0 : ℝ), z.2)) (x := ((0 : ℝ), x)) h hc
    exact h.dist h2
  let V := O ∩ cost ⁻¹' Iio δ
  have «near» (x : X) (hx : x ∈ K) : V ∈ 𝓝 ((0:ℝ),x) := by
    apply Filter.inter_mem (hO.mem_nhds (inside x hx))
    exact cont x hx (Iio_mem_nhds (by simpa [cost] using positive))
  obtain ⟨r,hr,B,_,cover,tube⟩ := exists_material_width_tube K compact (interior V) isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.mpr («near» x hx))
  refine ⟨r,hr,fun ε he x hx => ?_⟩
  have here := interior_subset (tube ε he x (cover hx))
  have hz := reg.contDiffAt (hO.mem_nhds here.1)
  have hzero := reg.contDiffAt (hO.mem_nhds (inside x hx))
  refine ⟨here.1,?_⟩
  have paid := here.2
  change dist (jet (ε,x)) (jet (0,x)) < δ at paid
  simpa only [jet,materialSpatialDerivative_eq F ε x (hz.differentiableAt (by simp)),
    materialSpatialDerivative_eq F 0 x (hzero.differentiableAt (by simp))] using paid

end Spatial

section OrdinaryPart

variable {n q p m s : ℕ} {Site Color S : Type*} [Fintype Site]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

def ordinaryPhaseTensor (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (phase : Fin m → Eu n → ℝ) (point : Eu n → Eu n) (y : Eu n) : HeldShapeTensor n q :=
  ∑ i : Fin q, if hi : f.kind i = .ordinary then
    let ξ := fderiv ℝ (phase (rows ⟨i,hi⟩)) (point y)
    ξ.smulRight (ξ.smulRight (EuclideanSpace.basisFun (Fin q) ℝ i))
  else 0

def ordinaryPhaseStress (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (phase : Fin m → Eu n → ℝ) (point : Eu n → Eu n) (y : Eu n) :
    S →L[ℝ] Eu q := terminalTensorStressRead j (ordinaryPhaseTensor f rows phase point y)

def localSolvedObservations (slots : Fin m → Fin s) (layout : MeasuringLayout Site Color (Fin s))
    (η : Site → Eu n → ℝ) (F : Eu n → Fin s → ℝ) (ε : ℝ) (i : Fin m) (x : Eu n) : ℝ :=
  couplingInverse (layout.operator η) (ε,x) (F x) (slots i)

theorem localSolvedObservations_zero (slots : Fin m → Fin s) (layout : MeasuringLayout Site Color (Fin s))
    (η : Site → Eu n → ℝ) (F : Eu n → Fin s → ℝ) :
    localSolvedObservations slots layout η F 0 = fun i x => F x (slots i) := by
  funext i x
  simp [localSolvedObservations,couplingInverse,couplingOperator]

private theorem solved_ordinary_tensor_regular (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (slots : Fin m → Fin s) (Φ : ℝ × Eu n → Fin s → ℝ) (Ω : Set (ℝ × Eu n)) (hΩ : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ Φ Ω) (point : Eu n → Eu n) (pt : ContDiff ℝ ∞ point) :
    let track := fun z : ℝ × Eu n => (z.1,point z.2)
    ContDiffOn ℝ ∞ (fun z : ℝ × Eu n =>
      ordinaryPhaseTensor f rows (fun i x => Φ (z.1,x) (slots i)) point z.2) (track ⁻¹' Ω) := by
  intro track
  have htrack : ContDiff ℝ ∞ track := contDiff_fst.prodMk (pt.comp contDiff_snd)
  apply ContDiffOn.sum
  intro i _
  by_cases hi : f.kind i = .ordinary
  · simp only [dif_pos hi]
    let r := rows ⟨i,hi⟩
    let scalar := fun z : ℝ × Eu n => Φ z (slots r)
    have sc : ContDiffOn ℝ ∞ scalar Ω :=
      (ContinuousLinearMap.proj (slots r) : (Fin s → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn smooth
    let ξ := fun z : ℝ × Eu n => fderiv ℝ (fun x => Φ (z.1,x) (slots r)) (point z.2)
    have first : ContDiffOn ℝ ∞ ξ (track ⁻¹' Ω) := by
      apply ((materialSpatialDerivative_smooth scalar Ω hΩ sc).comp htrack.contDiffOn (fun _ h => h)).congr
      intro z hz
      exact (materialSpatialDerivative_eq scalar z.1 (point z.2)
        ((sc.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))).symm
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    change ContDiffOn ℝ ∞ (fun z => ξ z u • (ξ z v • EuclideanSpace.basisFun (Fin q) ℝ i)) _
    exact (first.clm_apply contDiffOn_const).smul ((first.clm_apply contDiffOn_const).smul contDiffOn_const)
  · simpa only [dif_neg hi] using (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : ℝ × Eu n => (0 : HeldShapeTensor n q)) (track ⁻¹' Ω))

/-- H3's actual inverse makes all the ordinary native row jets uniformly
close to the installed registered baseline. The joint inverse is used on
a chart buffer containing the image of the observation compact. -/
theorem coupledOrdinaryStress_uniform (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (layout : MeasuringLayout Site Color (Fin s))
    (η : Site → Eu n → ℝ) (F : Eu n → Fin s → ℝ) (point : Eu n → Eu n) (pt : ContDiff ℝ ∞ point)
    (U K : Set (Eu n)) (openU : IsOpen U) (compact : IsCompact K) (into : MapsTo point K U)
    (sel : ∀ a, ContDiffOn ℝ ∞ (η a) U) (base : ContDiffOn ℝ ∞ F U) (δ : ℝ) (positive : 0<δ) :
    ∃ r>0, ∀ ε : ℝ, |ε| ≤ r → ∀ y ∈ K,
      let native := ordinaryPhaseStress j f rows (localSolvedObservations slots layout η F ε) point
      let reference := ordinaryPhaseStress j f rows (fun i x => F x (slots i)) point
      DifferentiableAt ℝ native y ∧ DifferentiableAt ℝ reference y ∧
        dist (physicalShapeJetAt native y) (physicalShapeJetAt reference y) < δ := by
  obtain ⟨d,hd,Ω,hΩ,cover,joint,_⟩ := layout.exists_solved_chart η F U (point '' K) openU
    (compact.image pt.continuous) (image_subset_iff.mpr into) sel base
  let track := fun z : ℝ × Eu n => (z.1,point z.2)
  let V := track ⁻¹' Ω
  let ordinary := fun ε => ordinaryPhaseStress j f rows (localSolvedObservations slots layout η F ε) point
  let task := fun z : ℝ × Eu n => ordinary z.1 z.2
  have trackReg : Continuous track := continuous_fst.prodMk (pt.continuous.comp continuous_snd)
  have openV : IsOpen V := hΩ.preimage trackReg
  have hs : ContDiffOn ℝ ∞ task V := by
    change ContDiffOn ℝ ∞ ((terminalTensorStressRead (q := q) j) ∘ _) V
    exact (terminalTensorStressRead (q := q) j).contDiff.comp_contDiffOn
      (solved_ordinary_tensor_regular f rows slots (fun z => (couplingInverse (layout.operator η) z) (F z.2)) Ω hΩ joint point pt)
  have center (x : Eu n) (hx : x ∈ K) : ((0:ℝ),x) ∈ V :=
    cover ⟨⟨by linarith,hd.le⟩,x,hx,rfl⟩
  obtain ⟨r,hr,good⟩ := materialSpatialJet_uniform task V openV hs K compact center δ positive
  refine ⟨r,hr,?_⟩
  intro ε he y hy native reference
  obtain ⟨ok,bound⟩ := good ε he y hy
  have sliceReg (t : ℝ) (ht : (t,y) ∈ V) : DifferentiableAt ℝ (ordinary t) y :=
    ((hs.contDiffAt (openV.mem_nhds ht)).differentiableAt (by simp)).comp y
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have anch : ordinary 0 = reference := by simp [ordinary,reference,localSolvedObservations_zero]
  refine ⟨sliceReg ε ok,anch ▸ sliceReg 0 (center y hy),?_⟩
  change dist (physicalShapeJetAt (ordinary ε) y) (physicalShapeJetAt reference y) < δ
  rw [← anch]
  exact bound

end OrdinaryPart

section Model

variable {m k n p q d : ℕ} {M Reg Lab Donor Copy S : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Physical part containing all nonordinary old positions and the main
packet. Its source tensor includes the pulse and any spare or weak
positions in the specified target basis. -/
def nonordinaryTerminalTensor (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (y : Eu n) :
    HeldShapeTensor n q :=
  (∑ i : Fin q, if f.kind i = .ordinary then 0 else f.rowModel w.C i w.point y) +
    readTensor (f.reader w.C y) (packetAcceleration w.main w.center w.scale y)

theorem frameFromOrdinaryRecipe_model (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (data : Recipe M m k) (e : OpenPartialHomeomorph M (Eu n)) (y : Eu n) (hC : 1 ≤ w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) :
    terminalModelShape j w (frameFromOrdinaryRecipe f rows data e) y =
      ordinaryPhaseStress j f rows (fun i => data.phase i ∘ e.symm) w.point y +
      terminalTensorStressRead j (nonordinaryTerminalTensor w f y) := by
  let F := frameFromOrdinaryRecipe f rows data e
  have cr (i : Fin q) (hi : f.kind i = .ordinary) :
      F.gain w.C i y*F.modelWeight w.C i y = 1 := by
    obtain ⟨low,high⟩ := cutoff ⟨i,hi⟩
    have hCp : 0<w.C := lt_of_lt_of_le zero_lt_one hC
    have pos : 0<1-f.cutoff i y+f.cutoff i y/w.C := by
      by_cases same : f.cutoff i y=1
      · rw [same,sub_self,zero_add]
        exact one_div_pos.mpr hCp
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne high same)) (div_nonneg low hCp.le)
    simpa only [F,frameFromOrdinaryRecipe,OldFrame.gain,OldFrame.modelWeight,hi] using mul_inv_cancel₀ pos.ne'
  have each (i : Fin q) : F.rowModel w.C i w.point y =
      (if hi : f.kind i=.ordinary then
        let ξ := fderiv ℝ (data.phase (rows ⟨i,hi⟩) ∘ (e.symm : Eu n → M)) (w.point y)
        ξ.smulRight (ξ.smulRight (EuclideanSpace.basisFun (Fin q) ℝ i))
      else 0) + (if f.kind i=.ordinary then 0 else f.rowModel w.C i w.point y) := by
    by_cases hi : f.kind i=.ordinary
    · simp only [dif_pos hi, if_pos hi, add_zero]
      change (fderiv ℝ (F.phase i) (w.point y)).smulRight ((fderiv ℝ (F.phase i) (w.point y)).smulRight
        ((F.gain w.C i y*F.modelWeight w.C i y) • EuclideanSpace.basisFun (Fin q) ℝ i)) = _
      rw [cr i hi,one_smul]
      have eq := frameFromOrdinaryRecipe_reads f rows data e (⟨i,hi⟩ : OrdinaryFramePosition f)
      rw [show F.phase i = _ from eq]
    · simp only [dif_neg hi, if_neg hi, zero_add]
      unfold OldFrame.rowModel
      simp [F,frameFromOrdinaryRecipe,OldFrame.gain,OldFrame.modelWeight,hi]
  change terminalTensorStressRead j (terminalShapeModel w F y) = _
  have all : terminalShapeModel w F y =
      ordinaryPhaseTensor f rows (fun i => data.phase i ∘ e.symm) w.point y + nonordinaryTerminalTensor w f y := by
    unfold terminalShapeModel OldFrame.model ordinaryPhaseTensor nonordinaryTerminalTensor
    simp only [each,Finset.sum_add_distrib,add_assoc] <;> rfl
  rw [all,map_add] <;> rfl

private theorem jet_dist_le_of_sub {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a b : X → Y) (y : X)
    (regular : DifferentiableAt ℝ (fun x => a x-b x) y) :
    (DifferentiableAt ℝ a y ↔ DifferentiableAt ℝ b y) ∧
      dist ((a y,fderiv ℝ a y) : Y × (X →L[ℝ] Y)) (b y,fderiv ℝ b y) ≤
        max ‖a y-b y‖ ‖fderiv ℝ (fun x => a x-b x) y‖ := by
  have reg : DifferentiableAt ℝ a y ↔ DifferentiableAt ℝ b y := by
    constructor
    · intro ha
      have same : b = fun x => a x-(a x-b x) := funext fun x => by abel
      rw [same]
      exact ha.sub regular
    · intro hb
      have same : a = fun x => (a x-b x)+b x := funext fun x => (sub_add_cancel _ _).symm
      rw [same]
      exact regular.add hb
  refine ⟨reg,?_⟩
  change max (dist (a y) (b y)) (dist (fderiv ℝ a y) (fderiv ℝ b y)) ≤ _
  simp only [dist_eq_norm]
  apply max_le_max le_rfl
  by_cases hb : DifferentiableAt ℝ b y
  · have hsub : HasFDerivAt (fun x => a x - b x) (fderiv ℝ a y - fderiv ℝ b y) y := (reg.mpr hb).hasFDerivAt.sub hb.hasFDerivAt
    rw [hsub.fderiv]
  · have ha : ¬ DifferentiableAt ℝ a y := fun h => hb (reg.mp h)
    rw [fderiv_zero_of_not_differentiableAt ha,fderiv_zero_of_not_differentiableAt hb,sub_zero,norm_zero]
    exact norm_nonneg _

/-- The common background cancels on the original open window, so the model difference
has its paid first jet even where the separate model fields lack derivatives. -/
theorem fullOrdinaryRecipe_uniform_with_difference {s : ℕ} {Site Color : Type*} [Fintype Site]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (base : Recipe M m k) (slots : Fin m → Fin s)
    (layout : MeasuringLayout Site Color (Fin s)) (η : Site → M → ℝ) (F : M → Fin s → ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (U K : Set (Eu n)) (openU : IsOpen U) (compact : IsCompact K)
    (into : MapsTo w.point K U) (sel : ∀ a, ContDiffOn ℝ ∞ (η a ∘ e.symm) U) (fields : ContDiffOn ℝ ∞ (F ∘ e.symm) U)
    (domain : IsOpen w.domain) (within : K ⊆ w.domain) (hC : 1 ≤ w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1)
    (δ : ℝ) (positive : 0<δ) :
    let recipe := fun ε => namedCoupledOrdinaryRecipe base slots layout η F ε
    let installed := fun ε => terminalModelShape j w (frameFromOrdinaryRecipe f rows (recipe ε) e)
    ∃ r>0, ∀ ε : ℝ, |ε| ≤ r → ∀ y ∈ K,
      ((DifferentiableAt ℝ (installed ε) y ↔ DifferentiableAt ℝ (installed 0) y) ∧
        dist (physicalShapeJetAt (installed ε) y) (physicalShapeJetAt (installed 0) y) < δ) ∧
      let diff := fun x => installed ε x-installed 0 x
      DifferentiableAt ℝ diff y ∧ max ‖diff y‖ ‖fderiv ℝ diff y‖ < δ := by
  intro recipe installed
  let loc := fun ε => localSolvedObservations (slots : Fin m → Fin s) layout (fun a => η a ∘ e.symm) (F ∘ e.symm) ε
  let ord := fun ε => ordinaryPhaseStress j f rows (loc ε) w.point
  have matchPhase (ε : ℝ) : (fun i => (recipe ε).phase i ∘ (e.symm : Eu n → M)) = loc ε :=
    funext (namedCoupledOrdinaryRecipe_chart base slots layout η F e ε)
  have flat : loc 0 = fun i x => (F ∘ (e.symm : Eu n → M)) x (slots i) := localSolvedObservations_zero _ _ _ _
  have pt : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul _)
  obtain ⟨r,hr,observed⟩ := coupledOrdinaryStress_uniform j f rows slots layout (fun a => η a ∘ e.symm)
    (F ∘ e.symm) w.point pt U K openU compact into sel fields δ positive
  refine ⟨r,hr,?_⟩
  intro ε small y hy
  have checks := observed ε small y hy
  change DifferentiableAt ℝ (ord ε) y ∧ DifferentiableAt ℝ (ordinaryPhaseStress j f rows
    (fun i x => (F ∘ (e.symm : Eu n → M)) x (slots i)) w.point) y ∧
    dist (physicalShapeJetAt (ord ε) y) (physicalShapeJetAt (ordinaryPhaseStress j f rows
      (fun i x => (F ∘ (e.symm : Eu n → M)) x (slots i)) w.point) y) < δ at checks
  rw [← flat] at checks
  have hon (t : ℝ) (x : Eu n) (hx : x ∈ w.domain) :
      installed t x = ord t x + terminalTensorStressRead j (nonordinaryTerminalTensor w f x) := by
    exact (frameFromOrdinaryRecipe_model j w f rows (recipe t) e x hC (fun i => cutoff i x hx)).trans
      (by rw [matchPhase t])
  have difference : (fun z => installed ε z-installed 0 z) =ᶠ[𝓝 y] fun z => ord ε z-ord 0 z := by
    filter_upwards [domain.mem_nhds (within hy)] with x hx
    rw [hon ε x hx,hon 0 x hx]
    abel
  let diff := fun x => installed ε x-installed 0 x
  have localDer := checks.1.hasFDerivAt.sub checks.2.1.hasFDerivAt
  have der : HasFDerivAt diff (fderiv ℝ (ord ε) y - fderiv ℝ (ord 0) y) y :=
    localDer.congr_of_eventuallyEq difference
  have val : diff y = ord ε y-ord 0 y := difference.eq_of_nhds
  have error : max ‖diff y‖ ‖fderiv ℝ diff y‖ < δ := by
    rw [val,der.fderiv]
    have smallJet : max (dist (ord ε y) (ord 0 y))
        (dist (fderiv ℝ (ord ε) y) (fderiv ℝ (ord 0) y)) < δ := checks.2.2
    simpa only [dist_eq_norm] using smallJet
  obtain ⟨equiv,bound⟩ := jet_dist_le_of_sub (installed ε) (installed 0) y der.differentiableAt
  exact ⟨⟨equiv,bound.trans_lt error⟩,der.differentiableAt,error⟩

/-- A joint small coupling over a compact chart buys the same spatial
jet tolerance for the full terminal operator, without summing independently
selected per-position tolerances. The ordinary amplitude is one in the
normalized model and every other actual contribution cancels in this
comparison. -/
theorem fullOrdinaryRecipe_uniform {s : ℕ} {Site Color : Type*} [Fintype Site]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (base : Recipe M m k) (slots : Fin m → Fin s)
    (layout : MeasuringLayout Site Color (Fin s)) (η : Site → M → ℝ) (F : M → Fin s → ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (U K : Set (Eu n)) (openU : IsOpen U) (compact : IsCompact K)
    (into : MapsTo w.point K U) (sel : ∀ a, ContDiffOn ℝ ∞ (η a ∘ e.symm) U) (fields : ContDiffOn ℝ ∞ (F ∘ e.symm) U)
    (domain : IsOpen w.domain) (within : K ⊆ w.domain) (hC : 1 ≤ w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1)
    (δ : ℝ) (positive : 0<δ) :
    let recipe := fun ε => namedCoupledOrdinaryRecipe base slots layout η F ε
    let installed := fun ε => terminalModelShape j w (frameFromOrdinaryRecipe f rows (recipe ε) e)
    ∃ r>0, ∀ ε : ℝ, |ε| ≤ r → ∀ y ∈ K,
      (DifferentiableAt ℝ (installed ε) y ↔ DifferentiableAt ℝ (installed 0) y) ∧
      (DifferentiableAt ℝ (installed ε) y →
        dist (physicalShapeJetAt (installed ε) y) (physicalShapeJetAt (installed 0) y) < δ) := by
  intro recipe installed
  obtain ⟨r,hr,paid⟩ := fullOrdinaryRecipe_uniform_with_difference j w f rows base slots
    layout η F e U K openU compact into sel fields domain within hC cutoff δ positive
  refine ⟨r,hr,?_⟩
  intro ε small y hy
  obtain ⟨equiv,bound⟩ := (paid ε small y hy).1
  exact ⟨equiv,fun _ => bound⟩

end Model

section ReferenceJet

variable {n d p q J : ℕ} {Reg Lab Donor Copy S Hout : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Hout] [NormedSpace ℝ Hout]
  {K Ω : Set (Eu n)} {initial : MainPacket.Event Lab d → ℝ} {history : ShapePrices}

private theorem postcomp_jet_dist_of_sub {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : Y →L[ℝ] Z) (a b : X → Y) (y : X)
    {cost : ℝ} (regular : DifferentiableAt ℝ (fun x => a x-b x) y)
    (bound : max ‖a y-b y‖ ‖fderiv ℝ (fun x => a x-b x) y‖ ≤ cost) :
    dist ((L (a y),fderiv ℝ (L ∘ a) y) : Z × (X →L[ℝ] Z))
      (L (b y),fderiv ℝ (L ∘ b) y) ≤ ‖L‖*cost := by
  let A := L ∘ a
  let B := L ∘ b
  let diff := fun x => a x-b x
  have same : (fun x => A x-B x) = L ∘ diff := funext fun x => (L.map_sub (a x) (b x)).symm
  have linearized : HasFDerivAt (fun x => A x-B x) (L.comp (fderiv ℝ diff y)) y := by
    rw [same]
    exact L.hasFDerivAt.comp y regular.hasFDerivAt
  apply (jet_dist_le_of_sub A B y linearized.differentiableAt).2.trans
  apply max_le
  · change ‖L (a y)-L (b y)‖ ≤ _
    rw [←map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans bound) (norm_nonneg _))
  · rw [linearized.fderiv]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans bound) (norm_nonneg _))

/-- The residual budget and the registered model difference control the physical jet
in the requested target coordinates at the same observation. -/
theorem terminalPhysicalShape_jetDistance_of_model_difference
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (hist : ShapeInputs J K Ω initial history w f) (hJ : 1 ≤ J)
    {price δ : ℝ} (budget : JetBudget J nativeScale w.domain w.observations (shapeResidual w f) price)
    (raw : Eu n → S →L[ℝ] Eu q) (y : Eu n) (seen : y ∈ w.observations)
    (coupling : let diff := fun x => terminalModelShape j w f x-raw x
      DifferentiableAt ℝ diff y ∧ max ‖diff y‖ ‖fderiv ℝ diff y‖ < δ)
    (T : Eu q →L[ℝ] Hout) :
    dist (physicalShapeJetAt (fun x => T.comp (terminalPhysicalShape j w f x)) y)
      (physicalShapeJetAt (fun x => T.comp (raw x)) y) ≤
      ‖terminalTargetChange (S := S) T‖ * (‖terminalTensorStressRead (q := q) j‖*price+δ) := by
  let real := terminalPhysicalShape j w f
  let model := terminalModelShape j w f
  let err := fun x => real x-model x
  let fee := ‖terminalTensorStressRead (q := q) j‖*price
  have paid : JetBudget J nativeScale w.domain w.observations err fee :=
    terminalPhysicalShape_errorJets j w f hist.valid.μ_pos hist.valid.openDomain hist.valid.observed
      price budget (fun z _ => terminalCarrierReader_comp_normalProjection w f hist.valid.μ_pos z)
  have one : (1 : ℕ∞ω) ≤ J := by exact_mod_cast hJ
  have reg : DifferentiableAt ℝ err y :=
    ((paid.1.of_le one).contDiffAt (hist.valid.openDomain.mem_nhds (hist.valid.observed seen))).differentiableAt_one
  have funded : max ‖err y‖ ‖fderiv ℝ err y‖ ≤ fee := by
    apply max_le
    · simpa only [nativeScale,pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid.2.2 0 (Nat.zero_le _) y seen
    · simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one] using paid.2.2 1 hJ y seen
  let L := terminalTargetChange (S := S) T
  let jet := fun a : Eu n → S →L[ℝ] Eu q => physicalShapeJetAt (fun x => T.comp (a x)) y
  have actual : dist (jet real) (jet model) ≤ ‖L‖*fee := postcomp_jet_dist_of_sub L real model y reg funded
  have reference : dist (jet model) (jet raw) ≤ ‖L‖*δ :=
    postcomp_jet_dist_of_sub L model raw y coupling.1 coupling.2.le
  exact (dist_triangle (jet real) (jet model) (jet raw)).trans
    ((add_le_add actual reference).trans_eq (mul_add ‖L‖ fee δ).symm)

/-- At a sampled reference point the complete column derivative makes the model
differentiable through the registered comparison. The signed residual then gives
the derivative of the physical shape at the same point and coupling radius. -/
theorem terminalPhysicalShape_reference_jet_of_model
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (hist : ShapeInputs J K Ω initial history w f) (hJ : 1 ≤ J)
    {price δ : ℝ} (budget : JetBudget J nativeScale w.domain w.observations (shapeResidual w f) price)
    (raw : Eu n → S →L[ℝ] Eu q) (y : Eu n) (seen : y ∈ w.observations)
    (hraw : DifferentiableAt ℝ raw y)
    (coupling : (DifferentiableAt ℝ (terminalModelShape j w f) y ↔ DifferentiableAt ℝ raw y) ∧
      (DifferentiableAt ℝ (terminalModelShape j w f) y →
        dist (physicalShapeJetAt (terminalModelShape j w f) y) (physicalShapeJetAt raw y) < δ))
    (T : Eu q →L[ℝ] Hout) :
    DifferentiableAt ℝ (terminalPhysicalShape j w f) y ∧ DifferentiableAt ℝ (terminalModelShape j w f) y ∧
      dist (physicalShapeJetAt (fun x => T.comp (terminalPhysicalShape j w f x)) y)
        (physicalShapeJetAt (fun x => T.comp (raw x)) y) ≤
          ‖terminalTargetChange (S := S) T‖ * (‖terminalTensorStressRead (q := q) j‖*price+δ) := by
  let real := terminalPhysicalShape j w f
  let model := terminalModelShape j w f
  let difference := fun x => real x-model x
  have paid : JetBudget J nativeScale w.domain w.observations difference
      (‖terminalTensorStressRead (q := q) j‖*price) :=
    terminalPhysicalShape_errorJets j w f hist.valid.μ_pos hist.valid.openDomain hist.valid.observed
      price budget (fun z _ => terminalCarrierReader_comp_normalProjection w f hist.valid.μ_pos z)
  have one : (1 : ℕ∞ω) ≤ J := by exact_mod_cast hJ
  have hd : DifferentiableAt ℝ difference y :=
    ((paid.1.of_le one).contDiffAt (hist.valid.openDomain.mem_nhds (hist.valid.observed seen))).differentiableAt_one
  have hm : DifferentiableAt ℝ model y := coupling.1.mpr hraw
  have hr : DifferentiableAt ℝ real y := by
    rw [show real = fun x => difference x + model x from
      funext fun x => (sub_add_cancel (real x) (model x)).symm]
    exact hd.add hm
  have der : fderiv ℝ real y-fderiv ℝ model y = fderiv ℝ difference y :=
    (hr.hasFDerivAt.sub hm.hasFDerivAt).fderiv.symm
  have funded : dist (physicalShapeJetAt real y) (physicalShapeJetAt model y) ≤
      ‖terminalTensorStressRead (q := q) j‖*price := by
    change max (dist (real y) (model y)) (dist (fderiv ℝ real y) (fderiv ℝ model y)) ≤ _
    apply max_le
    · simpa only [dist_eq_norm, nativeScale, pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        paid.2.2 0 (Nat.zero_le _) y seen
    · rw [dist_eq_norm, der]
      simpa only [nativeScale, one_pow, one_mul, norm_iteratedFDeriv_one] using paid.2.2 1 hJ y seen
  have bound := (dist_triangle (physicalShapeJetAt real y) (physicalShapeJetAt model y)
    (physicalShapeJetAt raw y)).trans (add_le_add funded (coupling.2 hm).le)
  exact ⟨hr,hm,(terminalTargetChange_jet T real raw y hr hraw).trans
    (mul_le_mul_of_nonneg_left bound (ContinuousLinearMap.opNorm_nonneg _))⟩

end ReferenceJet

section Affine

open Incidence.OldClassification Incidence.OldRows Incidence.BaselineBlocks
open scoped AtlasParameterInstances

variable {n p q v m k d s h : ℕ} {M W N U L R Reg Lab Donor Copy S Site Color : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [Fintype W] [Fintype N] [Fintype U] [Fintype L] [Fintype R] [Fintype Site]
  [Fintype Lab] [Fintype Donor] [Fintype Copy] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "IM" => 𝓘(ℝ,Eu n)
private local instance opa_fintype_inst3 (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance opa_fintype_inst4 (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

def fullRegisteredChartSample (ord : Fin v ≃ PhysicalRegisterNames n W) (numbers : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (G : N → M → ℝ) (b : Basis (Fin n) ℝ (Eu n))
    (chartInv : Eu n → M) (z : Eu n) : Matrix (Fin n) (Fin v) ℝ :=
  realSparseMaterialColumns ord numbers (fun t i => fderiv ℝ (G (input t) ∘ chartInv) z (b i))

/-- In D's atlas this is literally its original affine sample. -/
theorem fullRegisteredChartSample_installed (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b : Basis (Fin n) ℝ (Eu n)) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (ord : Fin v ≃ PhysicalRegisterNames n W) (numbers : PhysicalNumericWeights n U L R)
    (t : Fin h → ℝ) (c : A.centers) (z : Eu n) :
    fullRegisteredChartSample ord numbers input (affineGlobalField A f₀ (params t)) b
      (extChartAt IM (c : M)).symm z = installedAffineSample A params f₀ b input ord numbers t c z := rfl

/-- The spatial derivative of each scalar in the complete raw table,
including nonpayer observations, uses the columns of the single actual
registered sample. No assumption identifies two lists of covectors. -/
theorem fullRegisteredChartSample_first {pos : 0<n} (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (G : N → M → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (chartInv : Eu n → M) (z : Eu n)
    (regular : ∀ a, DifferentiableAt ℝ (G (input a) ∘ chartInv) z) (i : Fin s) :
    let F := fundedBaselineFields ord numbers input G mark banks
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let P := fullRegisteredChartSample ord numbers input G b chartInv z
    fderiv ℝ (fun y => F (chartInv y) i) z = (terminalCovectorBasis b).equivFun.symm (P.mulVec (first i)) := by
  intro F first P
  let weight := registeredFirstWeights ord numbers (first i)
  let α := fun a j => fderiv ℝ (G (input a) ∘ chartInv) z (b j)
  let g := fun y a => G (input a) (chartInv y)
  let «D» := ContinuousLinearMap.pi fun a => fderiv ℝ (G (input a) ∘ chartInv) z
  let V := PhysicalRegister.RawNames n W L R U
  let H : (V → ℝ) →L[ℝ] ℝ := ∑ a, weight a • ContinuousLinearMap.proj a
  have Hread (y : V → ℝ) : H y = ∑ a, weight a*y a := by
    simp [H,ContinuousLinearMap.sum_apply,smul_eq_mul]
  have gder : HasFDerivAt g «D» z := hasFDerivAt_pi.mpr fun a => (regular a).hasFDerivAt
  have same : (fun y => F (chartInv y) i) = H ∘ g := funext fun y => (Hread (g y)).symm
  rw [same,(H.hasFDerivAt.comp z gder).fderiv]
  apply (terminalCovectorBasis b).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext a
  rw [terminalCovectorBasis_apply]
  exact (Hread («D» (b a))).trans (registeredFirstWeights_read ord numbers α (first i) a).symm

def registeredOrdinaryTensor (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
    (b : Basis (Fin n) ℝ (Eu n)) (P : Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) : HeldShapeTensor n q :=
  ∑ i : Fin q, if hi : f.kind i=.ordinary then
    let ξ := (terminalCovectorBasis b).equivFun.symm (P.mulVec (first (slots (rows ⟨i,hi⟩))))
    ξ.smulRight (ξ.smulRight (EuclideanSpace.basisFun (Fin q) ℝ i))
  else 0

/-- The entire unchanged part of the reference is the actual terminal
pulse/spares and packet output. Only the ordinary summands use the
matrix of the numerical register, with their original row names. -/
def registeredReferenceShape (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
    (b : Basis (Fin n) ℝ (Eu n)) (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ)
    (y : Eu n) : S →L[ℝ] Eu q :=
  terminalTensorStressRead j (registeredOrdinaryTensor f rows slots b (P (w.point y)) first + nonordinaryTerminalTensor w f y)

/-- Exact reference anchor on the ordinary part, simultaneously over an
open native chart. Its derivative is therefore the derivative of this
same registered table, before taking positive measuring coupling. -/
theorem registeredReferenceShape_anchor {pos : 0<n} (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (base : Recipe M m k) (slots : Fin m → Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (G : N → M → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (layout : MeasuringLayout Site Color (Fin s))
    (η : Site → M → ℝ) (y : Eu n) (hC : 1≤w.C) (cutoff : ∀ i : OrdinaryFramePosition f, 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (reg : ∀ a, DifferentiableAt ℝ (G (input a) ∘ e.symm) (w.point y)) :
    let F := fundedBaselineFields ord numbers input G mark banks
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let P := fullRegisteredChartSample ord numbers input G b e.symm
    let data := namedCoupledOrdinaryRecipe base slots layout η F 0
    terminalModelShape j w (frameFromOrdinaryRecipe f rows data e) y =
      registeredReferenceShape j w f rows slots b P first y := by
  intro F first P data
  rw [frameFromOrdinaryRecipe_model j w f rows data e y hC cutoff]
  let phase := fun i => data.phase i ∘ (e.symm : Eu n → M)
  have row (i : Fin m) : phase i = fun x => F (e.symm x) (slots i) :=
    funext fun x => namedCoupledOrdinaryRecipe_zero base slots layout η F i (e.symm x)
  have eqn : ordinaryPhaseTensor f rows phase w.point y = registeredOrdinaryTensor f rows slots b (P (w.point y)) first := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f.kind i=.ordinary
    · simp only [dif_pos hi, row]
      rw [fullRegisteredChartSample_first ord numbers input G mark banks b (e.symm : Eu n → M) (w.point y) reg (slots (rows ⟨i, hi⟩))]
    · simp only [dif_neg hi]
  change terminalTensorStressRead j (ordinaryPhaseTensor f rows phase w.point y) + _ = terminalTensorStressRead j (_+_)
  rw [eqn,map_add]

/-- At the common coupling radius the registered reference gives the same local
difference as the zero-coupling model, including its spatial derivative. -/
theorem registeredOrdinaryModel_uniform_with_difference {pos : 0<n} (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (base : Recipe M m k) (slots : Fin m → Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf₀ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (smoothEta : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a))
    (K : Set (Eu n)) (compact : IsCompact K) (domain : IsOpen w.domain) (within : K ⊆ w.domain)
    (into : MapsTo w.point w.domain e.target) (hC : 1≤w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (δ : ℝ) (positive : 0<δ) :
    let G := affineGlobalField A f₀ (params t)
    let F := fundedBaselineFields ord numbers input G mark banks
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let P := fullRegisteredChartSample ord numbers input G b e.symm
    let raw := registeredReferenceShape j w f rows slots b P first
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let data := fun ε => namedCoupledOrdinaryRecipe base slots layout η F ε
    let frame := fun ε => frameFromOrdinaryRecipe f rows (data ε) e
    let total := fun ε => terminalModelShape j w (frame ε)
    ∃ r>0, ∀ y ∈ K, physicalShapeJetAt (total 0) y = physicalShapeJetAt raw y ∧
      ∀ ε : ℝ, |ε|≤r →
        ((DifferentiableAt ℝ (total ε) y ↔ DifferentiableAt ℝ raw y) ∧
        dist (physicalShapeJetAt (total ε) y) (physicalShapeJetAt raw y) < δ ∧
        (∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
          ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1≤J → ∀ price : ℝ,
          JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price →
          y ∈ w.observations → ∀ (Hout : Type*) [NormedAddCommGroup Hout] [NormedSpace ℝ Hout]
            (T : Eu q →L[ℝ] Hout),
          let real := fun x => T.comp (terminalPhysicalShape j w (frame ε) x)
          let anchor := fun x => T.comp (raw x)
          dist (physicalShapeJetAt real y) (physicalShapeJetAt anchor y) ≤
            ‖terminalTargetChange (S := S) T‖ * (‖terminalTensorStressRead (q := q) j‖*price+δ))) ∧
        let diff := fun x => total ε x-raw x
        DifferentiableAt ℝ diff y ∧ max ‖diff y‖ ‖fderiv ℝ diff y‖ < δ := by
  intro G F first P raw layout data frame total
  have rg (a : N) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G a) := (hf₀ a).add (finiteJetField_contMDiff A (params t) a)
  have gf (i : Fin s) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => F x i) :=
    linearMaterialPotential_smooth _ _ (fun a => rg (input a))
  have smooth (i : Fin s) : ContDiffOn ℝ ∞ (fun x => F (e.symm x) i) e.target :=
    ((gf i).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  have sel (a : Site) : ContDiffOn ℝ ∞ (η a ∘ e.symm) e.target :=
    ((smoothEta a).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  have reg (a : PhysicalRegister.RawNames n W L R U) (x : Eu n) (hx : x ∈ e.target) :
      DifferentiableAt ℝ (G (input a) ∘ e.symm) x :=
    (((rg (input a)).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn.contDiffAt
      (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨r,hr,all⟩ := fullOrdinaryRecipe_uniform_with_difference j w f rows base slots layout η F e e.target K e.open_target
    compact (fun y hy => into (within hy)) sel (contDiffOn_pi.mpr smooth) domain within hC cutoff δ positive
  refine ⟨r,hr,?_⟩
  intro y hy
  have «near» : total 0 =ᶠ[𝓝 y] raw := by
    filter_upwards [domain.mem_nhds (within hy)] with x hx
    exact registeredReferenceShape_anchor j w f rows base slots ord numbers input G mark banks b e layout η x hC
      (fun i => cutoff i x hx) (fun a => reg a _ (into hx))
  have eqJet : physicalShapeJetAt (total 0) y = physicalShapeJetAt raw y := Prod.ext «near».eq_of_nhds «near».fderiv_eq
  refine ⟨eqJet,?_⟩
  intro ε small
  obtain ⟨⟨smoothEq,bound⟩,diffReg,diffPaid⟩ := all ε small y hy
  have diffGerm : (fun x => total ε x-raw x) =ᶠ[𝓝 y] fun x => total ε x-total 0 x := by
    filter_upwards [«near»] with x hx
    rw [hx]
  have diffBound : max ‖total ε y-raw y‖ ‖fderiv ℝ (fun x => total ε x-raw x) y‖ < δ := by
    have val : total ε y-raw y = total ε y-total 0 y := diffGerm.eq_of_nhds
    rw [val,diffGerm.fderiv_eq]
    exact diffPaid
  have relative : DifferentiableAt ℝ (fun x => total ε x-raw x) y :=
    (diffReg.hasFDerivAt.congr_of_eventuallyEq diffGerm).differentiableAt
  refine ⟨?_,relative,diffBound⟩
  have rawSmooth : DifferentiableAt ℝ (total 0) y ↔ DifferentiableAt ℝ raw y :=
    ⟨fun h => (h.hasFDerivAt.congr_of_eventuallyEq «near».symm).differentiableAt,
     fun h => (h.hasFDerivAt.congr_of_eventuallyEq «near»).differentiableAt⟩
  have modelDiff : dist (physicalShapeJetAt (total ε) y) (physicalShapeJetAt raw y) < δ := eqJet ▸ bound
  refine ⟨smoothEq.trans rawSmooth,modelDiff,?_⟩
  intro J Ω₀ Ω₁ initial history hist hJ bill budget seen Hout instG instV T real anchor
  exact terminalPhysicalShape_jetDistance_of_model_difference j w (frame ε) hist hJ budget raw y seen
    ⟨relative,diffBound⟩ T

/-- Same numerical tuple and same affine raw parameter for all the
ordinary phases. The reference operator is computed from the funded
matrix and the other physically installed terms. The permitted radius
is common to every actual ordinary position and observation. -/
theorem registeredOrdinaryModel_uniform {pos : 0<n} (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (base : Recipe M m k) (slots : Fin m → Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf₀ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (smoothEta : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a))
    (K : Set (Eu n)) (compact : IsCompact K) (domain : IsOpen w.domain) (within : K ⊆ w.domain)
    (into : MapsTo w.point w.domain e.target) (hC : 1≤w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (δ : ℝ) (positive : 0<δ) :
    let G := affineGlobalField A f₀ (params t)
    let F := fundedBaselineFields ord numbers input G mark banks
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let P := fullRegisteredChartSample ord numbers input G b e.symm
    let raw := registeredReferenceShape j w f rows slots b P first
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let data := fun ε => namedCoupledOrdinaryRecipe base slots layout η F ε
    let frame := fun ε => frameFromOrdinaryRecipe f rows (data ε) e
    let total := fun ε => terminalModelShape j w (frame ε)
    ∃ r>0, ∀ y ∈ K, physicalShapeJetAt (total 0) y = physicalShapeJetAt raw y ∧
      ∀ ε : ℝ, |ε|≤r →
        (DifferentiableAt ℝ (total ε) y ↔ DifferentiableAt ℝ raw y) ∧
        (DifferentiableAt ℝ (total ε) y → dist (physicalShapeJetAt (total ε) y) (physicalShapeJetAt raw y) < δ) ∧
        (∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
          ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1≤J → ∀ R price : ℝ,
          JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w (frame ε)) R →
          JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price →
          y ∈ w.observations → ∀ (Hout : Type*) [NormedAddCommGroup Hout] [NormedSpace ℝ Hout]
            (T : Eu q →L[ℝ] Hout),
          let real := fun x => T.comp (terminalPhysicalShape j w (frame ε) x)
          let anchor := fun x => T.comp (raw x)
          dist (physicalShapeJetAt real y) (physicalShapeJetAt anchor y) ≤
            ‖terminalTargetChange (S := S) T‖ * (‖terminalTensorStressRead (q := q) j‖*price+δ)) := by
  intro G F first P raw layout data frame total
  obtain ⟨r,hr,paid⟩ := registeredOrdinaryModel_uniform_with_difference j w f rows base slots ord
    numbers input A params f₀ hf₀ t mark banks b e chart color target assign η smoothEta K compact
    domain within into hC cutoff δ positive
  refine ⟨r,hr,?_⟩
  intro y hy
  obtain ⟨anchor,small⟩ := paid y hy
  refine ⟨anchor,?_⟩
  intro ε inside
  obtain ⟨⟨regular,bound,physical⟩,_⟩ := small ε inside
  refine ⟨regular,fun _ => bound,?_⟩
  intro J Ω₀ Ω₁ initial history hist hJ _R price _reader
  exact physical J Ω₀ Ω₁ initial history hist hJ price

end Affine

section Dimension

/-- One literal absolute constant covers the two square-root conventions
on every positive dimension and therefore the measured loss in A's
threshold. -/
theorem registeredDirectionalLoss_real {n J : ℕ} (hn : 0<n) (hj : J≤13603*ceilSqrt n) :
    (J : ℝ) ≤ 27206*Real.sqrt (n : ℝ) := by
  have one : 1 ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    norm_num <;> exact_mod_cast hn
  have root : (ceilSqrt n : ℝ) ≤ 2*Real.sqrt (n : ℝ) := by
    change (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) ≤ _
    have ceil := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))).le
    linarith
  have cost : (J : ℝ) ≤ 13603*(ceilSqrt n : ℝ) := by exact_mod_cast hj
  linarith

/-- The new absolute tail combines the formerly elected full layout
and sparse menu with the published combined signed-pencil election.
Neither term depends on a manifold, atlas, derivative order or price. -/
def absoluteSignedEndpointThreshold : ℕ :=
  max absoluteEndpointThreshold (SignedPencils.absolute_signedPencil_threshold 27206 (by norm_num)).choose

theorem absoluteSignedEndpoint_base {n : ℕ} (hn : absoluteSignedEndpointThreshold ≤ n) :
    absoluteEndpointThreshold ≤ n := (le_max_left _ _).trans hn

theorem absoluteSignedEndpoint_dimension {n : ℕ} (hn : absoluteSignedEndpointThreshold ≤ n) :
    EndpointDimensionData n ∧ 100000 ≤ n ∧ 96 ≤ n ∧ SignedPencilScratch.pencilTestDim 96 n+1 ≤ n/9 ∧
    ∀ J : ℕ, J ≤ 13603*ceilSqrt n →
      SignedPencils.P03.SignedGroupDimensionBounds n J ∧
      (∀ l : ℕ, l < 2*⌈Real.sqrt (n : ℝ)⌉₊ → SignedPencils.P03.SchurMarkedDimension n l J) ∧
      (∀ marks : ℕ, marks ≤ 3*n →
        marks < n*(n-J) ∧ marks < (2*⌈Real.sqrt (n : ℝ)⌉₊)*(2*⌈Real.sqrt (n : ℝ)⌉₊)) ∧
      (∀ H : ℕ, H ≤ 96*(n/(17*96)) →
        n-(97*n)/100+H+2 < n/9-1-96^2 ∧ H+n < (n/9-1-96^2)+(97*n)/100) ∧
      (∀ a m : ℕ, a ≤ n/20 →
        m+4*((n-1)-(3*96+2*a))+4 ≤ 4*(n-1)+n*(n-1)+4*(2*96*96) →
          m+(n+1+n/20) < n*(n-1)+4*(n-1-96*96)) := by
  have base := absoluteSignedEndpoint_base hn
  have pay := (SignedPencils.absolute_signedPencil_threshold 27206 (by norm_num)).choose_spec n ((le_max_right _ _).trans hn)
  exact ⟨absoluteEndpointDimensionData base,pay.1,pay.2.1,pay.2.2.1,fun J hj =>
    pay.2.2.2 J (registeredDirectionalLoss_real (by have h := pay.1; omega) hj)⟩

open Incidence.OldClassification Incidence.OldRows Incidence.BaselineBlocks Coefficients.FundedRestricted

private local instance opa_fintype_inst5 (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance opa_fintype_inst6 (n : ℕ) (h : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _

/-- Elect the genuine registered graph once. Every deletion and every
enabled shift uses it, as do all marked Schur comparisons in the same
dimension. The degree and the total budget are those of the old register. -/
theorem absoluteSignedEndpoint_registered_rows {n v q : ℕ} {W : Type*} [Fintype W]
    (hn : absoluteSignedEndpointThreshold ≤ n) (vertex : Fin v ≃ PhysicalVertices n W)
    (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (l r : Fin 2 → Triples n → ℝ)
    (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0) :
    let pos := (absoluteSignedEndpoint_dimension hn).1.slice.positive
    ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      (∀ (enabled : Fin 2 → Prop) (shift : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ),
        (∀ j, shift j ≠ 0) → ∀ (name : Fin q ≃ FullPositions n pos W) (d : Finset (Fin q)),
        let f := completeFundedFirst (namedFundedBank l r hl hr) enabled shift name vertex
        let sel := initial (ordinarySlot name) keep d
        ∀ t i j, j ∉ g.val i → fundedOuter (f (sel t)) (f (sel t)) i j = 0) ∧
      (∀ J : ℕ, J ≤ 13603*ceilSqrt n → ∀ a : ℕ, a < 2*⌈Real.sqrt (n : ℝ)⌉₊ →
        SignedPencils.P03.SchurMarkedDimension n a J) := by
  intro pos
  obtain ⟨g,hg⟩ := registeredPaidSupport (q := q) (absoluteSignedEndpoint_base hn) vertex keep l r hl hr
  exact ⟨g,hg,fun J hj => ((absoluteSignedEndpoint_dimension hn).2.2.2.2 J hj).2.1⟩

end Dimension

section MeasuredDimension

universe u

/-- One absolute tail also pays the measured terminal span's possible
one-dimensional defect. The coefficient 27206 is the fixed conversion
of the registered integer loss, not a chart count or a regularity price. -/
def absoluteMeasuredEndpointThreshold : ℕ :=
  max absoluteSignedEndpointThreshold
    (SignedPencils.P03.measuredSignedGroupThreshold 27206 (by norm_num))

theorem absoluteMeasuredEndpoint_signed {n : ℕ} (hn : absoluteMeasuredEndpointThreshold ≤ n) :
    absoluteSignedEndpointThreshold ≤ n := (le_max_left _ _).trans hn

theorem absoluteMeasuredEndpoint_base {n : ℕ} (hn : absoluteMeasuredEndpointThreshold ≤ n) :
    absoluteEndpointThreshold ≤ n := absoluteSignedEndpoint_base (absoluteMeasuredEndpoint_signed hn)

/-- All former reference, sparse, complex, pencil and exact-target
budgets remain available at the same new absolute tail. -/
theorem absoluteMeasuredEndpoint_dimension {n : ℕ} (hn : absoluteMeasuredEndpointThreshold ≤ n) :
    EndpointDimensionData n := absoluteEndpointDimensionData (absoluteMeasuredEndpoint_base hn)

/-- The terminal labels can span only p-1 dimensions. The measured
Schur test is therefore paid at J+1, while the actual one- and
two-direction kernel loss is still the original J. -/
theorem absoluteMeasuredEndpoint_group_costs {n J : ℕ} (hn : absoluteMeasuredEndpointThreshold ≤ n)
    (hJ : J ≤ 13603*ceilSqrt n) :
    100000 ≤ n ∧ 96 ≤ n ∧ SignedPencilScratch.pencilTestDim 96 n+1 ≤ n/9 ∧
      (∀ r < 2*⌈Real.sqrt (n : ℝ)⌉₊, SignedPencils.P03.SchurMarkedDimension n r (J+1)) ∧
      96*(n/(17*96))+n < (n/9-1-96*96)+97*n/100 ∧
      2*(n/(17*96))+J < n/9-1-96*96 ∧
      J < n-1-SignedPencilScratch.pencilTestDim 96 n ∧
      (n-1-SignedPencilScratch.pencilTestDim 96 n)+(SignedPencilScratch.pencilTestDim 96 n+1) ≤ n ∧
      96*4+n < (n-1-96*96)+97*n/100 ∧ 96*4+J < n-1-96*96 := by
  have positive : 0 < n := by
    have large := (absoluteMeasuredEndpoint_dimension hn).source
    omega
  exact (SignedPencils.P03.absolute_measured_group_costs 27206 (by norm_num)).choose_spec
    n ((le_max_right _ _).trans hn) J (registeredDirectionalLoss_real positive hJ)

/-- The threshold remains unchanged for empty sources and for any
number of connected components. The existing same-map component
assembly uses one coordinate already in the critical target. -/
theorem absoluteMeasuredEndpoint_connected_iff {n : ℕ} (hn : absoluteMeasuredEndpointThreshold ≤ n) :
    PrescribedMetricAt.{u} n ↔ PrescribedMetricAtConnected.{u} n :=
  prescribedMetricAt_iff_connected (absoluteMeasuredEndpoint_dimension hn).targetCoordinate

theorem prescribedMetricTarget_of_absoluteMeasuredConnected
    (connected : ∀ n ≥ absoluteMeasuredEndpointThreshold, PrescribedMetricAtConnected.{u} n) :
    PrescribedMetricTarget.{u} :=
  ⟨absoluteMeasuredEndpointThreshold,fun n hn => (absoluteMeasuredEndpoint_connected_iff hn).mpr (connected n hn)⟩

open Module Submodule MeasureTheory GlobalEmbedding.Paper SignedPencilScratch SignedPencils.P03
open scoped MeasureTheory

variable {I Z N V S X : Type*} [Fintype I]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private local instance opaSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Apply A's measured joint election at the literal registered loss.
The absolute threshold is already fixed when the material spaces,
original stress operator, labels, masks and raw chart are supplied.
All three exceptional sets use one original raw parameter and all
subsequent stress directions and signs are quantified afterward. -/
theorem ae_absoluteMeasured_signed_patches {n p b e l : ℕ}
    (hn : absoluteMeasuredEndpointThreshold ≤ n)
    (B : Z →L[ℝ] N) (hB : Function.Surjective B)
    (T : S × V → MaterialCubicOperator Z X)
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (hmarks : finrank ℝ S≤n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z∈Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C z),second z)) Ω)
    (hraw : ∀ z∈Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph B hB (C (q,z.2)),second (q,z.2))) z.1))
    (hl : l≤n/20) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a)∈Ω →
      let s := (a,second (q,a))
      s∈O → ∀ hi : Function.Injective (materialCubicForm (T s)),
      let W := materialCubicHeld (T s)
      let «D» := supportedMaterialResidual (T s) hi (C (q,a))
      let P := span ℝ (range (β s))
      n/20-1≤finrank ℝ P → finrank ℝ P≤l →
      (∀ L : Finset I, L.card=b → span ℝ (measuredTerminalLabel (β s) '' (L : Set I))=⊤) →
      e+b≤(Finset.univ.filter (fun i => mask s i≠0)).card+1 →
      (∀ L : Finset I, L.card=e → (∀ i∈L, mask s i≠0) →
        span ℝ (heldCubicSquare W P (measuredTerminalLabel (β s)) (mask s) '' (L : Set I))=⊤) →
      (∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x) →
      (∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+13603*ceilSqrt n) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤13603*ceilSqrt n) →
      (∀ v : «D».ker, v≠0 → 97*n/100≤finrank ℝ (kernelForm W «D» v).range) →
      ∃ hD : Function.Surjective «D», ∀ (τ : «D».ker) (sign : ℝ),
        n/9≤signedInertiaIndex (materialStressQuadratic W «D» τ) sign →
        let bad := materialAngularFailureCone W «D» ⊤ ∪ materialAngularFailureCone W «D» P
        Nonempty (MaterialSignedGroupPatch W «D» hD τ sign bad (β s) (mask s)
          96 (n/(17*96)) (n/9)) := by
  have positive : 0<n := by have h := (absoluteMeasuredEndpoint_dimension hn).source; omega
  exact ae_supported_material_signed_patches (J := 13603*ceilSqrt n) 27206 (by norm_num)
    ((le_max_right _ _).trans hn) (registeredDirectionalLoss_real positive le_rfl)
    B hB T β mask hX hZ hN hmarks O hO hT hβ hmask Ω hΩ C second hpivot hΨ hraw hl

/-- Elect one raw parameter for the original measured register at its funded
directional loss. The three label counts agree with the physical register's
signed-patch theorem, including in square dimensions. -/
theorem ae_absoluteMeasured_registered_patches {n p : ℕ}
    (hn : absoluteMeasuredEndpointThreshold ≤ n)
    (anchor : Z →L[ℝ] N) (onto : Function.Surjective anchor)
    (frame : S × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : S × V → X →L[ℝ] (Fin n → ℝ))
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X = n) (hZ : finrank ℝ Z = n+(n-1)) (hN : finrank ℝ N = n-1)
    (hmarks : finrank ℝ S ≤ n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z ∈ Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator anchor onto (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor onto (C z),second z)) Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor onto (C (q,z.2)),second (q,z.2))) z.1)) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a) ∈ Ω →
      let s := (a,second (q,a))
      s ∈ O → ∀ (basis : Basis (Fin n) ℝ X)
        (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)),
      read s = basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      ∀ hframe : (frame s).range = B.ker, ∀ hi : Function.Injective (frame s),
      let j := measuredStressCoefficientFrame B (frame s) hframe hi
      let «D» := (C (q,a)).toLinearMap.comp j.symm.toLinearMap
      measuredSignedPatchConclusion (measuredHeldForms basis B) (measuredHeldResidual basis B «D»)
        (β s) (mask s) n (13603*(Nat.sqrt n+1)) (n/20) ((31*n+9)/10) (n/20) := by
  exact ae_original_measured_signed_group_patches 27206 (by norm_num) ((le_max_right _ _).trans hn)
    (funded_direction_fee_bound (absoluteMeasuredEndpoint_dimension hn).slice.positive)
    anchor onto frame read β mask hX hZ hN hmarks O hO hf hr hβ hmask Ω hΩ C second hpivot hΨ hraw le_rfl

section RegisteredSigns

open Matrix

variable {E₁ H M Name Deletion Site Ordinary U : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E₁ H} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold IM ∞ M]
  [Fintype Name] [Countable Deletion] [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {n : ℕ} {g : Name → M → ℝ} {joint : Fin (2*(n/2)) ↪ Name}
  {basic : Fin (n/20) ↪ Name} {color : Fin (2*(n/2)) → Bool} {count : Deletion → ℕ}
  {live : ∀ d, Fin (count d) ↪ Name} {active : Deletion → Finset Site}
  {name : Site → Finset (Fin (2*(n/2)))}

/-- At each qualifying mark of the common raw election, derive both signed
patches of every nonzero residual stress. The actual range determines the
coefficient equivalence, and the complex two-direction bound supplies the
one-direction bound for the same symmetric measured table. -/
theorem ae_absoluteMeasured_registered_both_signs {p : ℕ}
    (hn : absoluteMeasuredEndpointThreshold ≤ n)
    (anchor : Z →L[ℝ] N) (onto : Function.Surjective anchor)
    (frame : S × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : S × V → X →L[ℝ] (Fin n → ℝ))
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X = n) (hZ : finrank ℝ Z = n+(n-1)) (hN : finrank ℝ N = n-1)
    (hmarks : finrank ℝ S ≤ n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z ∈ Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator anchor onto (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor onto (C z),second z)) Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor onto (C (q,z.2)),second (q,z.2))) z.1))
    (material : MaterialRankInertia IM g joint basic color count live active name)
    (reg : Matrix I (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ I, ((reg.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hcard : Fintype.card I = 4*n) (coords : U ≃ₗ[ℝ] PencilStressCoordinates n)
    (loss cost : ℕ) (hsize : 6400*(cost+1) ≤ n) (hcost : loss^2 ≤ cost*n) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a) ∈ Ω →
      let s := (a,second (q,a))
      s ∈ O → ∀ (basis : Basis (Fin n) ℝ X)
        (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ),
      let B := recordedMaterialTable A
      read s = basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      (frame s).range = B.ker → ∃ j : Z ≃ₗ[ℝ] B.ker,
      (∀ z, (j z : PencilStressCoordinates n) = frame s z) ∧
      let W := measuredHeldForms basis B
      let «D» := measuredHeldResidual basis B ((C (q,a)).toLinearMap.comp j.symm.toLinearMap)
      (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
        finrank ℂ (MaterialDirection.held (span ℂ (range u)) (fun i => (A i).map Complex.ofReal))
          ≤ 13603*(Nat.sqrt n+1)) →
      ∀ (first : Ordinary → Fin n → ℝ) (slot : Ordinary → Fin (verticalSlotCount n)) (weight : Ordinary → ℝ),
      (∀ i, weight i ≠ 0) → (∀ a i j, A (slot a) i j = weight a*(first a i*first a j)) →
      (∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm → ∀ t : Ordinary → ℂ,
        (∀ i, t i ≠ 0) → (∀ i, t i*complexCoordinateSquare Q (first i) = 0) → 97*n/100 ≤ Q.rank) →
      ∀ (x : M) (d : Deletion) (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] X),
      (∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x) →
      β s = (fun i => σ (mvfderiv IM
        (fun y => dotProduct (fun k => (reg i k : ℝ)) (fun k => g (basic k) y)) x)) →
      (Finset.univ.filter (fun i => mask s i = 0)).card ≤ loss → ∀ κ : ℝ, 0 < κ →
      (let jet := fun i => (g (basic i) x,basis.equivFun (σ (mvfderiv IM (g (basic i)) x)))
       ∀ L : Finset I, L.card = (31*n+9)/10 → ∀ v : U, B (coords v) = 0 →
         κ*‖v‖^2 ≤ ∑ i ∈ L, (mask s i*dotProduct (optionalCharacterRows reg id jet i) (coords v))^2) →
      (∀ i, IsMeasuredSquare basis B (σ (mvfderiv IM (g (live d i)) x))) →
      (∀ i, ({i} : Finset _) ∉ (active d).image name →
        IsMeasuredSquare basis B (σ (mvfderiv IM (g (joint i)) x))) →
      (∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ (active d).image name →
        IsMeasuredSquare basis B (σ (mvfderiv IM (g (joint i)) x)+σ (mvfderiv IM (g (joint j)) x))) →
      ∃ hD : Function.Surjective «D», ∀ τ : «D».ker, τ ≠ 0 →
        let P := span ℝ (range (β s))
        let bad := materialAngularFailureCone W «D» ⊤ ∪ materialAngularFailureCone W «D» P
        Nonempty (MaterialSignedGroupPatch W «D» hD τ 1 bad (β s) (mask s) 96 (n/(17*96)) (n/9)) ∧
        Nonempty (MaterialSignedGroupPatch W «D» hD τ (-1) bad (β s) (mask s) 96 (n/(17*96)) (n/9)) := by
  filter_upwards [ae_original_measured_signed_group_patches_of_range
    (J := 13603*(Nat.sqrt n+1)) (b := n/20) (e := (31*n+9)/10) (l := n/20)
    27206 (by norm_num) ((le_max_right _ _).trans hn)
    (funded_direction_fee_bound (absoluteMeasuredEndpoint_dimension hn).slice.positive)
    anchor onto frame read β mask hX hZ hN hmarks O hO hf hr hβ hmask Ω hΩ C second
    hpivot hΨ hraw le_rfl] with q elect
  intro a ha
  dsimp only
  intro hs basis A hread hframe
  let s := (a,second (q,a))
  let B := recordedMaterialTable A
  obtain ⟨j, hj, elected⟩ := elect a ha hs basis B hread hframe
  refine ⟨j, hj, ?_⟩
  let W := measuredHeldForms basis B
  let «D» := measuredHeldResidual basis B ((C (q,a)).toLinearMap.comp j.symm.toLinearMap)
  intro two first slot weight hw hrow hrank
  intro x d σ hg hlabel hzeros κ hκ hfloor hord hsingle hpair
  have twoReal (u v : X) (huv : LinearIndependent ℝ ![u,v]) :
      finrank ℝ (doubleStressKernel W u v) ≤ 13603*(Nat.sqrt n+1) := by
    let dirs : Fin 2 → X := ![u,v]
    have hi : LinearIndependent ℂ (fun i => measuredComplexDirection basis (dirs i)) :=
      measuredComplexDirection_independent basis huv
    have bound := measured_direction_finrank_le_complex_held basis B
      (fun i => (A i).map Complex.ofReal) (measuredComplexMatrix_recorded_pairing basis A)
      (doubleStressKernel W u v) (range dirs) (by
        rintro w _ ⟨i,rfl⟩
        have hz : ((W.subtype.flip u).prod (W.subtype.flip v)) w.val = 0 := w.property
        fin_cases i
        · exact congrArg Prod.fst hz
        · exact congrArg Prod.snd hz)
    rw [← Set.range_comp] at bound
    exact bound.trans (two _ hi)
  have rankReal := measured_residual_rank_of_weighted_ordinary basis B «D»
    first slot weight hw
    (fun i => recordedMaterialTable_square A (slot i) (weight i) (first i) (hrow i)) _ hrank
  rw [hlabel] at elected ⊢
  exact measured_signed_patches_both_signs_of_double material x d hg σ reg hdet hcard coords basis B «D» (mask s)
    loss cost hsize hcost hzeros κ hκ hfloor twoReal rankReal hord hsingle hpair elected

open scoped AtlasParameterInstances

/-- Intersect the original raw group election with the released ordinary
rank election on the same affine parameter. The rank of every residual
stress is obtained from the actual retained rows of the recorded table;
it is not a new hypothesis on the later signed-patch consumer. -/
theorem ae_absoluteMeasured_registered_released_both_signs {p : ℕ}
    (hn : absoluteMeasuredEndpointThreshold ≤ n)
    (anchor : Z →L[ℝ] N) (onto : Function.Surjective anchor)
    (frame : S × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : S × V → X →L[ℝ] (Fin n → ℝ))
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X = n) (hZ : finrank ℝ Z = n+(n-1)) (hN : finrank ℝ N = n-1)
    (hmarks : finrank ℝ S ≤ n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z ∈ Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator anchor onto (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor onto (C z),second z)) Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor onto (C (q,z.2)),second (q,z.2))) z.1))
    (atlas : FiniteJetAtlas IM M)
    (parameters : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas Name)
    (f₀ : Name → M → ℝ) (hf₀ : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b₀ : Basis (Fin n) ℝ E₁)
    (releasedCount : Deletion → ℕ) (releasedNames : ∀ d, Fin (releasedCount d) ↪ Name)
    (released : ∀ d, releasedOrdinaryInventory n (releasedCount d))
    (reg : Matrix I (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ I, ((reg.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hcard : Fintype.card I = 4*n) (coords : U ≃ₗ[ℝ] PencilStressCoordinates n)
    (loss cost : ℕ) (hsize : 6400*(cost+1) ≤ n) (hcost : loss^2 ≤ cost*n) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a) ∈ Ω →
      let s := (a,second (q,a))
      s ∈ O → ∀ (basis : Basis (Fin n) ℝ X)
        (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ),
      let B := recordedMaterialTable A
      read s = basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      (frame s).range = B.ker → ∃ j : Z ≃ₗ[ℝ] B.ker,
      (∀ z, (j z : PencilStressCoordinates n) = frame s z) ∧
      let W := measuredHeldForms basis B
      let «D» := measuredHeldResidual basis B ((C (q,a)).toLinearMap.comp j.symm.toLinearMap)
      (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
        finrank ℂ (MaterialDirection.held (span ℂ (range u)) (fun i => (A i).map Complex.ofReal))
          ≤ 13603*(Nat.sqrt n+1)) →
      ∀ (center : atlas.centers) (y : E₁), y ∈ (extChartAt IM (center : M)).target →
      ∀ omitted : Deletion,
      let first := releasedMaterialFirsts atlas parameters f₀ b₀ (releasedNames omitted) center (q,y)
      ∀ (slot : Fin (releasedCount omitted) → Fin (verticalSlotCount n))
        (weight : Fin (releasedCount omitted) → ℝ),
      (∀ i, weight i ≠ 0) → (∀ a i j, A (slot a) i j = weight a*(first a i*first a j)) →
      ∀ field : Name → M → ℝ,
      MaterialRankInertia IM field joint basic color count live active name →
      ∀ (x : M) (d : Deletion) (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] X),
      (∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (field (basic i)) x) →
      β s = (fun i => σ (mvfderiv IM
        (fun y => dotProduct (fun k => (reg i k : ℝ)) (fun k => field (basic k) y)) x)) →
      (Finset.univ.filter (fun i => mask s i = 0)).card ≤ loss → ∀ κ : ℝ, 0 < κ →
      (let jet := fun i => (field (basic i) x,basis.equivFun (σ (mvfderiv IM (field (basic i)) x)))
       ∀ L : Finset I, L.card = (31*n+9)/10 → ∀ v : U, B (coords v) = 0 →
         κ*‖v‖^2 ≤ ∑ i ∈ L, (mask s i*dotProduct (optionalCharacterRows reg id jet i) (coords v))^2) →
      (∀ i, IsMeasuredSquare basis B (σ (mvfderiv IM (field (live d i)) x))) →
      (∀ i, ({i} : Finset _) ∉ (active d).image name →
        IsMeasuredSquare basis B (σ (mvfderiv IM (field (joint i)) x))) →
      (∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ (active d).image name →
        IsMeasuredSquare basis B (σ (mvfderiv IM (field (joint i)) x)+σ (mvfderiv IM (field (joint j)) x))) →
      ∃ hD : Function.Surjective «D», ∀ τ : «D».ker, τ ≠ 0 →
        let P := span ℝ (range (β s))
        let bad := materialAngularFailureCone W «D» ⊤ ∪ materialAngularFailureCone W «D» P
        Nonempty (MaterialSignedGroupPatch W «D» hD τ 1 bad (β s) (mask s) 96 (n/(17*96)) (n/9)) ∧
        Nonempty (MaterialSignedGroupPatch W «D» hD τ (-1) bad (β s) (mask s) 96 (n/(17*96)) (n/9)) := by
  filter_upwards [ae_original_measured_signed_group_patches_of_range
    (J := 13603*(Nat.sqrt n+1)) (b := n/20) (e := (31*n+9)/10) (l := n/20)
    27206 (by norm_num) ((le_max_right _ _).trans hn)
    (funded_direction_fee_bound (absoluteMeasuredEndpoint_dimension hn).slice.positive)
    anchor onto frame read β mask hX hZ hN hmarks O hO hf hr hβ hmask Ω hΩ C second
    hpivot hΨ hraw le_rfl,
    ae_releasedComplexOrdinary
      (absoluteEndpointThreshold_released (absoluteMeasuredEndpoint_base hn))
      atlas parameters f₀ hf₀ b₀ releasedCount releasedNames released] with q elect whole
  intro a ha
  dsimp only
  intro hs basis A hread hframe
  let s := (a,second (q,a))
  let B := recordedMaterialTable A
  obtain ⟨j, hj, elected⟩ := elect a ha hs basis B hread hframe
  refine ⟨j, hj, ?_⟩
  let W := measuredHeldForms basis B
  let «D» := measuredHeldResidual basis B ((C (q,a)).toLinearMap.comp j.symm.toLinearMap)
  intro two center y hy omitted
  let first := releasedMaterialFirsts atlas parameters f₀ b₀ (releasedNames omitted) center (q,y)
  intro slot weight hw hrow field material
  intro x d σ hg hlabel hzeros κ hκ hfloor hord hsingle hpair
  have twoReal (u v : X) (huv : LinearIndependent ℝ ![u,v]) :
      finrank ℝ (doubleStressKernel W u v) ≤ 13603*(Nat.sqrt n+1) := by
    let dirs : Fin 2 → X := ![u,v]
    have hi : LinearIndependent ℂ (fun i => measuredComplexDirection basis (dirs i)) :=
      measuredComplexDirection_independent basis huv
    have bound := measured_direction_finrank_le_complex_held basis B
      (fun i => (A i).map Complex.ofReal) (measuredComplexMatrix_recorded_pairing basis A)
      (doubleStressKernel W u v) (range dirs) (by
        rintro w _ ⟨i,rfl⟩
        have hz : ((W.subtype.flip u).prod (W.subtype.flip v)) w.val = 0 := w.property
        fin_cases i
        · exact congrArg Prod.fst hz
        · exact congrArg Prod.snd hz)
    rw [← Set.range_comp] at bound
    exact bound.trans (two _ hi)
  have releasedRank :
      ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
        ∀ t : Fin (releasedCount omitted) → ℂ, (∀ i, t i ≠ 0) →
          (∀ i, t i*complexCoordinateSquare Q (first i) = 0) → 97*n/100 ≤ Q.rank := by
    intro Q hQ hsym t ht hz
    have bound := whole center y hy omitted Q hQ hsym
      (fun i => (mul_eq_zero.mp (hz i)).resolve_left (ht i))
    have cut : 97*n/100 ≤ 98*n/100 := Nat.div_le_div_right (by omega)
    exact cut.trans bound.le
  have rankReal := measured_residual_rank_of_weighted_ordinary basis B «D»
    first slot weight hw
    (fun i => recordedMaterialTable_square A (slot i) (weight i) (first i) (hrow i)) _ releasedRank
  rw [hlabel] at elected ⊢
  exact measured_signed_patches_both_signs_of_double material x d hg σ reg hdet hcard coords basis B «D» (mask s)
    loss cost hsize hcost hzeros κ hκ hfloor twoReal rankReal hord hsingle hpair elected

#print axioms ae_absoluteMeasured_registered_released_both_signs

/-- The affine field supplying the original inertia inventory and all label derivatives
comes from the same raw parameter as the released squares and the measured residual. -/
theorem ae_absoluteMeasured_registered_affine_both_signs {p : ℕ}
    (hn : absoluteMeasuredEndpointThreshold ≤ n)
    (anchor : Z →L[ℝ] N) (onto : Function.Surjective anchor)
    (frame : S × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : S × V → X →L[ℝ] (Fin n → ℝ))
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X = n) (hZ : finrank ℝ Z = n+(n-1)) (hN : finrank ℝ N = n-1)
    (hmarks : finrank ℝ S ≤ n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z ∈ Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator anchor onto (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor onto (C z),second z)) Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor onto (C (q,z.2)),second (q,z.2))) z.1))
    (atlas : FiniteJetAtlas IM M)
    (parameters : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas Name)
    (f₀ : Name → M → ℝ) (hf₀ : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b₀ : Basis (Fin n) ℝ E₁)
    (siteColor : Site → Fin (fundedColors n))
    (independentColors : ∀ d, Set.InjOn siteColor (↑(active d) : Set Site))
    (oldInventory : ∀ d, verticalSlotCount n ≤ count d + inertiaBatchSlots n + 13603*(n*ceilSqrt n))
    (supports : ∀ d s, s ∈ (active d).image name → s.card ≤ 2)
    (releasedCount : Deletion → ℕ) (releasedNames : ∀ d, Fin (releasedCount d) ↪ Name)
    (released : ∀ d, releasedOrdinaryInventory n (releasedCount d))
    (reg : Matrix I (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ I, ((reg.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hcard : Fintype.card I = 4*n) (coords : U ≃ₗ[ℝ] PencilStressCoordinates n)
    (loss cost : ℕ) (hsize : 6400*(cost+1) ≤ n) (hcost : loss^2 ≤ cost*n) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a) ∈ Ω →
      let s := (a,second (q,a))
      s ∈ O → ∀ (basis : Basis (Fin n) ℝ X)
        (A : Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ),
      let B := recordedMaterialTable A
      read s = basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      (frame s).range = B.ker → ∃ j : Z ≃ₗ[ℝ] B.ker,
      (∀ z, (j z : PencilStressCoordinates n) = frame s z) ∧
      let W := measuredHeldForms basis B
      let «D» := measuredHeldResidual basis B ((C (q,a)).toLinearMap.comp j.symm.toLinearMap)
      (∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
        finrank ℂ (MaterialDirection.held (span ℂ (range u)) (fun i => (A i).map Complex.ofReal))
          ≤ 13603*(Nat.sqrt n+1)) →
      ∀ (center : atlas.centers) (y : E₁), y ∈ (extChartAt IM (center : M)).target →
      ∀ omitted : Deletion,
      let first := releasedMaterialFirsts atlas parameters f₀ b₀ (releasedNames omitted) center (q,y)
      ∀ (slot : Fin (releasedCount omitted) → Fin (verticalSlotCount n))
        (weight : Fin (releasedCount omitted) → ℝ),
      (∀ i, weight i ≠ 0) → (∀ a i j, A (slot a) i j = weight a*(first a i*first a j)) →
      let field := affineGlobalField atlas f₀ (parameters q)
      ∀ (x : M) (d : Deletion) (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] X),
      β s = (fun i => σ (mvfderiv IM
        (fun y => dotProduct (fun k => (reg i k : ℝ)) (fun k => field (basic k) y)) x)) →
      (Finset.univ.filter (fun i => mask s i = 0)).card ≤ loss → ∀ κ : ℝ, 0 < κ →
      (let jet := fun i => (field (basic i) x,basis.equivFun (σ (mvfderiv IM (field (basic i)) x)))
       ∀ L : Finset I, L.card = (31*n+9)/10 → ∀ v : U, B (coords v) = 0 →
         κ*‖v‖^2 ≤ ∑ i ∈ L, (mask s i*dotProduct (optionalCharacterRows reg id jet i) (coords v))^2) →
      (∀ i, IsMeasuredSquare basis B (σ (mvfderiv IM (field (live d i)) x))) →
      (∀ i, ({i} : Finset _) ∉ (active d).image name →
        IsMeasuredSquare basis B (σ (mvfderiv IM (field (joint i)) x))) →
      (∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ (active d).image name →
        IsMeasuredSquare basis B (σ (mvfderiv IM (field (joint i)) x)+σ (mvfderiv IM (field (joint j)) x))) →
      ∃ hD : Function.Surjective «D», ∀ τ : «D».ker, τ ≠ 0 →
        let P := span ℝ (range (β s))
        let bad := materialAngularFailureCone W «D» ⊤ ∪ materialAngularFailureCone W «D» P
        Nonempty (MaterialSignedGroupPatch W «D» hD τ 1 bad (β s) (mask s) 96 (n/(17*96)) (n/9)) ∧
        Nonempty (MaterialSignedGroupPatch W «D» hD τ (-1) bad (β s) (mask s) 96 (n/(17*96)) (n/9)) := by
  have dim : finrank ℝ E₁ = n := by simpa using Module.finrank_eq_card_basis b₀
  have groups := ae_absoluteMeasured_registered_released_both_signs
    (joint := joint) (basic := basic) (color := color) (count := count) (live := live)
    (active := active) (name := name)
    hn anchor onto frame read β mask hX hZ hN hmarks O hO hf hr hβ hmask Ω hΩ C second hpivot hΨ hraw
    atlas parameters f₀ hf₀ b₀ releasedCount releasedNames released reg hdet hcard coords loss cost hsize hcost
  have inertia := ae_realSliceRankInertia (absoluteEndpointThreshold_realSlice (absoluteMeasuredEndpoint_base hn))
    atlas parameters f₀ hf₀ b₀ dim joint basic color count live active name siteColor independentColors oldInventory supports
  filter_upwards [groups, inertia] with q elected material
  let field := affineGlobalField atlas f₀ (parameters q)
  have smooth (i : Name) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (field i) :=
    (hf₀ i).add (finiteJetField_contMDiff atlas (parameters q) i)
  intro a ha
  dsimp only
  intro hs basis A hread hframe
  obtain ⟨j,hj,available⟩ := elected a ha hs basis A hread hframe
  refine ⟨j,hj,?_⟩
  intro two center y hy omitted
  try dsimp only
  intro slot weight hw hrow
  try dsimp only
  intro x d σ
  exact available two center y hy omitted slot weight hw hrow field material x d σ
    (fun i => (smooth (basic i)).mdifferentiableAt (by simp))

#print axioms ae_absoluteMeasured_registered_affine_both_signs

end RegisteredSigns

end MeasuredDimension

end CriticalEmbedding.Endpoint

