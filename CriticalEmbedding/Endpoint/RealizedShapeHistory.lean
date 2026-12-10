import CriticalEmbedding.Endpoint.OrdinaryPhaseAnchor
import CriticalEmbedding.Incidence.RegisteredFundingFrame
import CriticalEmbedding.Incidence.MeasuringCoupling

/-!
# The finite installation as the old frame in the terminal window

All measured axes, the actual post-pulse spare, and the complementary
coordinates are retained. The chart reading uses the paid reciprocal
ordinary amplitude, so that a row reader reproduces its normalized
model on the full observation domain.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Filter Function Manifold Module GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.PolarGap Installation.FirstJetClass Installation.NativeAccelerationJets Installation.DonorGramJets
open Convergence Convergence.Smoothing Correction.Phase1 CriticalEmbedding.NewBatch06 Installation.NativeCircleJets
open scoped ContDiff InnerProductSpace BigOperators Classical Topology

set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
private abbrev rshMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev rshMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev rshMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev rshMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] rshMapNorm rshMapSeminorm rshMapSpace rshMapOpNorm
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
private local instance rshLinNorm (n p : ℕ) : NormedAddCommGroup (Eu n →L[ℝ] Eu p) := inferInstance
private local instance rshLinSpace (n p : ℕ) : NormedSpace ℝ (Eu n →L[ℝ] Eu p) := inferInstance
private local instance rshTensorNorm (n p : ℕ) : NormedAddCommGroup (HeldShapeTensor n p) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rshTensorSpace (n p : ℕ) : NormedSpace ℝ (HeldShapeTensor n p) :=
  ContinuousLinearMap.toNormedSpace
private local instance rshTensorHomNorm (n p q : ℕ) : NormedAddCommGroup (HeldShapeTensor n p →L[ℝ] HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rshTensorHomSpace (n p q : ℕ) : NormedSpace ℝ (HeldShapeTensor n p →L[ℝ] HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedSpace

section Positions

variable {q m k n p : ℕ} {Rest M : Type*}
variable (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))

def recipeKind (i : Fin q) : RowKind :=
  match names i with
  | .inl _ => .ordinary
  | .inr (.inl _) => .pulse
  | .inr (.inr _) => .spare

def recipePulseIndex : Fin q := names.symm (.inr (.inl ()))

def recipeRowPhase (data : Recipe M m k) (inv : Eu n → M) (i : Fin q) : Eu n → ℝ :=
  match names i with
  | .inl a => data.phase a ∘ inv
  | .inr (.inl _) => data.pulsePhase ∘ inv
  | .inr (.inr _) => 0

def strengthRecipe (base : Recipe M m k) (χ : Fin m → M → ℝ) (C : ℝ) : Recipe M m k :=
  {base with amplitude := fun i x => (1-χ i x+χ i x/C)⁻¹}

@[simp] theorem strengthRecipe_phase (base : Recipe M m k) (χ : Fin m → M → ℝ) (C : ℝ) (i : Fin m) :
    (strengthRecipe base χ C).phase i = base.phase i := rfl

theorem strengthRecipe_positive (base : Recipe M m k) (χ : Fin m → M → ℝ) {C : ℝ} (hC : 1≤C) (i : Fin m)
    (x : M) (lo : 0 ≤ χ i x) (hi : χ i x ≤ 1) : 0 < (strengthRecipe base χ C).amplitude i x := by
  apply inv_pos.mpr
  have h : 0<C := zero_lt_one.trans_le hC
  by_cases edge : χ i x=1
  · rw [edge,sub_self,zero_add]
    exact one_div_pos.mpr h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne hi edge)) (div_nonneg lo h.le)

theorem strengthRecipe_smooth [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (base : Recipe M m k)
    (χ : Fin m → M → ℝ) {C : ℝ} (hC : 1≤C) (i : Fin m)
    (reg : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,ℝ) ∞ (χ i)) (range : ∀ x, 0≤χ i x ∧ χ i x≤1) :
    ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,ℝ) ∞ ((strengthRecipe base χ C).amplitude i) := by
  have h : 0<C := zero_lt_one.trans_le hC
  change ContMDiff _ _ _ (fun x => (1-χ i x+χ i x/C)⁻¹)
  apply ((contMDiff_const.sub reg).add (reg.div₀ contMDiff_const (fun _ => h.ne'))).inv₀
  intro x
  exact (inv_pos.mp (strengthRecipe_positive base χ hC i x (range x).1 (range x).2)).ne'

/-- The input is the complete frame at the actual material point.
The pulse coefficient reads the norm of the pre-pulse acceleration;
the transported spare is its post-pulse axis. -/
def recipeTerminalFrame (data : Recipe M m k) (χ : Fin m → M → ℝ) (inv : Eu n → M)
    (point : Eu n → Eu n) (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) : OldFrame n p q where
  frame := axes
  kind := recipeKind names
  cutoff := fun i y => match names i with
    | .inl a => χ a (inv (point y))
    | .inr _ => 0
  pulseAmplitude := fun _ y => data.pulseAmplitude (inv (point y))
  pulseAcceleration := fun _ y => accel (inv (point y))
  phase := recipeRowPhase names data inv

theorem recipeTerminalFrame_ordinary (base : Recipe M m k) (χ : Fin m → M → ℝ) (C : ℝ) (inv : Eu n → M)
    (point : Eu n → Eu n) (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) (a : Fin m) (y : Eu n) :
    let data := strengthRecipe base χ C
    let frame := recipeTerminalFrame names data χ inv point axes accel
    let i := names.symm (.inl a)
    frame.kind i = .ordinary ∧ frame.phase i = data.phase a ∘ inv ∧
    frame.modelWeight C i y = data.amplitude a (inv (point y)) := by
  dsimp only
  simp [recipeTerminalFrame,recipeRowPhase,recipeKind,OldFrame.gain,OldFrame.modelWeight,strengthRecipe]

theorem recipeTerminalFrame_pulse (data : Recipe M m k) (χ : Fin m → M → ℝ) (C : ℝ) (inv : Eu n → M)
    (point : Eu n → Eu n) (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) (y : Eu n) :
    let f := recipeTerminalFrame names data χ inv point axes accel
    let i := recipePulseIndex names
    f.kind i = .pulse ∧ f.phase i = data.pulsePhase ∘ inv ∧
    f.modelWeight C i y = data.pulseAmplitude (inv (point y))*‖accel (inv (point y))‖ := by
  dsimp only
  simp [recipeTerminalFrame,recipeRowPhase,recipeKind,recipePulseIndex,OldFrame.modelWeight]

theorem recipeTerminalFrame_spare (data : Recipe M m k) (χ : Fin m → M → ℝ) (C : ℝ) (inv : Eu n → M)
    (point : Eu n → Eu n) (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) (a : Rest) (y : Eu n) :
    let f := recipeTerminalFrame names data χ inv point axes accel
    let i := names.symm (.inr (.inr a))
    f.kind i = .spare ∧ f.modelWeight C i y = 0 := by
  dsimp only
  simp [recipeTerminalFrame,recipeKind,OldFrame.modelWeight]

end Positions

section Physical

variable {q m k n p : ℕ} {M Rest : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- These are TB07's actual initial columns obtained from the
distinguished positions in the supplied initial normal frame. Local
weak inputs are kept separately and retain their original weights. -/
def recipeInitialColumns (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x) (weak : Fin k → M → Eu p) :
    InitialColumns M p m k where
  measured := fun i x => seed x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inl i)))
  spare := fun x => seed x (EuclideanSpace.basisFun (Fin q) ℝ (recipePulseIndex names))
  weak := weak

def recipeCarriedAxes (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x)
    (h : State M p) (carried : Carries (n := n) F h) (x : M) : Eu q →ₗᵢ[ℝ] Eu p :=
  (carried.normalIsometry x).comp (seed x)

theorem recipeCarriedAxes_mem (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x)
    (h : State M p) (carried : Carries (n := n) F h) (x : M) (v : Eu q) :
    recipeCarriedAxes F seed h carried x v ∈ normalSpace (I := IM) h.F x :=
  carried.mem x _ (seed x v).property

theorem recipeCarriedAxes_measured (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x) (weak : Fin k → M → Eu p)
    (h : State M p) (carried : Carries (n := n) F h) (a : Fin m) (x : M) :
    recipeCarriedAxes F seed h carried x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inl a))) =
      h.read ((recipeInitialColumns names F seed weak).measured a) x := rfl

theorem recipeCarriedAxes_pulse (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x) (weak : Fin k → M → Eu p)
    (h : State M p) (carried : Carries (n := n) F h) (x : M) :
    recipeCarriedAxes F seed h carried x (EuclideanSpace.basisFun (Fin q) ℝ (recipePulseIndex names)) =
      h.read (recipeInitialColumns names F seed weak).spare x := rfl

/-- Both pre- and post-pulse states are from one call to the actual
finite recursion. This frame includes all unused complementary axes. -/
def realizedRecipeFrame (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (base : Recipe M m k)
    (χ : Fin m → M → ℝ) (C : ℝ) (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x)
    (weak : Fin k → M → Eu p) (r : Fin m → FiniteInstallationFamily.Scale) (slope : Fin m → ℝ)
    (rp : FiniteInstallationFamily.Scale) (up : ℝ) (inv : Eu n → M) (point : Eu n → Eu n)
    (valid : (recipeInitialColumns names F seed weak).Valid (n := n) (strengthRecipe base χ C) F)
    (doors : ∀ i ≤ m, ProjectionDoor (n := n)
      (realize (n := n) (strengthRecipe base χ C) (recipeInitialColumns names F seed weak) F r slope rp up i).F
      (realize (n := n) (strengthRecipe base χ C) (recipeInitialColumns names F seed weak) F r slope rp up (i+1)).F) :
    OldFrame n p q :=
  let data := strengthRecipe base χ C
  let cols := recipeInitialColumns names F seed weak
  let state := realize (n := n) data cols F r slope rp up
  let carried := realize_carries data cols F r slope rp up valid doors (m+1)
  recipeTerminalFrame names data χ inv point (fun y => recipeCarriedAxes F seed (state (m+1)) carried (inv (point y)))
    (fun x => pulseK data cols (state m) (x,(rp:ℝ)⁻¹*data.pulsePhase x))

end Physical

section Model

variable {n p q : ℕ}

/-- The aggregate vector held model in the ambient Euclidean target,
before its coordinates are read. In particular, the reader has not
yet multiplied the ordinary coefficient by its reciprocal. -/
def unweightedReaderModel (f : OldFrame n p q) (C : ℝ) (point : Eu n → Eu n) (y : Eu n) :
    HeldShapeTensor n p :=
  ∑ i : Fin q, let ξ := fderiv ℝ (f.phase i) (point y)
    ξ.smulRight (ξ.smulRight (f.modelWeight C i y • f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)))

theorem unweightedReaderModel_apply (f : OldFrame n p q) (C : ℝ) (point : Eu n → Eu n) (y v z : Eu n) :
    unweightedReaderModel f C point y v z = ∑ i : Fin q,
      (f.modelWeight C i y*fderiv ℝ (f.phase i) (point y) v*fderiv ℝ (f.phase i) (point y) z) •
        (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) := by
  simp only [unweightedReaderModel,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1 <;> ring

theorem rowReader_on_frameAxis (f : OldFrame n p q) (C : ℝ) (y : Eu n) (i j : Fin q) :
    f.rowReader C i y (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ j)) =
      if i=j then f.gain C i y • EuclideanSpace.basisFun (Fin q) ℝ i else 0 := by
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  change inner ℝ (f.frame y (e i)) (f.frame y (e j)) • (f.gain C i y • e i) = _
  rw [(f.frame y).inner_map_map]
  by_cases eqn : i=j
  · subst j
    simp [e,real_inner_self_eq_norm_sq]
  · rw [if_neg eqn,e.orthonormal.inner_eq_zero eqn,zero_smul]

/-- Apply each genuine row reader to all ambient summands. Orthogonality
leaves exactly its true coordinate, including the zero spare rows. -/
theorem rowReader_model (f : OldFrame n p q) (C : ℝ) (point : Eu n → Eu n) (y : Eu n) (i : Fin q) :
    readTensor (f.rowReader C i y) (unweightedReaderModel f C point y) = f.rowModel C i point y := by
  ext v z : 2
  change f.rowReader C i y (unweightedReaderModel f C point y v z) = _
  rw [unweightedReaderModel_apply,map_sum]
  simp only [map_smul,rowReader_on_frameAxis]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
    simp only [OldFrame.rowModel,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_smul]
    exact congrArg (· • EuclideanSpace.basisFun (Fin q) ℝ i) (by ring)
  · intro a _ ha
    rw [if_neg (Ne.symm ha),smul_zero]
  · simp

/-- Orthogonality of the carried frame to the actual old tangent gives
every row reader's projection identity; summation gives the full one. -/
theorem oldFrame_normalReaders (f : OldFrame n p q) (C : ℝ) (y : Eu n) (E : Submodule ℝ (Eu p))
    (member : ∀ i : Fin q, f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i) ∈ E) :
    (∀ i, (f.rowReader C i y).comp E.starProjection = f.rowReader C i y) ∧
      (f.reader C y).comp E.starProjection = f.reader C y := by
  have one (i : Fin q) : (f.rowReader C i y).comp E.starProjection = f.rowReader C i y := by
    ext v : 1
    let e := EuclideanSpace.basisFun (Fin q) ℝ i
    change inner ℝ (f.frame y e) (E.starProjection v) • (f.gain C i y • e) = inner ℝ (f.frame y e) v • (f.gain C i y • e)
    rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (member i)]
  refine ⟨one,?_⟩
  ext v : 1
  change (∑ i, f.rowReader C i y) (E.starProjection v) = (∑ i, f.rowReader C i y) v
  simp only [ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (one i) v

end Model

section SameHistory

variable {q m k n p : ℕ} {M Rest : Type*} [Fintype Rest]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

private theorem actualRecipePhase_chart (φ : M → ℝ) (e : OpenPartialHomeomorph M (Eu n))
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M) (x : Eu n) (hx : x ∈ e.target)
    (hφ : MDifferentiableAt IM 𝓘(ℝ,ℝ) φ (e.symm x)) (v : Eu n) :
    mvfderiv IM φ (e.symm x) (inverseChartTangent e x v) =
      fderiv ℝ (φ ∘ (e.symm : Eu n → M)) x v := by
  have d := mvfderiv_comp_apply x hφ
    ((contMDiffAt_symm_of_mem_maximalAtlas chart hx).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm v)
  rw [mvfderiv_eq_fderiv] at d
  exact d.symm

/-- Pull the exact source tensor of the held model through the chart.
The pulse test is on the very same finite recursion and carries its
actual acceleration norm. This identifies the vector model to which
the final shape error must be compared. -/
theorem realizedRecipeFrame_heldModel (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (base : Recipe M m k)
    (χ : Fin m → M → ℝ) (C : ℝ) (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x)
    (weak : Fin k → M → Eu p) (r : Fin m → FiniteInstallationFamily.Scale) (slope : Fin m → ℝ)
    (rp : FiniteInstallationFamily.Scale) (up : ℝ) (e : OpenPartialHomeomorph M (Eu n)) (point : Eu n → Eu n)
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (valid : (recipeInitialColumns names F seed weak).Valid (n := n) (strengthRecipe base χ C) F)
    (doors : ∀ i ≤ m, ProjectionDoor (n := n)
      (realize (n := n) (strengthRecipe base χ C) (recipeInitialColumns names F seed weak) F r slope rp up i).F
      (realize (n := n) (strengthRecipe base χ C) (recipeInitialColumns names F seed weak) F r slope rp up (i+1)).F)
    (y v z : Eu n) (inside : point y ∈ e.target)
    (smooth : ∀ a, MDifferentiableAt IM 𝓘(ℝ,ℝ) (base.phase a) (e.symm (point y)))
    (pulse : MDifferentiableAt IM 𝓘(ℝ,ℝ) base.pulsePhase (e.symm (point y))) :
    let data := strengthRecipe base χ C
    let cols := recipeInitialColumns names F seed weak
    let state := realize (n := n) data cols F r slope rp up
    let frame := realizedRecipeFrame names base χ C F seed weak r slope rp up e.symm point valid doors
    let x := e.symm (point y)
    let tangent := inverseChartTangent e (point y)
    unweightedReaderModel frame C point y v z =
      pulseHeldModel data cols (state m) rp up x (tangent v) (tangent z) := by
  intro data cols state frame x tangent
  let track := recipeCarriedAxes F seed (state (m+1)) (realize_carries data cols F r slope rp up valid doors (m+1))
  let accel := fun x => pulseK data cols (state m) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
  let post := pulseStep (n := n) data cols (state m) rp up
  have step : state (m+1) = post := realize_pulse data cols F r slope rp up
  let term (i : Fin q) := (frame.modelWeight C i y*fderiv ℝ (frame.phase i) (point y) v*
    fderiv ℝ (frame.phase i) (point y) z) • frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)
  have ordinary (a : Fin m) : term (names.symm (.inl a)) =
      FiniteInstallationFamily.ordinaryRow data a x (tangent v) (tangent z) • post.read (cols.measured a) x := by
    obtain ⟨_,ph,wt⟩ := recipeTerminalFrame_ordinary names base χ C e.symm point (fun y => track (e.symm (point y))) accel a y
    have axis : frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inl a))) = post.read (cols.measured a) x :=
      (recipeCarriedAxes_measured names F seed weak _ _ a x).trans (congrArg (fun st : State M p => st.read (cols.measured a) x) step)
    change _ • frame.frame y _ = _
    rw [axis]
    change (frame.modelWeight C _ y * fderiv ℝ (frame.phase _) (point y) v *
      fderiv ℝ (frame.phase _) (point y) z) • _ = _
    rw [show frame.modelWeight C (names.symm (.inl a)) y = _ from wt,show frame.phase (names.symm (.inl a)) = _ from ph]
    change _ = (data.amplitude a x*mvfderiv IM (data.phase a) x (tangent v)*
      mvfderiv IM (data.phase a) x (tangent z)) • _
    dsimp only [data, x, tangent]
    rw [show (strengthRecipe base χ C).phase a = base.phase a from rfl]
    rw [actualRecipePhase_chart (base.phase a) e chart (point y) inside (smooth a) v,actualRecipePhase_chart (base.phase a) e chart (point y) inside (smooth a) z]
  have onePulse : term (names.symm (.inr (.inl ()))) =
      (pulseRow data x (tangent v) (tangent z)*‖accel x‖) • post.read cols.spare x := by
    obtain ⟨_,ph,wt⟩ := recipeTerminalFrame_pulse names data χ C e.symm point (fun y => track (e.symm (point y))) accel y
    have axis : frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ (recipePulseIndex names)) = post.read cols.spare x :=
      (recipeCarriedAxes_pulse names F seed weak _ _ x).trans (congrArg (fun st : State M p => st.read cols.spare x) step)
    change (frame.modelWeight C (recipePulseIndex names) y*fderiv ℝ (frame.phase (recipePulseIndex names)) (point y) v*
      fderiv ℝ (frame.phase (recipePulseIndex names)) (point y) z) • frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ (recipePulseIndex names)) = _
    rw [axis,show frame.modelWeight C (recipePulseIndex names) y = _ from wt,show frame.phase (recipePulseIndex names) = _ from ph]
    change _ = ((data.pulseAmplitude x*mvfderiv IM data.pulsePhase x (tangent v)*mvfderiv IM data.pulsePhase x (tangent z))*_) • _
    dsimp only [data, x, tangent]
    rw [show (strengthRecipe base χ C).pulsePhase = base.pulsePhase from rfl]
    rw [actualRecipePhase_chart base.pulsePhase e chart (point y) inside pulse v,actualRecipePhase_chart base.pulsePhase e chart (point y) inside pulse z]
    exact congrArg (· • post.read cols.spare (e.symm (point y))) (by ring)
  have spare (a : Rest) : term (names.symm (.inr (.inr a))) = 0 := by
    have wt := (recipeTerminalFrame_spare names data χ C e.symm point (fun y => track (e.symm (point y))) accel a y).2
    change (frame.modelWeight C (names.symm (.inr (.inr a))) y * _ * _) • _ = 0
    rw [show frame.modelWeight C (names.symm (.inr (.inr a))) y = 0 from wt,zero_mul,zero_mul,zero_smul]
  rw [unweightedReaderModel_apply]
  change (∑ i, term i) = _
  rw [← names.symm.sum_comp term,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [ordinary,spare,Finset.sum_const_zero,add_zero,Fintype.sum_unique,onePulse]
  change _ = heldModel data cols post m x (tangent v) (tangent z) + _
  simp [heldModel,post,accel]

end SameHistory

section Window

open CriticalEmbedding.NewBatch09 Installation.NativeCircleJets

variable {n p q d J : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- Build the terminal window's old position, donor phase, donor axis
and donor strength from the same frame at the actual terminal scale.
The partition, torus, main packet and other installation data belong
to the original window. -/
def recipeMaterialWindow (w : Window Reg Lab Donor Copy n d p) (physical : Eu n → Eu p)
    (frame : OldFrame n p q) (payer : Donor → Fin q) : Window Reg Lab Donor Copy n d p :=
  {w with old := nativePosition physical w.center w.scale
          donorPhase := fun j => frame.phase (payer j)
          donorStrength := fun j y => frame.modelWeight w.C (payer j) y
          donorColumn := fun j y => frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))}

theorem recipeMaterialWindow_payer (w : Window Reg Lab Donor Copy n d p) (physical : Eu n → Eu p)
    (frame : OldFrame n p q) (payer : Donor → Fin q) (j : Donor) (y : Eu n) :
    let v := recipeMaterialWindow w physical frame payer
    v.donorColumn j y = frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j)) ∧
    fderiv ℝ (frame.phase (payer j)) (v.point y) = v.donorFirst j (v.point y) ∧
    v.donorStrength j y = frame.modelWeight v.C (payer j) y := ⟨rfl,rfl,rfl⟩

theorem carriedFrame_range {q n p : ℕ} (axis : Eu q →ₗᵢ[ℝ] Eu p) (A : Eu n →L[ℝ] Eu p)
    (normal : ∀ v, axis v ∈ firstJetNormal A) (injective : Injective A) (dim : q+n=p) :
    LinearMap.range axis.toLinearMap = firstJetNormal A := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact normal v
  · have hold := LinearMap.finrank_range_of_inj (f := A.toLinearMap) injective
    have haxis := LinearMap.finrank_range_of_inj (f := axis.toLinearMap) axis.injective
    have dims := (LinearMap.range A.toLinearMap).finrank_add_finrank_orthogonal
    change finrank ℝ ((LinearMap.range A.toLinearMap)ᗮ) ≤ _
    simp only [finrank_euclideanSpace_fin] at hold haxis dims
    omega

/-- The row and the differentiated model use the true linear
composition on both source slots. This single bilinear map has norm
at most one in the actual operator norms. -/
def readTensorBilinear :
    (Eu p →L[ℝ] Eu q) →L[ℝ] HeldShapeTensor n p →L[ℝ] HeldShapeTensor n q :=
  (ContinuousLinearMap.compL ℝ (Eu n) (Eu n →L[ℝ] Eu p) (Eu n →L[ℝ] Eu q)).comp
    (ContinuousLinearMap.compL ℝ (Eu n) (Eu p) (Eu q))

theorem readTensorBilinear_norm : ‖readTensorBilinear (n:=n) (p:=p) (q:=q)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro H
  let post := ContinuousLinearMap.compL ℝ (Eu n) (Eu p) (Eu q) L
  have norm : ‖post‖ ≤ ‖L‖ := post.opNorm_le_bound (norm_nonneg _) (fun A => L.opNorm_comp_le A)
  change ‖post.comp H‖ ≤ ‖L‖*‖H‖
  exact (post.opNorm_comp_le H).trans (mul_le_mul_of_nonneg_right norm (norm_nonneg _))

/-- Pull the physical vector budget at its recorded previous width
through the real terminal rescaling. Only the spatial radius is used
here. Positive derivatives of the reader are charged separately. -/
theorem lastPhysicalBudget_native {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : Window Reg Lab Donor Copy n d p) (Ω : Set (Eu n)) (r : FiniteInstallationFamily.Scale)
    (small : (w.scale:ℝ)≤r) (inside : MapsTo w.point w.domain Ω) (E : Eu n → Y) (bill : ℝ)
    (paid : JetBudget J r Ω (w.point '' w.observations) E bill) :
    JetBudget J nativeScale w.domain w.observations (E ∘ w.point) bill := by
  have affine : ContDiff ℝ J w.point := contDiff_const.add (contDiff_id.const_smul _)
  refine ⟨paid.1.comp affine.contDiffOn inside,paid.2.1,?_⟩
  intro j hj y hy
  have eqn := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling E w.center
    (inv_ne_zero w.scale.property.ne') j y
  simp only [inv_inv] at eqn
  change (1:ℝ)^j * ‖iteratedFDeriv ℝ j (fun z => E (w.center+(w.scale:ℝ) • z)) y‖ ≤ bill
  rw [one_pow,one_mul,eqn,norm_smul,Real.norm_of_nonneg (pow_nonneg w.scale.property.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.scale.property.le small j) (norm_nonneg _)).trans
    (paid.2.2 j hj _ ⟨y,hy,rfl⟩)

def undoTerminalPoint (w : Window Reg Lab Donor Copy n d p) (x : Eu n) : Eu n :=
  (w.scale:ℝ)⁻¹ • (x-w.center)

theorem undoTerminalPoint_left (w : Window Reg Lab Donor Copy n d p) (y : Eu n) :
    undoTerminalPoint w (w.point y) = y := by
  change (w.scale:ℝ)⁻¹ • ((w.center+(w.scale:ℝ) • y)-w.center) = y
  simp [smul_smul,w.scale.property.ne']

def heldPhysicalArray (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (x : Eu n) : HeldShapeTensor n p :=
  unweightedReaderModel f w.C w.point (undoTerminalPoint w x)

/-- The physical H7 discrepancy is in units of the common slope.
Converting the terminal Hessian into the native chart contributes
exactly one terminal scale; it cancels the same scale in μ. -/
theorem physicalHeldError_read (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (physical : Eu n → Eu p) (slope : ℝ) (positive : 0<slope) (slope_eq : w.μ=slope*(w.scale:ℝ))
    (i : Fin q) (y : Eu n) (reg : ContDiffAt ℝ 2 physical (w.point y))
    (axis : f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i) ∈ firstJetNormal (fderiv ℝ physical (w.point y))) :
    readTensor (f.rowReader w.C i y) (PulseStageMetricBudget.oldError physical slope (heldPhysicalArray w f) (w.point y)) =
      w.μ⁻¹ • readTensor (f.rowReader w.C i y)
        (fderiv ℝ (fderiv ℝ (nativePosition physical w.center w.scale)) y) -
          f.rowModel w.C i w.point y := by
  rw [← rowReader_model]
  ext v z : 2
  let A := f.rowReader w.C i y
  let X := f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)
  let H := fderiv ℝ (fderiv ℝ physical) (w.point y)
  have projected := congrArg (fun T : Eu n →L[ℝ] Eu n →L[ℝ] ℝ => T v z)
    (normalHessianPair_nativeSecondFormArray physical (w.point y) X axis)
  change inner ℝ X (nativeSecondFormArray physical (w.point y) v z) = inner ℝ X (H v z) at projected
  have ax : A (nativeSecondFormArray physical (w.point y) v z) = A (H v z) := by
    change inner ℝ X (nativeSecondFormArray physical (w.point y) v z) • (f.gain w.C i y • EuclideanSpace.basisFun (Fin q) ℝ i) = inner ℝ X (H v z) • (f.gain w.C i y • EuclideanSpace.basisFun (Fin q) ℝ i)
    rw [projected]
  change A ((slope⁻¹ • nativeSecondFormArray physical (w.point y)-heldPhysicalArray w f (w.point y)) v z) =
    w.μ⁻¹ • A (fderiv ℝ (fderiv ℝ (nativePosition physical w.center w.scale)) y v z) -
      A (unweightedReaderModel f w.C w.point y v z)
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul,heldPhysicalArray,
    undoTerminalPoint_left,native_hessian_apply physical w.center w.scale y v z reg,ax]
  rw [slope_eq,mul_inv_rev,smul_smul]
  congr 2 <;> field_simp [positive.ne',w.scale.property.ne'] <;> ring

end Window

section Assembly

open CriticalEmbedding.NewBatch09 Installation.NativeCircleJets

variable {n p q d J : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

def isolatedFrameCoordinate (i : Fin q) : Eu q →L[ℝ] Eu q :=
  let e := EuclideanSpace.basisFun (Fin q) ℝ i
  (innerSL ℝ e).smulRight e

theorem isolatedFrameCoordinate_axis (i j : Fin q) :
    isolatedFrameCoordinate i (EuclideanSpace.basisFun (Fin q) ℝ j) =
      if i=j then EuclideanSpace.basisFun (Fin q) ℝ j else 0 := by
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  change inner ℝ (e i) (e j) • e i = _
  by_cases h : i=j
  · subst j
    simp [e,real_inner_self_eq_norm_sq]
  · rw [if_neg h,e.orthonormal.inner_eq_zero h,zero_smul]

theorem isolatedFrameCoordinate_norm (i : Fin q) : ‖isolatedFrameCoordinate i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  let e := EuclideanSpace.basisFun (Fin q) ℝ i
  change ‖inner ℝ e v • e‖ ≤ 1*‖v‖
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal.1 i
  rw [norm_smul, Real.norm_eq_abs, he, mul_one, one_mul]
  exact (norm_inner_le_norm (𝕜 := ℝ) e v).trans (by rw [he, one_mul])

theorem isolatedFrameCoordinate_reader (f : OldFrame n p q) (C : ℝ) (i : Fin q) (y : Eu n) :
    (isolatedFrameCoordinate i).comp (f.reader C y) = f.rowReader C i y := by
  ext v : 1
  change isolatedFrameCoordinate i ((∑ a, f.rowReader C a y) v) = _
  rw [ContinuousLinearMap.sum_apply,map_sum,Finset.sum_eq_single i]
  · change isolatedFrameCoordinate i (inner ℝ _ v • (f.gain C i y • _)) = _
    rw [map_smul,map_smul,isolatedFrameCoordinate_axis,if_pos rfl] <;> rfl
  · intro a _ ha
    change isolatedFrameCoordinate i (inner ℝ _ v • (f.gain C a y • _)) = _
    rw [map_smul,map_smul,isolatedFrameCoordinate_axis,if_neg (Ne.symm ha),smul_zero,smul_zero]
  · simp

theorem isolatedFrameCoordinate_budget {O S : Set (Eu n)} (hO : IsOpen O) (hS : S ⊆ O)
    (f : OldFrame n p q) (C A : ℝ) (paid : JetBudget J nativeScale O S (f.reader C) A) (i : Fin q) :
    JetBudget J nativeScale O S (f.rowReader C i) A := by
  let proj := ContinuousLinearMap.compL ℝ (Eu p) (Eu q) (Eu q) (isolatedFrameCoordinate i)
  have bound : ‖proj‖ ≤ 1 := by
    apply proj.opNorm_le_bound zero_le_one
    intro L
    exact ((isolatedFrameCoordinate i).opNorm_comp_le L).trans (mul_le_mul_of_nonneg_right (isolatedFrameCoordinate_norm i) (norm_nonneg _))
  have eqn : f.rowReader C i = proj ∘ f.reader C := funext fun y => (isolatedFrameCoordinate_reader f C i y).symm
  rw [eqn]
  refine ⟨proj.contDiff.comp_contDiffOn paid.1,paid.2.1,?_⟩
  intro j hj y hy
  have hj' : (j:ℕ∞ω) ≤ J := by exact_mod_cast hj
  have cost := proj.norm_iteratedFDeriv_comp_left (paid.1.contDiffAt (hO.mem_nhds (hS hy))) hj'
  exact (mul_le_mul_of_nonneg_left (cost.trans (mul_le_of_le_one_left (norm_nonneg _) bound))
    (pow_nonneg nativeScale.property.le _)).trans (paid.2.2 j hj y hy)

/-- Transfer a *single* physical aggregate old-shape bill into each of
the q required row budgets. The price keeps derivatives of the whole
reader up to J; only its coordinate projections have norm at most one. -/
theorem recipeMaterialWindow_oldErrors (w : Window Reg Lab Donor Copy n d p) (physical : Eu n → Eu p)
    (f : OldFrame n p q) (payer : Donor → Fin q) (Ω : Set (Eu n)) (r : FiniteInstallationFamily.Scale)
    (L A B : ℝ) (hL : 0<L) (slope_eq : w.μ=L*(w.scale:ℝ))
    (openD : IsOpen w.domain) (seen : w.observations ⊆ w.domain) (inside : MapsTo w.point w.domain Ω)
    (small : (w.scale:ℝ)≤r) (smooth : ∀ y ∈ w.domain, ContDiffAt ℝ 2 physical (w.point y))
    (normals : ∀ y ∈ w.domain, ∀ u : Eu q, f.frame y u ∈ firstJetNormal (fderiv ℝ physical (w.point y)))
    (reader : JetBudget J nativeScale w.domain w.observations (f.reader w.C) A)
    (held : JetBudget J r Ω (w.point '' w.observations)
      (PulseStageMetricBudget.oldError physical L (heldPhysicalArray w f)) (w.eOld*B)) :
    let v := recipeMaterialWindow w physical f payer
    ∀ i, JetBudget J nativeScale v.domain v.observations
      (fun y => v.μ⁻¹ • readTensor (f.rowReader v.C i y) (fderiv ℝ (fderiv ℝ v.old) y) -
        f.rowModel v.C i v.point y) (v.eOld*((2:ℝ)^J*A*B)) := by
  intro v i
  let error := PulseStageMetricBudget.oldError physical L (heldPhysicalArray w f)
  have bound := lastPhysicalBudget_native w Ω r small inside error _ held
  have scalar := isolatedFrameCoordinate_budget openD seen f w.C A reader i
  have combined := JetBudget.bilinear openD seen readTensorBilinear readTensorBilinear_norm scalar bound
  let row := fun y => v.μ⁻¹ • readTensor (f.rowReader v.C i y) (fderiv ℝ (fderiv ℝ v.old) y) - f.rowModel v.C i v.point y
  have eqn : EqOn row (fun y => readTensor (f.rowReader w.C i y) (error (w.point y))) w.domain := by
    intro y hy
    exact (physicalHeldError_read w f physical L hL slope_eq i y (smooth y hy) (normals y hy _)).symm
  have reg : ContDiffOn ℝ J row w.domain := combined.1.congr (fun _ h => eqn h)
  have charge : (2:ℝ)^J*A*(w.eOld*B) = w.eOld*((2:ℝ)^J*A*B) := by ring
  refine ⟨reg,charge ▸ combined.2.1,?_⟩
  intro j hj y hy
  rw [((eqn.eventuallyEq_of_mem (openD.mem_nhds (seen hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  change _ ≤ w.eOld * ((2:ℝ)^J*A*B)
  rw [← charge]
  exact combined.2.2 j hj y hy

/-- Construct the actual TB07 input record. The independent main-packet
and first-derivative prices remain those of the chosen installation.
The old per-row budget, donor identities, reader projection and full
normal image are consequences here. The sole old-shape discrepancy
in the premises is the H7 vector error in physical coordinates. -/
def recipeMaterialWindow_shapeInputs (w : Window Reg Lab Donor Copy n d p) (physical : Eu n → Eu p)
    (f : OldFrame n p q) (payer : Donor → Fin q) (K Ω : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ)
    (p₀ : ShapePrices) (r : FiniteInstallationFamily.Scale) (L B : ℝ)
    (valid : (recipeMaterialWindow w physical f payer).Valid (J+1) K Ω initial)
    (rle : (r:ℝ)≤1) (ratio : w.t=(w.scale:ℝ)/(r:ℝ)) (hL : 0<L) (slope_eq : w.μ=L*(w.scale:ℝ))
    (smooth : ContDiffOn ℝ ∞ physical Ω) (openΩ : IsOpen Ω)
    (raw : ∀ j ≤ J+1, ∀ y ∈ w.domain, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) physical (w.point y)‖ ≤ p₀.rawOld)
    (displacement : ContDiffOn ℝ ∞ (w.μ⁻¹ • (recipeMaterialWindow w physical f payer).Z) w.domain)
    (lower : ∀ y ∈ w.domain, ∀ u : Eu n, p₀.elliptic*‖u‖ ≤ ‖fderiv ℝ (nativePosition physical w.center w.scale) y u‖)
    (first : WeightedJetBound (J+1) nativeScale w.domain (fderiv ℝ (nativePosition physical w.center w.scale)) p₀.firsts)
    (changeFirst : WeightedJetBound (J+1) nativeScale w.domain
      (fderiv ℝ (w.μ⁻¹ • (recipeMaterialWindow w physical f payer).Z)) p₀.firsts)
    (main : ∀ i, w.mainPrices.mask i≤p₀.mainMask ∧ w.mainPrices.transport i≤p₀.mainTransport ∧ w.mainPrices.accel i≤p₀.mainAccel)
    (tangent : ∀ i, w.tangentPrices.mask i≤p₀.tangMask ∧ w.tangentPrices.transport i≤p₀.tangTransport ∧ w.tangentPrices.accel i≤p₀.tangAccel)
    (columns : ∀ i, w.columnPrice i≤p₀.column) (dimension : q+n=p)
    (normal : ∀ y ∈ w.domain, ∀ u : Eu q, f.frame y u ∈ firstJetNormal (fderiv ℝ (nativePosition physical w.center w.scale) y))
    (cutoff : ∀ i y, y ∈ w.domain → f.kind i=.ordinary → 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (reader : JetBudget J nativeScale w.domain w.observations (f.reader w.C) (p₀.reader:ℝ))
    (plateau : ∀ j y, y ∈ w.domain ∩ tsupport (w.b j) → f.kind (payer j)=.ordinary ∧ f.cutoff (payer j) y=1)
    (held : JetBudget J r Ω (w.point '' w.observations)
      (PulseStageMetricBudget.oldError physical L (heldPhysicalArray w f)) (w.eOld*B))
    (bill : (q:ℝ)*((2:ℝ)^J*(p₀.reader:ℝ)*B) ≤ p₀.oldRows) :
    ShapeInputs J K Ω initial p₀ (recipeMaterialWindow w physical f payer) f := by
  let v := recipeMaterialWindow w physical f payer
  have mat : MapsTo w.point w.domain Ω := valid.material
  have aff : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul _)
  have reg (y : Eu n) (hy : y ∈ w.domain) : ContDiffAt ℝ ∞ physical (w.point y) :=
    smooth.contDiffAt (openΩ.mem_nhds (mat hy))
  have deriv (y : Eu n) (hy : y ∈ w.domain) : fderiv ℝ (nativePosition physical w.center w.scale) y =
      fderiv ℝ physical (w.point y) := nativePosition_fderiv physical w.center w.scale y ((reg y hy).differentiableAt (by simp))
  have physicalNormal (y : Eu n) (hy : y ∈ w.domain) (a : Eu q) :
      f.frame y a ∈ firstJetNormal (fderiv ℝ physical (w.point y)) := deriv y hy ▸ normal y hy a
  have hsmall : (w.scale:ℝ) ≤ r := by
    have ht : w.t ≤ 1 := valid.t_le
    rw [ratio] at ht
    simpa using (div_le_iff₀ r.property).mp ht
  have errs := recipeMaterialWindow_oldErrors w physical f payer Ω r L (p₀.reader:ℝ) B hL slope_eq
    valid.openDomain valid.observed mat hsmall (fun y h => (reg y h).of_le (by simp)) physicalNormal reader held
  refine {
    valid := valid
    physicalOld := physical
    previousWidth := r
    width_le_one := rle
    ratio := ratio
    stageSlope := L
    slope_eq := slope_eq
    oldNative := fun _ _ => rfl
    smoothOld := smooth
    physicalRows := raw
    nativeOldSmooth := ?_
    displacementSmooth := displacement
    lower := lower
    firstOld := first
    firstDisplacement := changeFirst
    mainBound := main
    tangentBound := tangent
    colBound := columns
    frameImage := fun y hy => carriedFrame_range _ _ (normal y hy) (valid.injectiveOld y hy) dimension
    cutoff_range := cutoff
    oldReading := reader
    normalReading := fun y hy => (oldFrame_normalReaders f w.C y _ (fun i => normal y hy _)).2
    payerIndex := payer
    payerPlateau := fun j y hy => ⟨(plateau j y hy).1,(plateau j y hy).2,rfl⟩
    payerFirst := fun _ _ _ => rfl
    rowCost := fun _ => (2:ℝ)^J*(p₀.reader:ℝ)*B
    oldErrors := errs
    rowCost_le := ?_ }
  · change ContDiffOn ℝ ∞ (fun y => (w.scale:ℝ)⁻¹ • (physical (w.point y)-physical w.center)) w.domain
    exact ((smooth.comp aff.contDiffOn mat).sub contDiffOn_const).const_smul _
  · simpa [nsmul_eq_mul] using bill

end Assembly

section NamedFrame

variable {n p q m k : ℕ} {M Rest : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

def namedOrdinaryPosition (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (f : OldFrame n p q)
    (kind : f.kind=recipeKind names) (a : Fin m) : OrdinaryFramePosition f :=
  ⟨names.symm (.inl a),by simp [kind,recipeKind]⟩

def ordinaryPositionOrder (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (f : OldFrame n p q)
    (kind : f.kind=recipeKind names) : OrdinaryFramePosition f ≃ Fin m :=
  (Equiv.ofBijective (namedOrdinaryPosition names f kind) (by
    constructor
    · intro i j eqn
      have same := congrArg names (congrArg Subtype.val eqn)
      simpa [namedOrdinaryPosition] using same
    · intro i
      rcases eqn : names i.val with a | u
      · refine ⟨a,Subtype.ext ?_⟩
        exact (names.symm_apply_eq).mpr eqn.symm
      · have hi : recipeKind names i.val = .ordinary := (congrFun kind i.val).symm.trans i.property
        cases u <;> simp [recipeKind,eqn] at hi)).symm

theorem ordinaryPositionOrder_slot (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (f : OldFrame n p q)
    (kind : f.kind=recipeKind names) (i : OrdinaryFramePosition f) :
    names i = Sum.inl (ordinaryPositionOrder names f kind i) := by
  let order := ordinaryPositionOrder names f kind
  have back : namedOrdinaryPosition names f kind (order i) = i := order.symm_apply_apply i
  exact (congrArg names (congrArg Subtype.val back)).symm.trans (names.apply_symm_apply _)

theorem recipeTerminalFrame_installed (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (data : Recipe M m k)
    (χ : Fin m → M → ℝ) (e : OpenPartialHomeomorph M (Eu n)) (point : Eu n → Eu n)
    (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) :
    let frame := recipeTerminalFrame names data χ e.symm point axes accel
    let rows := ordinaryPositionOrder names frame rfl
    frameFromOrdinaryRecipe frame rows data e = frame := by
  intro frame rows
  have phases : (frameFromOrdinaryRecipe frame rows data e).phase = frame.phase := by
    funext i
    by_cases hi : frame.kind i=.ordinary
    · let z : OrdinaryFramePosition frame := ⟨i,hi⟩
      have ord := ordinaryPositionOrder_slot names frame rfl z
      have take := frameFromOrdinaryRecipe_reads frame rows data e z
      change (frameFromOrdinaryRecipe frame rows data e).phase z = _
      rw [take]
      change _ = recipeRowPhase names data e.symm i
      simp only [recipeRowPhase,show names i = _ from ord]; rfl
    · exact frameFromOrdinaryRecipe_other frame rows data e i hi
  exact congrArg (fun phase => {frame with phase := phase}) phases

/-- All first-jet normal memberships and payer identities for the
post-pulse finite family follow at once in the genuine material chart.
Only the scalar cutoff on the active support remains a geometric input. -/
theorem realizedRecipeFrame_native_data (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (base : Recipe M m k)
    (χ : Fin m → M → ℝ) (C : ℝ) (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x)
    (weak : Fin k → M → Eu p) (r : Fin m → FiniteInstallationFamily.Scale) (slope : Fin m → ℝ)
    (rp : FiniteInstallationFamily.Scale) (up : ℝ) (e : OpenPartialHomeomorph M (Eu n))
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M) (c : Eu n) (s : FiniteInstallationFamily.Scale)
    (valid : (recipeInitialColumns names F seed weak).Valid (n := n) (strengthRecipe base χ C) F)
    (doors : ∀ i ≤ m, ProjectionDoor (n := n)
      (realize (n := n) (strengthRecipe base χ C) (recipeInitialColumns names F seed weak) F r slope rp up i).F
      (realize (n := n) (strengthRecipe base χ C) (recipeInitialColumns names F seed weak) F r slope rp up (i+1)).F) :
    let data := strengthRecipe base χ C
    let cols := recipeInitialColumns names F seed weak
    let endMap := historyMap (n:=n) data cols F r slope rp up (m+1)
    let physical := endMap ∘ (e.symm : Eu n → M)
    let point := fun y : Eu n => c+(s:ℝ) • y
    let frame := realizedRecipeFrame names base χ C F seed weak r slope rp up e.symm point valid doors
    let rows := ordinaryPositionOrder names frame rfl
    frameFromOrdinaryRecipe frame rows base e = frame ∧
    (∀ y, point y ∈ e.target → MDifferentiableAt IM 𝓘(ℝ,Eu p) endMap (e.symm (point y)) →
      ∀ u : Eu q, frame.frame y u ∈ firstJetNormal (fderiv ℝ (nativePosition physical c s) y)) ∧
    (∀ i : Fin m, ∀ y, frame.kind (names.symm (.inl i))=.ordinary ∧
      frame.cutoff (names.symm (.inl i)) y=χ i (e.symm (point y))) := by
  intro data cols endMap physical point frame rows
  let state := realize (n:=n) data cols F r slope rp up
  let carried := realize_carries data cols F r slope rp up valid doors (m+1)
  let axis := fun y => recipeCarriedAxes F seed (state (m+1)) carried (e.symm (point y))
  let acc := fun x => pulseK data cols (state m) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
  refine ⟨recipeTerminalFrame_installed names data χ e point axis acc,?_,?_⟩
  · intro y hy reg u
    change frame.frame y u ∈ firstJetNormal (fderiv ℝ (nativePosition (endMap ∘ (e.symm : Eu n → M)) c s) y)
    rw [native_firstJetNormal_eq endMap e chart c s y hy reg]
    exact recipeCarriedAxes_mem F seed _ carried _ u
  · intro a y
    simp [frame,realizedRecipeFrame,recipeTerminalFrame,recipeKind]

end NamedFrame

section CommonRadius

variable {n q p m k s : ℕ} {M Rest Site Color S : Type*} [Fintype Site]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- The universal ordinary-array estimate only needs the position order.
It is computed in its own coordinate space, independently of all
post-pulse axes, packets, slopes and chart histories. -/
def ordinaryIndexFrame (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) : OldFrame n q q where
  frame := fun _ => LinearIsometry.id
  kind := recipeKind names
  cutoff := fun _ _ => 0
  pulseAmplitude := fun _ _ => 0
  pulseAcceleration := fun _ _ => 0
  phase := fun _ _ => 0

theorem ordinaryTensor_dependsOnPositions (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (f : OldFrame n p q)
    (kind : f.kind=recipeKind names) (phase : Fin m → Eu n → ℝ) (point : Eu n → Eu n) (y : Eu n) :
    let index := ordinaryIndexFrame (n:=n) names
    ordinaryPhaseTensor f (ordinaryPositionOrder names f kind) phase point y =
      ordinaryPhaseTensor index (ordinaryPositionOrder names index rfl) phase point y := by
  intro index
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f.kind i=.ordinary
  · have hi' : index.kind i=.ordinary := (congrFun kind i).symm.trans hi
    let a : OrdinaryFramePosition f := ⟨i,hi⟩
    let b : OrdinaryFramePosition index := ⟨i,hi'⟩
    have same : ordinaryPositionOrder names f kind a = ordinaryPositionOrder names index rfl b :=
      Sum.inl.inj ((ordinaryPositionOrder_slot names f kind a).symm.trans (ordinaryPositionOrder_slot names index rfl b))
    simp only [dif_pos hi,dif_pos hi']
    exact congrArg (fun j : Fin m => let ξ := fderiv ℝ (phase j) (point y)
      ξ.smulRight (ξ.smulRight (EuclideanSpace.basisFun (Fin q) ℝ i))) same
  · have hi' : index.kind i ≠ .ordinary := by
      intro h
      exact hi (show f.kind i=.ordinary by rw [kind]; exact h)
    simp only [dif_neg hi,dif_neg hi']

private theorem transferJetDifference {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b u v : X → Y} {x : X}
    (localDiff : (fun z => a z-b z) =ᶠ[𝓝 x] fun z => u z-v z)
    (ha : DifferentiableAt ℝ a x) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ b x ∧ dist ((a x,fderiv ℝ a x) : Y × (X →L[ℝ] Y)) (b x,fderiv ℝ b x) =
      dist ((u x,fderiv ℝ u x) : Y × (X →L[ℝ] Y)) (v x,fderiv ℝ v x) := by
  have germ : b =ᶠ[𝓝 x] fun z => a z-(u z-v z) := by
    filter_upwards [localDiff] with z hz
    rw [← hz]
    abel
  have hb := ((ha.sub (hu.sub hv)).hasFDerivAt.congr_of_eventuallyEq germ).differentiableAt
  have der := ((ha.hasFDerivAt.sub hb.hasFDerivAt).fderiv.symm.trans localDiff.fderiv_eq).trans
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  refine ⟨hb, ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact congrArg norm (Prod.ext localDiff.eq_of_nhds der)

open CriticalEmbedding.Incidence Incidence.FundedInventory Incidence.FundedBaseline Incidence.MasterGroup Incidence.OldClassification Incidence.FundedGraph
open Incidence.OldRows Incidence.BaselineBlocks Coefficients Coefficients.Continuation
variable {d v : ℕ} {Reg Lab Donor Copy W N L R U : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype W] [Fintype L] [Fintype R] [Fintype U]
private local instance rsh_fintype_inst1 (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance rsh_fintype_inst2 (n : ℕ) (h : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) := Fintype.ofFinite _

private theorem rsh_fullRegisteredChartSample_first {pos : 0<n} (ord : Fin v ≃ PhysicalRegisterNames n W)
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
  let dG := ContinuousLinearMap.pi fun a => fderiv ℝ (G (input a) ∘ chartInv) z
  let V := PhysicalRegister.RawNames n W L R U
  let H : (V → ℝ) →L[ℝ] ℝ := ∑ a, weight a • ContinuousLinearMap.proj a
  have Hread (y : V → ℝ) : H y = ∑ a, weight a * y a := by
    simp only [H, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl
  have gder : HasFDerivAt g dG z := hasFDerivAt_pi.mpr fun a => (regular a).hasFDerivAt
  have same : (fun y => F (chartInv y) i) = H ∘ g := funext fun y => (Hread (g y)).symm
  rw [same, (H.hasFDerivAt.comp z gder).fderiv]
  apply (terminalCovectorBasis b).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext a
  rw [terminalCovectorBasis_apply]
  exact (Hread (dG (b a))).trans (registeredFirstWeights_read ord numbers α (first i) a).symm

/-- The radius is chosen before the coupling, the ambient dimension of
the installation, the old frame, and the terminal window, with a fixed
native observation map. In each comparison the complete anchor uses
that window's actual pulse and packet, including their derivatives.
A separate distance to an A-reference is displayed explicitly. -/
theorem registeredReference_commonRadius {pos : 0<n} (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (base : Recipe M m k) (slots : Fin m ↪ Fin s)
    (ord : Fin v ≃ PhysicalRegisterNames n W) (numbers : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (G : N → M → ℝ)
    (mark : PhysicalRegister.Mark n s pos W) (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (layout : MeasuringLayout Site Color (Fin s))
    (η : Site → M → ℝ) (point : Eu n → Eu n) (pt : ContDiff ℝ ∞ point) (O K : Set (Eu n)) (hO : IsOpen O)
    (compact : IsCompact K) (inside : MapsTo point K O) (sel : ∀ a, ContDiffOn ℝ ∞ (η a ∘ e.symm) O)
    (fields : ContDiffOn ℝ ∞ (fundedBaselineFields ord numbers input G mark banks ∘ e.symm) O)
    (smooth : ∀ a, DifferentiableOn ℝ (G (input a) ∘ e.symm) O) (δ : ℝ) (positive : 0<δ) :
    let F := fundedBaselineFields ord numbers input G mark banks
    let P := fullRegisteredChartSample ord numbers input G b e.symm
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let data := fun ε => namedCoupledOrdinaryRecipe base slots layout η F ε
    ∃ rad>0, ∀ ε : ℝ, |ε|≤rad → ∀ (p : ℕ) (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
      (kind : f.kind=recipeKind names), w.point=point → IsOpen w.domain → K ⊆ w.domain → MapsTo point w.domain O →
      1≤w.C → (∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0≤f.cutoff i y ∧ f.cutoff i y≤1) →
      let rows := ordinaryPositionOrder names f kind
      let installed := terminalModelShape j w (frameFromOrdinaryRecipe f rows (data ε) e)
      let ref := registeredReferenceShape j w f rows slots b P first
      ∀ y ∈ K, DifferentiableAt ℝ installed y → DifferentiableAt ℝ ref y ∧
        dist (physicalShapeJetAt installed y) (physicalShapeJetAt ref y)<δ ∧
        ∀ (Out : Type*) [NormedAddCommGroup Out] [NormedSpace ℝ Out] (T : Eu q →L[ℝ] Out)
          (centre : (S →L[ℝ] Out) × (Eu n →L[ℝ] S →L[ℝ] Out)) (ρ : ℝ),
          ‖terminalTargetChange (S:=S) T‖*δ +
            dist (physicalShapeJetAt (fun x => T.comp (ref x)) y) centre < ρ →
            dist (physicalShapeJetAt (fun x => T.comp (installed x)) y) centre < ρ := by
  intro F P first data
  let index := ordinaryIndexFrame (n:=n) names
  let posOrd := ordinaryPositionOrder names index rfl
  let phases := fun ε => localSolvedObservations (slots : Fin m → Fin s) layout (fun a => η a ∘ e.symm) (F ∘ e.symm) ε
  let native := fun ε => ordinaryPhaseStress j index posOrd (phases ε) point
  let baseline := ordinaryPhaseStress j index posOrd (fun i x => F (e.symm x) (slots i)) point
  obtain ⟨rad,hr,priced⟩ := coupledOrdinaryStress_uniform j index posOrd slots layout (fun a => η a ∘ e.symm)
    (F ∘ e.symm) point pt O K hO compact inside sel fields δ positive
  refine ⟨rad,hr,?_⟩
  intro ε he p w f kind pointEq domain within into hC cutoff rows installed ref y hy hi
  have model (t : ℝ) (x : Eu n) (hx : x ∈ w.domain) :
      terminalModelShape j w (frameFromOrdinaryRecipe f rows (data t) e) x =
        native t x+terminalTensorStressRead j (nonordinaryTerminalTensor w f x) := by
    rw [frameFromOrdinaryRecipe_model j w f rows (data t) e x hC (fun i => cutoff i x hx)]
    have read : (fun i => (data t).phase i ∘ (e.symm : Eu n → M)) = phases t :=
      funext (namedCoupledOrdinaryRecipe_chart base slots layout η F e t)
    rw [read]
    change terminalTensorStressRead j (ordinaryPhaseTensor f rows (phases t) w.point x) + _ =
      terminalTensorStressRead j (ordinaryPhaseTensor index posOrd (phases t) point x) + _
    rw [pointEq]
    exact congrArg (fun A => terminalTensorStressRead j A + terminalTensorStressRead j (nonordinaryTerminalTensor w f x))
      (ordinaryTensor_dependsOnPositions names f kind (phases t) point x)
  have reference (x : Eu n) (hx : x ∈ w.domain) :
      ref x = baseline x+terminalTensorStressRead j (nonordinaryTerminalTensor w f x) := by
    have reg : ∀ a, DifferentiableAt ℝ (G (input a) ∘ e.symm) (w.point x) :=
      fun a => (smooth a).differentiableAt (hO.mem_nhds (by simpa only [pointEq] using into hx))
    have eqn : ordinaryPhaseTensor f rows (fun i y => F (e.symm y) (slots i)) w.point x =
        registeredOrdinaryTensor f rows slots b (P (w.point x)) first := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : f.kind i = .ordinary
      · simp only [dif_pos hi]
        rw [rsh_fullRegisteredChartSample_first ord numbers input G mark banks b (e.symm : Eu n → M) (w.point x) reg (slots (rows ⟨i, hi⟩))]
      · simp only [dif_neg hi]
    have h1 : registeredOrdinaryTensor f rows slots b (P (w.point x)) first =
        ordinaryPhaseTensor index posOrd (fun i y => F (e.symm y) (slots i)) point x := by
      rw [← eqn, pointEq]
      exact ordinaryTensor_dependsOnPositions names f kind (fun i y => F (e.symm y) (slots i)) point x
    change terminalTensorStressRead j (registeredOrdinaryTensor f rows slots b (P (w.point x)) first + nonordinaryTerminalTensor w f x) =
      terminalTensorStressRead j (ordinaryPhaseTensor index posOrd (fun i y => F (e.symm y) (slots i)) point x) +
        terminalTensorStressRead j (nonordinaryTerminalTensor w f x)
    rw [h1]
    exact (terminalTensorStressRead j).map_add _ _
  have difference : (fun x => installed x-ref x) =ᶠ[𝓝 y] fun x => native ε x-baseline x := by
    filter_upwards [domain.mem_nhds (within hy)] with x hx
    change terminalModelShape j w _ x-ref x = _
    rw [model ε x hx,reference x hx]
    abel
  obtain ⟨hn,hb,distEq⟩ := priced ε he y hy
  have transferred := transferJetDifference difference hi hn hb
  have small : dist (physicalShapeJetAt installed y) (physicalShapeJetAt ref y)<δ := transferred.2.trans_lt distEq
  refine ⟨transferred.1,small,?_⟩
  intro Out instA instB T centre ρ guard
  have cmp := (terminalTargetChange_jet T installed ref y hi transferred.1).trans
    (mul_le_mul_of_nonneg_left small.le (ContinuousLinearMap.opNorm_nonneg (terminalTargetChange (S:=S) T)))
  have tri := dist_triangle (physicalShapeJetAt (fun x => T.comp (installed x)) y)
    (physicalShapeJetAt (fun x => T.comp (ref x)) y) centre
  linarith

end CommonRadius

section FittedArray

open Installation.NativeTangentialLeakageJets CriticalEmbedding.NewBatch09

variable {n p m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

private theorem chartRegular_from_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : M → Y} {f : Eu n → Y} {e : OpenPartialHomeomorph M (Eu n)}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {U : Set (Eu n)} (hU : IsOpen U) (inChart : U ⊆ e.target)
    (regular : ContDiffOn ℝ ∞ f U) (same : EqOn (F ∘ (e.symm : Eu n → M)) f U)
    {x : Eu n} (hx : x ∈ U) : MDifferentiableAt IM 𝓘(ℝ,Y) F (e.symm x) := by
  have hs := e.map_target (inChart hx)
  have hit := e.right_inv (inChart hx)
  have atf := regular.contDiffAt (hU.mem_nhds hx)
  have at' : ContMDiffAt IM 𝓘(ℝ,Y) ∞ f (e (e.symm x)) := hit.symm ▸ atf.contMDiffAt
  apply ((at'.comp _ (contMDiffAt_of_mem_maximalAtlas he hs)).mdifferentiableAt (by simp)).congr_of_eventuallyEq
  have localU : e ⁻¹' U ∈ 𝓝 (e.symm x) := (e.continuousAt hs).preimage_mem_nhds (hU.mem_nhds (hit.symm ▸ hx))
  filter_upwards [e.open_source.mem_nhds hs,localU] with y hy hyU
  simpa only [Function.comp_apply,e.left_inv hy] using same (show e y ∈ U from hyU)

/-- The fitted physical array from TB07's terminal chart estimate and
the manifold pulse model agree on both tangent slots. Only the
pre-pulse and post-pulse chart equalities from its actual history
are used, together with the regularity on those same chart windows. -/
theorem inChart_pulseFittedArray (recipe : Recipe M m k) (bank : InitialColumns M p m k)
    (F : M → Eu p) (pre : State M p) (loc : State (Eu n) p) (r : FiniteInstallationFamily.Scale) (μ : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (U : Set (Eu n)) (hU : IsOpen U) (within : U ⊆ e.target)
    (valid : bank.Valid (n:=n) recipe F) (carry : Carries (n:=n) F pre)
    (before : pre.InChart loc e U)
    (after : (pulseStep (n:=n) recipe bank pre r μ).InChart
      (pulseStep (n:=n) (recipe.inChart e) (bank.inChart e) loc r μ) e U)
    (smoothBefore : ContDiffOn ℝ ∞ loc.F U)
    (smoothAfter : ContDiffOn ℝ ∞ (pulseStep (n:=n) (recipe.inChart e) (bank.inChart e) loc r μ).F U)
    (x : Eu n) (hx : x∈U)
    (phase : ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (recipe.phase i) (e.symm x))
    (pulse : MDifferentiableAt IM 𝓘(ℝ,ℝ) recipe.pulsePhase (e.symm x)) (v z : Eu n) :
    pulseFittedArray (recipe.inChart e) (bank.inChart e) loc r μ x v z =
      pulseHeldModel recipe bank pre r μ (e.symm x) (inverseChartTangent e x v) (inverseChartTangent e x z) := by
  let data := recipe.inChart e
  let cols := bank.inChart e
  let finalG := pulseStep (n:=n) recipe bank pre r μ
  let finalL := pulseStep (n:=n) data cols loc r μ
  let tx := inverseChartTangent e x
  have read (axis : M → Eu p) : pre.read axis (e.symm x) = loc.read (axis ∘ e.symm) x :=
    congrArg (fun A : Eu p →L[ℝ] Eu p => A (axis (e.symm x))) (before.operator_eq hx)
  have acc (θ : ℝ) : pulseK recipe bank pre (e.symm x,θ) = pulseK data cols loc (x,θ) := by
    dsimp only [pulseK,data,cols,Recipe.inChart,InitialColumns.inChart,Function.comp_apply]
    simp only [read]
  have samePrefix : prefixArray data cols loc m x v z = heldModel recipe bank pre m (e.symm x) (tx v) (tx z) := by
    rw [prefixArray,heldChart_apply,heldModel]
    apply Finset.sum_congr rfl
    intro a _
    unfold FiniteInstallationFamily.ordinaryRow
    rw [actualRecipePhase_chart _ e he x (within hx) (phase a) v,actualRecipePhase_chart _ e he x (within hx) (phase a) z,
      read (bank.measured a)] <;> rfl
  have Npre : normalSpace (I:=IM) pre.F (e.symm x)=firstJetNormal (fderiv ℝ loc.F x) := by
    rw [← chart_firstJetNormal_eq pre.F e he x (within hx) (chartRegular_from_map he hU within smoothBefore before.map_eq hx),
      (before.map_eq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]
  have Npost : normalSpace (I:=IM) finalG.F (e.symm x)=firstJetNormal (fderiv ℝ finalL.F x) := by
    rw [← chart_firstJetNormal_eq finalG.F e he x (within hx) (chartRegular_from_map he hU within smoothAfter after.map_eq hx),
      (after.map_eq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]
  have scalar : pulseRow recipe (e.symm x) (tx v) (tx z) =
      data.pulseAmplitude x*fderiv ℝ data.pulsePhase x v*fderiv ℝ data.pulsePhase x z := by
    unfold pulseRow
    rw [actualRecipePhase_chart _ e he x (within hx) pulse v,actualRecipePhase_chart _ e he x (within hx) pulse z] <;> rfl
  rw [pulseHeldModel_eq recipe bank F pre r μ valid carry]
  change actualPolarOperator _ _ ((prefixArray data cols loc m x + _) v z) =
    normalTransport (n:=n) pre.F finalG.F (e.symm x) (_+_)
  have hP1 : (normalSpace (I:=IM) pre.F (e.symm x)).starProjection = (firstJetNormal (fderiv ℝ loc.F x)).starProjection := by simp only [Npre]
  have hP2 : (normalSpace (I:=IM) finalG.F (e.symm x)).starProjection = (firstJetNormal (fderiv ℝ finalL.F x)).starProjection := by simp only [Npost]
  rw [normalTransport, hP1, hP2]
  apply congrArg
  dsimp only [tx, data] at scalar
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_smul,samePrefix,scalar,acc]
  congr 1
  exact congrArg (· • pulseK data cols loc (x, (↑r)⁻¹ * recipe.pulsePhase (e.symm x))) (by ring)

/-- Transfer TB07's actual post-pulse error budget, on its open
physical chart, to the manifold final position and the explicitly
computed terminal model. The assay of the model is pointwise only;
jet equality follows on the open chart. -/
theorem inChart_fittedBudget {J : ℕ} (r : FiniteInstallationFamily.Scale) (L bill : ℝ)
    (U S : Set (Eu n)) (hU : IsOpen U) (inside : S ⊆ U)
    (physical localMap : Eu n → Eu p) (model fitted : Eu n → HeldShapeTensor n p)
    (positions : EqOn physical localMap U) (rows : EqOn model fitted U)
    (paid : JetBudget (J+1) r U U (PulseStageMetricBudget.oldError localMap L fitted) bill) :
    JetBudget J r U S (PulseStageMetricBudget.oldError physical L model) bill := by
  have identity : EqOn (PulseStageMetricBudget.oldError physical L model) (PulseStageMetricBudget.oldError localMap L fitted) U := by
    intro x hx
    have germ := positions.eventuallyEq_of_mem (hU.mem_nhds hx)
    have d := germ.fderiv_eq (𝕜:=ℝ)
    have dd := (germ.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
    unfold PulseStageMetricBudget.oldError nativeSecondFormArray
    have hP : (firstJetNormal (fderiv ℝ physical x)).starProjection = (firstJetNormal (fderiv ℝ localMap x)).starProjection := by simp only [d]
    rw [hP,dd,rows hx]
  have reg := (paid.1.of_le (show (J:ℕ∞ω) ≤ ((J+1:ℕ):ℕ∞ω) by exact_mod_cast Nat.le_succ J)).congr (fun _ hx => identity hx)
  refine ⟨reg,paid.2.1,?_⟩
  intro j hj x hx
  rw [((identity.eventuallyEq_of_mem (hU.mem_nhds (inside hx))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j (by omega) x (inside hx)

/-- Direct consumer of the pre- and post-state chart comparisons and
the final vector budget from TB07. Nothing identifying a pair of
arbitrary arrays is required. The chart window may be restricted to
the material image of the terminal observations. -/
theorem realizedShapeHistory_fittedBudget {q d J : ℕ} {Rest Reg Lab Donor Copy : Type*}
    [Fintype Rest] [Fintype Lab] [Fintype Donor] [Fintype Copy]
    (w : Window Reg Lab Donor Copy n d p) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x) (weak : Fin k → M → Eu p)
    (r : Fin m → FiniteInstallationFamily.Scale) (L : ℝ) (rp : FiniteInstallationFamily.Scale)
    (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (domain : U ⊆ e.target) (seen : w.point '' w.observations ⊆ U)
    (cap : ℝ) :
    let data := strengthRecipe base χ w.C
    let cols := recipeInitialColumns names F seed weak
    let heights := fun i => L*(r i:ℝ)
    let μ := L*(rp:ℝ)
    let states := realize (n:=n) data cols F r heights rp μ
    let chartData := data.inChart e
    let chartCols := cols.inChart e
    let pre := ordinaryPrefix (n:=n) chartData chartCols (F ∘ (e.symm : Eu n → M)) r heights m
    let post := pulseStep (n:=n) chartData chartCols pre rp μ
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ i ≤ m, ProjectionDoor (n:=n) (states i).F (states (i+1)).F),
      (states m).InChart pre e U → (states (m+1)).InChart post e U →
      ContDiffOn ℝ ∞ pre.F U → ContDiffOn ℝ ∞ post.F U →
      (∀ i, ContDiffOn ℝ ∞ (chartData.phase i) U) → ContDiffOn ℝ ∞ chartData.pulsePhase U →
      JetBudget (J+1) rp U U (PulseStageMetricBudget.oldError post.F L (pulseFittedArray chartData chartCols pre rp μ)) cap →
      let frame := realizedRecipeFrame names base χ w.C F seed weak r heights rp μ e.symm w.point valid doors
      JetBudget J rp U (w.point '' w.observations)
        (PulseStageMetricBudget.oldError ((states (m+1)).F ∘ (e.symm : Eu n → M)) L (heldPhysicalArray w frame)) cap := by
  intro data cols heights μ states chartData chartCols pre post valid doors before after preReg postReg phase pulse paid frame
  apply inChart_fittedBudget rp L cap U _ opened seen _ post.F _ _ after.map_eq _ paid
  intro x hx
  let y := undoTerminalPoint w x
  have loc : w.point y=x := by
    change w.center+(w.scale:ℝ) • ((w.scale:ℝ)⁻¹ • (x-w.center)) = x
    rw [smul_smul,mul_inv_cancel₀ w.scale.property.ne',one_smul]
    abel
  have ordReg (i : Fin m) : MDifferentiableAt IM 𝓘(ℝ,ℝ) (base.phase i) (e.symm x) :=
    chartRegular_from_map chart opened domain (phase i) (fun _ _ => rfl) hx
  have pulseReg : MDifferentiableAt IM 𝓘(ℝ,ℝ) base.pulsePhase (e.symm x) :=
    chartRegular_from_map chart opened domain pulse (fun _ _ => rfl) hx
  have step := realize_pulse (n:=n) data cols F r heights rp μ
  have afterPulse : (pulseStep (n:=n) data cols (states m) rp μ).InChart post e U := step ▸ after
  have carry := realize_carries data cols F r heights rp μ valid doors m
  ext v z : 2
  have original := realizedRecipeFrame_heldModel names base χ w.C F seed weak r heights rp μ e w.point chart valid doors y v z
    (by simpa only [loc] using domain hx) (fun i => by simpa only [loc] using ordReg i)
    (by simpa only [loc] using pulseReg)
  rw [loc] at original
  change unweightedReaderModel frame w.C w.point y v z = _
  exact original.trans (inChart_pulseFittedArray data cols F (states m) pre rp μ e chart U opened domain valid carry
    before afterPulse preReg postReg x hx ordReg pulseReg v z).symm

end FittedArray

end CriticalEmbedding.Endpoint
