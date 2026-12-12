import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets
import CriticalEmbedding.Installation.TerminalShapeBudget

/-!
# Pricing a selectable family of terminal histories

The held shape bounds already control the three factors in the main and
tangential packet prices and the positive donor-column price. The actual
old derivative has its own weighted bound on the larger open buffer.
Only the coefficient-weighted price of the old main-row discrepancies
and the donor-row prices remain in the terminal history ceiling.

The terminal shape geometry identifies the width ratio as the quotient of
the actual terminal and previous widths. The error recorded in an arbitrary
window can also be replaced by the discrepancy of its actual old rows.
These changes affect only numerical bounds on the window, so the debit,
successive maps, all position jets and the receiving material radius agree.
-/

noncomputable section
open Filter Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Smoothing Installation Installation.NativeAccelerationJets Installation.NativeCircleJets
open Installation.DonorGramJets (nativeScale)
open Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.NewBatch09

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) backwardFormSeminorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n d q : ℕ} {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Win" => Window Reg Label Donor Copy n d (criticalDim n)

private theorem packetTotal_le_of_components {I : Type*} [Fintype I] (r : PacketPrices I)
    (a b c : ℝ≥0) (nn : ∀ j, 0 ≤ r.mask j ∧ 0 ≤ r.transport j ∧ 0 ≤ r.accel j)
    (le : ∀ j, r.mask j ≤ a ∧ r.transport j ≤ b ∧ r.accel j ≤ c) :
    r.total ≤ Fintype.card I * (a:ℝ)*b*c := by
  calc
    r.total ≤ ∑ _j : I, (a : ℝ)*b*c := Finset.sum_le_sum (fun j _ ↦
      mul_le_mul (mul_le_mul (le j).1 (le j).2.1 (nn j).2.1 a.property) (le j).2.2
        (nn j).2.2 (mul_nonneg a.property b.property))
    _ = _ := by simp [nsmul_eq_mul] <;> ring

/-- This history price can be held before the terminal scale and
amplitude. The two last arguments price the actual H6 row costs. -/
def terminalHistoryOfShape (Label : Type*) [Fintype Label] (d : ℕ) (p : ShapePrices)
    (mainRows donorRows : ℝ≥0) : HistoryPrices where
  main := (Fintype.card Label : ℝ≥0)*p.mainMask*p.mainTransport*p.mainAccel
  tangent := (Fintype.card (MainPacket.Event Label d) : ℝ≥0)*p.tangMask*p.tangTransport*p.tangAccel
  oldFirst := p.firsts
  columnPositive := p.column
  mainError := mainRows
  donorError := donorRows

/-- Retain the complete raw terminal operation and replace its numerical
old-position and old-discrepancy entries by the prices of the actual inputs. -/
def terminalWindowWithOldBounds (w : Win) (first error : ℝ) : Win :=
  {w with oldPrice := first, eOld := error}

theorem terminalWindowWithOldBounds_update (w : Win) (first error : ℝ) :
    (terminalWindowWithOldBounds w first error).Z = w.Z := rfl

theorem terminalWindowWithOldBounds_residual (w : Win) (first error : ℝ) :
    (terminalWindowWithOldBounds w first error).residual = w.residual := rfl

/-- The old derivative on the enclosing open buffer supplies any smaller
order on the actual observations. Its originally declared numerical price
can be larger than the held history ceiling. -/
theorem terminalOldJet_of_shape {m J : ℕ} {K Ω : Set X} {initial : MainPacket.Event Label d → ℝ}
    {p : ShapePrices} {w : Win} {f : OldFrame n (criticalDim n) q}
    (raw : ShapeInputs m K Ω initial p w f) (grade : J ≤ m+1) :
    JetBudget J nativeScale w.domain w.observations (fderiv ℝ w.old) (p.firsts : ℝ) := by
  have hle : (J : ℕ∞ω) ≤ (m+1 : ℕ) := by exact_mod_cast grade
  exact ⟨raw.valid.oldJets.1.of_le hle,p.firsts.property,
    fun k hk z hz ↦ raw.firstOld.2 k (hk.trans grade) z (raw.valid.observed hz)⟩

/-- Only the two actual row shapes change their numerical discrepancy
bounds. All orthogonality, geometry, oscillations and debits are inherited
from the original window. -/
structure TerminalOldRowBounds (w : Win) (J : ℕ) (error : ℝ) : Prop where
  main : ∀ i, JetBudget J nativeScale w.domain w.observations
    (fun y ↦ normalizedNormalShapeRow w.μ w.old (fun z ↦ w.main.column i (w.point z)) y - w.model i y)
      (error*w.mainError i)
  donor : ∀ j, JetBudget J nativeScale w.domain w.observations
    (fun y ↦ normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y - w.donorStrength j y • w.rank j y)
      (error*w.donorError j)

theorem terminalWindowWithOldBounds_valid {w : Win} {J : ℕ} {K Ω : Set X}
    {initial : MainPacket.Event Label d → ℝ} (old : w.Valid J K Ω initial) {first error : ℝ}
    (he : 0 ≤ error) (jets : JetBudget J nativeScale w.domain w.observations (fderiv ℝ w.old) first)
    (rows : TerminalOldRowBounds w J error) :
    (terminalWindowWithOldBounds w first error).Valid J K Ω initial := by
  exact {
    openDomain := old.openDomain
    observed := old.observed
    material := old.material
    compactMaterial := old.compactMaterial
    scale_le := old.scale_le
    μ_pos := old.μ_pos
    μ_le := old.μ_le
    C_ge := old.C_ge
    t_nonneg := old.t_nonneg
    t_le := old.t_le
    oldError_nonneg := he
    regularOld := old.regularOld
    oldJets := jets
    regularMain := old.regularMain
    regularTangent := old.regularTangent
    regularDonor := old.regularDonor
    donorUnit := old.donorUnit
    nonnegColumn := old.nonnegColumn
    slowColumn := old.slowColumn
    perpendicular := old.perpendicular
    split := old.split
    measured := old.measured
    actualLift := old.actualLift
    injectiveOld := old.injectiveOld
    differentiableNormal := old.differentiableNormal
    normality := old.normality
    supportPlateau := old.supportPlateau
    regularAmplitude := old.regularAmplitude
    boundedAmplitude := old.boundedAmplitude
    positiveAmplitudePrice := old.positiveAmplitudePrice
    slowAmplitude := old.slowAmplitude
    amplitudeRatio := old.amplitudeRatio
    coefficients := old.coefficients
    mainRows := rows.main
    donorRows := rows.donor }

/-- The positive-position data do not use either altered numerical entry. -/
theorem TerminalPositionInputs.withOldBounds {w : Win} {J : ℕ} {K Ω : Set X}
    {initial : MainPacket.Event Label d → ℝ} (v : TerminalPositionInputs w J K Ω initial)
    (first error : ℝ) : TerminalPositionInputs (terminalWindowWithOldBounds w first error) J K Ω initial := by
  exact ⟨v.openDomain,v.observed,v.material,v.compactMaterial,v.scale_le,v.μ_pos,v.μ_le,v.C_ge,v.t_le,
    v.regularMain,v.regularTangent,v.regularDonor,v.donorUnit,v.nonnegColumn,v.slowColumn,
    v.regularAmplitude,v.boundedAmplitude,v.positiveAmplitudePrice,v.slowAmplitude,v.amplitudeRatio⟩

/-- Four of the six history bounds follow from shape inputs. The other
two are the actual main coefficient times its old-row price and the
individual old donor-row prices. Their ceilings can be supplied uniformly
over a compact parameter class below. -/
theorem terminalHistoryOfShape_covers {m : ℕ} {K Ω : Set X} {initial : MainPacket.Event Label d → ℝ}
    {p : ShapePrices} {w : Win} {f : OldFrame n (criticalDim n) q}
    (raw : ShapeInputs m K Ω initial p w f) (error : ℝ) {Em Ed : ℝ≥0}
    (main : (∑ i, w.coeffPrice i*w.mainError i) ≤ Em) (donor : ∀ j, w.donorError j ≤ Ed) :
    (terminalHistoryOfShape Label d p Em Ed).Covers (terminalWindowWithOldBounds w p.firsts error) := by
  refine ⟨?_,?_,le_rfl,raw.colBound,main,donor⟩
  · have h := packetTotal_le_of_components w.mainPrices p.mainMask p.mainTransport p.mainAccel
      (fun i ↦ ⟨(raw.valid.regularMain.masks i).2.1,(raw.valid.regularMain.transports i).2.1,
        (raw.valid.regularMain.accelerations i).2.1⟩) raw.mainBound
    simpa [terminalHistoryOfShape,terminalWindowWithOldBounds] using h
  · have h := packetTotal_le_of_components w.tangentPrices p.tangMask p.tangTransport p.tangAccel
      (fun i ↦ ⟨(raw.valid.regularTangent.masks i).2.1,(raw.valid.regularTangent.transports i).2.1,
        (raw.valid.regularTangent.accelerations i).2.1⟩) raw.tangentBound
    simpa [terminalHistoryOfShape,terminalWindowWithOldBounds] using h

/-- The true terminal width ratio is already supplied by the geometric
shape inputs. A backward width cap therefore pays the estimator's t term. -/
theorem terminal_t_of_backward_width {m : ℕ} {K Ω : Set X} {initial : MainPacket.Event Label d → ℝ}
    {p : ShapePrices} {w : Win} {f : OldFrame n (criticalDim n) q}
    (raw : ShapeInputs m K Ω initial p w f) (δ : ℝ)
    (width : (w.scale : ℝ) ≤ δ*(raw.previousWidth : ℝ)) : w.t ≤ δ := by
  rw [raw.ratio]
  exact (div_le_iff₀ raw.previousWidth.property).mpr width

/-- Actual primitive price coordinates on a compact family. No topology
on a space of old installations or abstract topology on Window is required.
The compact parameter class itself has to contain the selectable histories. -/
structure TerminalPriceParameters (Param Atom Donor : Type*) [TopologicalSpace Param] where
  body : Set Param
  compact : IsCompact body
  coefficient : Atom → Param → ℝ
  mainError : Atom → Param → ℝ
  donorError : Donor → Param → ℝ
  coefficient_cont : ∀ i, ContinuousOn (coefficient i) body
  main_cont : ∀ i, ContinuousOn (mainError i) body
  donor_cont : ∀ j, ContinuousOn (donorError j) body

/-- Bounds for the two remaining classes, chosen before a point of the
compact parameter space, the amplitude, the old history and the width.
Products rather than separate potentially oversized labels are paid. -/
theorem TerminalPriceParameters.exists_error_prices {P Atom Dn : Type*} [TopologicalSpace P]
    [Fintype Atom] [Fintype Dn] (U : TerminalPriceParameters P Atom Dn) :
    ∃ Em Ed : ℝ≥0, ∀ x ∈ U.body,
      (∑ i, U.coefficient i x*U.mainError i x) ≤ (Em : ℝ) ∧ ∀ j, U.donorError j x ≤ Ed := by
  classical
  have sumCont (s : Finset Atom) : ContinuousOn (fun x ↦ ∑ i ∈ s, U.coefficient i x*U.mainError i x) U.body := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousOn_const : ContinuousOn (fun _ : P ↦ (0 : ℝ)) U.body)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((U.coefficient_cont i).mul (U.main_cont i)).add ih
  have cm := sumCont Finset.univ
  obtain ⟨B,hB⟩ := U.compact.exists_bound_of_continuousOn cm
  choose F cost using fun j ↦ U.compact.exists_bound_of_continuousOn (U.donor_cont j)
  let Ed : ℝ≥0 := ∑ j, (F j).toNNReal
  refine ⟨B.toNNReal,Ed,?_⟩
  intro x hx
  constructor
  · have b : |∑ i, U.coefficient i x*U.mainError i x| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB x hx
    exact (le_abs_self _).trans (b.trans (Real.le_coe_toNNReal B))
  · intro j
    have b : |U.donorError j x| ≤ F j := by simpa only [Real.norm_eq_abs] using cost j x hx
    have e : U.donorError j x ≤ ((F j).toNNReal : ℝ) :=
      (le_abs_self _).trans (b.trans (Real.le_coe_toNNReal _))
    have hj : (F j).toNNReal ≤ Ed :=
      Finset.single_le_sum (fun k _ ↦ (show 0 ≤ (F k).toNNReal from bot_le)) (Finset.mem_univ j)
    exact e.trans (by exact_mod_cast hj)

/-- The family parameter is selected with the operation. One pair of old
error ceilings covers every such realization from the given shape class. -/
theorem exists_uniform_terminal_history {P : Type*} [TopologicalSpace P] (p : ShapePrices)
    (U : TerminalPriceParameters P (Label × Fin d) Donor) :
    ∃ h : HistoryPrices, ∀ m (K Ω : Set X) (initial : MainPacket.Event Label d → ℝ)
      (w : Win) (f : OldFrame n (criticalDim n) q) (raw : ShapeInputs m K Ω initial p w f)
      (x : P), x ∈ U.body → (∀ i, w.coeffPrice i*w.mainError i ≤ U.coefficient i x*U.mainError i x) →
      (∀ j, w.donorError j ≤ U.donorError j x) →
      ∀ error : ℝ, h.Covers (terminalWindowWithOldBounds w p.firsts error) := by
  obtain ⟨Em,Ed,prices⟩ := U.exists_error_prices
  refine ⟨terminalHistoryOfShape Label d p Em Ed,?_⟩
  intro m K Ω initial w f raw x hx main donor error
  exact terminalHistoryOfShape_covers raw error
    ((Finset.sum_le_sum (fun i _ ↦ main i)).trans (prices x hx).1)
    (fun j ↦ (donor j).trans ((prices x hx).2 j))

section Predecessor
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

@[reducible] private local instance (priority := 2200) backwardChartGroup (n : ℕ) :
    NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))

@[reducible] private local instance (priority := 2200) backwardChartSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

@[reducible] private local instance (priority := 2200) backwardReaderGroup (n : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ChartForm (E n))

@[reducible] private local instance (priority := 2200) backwardReaderSpace (n : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ChartForm (E n)) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := ChartForm (E n))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Reading an actual old discrepancy on the receiving width uses its own
chartwise map, with the exact dilation factor in each derivative. -/
private theorem prior_budget_at_width {J : ℕ} {«D» S O U : Set X} (f : X → V) {E : ℝ}
    (jet : JetBudget J nativeScale «D» S f E) (openD : IsOpen «D») (subsetD : S ⊆ «D»)
    (d c : X) (t s : {r : ℝ // 0 < r}) (width : (s : ℝ) ≤ t)
    (mapO : MapsTo (terminalObservation d t c s) O «D») (mapU : MapsTo (terminalObservation d t c s) U S) :
    JetBudget J nativeScale O U (f ∘ terminalObservation d t c s) E := by
  let r := (s : ℝ)/(t : ℝ)
  let v := (t : ℝ)⁻¹ • (c-d)
  have hr : 0 < r := div_pos s.property t.property
  have hr₁ : r ≤ 1 := (div_le_iff₀ t.property).mpr (by simpa using width)
  have smooth : ContDiff ℝ ∞ (terminalObservation d t c s) :=
    contDiff_const.add (contDiff_id.const_smul r)
  refine ⟨jet.1.comp (smooth.contDiffOn.of_le (by simp)) mapO,jet.2.1,?_⟩
  intro k hk y hy
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f v (inv_ne_zero hr.ne') k y
  simp only [inv_inv] at scale
  change (nativeScale : ℝ)^k * ‖iteratedFDeriv ℝ k (fun z ↦ f (v+r • z)) y‖ ≤ E
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le _)]
  simp only [nativeScale,one_pow,one_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr₁)).trans
  simpa only [nativeScale,one_pow,one_mul,terminalObservation,v,r] using!
    jet.2.2 k hk (terminalObservation d t c s y) (mapU hy)

private theorem row_price_from_reading {J : ℕ} {O S : Set X} (hO : IsOpen O) (hS : S ⊆ O)
    {f : X → V} {L : X → V →L[ℝ] ChartForm X} {g : X → ChartForm X} {E P R : ℝ}
    (old : JetBudget J nativeScale O S f E) (reader : JetBudget J nativeScale O S L P)
    (same : EqOn g (fun z ↦ L z (f z)) O) (price : (2:ℝ)^J*P ≤ R) :
    JetBudget J nativeScale O S g (E*R) := by
  have ident : ‖ContinuousLinearMap.id ℝ (V →L[ℝ] ChartForm X)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
  have read := JetBudget.bilinear hO hS (ContinuousLinearMap.id ℝ (V →L[ℝ] ChartForm X)) ident reader old
  have bound : (2:ℝ)^J*P*E ≤ E*R := (mul_le_mul_of_nonneg_right price old.2.1).trans_eq (mul_comm _ _)
  have cost := JetBudget.le read bound
  refine ⟨cost.1.congr (fun y hy ↦ same hy),cost.2.1,?_⟩
  intro k hk z hz
  rw [((same.eventuallyEq_of_mem (hO.mem_nhds (hS hz))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact cost.2.2 k hk z hz

/-- The two actual native H6 row discrepancies are readings of a common
previous shape discrepancy. Only their geometric identification and the
jets of the row readers are supplied. The old tensor is transported once
to the current center and radius before either reader is applied. -/
theorem terminalOldRows_of_previous_tensor {J : ℕ} {K Ω : Set X} {initial : MainPacket.Event Label d → ℝ}
    {w : Win} (valid : w.Valid J K Ω initial)
    (f : X → V) (c₀ : X) (s₀ : {r : ℝ // 0 < r}) (O S : Set X) (openO : IsOpen O) (inside : S ⊆ O)
    {E : ℝ} (old : JetBudget J nativeScale O S f E) (width : (w.scale : ℝ) ≤ s₀)
    (mapO : MapsTo (terminalObservation c₀ s₀ w.center w.scale) w.domain O)
    (mapS : MapsTo (terminalObservation c₀ s₀ w.center w.scale) w.observations S)
    (mainReader : Label × Fin d → X → V →L[ℝ] ChartForm X) (mainPrice : Label × Fin d → ℝ)
    (donorReader : Donor → X → V →L[ℝ] ChartForm X) (donorPrice : Donor → ℝ)
    (main : ∀ i, JetBudget J nativeScale w.domain w.observations (mainReader i) (mainPrice i))
    (donor : ∀ j, JetBudget J nativeScale w.domain w.observations (donorReader j) (donorPrice j))
    (mainCost : ∀ i, (2:ℝ)^J*mainPrice i ≤ w.mainError i)
    (donorCost : ∀ j, (2:ℝ)^J*donorPrice j ≤ w.donorError j)
    (mainRead : ∀ i, EqOn
      (fun y ↦ normalizedNormalShapeRow w.μ w.old (fun z ↦ w.main.column i (w.point z)) y - w.model i y)
      (fun y ↦ mainReader i y (f (terminalObservation c₀ s₀ w.center w.scale y))) w.domain)
    (donorRead : ∀ j, EqOn
      (fun y ↦ normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y - w.donorStrength j y • w.rank j y)
      (fun y ↦ donorReader j y (f (terminalObservation c₀ s₀ w.center w.scale y))) w.domain) :
    TerminalOldRowBounds w J E := by
  have paid := prior_budget_at_width f old openO inside c₀ w.center s₀ w.scale width mapO mapS
  exact ⟨fun i ↦ row_price_from_reading valid.openDomain valid.observed paid (main i) (mainRead i) (mainCost i),
    fun j ↦ row_price_from_reading valid.openDomain valid.observed paid (donor j) (donorRead j) (donorCost j)⟩

/-- Geometric interface between the previous Hessian residual and the two
sorts of actual old rows that the next native packet uses. All identities
are on an open set before any jet is taken. No row-discrepancy bound is
included here. -/
structure PreviousShapeReaders (w : Win) (J : ℕ) (f : X → V) (c₀ : X)
    (s₀ : {r : ℝ // 0 < r}) (O S : Set X) where
  openBuffer : IsOpen O
  withinBuffer : S ⊆ O
  width : (w.scale : ℝ) ≤ s₀
  material : MapsTo (terminalObservation c₀ s₀ w.center w.scale) w.domain O
  observations : MapsTo (terminalObservation c₀ s₀ w.center w.scale) w.observations S
  mainReader : Label × Fin d → X → V →L[ℝ] ChartForm X
  donorReader : Donor → X → V →L[ℝ] ChartForm X
  mainPrice : Label × Fin d → ℝ
  donorPrice : Donor → ℝ
  mainJet : ∀ i, JetBudget J nativeScale w.domain w.observations (mainReader i) (mainPrice i)
  donorJet : ∀ j, JetBudget J nativeScale w.domain w.observations (donorReader j) (donorPrice j)
  mainPaid : ∀ i, (2:ℝ)^J*mainPrice i ≤ w.mainError i
  donorPaid : ∀ j, (2:ℝ)^J*donorPrice j ≤ w.donorError j
  mainRead : ∀ i, EqOn
    (fun y ↦ normalizedNormalShapeRow w.μ w.old (fun z ↦ w.main.column i (w.point z)) y - w.model i y)
    (fun y ↦ mainReader i y (f (terminalObservation c₀ s₀ w.center w.scale y))) w.domain
  donorRead : ∀ j, EqOn
    (fun y ↦ normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y - w.donorStrength j y • w.rank j y)
    (fun y ↦ donorReader j y (f (terminalObservation c₀ s₀ w.center w.scale y))) w.domain

theorem PreviousShapeReaders.oldRows {w : Win} {J : ℕ} {f : X → V} {c : X} {s : {r : ℝ // 0 < r}}
    {O S K Ω : Set X} {initial : MainPacket.Event Label d → ℝ} (read : PreviousShapeReaders w J f c s O S)
    (current : w.Valid J K Ω initial) {error : ℝ} (old : JetBudget J nativeScale O S f error) :
    TerminalOldRowBounds w J error :=
  terminalOldRows_of_previous_tensor current f c s O S read.openBuffer read.withinBuffer old read.width
    read.material read.observations read.mainReader read.mainPrice read.donorReader read.donorPrice
    read.mainJet read.donorJet read.mainPaid read.donorPaid read.mainRead read.donorRead

end Predecessor

section Physical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
open TerminalMetricBudget.InstalledPacket
variable {Ord Res Ax Mode Site G Kp Rp : Type*} [Fintype Rp] [Fintype G] [Fintype Kp]
variable {W : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup (W x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ (W x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace (W x)]
variable {T : TerminalFourierData Rp Res Mode (CriticalEmbedding.E n) W}
  {data : SlowDebit.FourPartData Ord Res Ax Mode Site (CriticalEmbedding.E n)}

/-- The full previous terminal shape and its price use the identical old
frame, physical graph, updated accelerations and material window. Its bound
can be used as the predecessor tensor in terminalOldRows_of_previous_tensor
when those two old-row reading identities hold. -/
theorem exists_previous_shape_price (S : FourPartEntryMaterial (W := W) T data) (J : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ C ≥ (1 : ℝ), ∀ p : ShapePrices, ∃ η KC : ℝ, 0 < η ∧ 0 < KC ∧
      ∀ (h : HistoryPrices) (w : Window Rp (TerminalMetricBudget.InstalledPacket.Label data) Kp G n (criticalDim n) (criticalDim n))
      (a : ℝ) (frame : OldFrame n (criticalDim n) q),
      FourPartEntryWindow S (J+1) C h w a →
      ShapeInputs J S.compact S.openSet S.initial p w frame → w.μ ≤ η →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w frame) (K₀/C ^ 2+KC*(w.eOld+w.t+w.μ)) := by
  -- Only the jet estimate is projected below. The unused ReadsTrueShape
  -- conjunct has its own manifold universe, absent from this statement.
  obtain ⟨K₀,hK,price⟩ :=
    TerminalShapeBudget.InstalledPacket.exists_four_part_terminal_shape_budget.{_,_,_,_,_,_,_,_,_,0}
    (κ := Kp) (G := G) (q := q) J T data S.initial S.compact S.openSet S.isCompact S.isOpen
    S.included S.phases S.eventPhases S.ceiling
  refine ⟨K₀,hK,?_⟩
  intro C hC p
  obtain ⟨η,hη,KC,hKC,estimate⟩ := price C hC p
  refine ⟨η,KC,hη,hKC,?_⟩
  intro h w a frame geo inputs small
  exact (estimate w frame a geo.cosine geo.sine geo.frame geo.axis geo.size geo.receivingPhase
    geo.energy geo.actual geo.receivingSize geo.receivingFirsts geo.strength geo.amplitude small
    (fun y hy i ↦ (geo.orthonormal _ ⟨y,hy,rfl⟩).norm_eq_one i) inputs).1

variable {M : Type*} [TopologicalSpace M] [backCharts : ChartedSpace (CriticalEmbedding.E n) M]
  [backSmooth : IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

/-- Transfer the exact physical reading of the original chart stage when
only its two numerical old bounds are changed. -/
theorem TerminalStageReading.withOldBounds {w : Win} {debit : X → X → X → ℝ}
    {F : ℕ → M → Y} {«D» : ℕ → Debit} {slope : ℕ → ℝ} {i : ℕ} {e : OpenPartialHomeomorph M X}
    (read : TerminalStageReading w debit F «D» slope i e) (first error : ℝ) :
    TerminalStageReading (terminalWindowWithOldBounds w first error) debit F «D» slope i e :=
  ⟨read.strength,read.smoothOld,read.smoothNew,read.maximal,read.inside,read.old,read.newPosition,read.purchased⟩

/-- A fitted price on a single realization need not be the price of the
whole history class. Replace it by the common held receipt using the
actual old jet and row prices, leaving its physical packet unchanged. -/
def FourPartEntryWindow.withOldBounds {S : FourPartEntryMaterial (W := W) T data} {J : ℕ} {C a : ℝ}
    {localPrice common : HistoryPrices} {w : Window Rp (TerminalMetricBudget.InstalledPacket.Label data) Kp G n (criticalDim n) (criticalDim n)}
    (geo : FourPartEntryWindow S J C localPrice w a) (first error : ℝ) (he : 0 ≤ error)
    (jet : JetBudget J nativeScale w.domain w.observations (fderiv ℝ w.old) first)
    (rows : TerminalOldRowBounds w J error) (held : common.Covers (terminalWindowWithOldBounds w first error)) :
    FourPartEntryWindow S J C common (terminalWindowWithOldBounds w first error) a where
  cosine := geo.cosine
  sine := geo.sine
  frame := geo.frame
  axis := geo.axis
  size := geo.size
  receivingPhase := geo.receivingPhase
  energy := geo.energy
  actual := geo.actual
  receivingSize := geo.receivingSize
  receivingFirsts := geo.receivingFirsts
  strength := geo.strength
  amplitude := geo.amplitude
  orthonormal := geo.orthonormal
  perpendicular := geo.perpendicular
  valid := terminalWindowWithOldBounds_valid geo.valid he jet rows
  covered := held

end Physical

/-- Evaluate an independently chosen backward allowance. The leading term
has already been paid at its own held strength, and the three late errors
are bounded at the scalar cutoff for the held response constant. -/
theorem previous_shape_cost_le {K₀ C K e t μ δ : ℝ} (hK : 0 < K)
    (leading : K₀/C ^ 2 ≤ δ/2) (he : e ≤ δ/(6*K)) (ht : t ≤ δ/(6*K)) (hμ : μ ≤ δ/(6*K)) :
    K₀/C ^ 2+K*(e+t+μ) ≤ δ := by
  have den : 0 < 6*K := by positivity
  have e' := (le_div_iff₀ den).mp he
  have t' := (le_div_iff₀ den).mp ht
  have μ' := (le_div_iff₀ den).mp hμ
  nlinarith only [leading,e',t',μ']

section Family
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
open TerminalMetricBudget.InstalledPacket
variable {Ord Res Ax Mode Site R Dn Cp L P : Type*} [Fintype R] [Fintype Dn] [Fintype Cp]
  [TopologicalSpace P]
variable {W : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup (W x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ (W x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace (W x)]
variable {M : Type*} [TopologicalSpace M] [backCharts : ChartedSpace (CriticalEmbedding.E n) M]
  [backSmooth : IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

/-- The forward consumer of the earlier backward choice. The shape ceilings
and compact primitive-price family are held before the requested cutoff.
The last window, observation point, physical installation and initial
amplitude are all chosen later. The input old shape bounds concern the
previously computed cost, without any assumption on the arbitrary eOld
price originally stored in this window. -/
theorem exists_backward_terminal_observation
    (T : L → TerminalFourierData R Res Mode (CriticalEmbedding.E n) W) (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := W) (T l) (data l)) (shape : L → ShapePrices)
    (U : ∀ l, TerminalPriceParameters P ((TerminalMetricBudget.InstalledPacket.Label (data l)) × Fin (criticalDim n)) Dn) :
    ∃ common : L → HistoryPrices, ∀ l (metricGrade positionGrade m : ℕ), metricGrade ≤ m+1 →
      ∀ (C a δ : ℝ) (loc : HistoryPrices)
      (w : Window R (TerminalMetricBudget.InstalledPacket.Label (data l)) Dn Cp n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) q),
      FourPartEntryWindow (S l) metricGrade C loc w a →
      TerminalPositionInputs w positionGrade (S l).compact (S l).openSet (S l).initial →
      ∀ raw : ShapeInputs m (S l).compact (S l).openSet (S l).initial (shape l) w frame,
      (w.scale : ℝ) ≤ δ*(raw.previousWidth : ℝ) →
      ∀ x ∈ (U l).body, (∀ i, w.coeffPrice i*w.mainError i ≤ (U l).coefficient i x*(U l).mainError i x) →
      (∀ j, w.donorError j ≤ (U l).donorError j x) →
      ∀ (K₀ Cprev KC ePrev tPrev μPrev : ℝ), 0 ≤ K₀ → 0 < KC →
      0 ≤ ePrev → 0 ≤ tPrev → 0 ≤ μPrev → K₀/Cprev^2 ≤ δ/2 →
      ePrev ≤ δ/(6*KC) → tPrev ≤ δ/(6*KC) → μPrev ≤ δ/(6*KC) →
      ∀ (kPrev : ℕ)
      (prev : Window R (TerminalMetricBudget.InstalledPacket.Label (data l)) Dn Cp n (criticalDim n) (criticalDim n))
      (prevFrame : OldFrame n (criticalDim n) kPrev),
      JetBudget metricGrade nativeScale prev.domain prev.observations (shapeResidual prev prevFrame)
        (K₀/Cprev^2+KC*(ePrev+tPrev+μPrev)) →
      PreviousShapeReaders w metricGrade (shapeResidual prev prevFrame) prev.center prev.scale prev.domain prev.observations →
      ∀ (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph M X),
      TerminalStageReading w (terminalDebit (T l) (data l) a) F «D» slope i e →
      ∀ (c : X) (s : {r : ℝ // 0 < r}) (z : X), (s : ℝ) ≤ w.scale →
      terminalObservation w.center w.scale c s z ∈ w.observations →
      JointTerminalObservation (W := W) (Donor := Dn) (Copy := Cp) T data S common metricGrade positionGrade
        C δ a F «D» slope i e c s z := by
  classical
  choose common receipt using fun l ↦ exists_uniform_terminal_history
    (n := n) (Reg := R) (Copy := Cp) (q := q) (shape l) (U l)
  refine ⟨common,?_⟩
  intro l J Jpos m grade C a δ loc w frame geo high raw width x hx main donor K₀ Cprev KC ePrev tPrev
    μPrev hK hKC he ht hμ lead oldCap widthCap slopeCap kPrev prev prevFrame previous readers F «D» slope i e reading c s z size seen
  let E := K₀/Cprev^2+KC*(ePrev+tPrev+μPrev)
  have hE : 0 ≤ E := add_nonneg (div_nonneg hK (sq_nonneg _)) (mul_nonneg hKC.le (add_nonneg (add_nonneg he ht) hμ))
  have bounded : E ≤ δ := previous_shape_cost_le hKC lead oldCap widthCap slopeCap
  have covers := receipt l m (S l).compact (S l).openSet (S l).initial w frame raw x hx main donor E
  let newWindow := terminalWindowWithOldBounds w (shape l).firsts E
  have geo' : FourPartEntryWindow (S l) J C (common l) newWindow a :=
    geo.withOldBounds _ E hE (terminalOldJet_of_shape raw grade) (readers.oldRows geo.valid previous) covers
  exact ⟨l,newWindow,⟨geo'⟩,high.withOldBounds _ E,bounded,terminal_t_of_backward_width raw δ width,
    reading.withOldBounds _ E,size,seen⟩

/-- A concrete selectable leaf prior to applying the uniform budget. The
present and predecessor windows carry the actual shape residual and the
old-row reading maps, so the input needed from finite geometry is explicit. -/
structure BackwardTerminalLeaf (T : TerminalFourierData R Res Mode (CriticalEmbedding.E n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : FourPartEntryMaterial (W := W) T data)
    (p : ShapePrices) (U : TerminalPriceParameters P ((TerminalMetricBudget.InstalledPacket.Label data) × Fin (criticalDim n)) Dn)
    (q J Jpos : ℕ) (C δ a : ℝ) (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ)
    (i : ℕ) (e : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r}) (z : X) where
  w : Window R (TerminalMetricBudget.InstalledPacket.Label data) Dn Cp n (criticalDim n) (criticalDim n)
  localPrice : HistoryPrices
  geo : FourPartEntryWindow S J C localPrice w a
  position : TerminalPositionInputs w Jpos S.compact S.openSet S.initial
  shapeOrder : ℕ
  grade : J ≤ shapeOrder+1
  frame : OldFrame n (criticalDim n) q
  shapeInputs : ShapeInputs shapeOrder S.compact S.openSet S.initial p w frame
  radius : (w.scale : ℝ) ≤ δ*(shapeInputs.previousWidth : ℝ)
  parameter : P
  inside : parameter ∈ U.body
  mainPrice : ∀ i, w.coeffPrice i*w.mainError i ≤ U.coefficient i parameter*U.mainError i parameter
  donorPrice : ∀ j, w.donorError j ≤ U.donorError j parameter
  prev : Window R (TerminalMetricBudget.InstalledPacket.Label data) Dn Cp n (criticalDim n) (criticalDim n)
  oldRank : ℕ
  prevFrame : OldFrame n (criticalDim n) oldRank
  previousPosition : ∃ offset : Y, EqOn (nativePosition (F i ∘ (e.symm : X → M)) prev.center prev.scale)
    (fun y ↦ (prev.old+prev.Z) y - offset) prev.domain
  K₀ : ℝ
  KC : ℝ
  K₀_nn : 0 ≤ K₀
  KC_pos : 0 < KC
  e_nn : 0 ≤ prev.eOld
  t_nn : 0 ≤ prev.t
  μ_nn : 0 ≤ prev.μ
  leading : K₀/prev.C ^ 2 ≤ δ/2
  e_cap : prev.eOld ≤ δ/(6*KC)
  t_cap : prev.t ≤ δ/(6*KC)
  μ_cap : prev.μ ≤ δ/(6*KC)
  prior : JetBudget J nativeScale prev.domain prev.observations (shapeResidual prev prevFrame)
    (K₀/prev.C ^ 2+KC*(prev.eOld+prev.t+prev.μ))
  readers : PreviousShapeReaders w J (shapeResidual prev prevFrame) prev.center prev.scale prev.domain prev.observations
  reading : TerminalStageReading w (terminalDebit T data a) F «D» slope i e
  smaller : (s : ℝ) ≤ w.scale
  observed : terminalObservation w.center w.scale c s z ∈ w.observations

/-- Hold the strength first. A single material class must then cover the
histories still selectable at arbitrary tighter backward width and amplitude
caps. The choice at the resulting caps returns both its physical side
property and the true installed rows on that very history. -/
theorem exists_paid_backward_terminal_rows {I : Type*} [Fintype I] [Fintype L]
    (A : BufferedScalarAtlas I n M) (T : L → TerminalFourierData R Res Mode (CriticalEmbedding.E n) W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := W) (T l) (data l))
    (q J Jpos m : ℕ) (terminalStages : Set ℕ) {rFinal η : ℝ} (hf : 0 < rFinal) (hr : ∀ l, 0 < (data l).terminalRatio) (hη : 0 < η)
    (side : ℝ → (I → X) → {r : ℝ // 0 < r} → (ℕ → M → Y) → (ℕ → Debit) → (ℕ → ℝ) → Prop)
    (select : ∀ C ≥ (1 : ℝ), ∃ (p : L → ShapePrices)
      (U : ∀ l, TerminalPriceParameters P ((TerminalMetricBudget.InstalledPacket.Label (data l)) × Fin (criticalDim n)) Dn),
      ∀ δ : ℝ, 0 < δ → ∀ cap : ℝ, 0 < cap → ∃ a : ℝ, 0 < a ∧ a ≤ cap ∧
      ∃ (c : I → X) (s : {r : ℝ // 0 < r}) (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ),
        side a c s F «D» slope ∧ ∀ i < m, i ∈ terminalStages → ∀ j, ∀ z ∈ A.observationSet c s j, ∃ l : L,
        Nonempty (BackwardTerminalLeaf (Cp := Cp) (T l) (data l) (S l) (p l) (U l)
          q J Jpos C δ a F «D» slope i (A.chart j) (c j) s z)) :
    ∃ a : ℝ, 0 < a ∧ ∃ (c : I → X) (s : {r : ℝ // 0 < r})
      (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ), side a c s F «D» slope ∧
        ∀ i < m, i ∈ terminalStages → ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ J,
          ‖iteratedFDeriv ℝ k (nativeInstallationStage F «D» slope i (A.chart j) (c j) s) z‖ ≤
            initialStageTolerance (a*rFinal) slope m η i := by
  obtain ⟨C,hC,selectPrices⟩ := exists_fourPart_terminal_entry_plan (W := W) (Donor := Dn) (Copy := Cp)
    (M := M) T data S J m hf hr hη
  obtain ⟨p,U,chooseWindow⟩ := select C hC
  obtain ⟨common,convertWindow⟩ := exists_backward_terminal_observation
    (Cp := Cp) (M := M) (q := q) T data S p U
  obtain ⟨δ,hδ,_,cap,hcap,use⟩ := selectPrices common
  obtain ⟨a,ha,hac,c,s,F,«D»,slope,physical,all⟩ := chooseWindow δ hδ cap hcap
  refine ⟨a,ha,c,s,F,«D»,slope,physical,?_⟩
  intro i hi terminal j z hz k hk
  obtain ⟨l,⟨leaf⟩⟩ := all i hi terminal j z hz
  have joint := convertWindow l J Jpos leaf.shapeOrder leaf.grade C a δ leaf.localPrice leaf.w leaf.frame
    leaf.geo leaf.position leaf.shapeInputs leaf.radius leaf.parameter leaf.inside leaf.mainPrice leaf.donorPrice
    leaf.K₀ leaf.prev.C leaf.KC leaf.prev.eOld leaf.prev.t leaf.prev.μ leaf.K₀_nn leaf.KC_pos leaf.e_nn leaf.t_nn
    leaf.μ_nn leaf.leading leaf.e_cap leaf.t_cap leaf.μ_cap leaf.oldRank leaf.prev leaf.prevFrame leaf.prior
    leaf.readers F «D» slope i (A.chart j) leaf.reading (c j) s z leaf.smaller leaf.observed
  obtain ⟨leaf',w,⟨geo⟩,_,he,ht,read,size,seen⟩ := joint
  exact use a ha hac leaf' w geo he ht F «D» slope i (A.chart j) read (c j) s size z seen k hk

end Family

#print axioms terminalHistoryOfShape_covers
#print axioms exists_uniform_terminal_history
#print axioms terminalOldRows_of_previous_tensor
#print axioms exists_previous_shape_price
#print axioms exists_backward_terminal_observation
#print axioms exists_paid_backward_terminal_rows

end CriticalEmbedding.Convergence
end
