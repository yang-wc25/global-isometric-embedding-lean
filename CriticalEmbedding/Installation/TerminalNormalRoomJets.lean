import CriticalEmbedding.Installation.TerminalSynthesisJetBudget
import CriticalEmbedding.Installation.TerminalNormalShapeRecovery

/-! Pullback, fitted row and leading acceleration estimates for the full normal jet. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}

variable {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

section AppliedMeanChart

private local instance budgetFirstNorm {n k : ℕ} : NormedAddCommGroup (Eu n →L[ℝ] Eu k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance budgetFirstSpace {n k : ℕ} : NormedSpace ℝ (Eu n →L[ℝ] Eu k) := inferInstance
private local instance budgetSecondNorm {n k : ℕ} :
    NormedAddCommGroup (Eu n →L[ℝ] Eu n →L[ℝ] Eu k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance budgetSecondSpace {n k : ℕ} :
    NormedSpace ℝ (Eu n →L[ℝ] Eu n →L[ℝ] Eu k) := inferInstance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

variable {«ι» : Type*} [Fintype «ι»] {J steps : ℕ}
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The same early Hessian purchase pays the actual leading acceleration.
Both the Hessian and its difference from this acceleration use that purchase. -/
private theorem native_main_acceleration_jet_price
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d k J : ℕ} {K Ω : Set (Eu n)} {sh : ShapePrices} {init : MainPacket.Event Id d → ℝ}
    {w : Window Reg Id Donor Copy n d k} {fr : OldFrame n k q}
    (h : ShapeInputs J K Ω init sh w fr) (φ : Id → Eu n → ℝ) (phase : w.main.phase = φ)
    (compact : IsCompact K) (opened : IsOpen Ω) (included : K ⊆ Ω) (reg : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) :
    let paid := exists_packet_hessian_prices (pD:=k) (pF:=d) (pReg:=Reg) J φ K Ω compact opened included reg
      sh.mainMask sh.mainTransport sh.mainAccel sh.mainMask.property sh.mainTransport.property sh.mainAccel.property
    JetBudget J DonorGramJets.nativeScale w.domain w.observations (packetAcceleration w.main w.center w.scale) (2*paid.choose) := by
  intro paid
  let H := fderiv ℝ (fderiv ℝ (w.main.position w.center w.scale))
  let acc := packetAcceleration w.main w.center w.scale
  have width : (w.scale:ℝ) ≤ w.t := by
    rw [h.ratio]
    exact (le_div_iff₀ h.previousWidth.property).mpr (mul_le_of_le_one_right w.scale.property.le h.width_le_one)
  obtain ⟨remainder,hess,_⟩ := paid.choose_spec.2 w.main w.mainPrices w.center w.scale w.domain w.observations w.t
    phase h.valid.openDomain h.valid.observed h.valid.material h.valid.compactMaterial width h.valid.t_nonneg
    h.valid.t_le h.valid.regularMain h.mainBound
  have delta : JetBudget J DonorGramJets.nativeScale w.domain w.observations (H-acc) (paid.choose*w.t) := remainder
  have diff := JetBudget.const_smul h.valid.openDomain h.valid.observed (-1:ℝ) delta
  have total := JetBudget.add h.valid.openDomain h.valid.observed hess diff
  have eq : H + (-1:ℝ) • (H - acc) = acc := by
    rw [neg_smul,one_smul]
    abel
  change JetBudget J DonorGramJets.nativeScale w.domain w.observations (H+(-1:ℝ) • (H-acc))
    (paid.choose+|(-1:ℝ)| *(paid.choose*w.t)) at total
  rw [eq] at total
  apply total.le
  have le := mul_le_of_le_one_right paid.choose_spec.1.le h.valid.t_le
  rw [abs_neg,abs_one,one_mul]
  linarith

/-- In a fitted row the ordinary gain cancels, the spare vanishes and the
pulse has precisely its physical scalar weight. All slots use the original
material phase covectors. -/
private theorem native_fitted_row_jet_price {J k : ℕ} {O S : Set (Eu n)}
    (op : IsOpen O) (sub : S ⊆ O) (fr : OldFrame n k q) (C : ℝ) (large : 1 ≤ C)
    (cut : ∀ i y, y ∈ O → fr.kind i = .ordinary → 0 ≤ fr.cutoff i y ∧ fr.cutoff i y ≤ 1)
    (point : Eu n → Eu n) (i : Fin q) {«D» pulse : ℝ}
    (ph : JetBudget J DonorGramJets.nativeScale O S (fun y => fderiv ℝ (fr.phase i) (point y)) «D»)
    (radial : fr.kind i = .pulse → JetBudget J DonorGramJets.nativeScale O S
      (fun y => fr.pulseAmplitude i y * ‖fr.pulseAcceleration i y‖) pulse) :
    JetBudget J DonorGramJets.nativeScale O S (fr.rowModel C i point)
      ((2:ℝ)^J*«D»*((2:ℝ)^J*«D»*(max 1 pulse))) := by
  let e := EuclideanSpace.basisFun (Fin q) ℝ i
  let coeff := fun y => fr.gain C i y * fr.modelWeight C i y
  have constant (t : ℝ) : JetBudget J DonorGramJets.nativeScale O S (fun _ : Eu n => t) |t| := by
    refine ⟨contDiffOn_const,abs_nonneg _,?_⟩
    intro j hj y hy
    cases j with
    | zero => simp [Real.norm_eq_abs]
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),abs_nonneg]
  have scalar : JetBudget J DonorGramJets.nativeScale O S coeff (max 1 pulse) := by
    cases tag : fr.kind i with
    | ordinary =>
      have eq : EqOn coeff (fun _ : Eu n => (1:ℝ)) O := by
        intro y hy
        have nz := (inv_pos.mpr (zero_lt_one.trans_le large)).trans_le (native_held_gain_lower fr C large y i (cut i y hy))
        simp only [coeff,OldFrame.modelWeight,tag,mul_inv_cancel₀ nz.ne']
      have one : JetBudget J DonorGramJets.nativeScale O S (fun _ : Eu n => (1:ℝ)) (max 1 pulse) :=
        (constant 1).le (by simpa using (le_max_left (1:ℝ) pulse))
      refine ⟨one.1.congr (fun _ hy => eq hy),one.2.1,?_⟩
      intro a ha y hy
      rw [((eq.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ a).eq_of_nhds]
      exact one.2.2 a ha y hy
    | pulse => simpa only [coeff,OldFrame.gain,OldFrame.modelWeight,tag,one_mul] using (radial tag).le (le_max_right 1 pulse)
    | spare =>
      have z : |(0:ℝ)| ≤ max 1 pulse := by simpa using (zero_le_one.trans (le_max_left (1:ℝ) pulse))
      simpa only [coeff,OldFrame.gain,OldFrame.modelWeight,tag,one_mul] using (constant 0).le z
  let line : ℝ →L[ℝ] Eu q := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have unit : ‖line‖ ≤ 1 := by
    apply line.opNorm_le_bound zero_le_one
    intro t
    change ‖t • e‖ ≤ 1*‖t‖
    rw [norm_smul,(EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one i,mul_one,one_mul]
  have amp := (native_terminal_linear_jet_price op sub line scalar).le
    (mul_le_of_le_one_left scalar.2.1 unit)
  have once := JetBudget.bilinear op sub (ContinuousLinearMap.smulRightL ℝ (Eu n) (Eu q)) ContinuousLinearMap.norm_smulRightL_le ph amp
  exact JetBudget.bilinear op sub (ContinuousLinearMap.smulRightL ℝ (Eu n) (Eu n →L[ℝ] Eu q)) ContinuousLinearMap.norm_smulRightL_le ph once

/-- Pull an original scalar or covector budget through the chosen native affine
coordinates. No new radius is selected. -/
private theorem native_terminal_pull_field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {Ω O S : Set (Eu n)} (c : Eu n) (s r : {v : ℝ // 0 < v}) (width : (s:ℝ) ≤ r)
    (mapped : MapsTo (fun y : Eu n => c+(s:ℝ) • y) O Ω) {field : Eu n → V} {P : ℝ}
    (paid : JetBudget J r Ω ((fun y : Eu n => c+(s:ℝ) • y) '' S) field P) :
    JetBudget J DonorGramJets.nativeScale O S (field ∘ fun y => c+(s:ℝ) • y) P := by
  have affine : ContDiff ℝ J (fun y : Eu n => c+(s:ℝ) • y) := contDiff_const.add (contDiff_id.const_smul _)
  refine ⟨paid.1.comp affine.contDiffOn mapped,paid.2.1,?_⟩
  intro j hj y hy
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling field c (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at scale
  change (1:ℝ)^j * ‖iteratedFDeriv ℝ j (fun z => field (c+(s:ℝ) • z)) y‖ ≤ P
  rw [one_pow,one_mul,scale,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le width j) (norm_nonneg _)).trans
    (paid.2.2 j hj _ ⟨y,hy,rfl⟩)

/-- Price a fixed physical material phase on its compact chart set before
choosing any center or width. -/
private theorem native_terminal_phase_covector_price (J : ℕ) (K Ω : Set (Eu n)) (compact : IsCompact K)
    (op : IsOpen Ω) (sub : K ⊆ Ω) (phase : Eu n → ℝ) (regular : ContDiffOn ℝ ∞ phase Ω) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (c : Eu n) (s : {v : ℝ // 0 < v}) (O S : Set (Eu n)), (s:ℝ) ≤ 1 →
      MapsTo (fun y : Eu n => c+(s:ℝ) • y) O Ω → MapsTo (fun y : Eu n => c+(s:ℝ) • y) S K →
      JetBudget J DonorGramJets.nativeScale O S (fun y => fderiv ℝ phase (c+(s:ℝ) • y)) P := by
  have diff := regular.fderiv_of_isOpen op (m:=∞) (by simp)
  obtain ⟨P,hP,price⟩ := Convergence.exists_compact_coefficient_jet_price (fun _ : Unit => K)
    (fun _ => compact) (fun _ : Unit => fderiv ℝ phase) (fun _ y hy => diff.contDiffAt (op.mem_nhds (sub hy))) 0 J
  refine ⟨P,hP,?_⟩
  intro c s O S width mapped seen
  apply native_terminal_pull_field c s DonorGramJets.nativeScale width mapped
  refine ⟨diff.of_le (by simp),hP,?_⟩
  intro j hj y hy
  obtain ⟨z,hz,rfl⟩ := hy
  simpa only [one_pow,one_mul,Nat.add_zero] using price () j hj _ (seen hz)

/-- The room price depends on its original compact phase data, held strength and purchased
reader and radial ceilings. Every use of the price supplies the displayed regularity. -/
noncomputable def nativeFundedFullNormalJetPrice (Reg : Type*) [Fintype Reg]
    {I : Type*} [Fintype I] {n q : ℕ} (J : ℕ) (K Ω : Set (Eu n))
    (mainPhase : I → Eu n → ℝ) (rowPhase : Fin q → Eu n → ℝ) (sh : ShapePrices)
    (held read residual radial : ℝ) : ℝ :=
  if ok : IsCompact K ∧ IsOpen Ω ∧ K ⊆ Ω ∧ 1 ≤ held ∧
      (∀ l, ContDiffOn ℝ ∞ (mainPhase l) Ω) ∧ ∀ l, ContDiffOn ℝ ∞ (rowPhase l) Ω then
    let main := (exists_packet_hessian_prices (pD:=criticalDim n) (pF:=criticalDim n) (pReg:=Reg)
      J mainPhase K Ω ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.2.1 sh.mainMask sh.mainTransport sh.mainAccel
      sh.mainMask.property sh.mainTransport.property sh.mainAccel.property).choose
    let phase := fun l => (native_terminal_phase_covector_price J K Ω ok.1 ok.2.1 ok.2.2.1
      (rowPhase l) (ok.2.2.2.2.2 l)).choose
    let back := nativeTerminalSynthesisJetPrice n (criticalDim n) q J held 2 read ok.2.2.2.1
    (2:ℝ)^J*back*(residual+((∑ l, (2:ℝ)^J*phase l*((2:ℝ)^J*phase l*(max 1 radial)))+
      (2:ℝ)^J*(sh.reader:ℝ)*(2*main)))
  else 0

/-- Save the full ambient tensor at the actual receiver with its stated price. -/
def NativeFundedFullNormalRoomJet {n : ℕ} (J : ℕ) (V : Set (Eu n))
    (μ : ℝ) (ref : Eu n → Eu (criticalDim n)) (price : ℝ) : Prop :=
  JetBudget J DonorGramJets.nativeScale V V (fun y => μ⁻¹ • nativeSecondFormArray ref y) price

/-- The preterminal fitted rows, the actual four-part residual and the complete
reader pay the normalized ambient tensor of the performed reference. Its
leading packet, reciprocal gains and transported columns are paid internally. -/
theorem native_performed_full_normal_shape_jet_budget
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0 < r})
    (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    (hc : app.window.center = c i) (cap : app.window.μ*(sh.firsts:ℝ) ≤ sh.elliptic/6)
    (cut read residual pulse : ℝ) (cutNN : 0 ≤ cut)
    (phaseRegular : ∀ l, ContDiffOn ℝ ∞ (app.frame.phase l) mat.openSet) :
    let w := app.window
    let fr := app.frame
    let ref := nativeReferenceMap A c s (F (steps+1)) i
    let phase := materialPhase T data
    let main := exists_packet_hessian_prices (pD:=criticalDim n) (pF:=criticalDim n) (pReg:=Reg) J phase
      mat.compact mat.openSet mat.isCompact mat.isOpen mat.included mat.phases sh.mainMask sh.mainTransport sh.mainAccel
      sh.mainMask.property sh.mainTransport.property sh.mainAccel.property
    let back := nativeTerminalSynthesisJetPrice n (criticalDim n) q J w.C cut read app.shape.valid.C_ge
    let «D» := fun l => (native_terminal_phase_covector_price J mat.compact mat.openSet mat.isCompact mat.isOpen
      mat.included (fr.phase l) (phaseRegular l)).choose
    let physical := fun (g : Eu n → ℝ) (P : ℝ) => ∃ raw : Eu n → ℝ,
      EqOn g (raw ∘ w.point) w.domain ∧ JetBudget J app.shape.previousWidth mat.openSet (w.point '' w.observations) raw P
    (∀ l, fr.kind l = .ordinary → physical (fr.cutoff l) cut) →
    (∀ l, fr.kind l = .pulse → physical (fun y => fr.pulseAmplitude l y * ‖fr.pulseAcceleration l y‖) pulse) →
    JetBudget J DonorGramJets.nativeScale w.domain w.observations (shapeResidual w fr) residual →
    JetBudget J DonorGramJets.nativeScale w.domain w.observations (terminalCarrierReader w fr) read →
    JetBudget J DonorGramJets.nativeScale w.domain w.observations (fun y => w.μ⁻¹ • nativeSecondFormArray ref y)
      ((2:ℝ)^J*back*(residual+((∑ l, (2:ℝ)^J*«D» l*((2:ℝ)^J*«D» l*(max 1 pulse)))+(2:ℝ)^J*(sh.reader:ℝ)*(2*main.choose)))) := by
  classical
  intro w fr ref phase main back «D» physical cutRows pulseRows delta measured
  have op := app.shape.valid.openDomain
  have sub := app.shape.valid.observed
  have pull {g : Eu n → ℝ} {P : ℝ} (row : physical g P) : JetBudget J DonorGramJets.nativeScale w.domain w.observations g P := by
    obtain ⟨raw,eq,paid⟩ := row
    have width : (w.scale:ℝ) ≤ app.shape.previousWidth :=
      (div_le_one app.shape.previousWidth.property).mp (by rw [← app.shape.ratio]; exact app.shape.valid.t_le)
    have val := native_terminal_pull_field w.center w.scale app.shape.previousWidth width app.shape.valid.material paid
    refine ⟨val.1.congr (fun _ hy => eq hy),val.2.1,?_⟩
    intro j hj y hy
    rw [((eq.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ j).eq_of_nhds]
    exact val.2.2 j hj y hy
  have phases (l : Fin q) : JetBudget J DonorGramJets.nativeScale w.domain w.observations
      (fun y => fderiv ℝ (fr.phase l) (w.point y)) («D» l) :=
    (native_terminal_phase_covector_price J mat.compact mat.openSet mat.isCompact mat.isOpen mat.included
      (fr.phase l) (phaseRegular l)).choose_spec.2 w.center w.scale w.domain w.observations
      app.shape.valid.scale_le app.shape.valid.material app.shape.valid.compactMaterial
  have shapePhase : w.main.phase = phase := by
    change app.window.main.phase = materialPhase T data
    rw [app.geometry.actual]
    funext l y
    cases l <;> rfl
  have leading := native_main_acceleration_jet_price app.shape phase shapePhase
    mat.isCompact mat.isOpen mat.included mat.phases
  let row := fun l => (2:ℝ)^J*«D» l*((2:ℝ)^J*«D» l*(max 1 pulse))
  have old : JetBudget J DonorGramJets.nativeScale w.domain w.observations (fr.model w.C w.point) (∑ l, row l) :=
    native_terminal_jet_sum op sub (fun l => fr.rowModel w.C l w.point) row (fun l => native_fitted_row_jet_price
      op sub fr w.C app.shape.valid.C_ge app.shape.cutoff_range w.point l (phases l) (fun tag => pull (pulseRows l tag)))
  have refModel : JetBudget J DonorGramJets.nativeScale w.domain w.observations (terminalShapeModel w fr)
      ((∑ l, (2:ℝ)^J*«D» l*((2:ℝ)^J*«D» l*(max 1 pulse)))+(2:ℝ)^J*(sh.reader:ℝ)*(2*main.choose)) :=
    JetBudget.add op sub old (native_terminal_tensor_jet_price op sub app.shape.oldReading leading)
  have backPrice := native_terminal_synthesis_jet_budget (J:=J) w.C cut read app.shape.valid.C_ge cutNN w fr rfl
    op sub app.shape.valid.μ_pos app.shape.cutoff_range (fun l tag => pull (cutRows l tag)) measured
  have built := native_terminal_tensor_jet_price op sub backPrice (JetBudget.add op sub delta refModel)
  let T₀ := fun y => readTensor ((terminalCarrierFrame w fr y).comp (nativeHeldReciprocal fr w.C y))
    ((shapeResidual w fr+terminalShapeModel w fr) y)
  have same : EqOn (fun y => w.μ⁻¹ • nativeSecondFormArray ref y) T₀ w.domain := by
    intro y hy
    ext a b : 2
    exact native_performed_full_normal_shape_recovery A c s F i app hc cap y hy a b
  refine ⟨built.1.congr (fun _ hy => same hy),built.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact built.2.2 j hj y hy

#print axioms exists_native_held_inverse_jet_price
#print axioms native_terminal_synthesis_jet_budget
#print axioms native_performed_full_normal_shape_jet_budget

end AppliedMeanChart

end CriticalEmbedding.Installation.TerminalSampledShape
end
