import CriticalEmbedding.Installation.TerminalShapeSamplingEstimates
import CriticalEmbedding.Installation.TerminalSampleGauge
import CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalInstalledJetBalance
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.Data.Set.Sigma
import Upgrade.RankQSchurRank

/-! Uniform derivative estimates for the held gain and terminal synthesis. -/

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

/-- The compact interval belongs to the held coefficient before any terminal
waveform is selected.  The same price applies to every admissible gain field. -/
theorem exists_native_held_inverse_jet_price (J : ℕ) (C B : ℝ) (large : 1 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (O S : Set (Eu n)) (g : Eu n → ℝ), IsOpen O → S ⊆ O →
      (∀ y ∈ O, C⁻¹ ≤ g y) → JetBudget J DonorGramJets.nativeScale O S g B →
      JetBudget J DonorGramJets.nativeScale O S (fun y => (g y)⁻¹) R :=
  OldFrame.exists_gain_inverse_jet_price (n:=n) J C B large

theorem native_terminal_linear_jet_price {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ℕ} {O S : Set (Eu n)} (opened : IsOpen O) (seen : S ⊆ O)
    (L : E →L[ℝ] F) {g : Eu n → E} {b : ℝ} (jets : JetBudget J DonorGramJets.nativeScale O S g b) :
    JetBudget J DonorGramJets.nativeScale O S (L ∘ g) (‖L‖*b) := by
  refine ⟨L.contDiff.comp_contDiffOn jets.1,mul_nonneg (norm_nonneg _) jets.2.1,?_⟩
  intro k hk y hy
  have h := L.norm_iteratedFDeriv_comp_left (jets.1.contDiffAt (opened.mem_nhds (seen hy)))
    (by exact_mod_cast hk : (k:ℕ∞ω) ≤ J)
  have paid : ‖iteratedFDeriv ℝ k g y‖ ≤ b := by simpa only [DonorGramJets.nativeScale,one_pow,one_mul] using jets.2.2 k hk y hy
  simpa only [DonorGramJets.nativeScale,one_pow,one_mul] using h.trans (mul_le_mul_of_nonneg_left paid (norm_nonneg L))

/-- Post-composition reads both tangent slots of the original tensor. -/
theorem native_terminal_tensor_jet_price {k l J : ℕ} {O S : Set (Eu n)} (op : IsOpen O) (sub : S ⊆ O)
    {L : Eu n → Eu k →L[ℝ] Eu l} {T : Eu n → Eu n →L[ℝ] Eu n →L[ℝ] Eu k} {a b : ℝ}
    (left : JetBudget J DonorGramJets.nativeScale O S L a) (right : JetBudget J DonorGramJets.nativeScale O S T b) :
    JetBudget J DonorGramJets.nativeScale O S (fun y => readTensor (L y) (T y)) ((2:ℝ)^J*a*b) := by
  let lift := (ContinuousLinearMap.compL ℝ (Eu n) (Eu n →L[ℝ] Eu k) (Eu n →L[ℝ] Eu l)).comp
    (ContinuousLinearMap.compL ℝ (Eu n) (Eu k) (Eu l))
  have norm : ‖lift‖ ≤ 1 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact (mul_le_mul (ContinuousLinearMap.norm_compL_le _ _ _ _) (ContinuousLinearMap.norm_compL_le _ _ _ _)
      ((ContinuousLinearMap.compL ℝ (Eu n) (Eu k) (Eu l)).opNorm_nonneg) zero_le_one).trans_eq (one_mul 1)
  exact JetBudget.bilinear op sub lift norm left right

theorem native_terminal_jet_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type*} [Fintype I] {J : ℕ} {O S : Set (Eu n)} (op : IsOpen O) (sub : S ⊆ O)
    (g : I → Eu n → E) (P : I → ℝ) (jets : ∀ i, JetBudget J DonorGramJets.nativeScale O S (g i) (P i)) :
    JetBudget J DonorGramJets.nativeScale O S (fun y => ∑ i, g i y) (∑ i, P i) := by
  classical
  refine ⟨ContDiffOn.sum (fun i _ => (jets i).1),Finset.sum_nonneg (fun i _ => (jets i).2.1),?_⟩
  intro k hk y hy
  have order : (k:ℕ∞ω) ≤ J := by exact_mod_cast hk
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((jets i).1.contDiffAt (op.mem_nhds (sub hy))).of_le order)]
  simp only [DonorGramJets.nativeScale,one_pow,one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa only [DonorGramJets.nativeScale,one_pow,one_mul] using (jets i).2.2 k hk y hy)

/-- The synthesis bill is fixed by the order, the held strength and the two
material ceilings. Its formula contains no realized window or label type. -/
noncomputable def nativeTerminalSynthesisJetPrice (n k q J : ℕ) (C cut read : ℝ) (large : 1 ≤ C) : ℝ :=
  OldFrame.synthesisJetPrice n k q J C cut read large

/-- Price the actual inverse on the new normal by the gained columns of its
own reader. The two reciprocal factors undo the gain in both analysis and
synthesis. All prices precede the window and the terminal slope. -/
theorem native_terminal_synthesis_jet_budget {n k q J : ℕ} (C cut read : ℝ)
    (large : 1 ≤ C) (cutNN : 0 ≤ cut)
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d : ℕ} (w : Window Reg Id Donor Copy n d k) (fr : OldFrame n k q) (fixed : w.C = C) :
      IsOpen w.domain → w.observations ⊆ w.domain → 0 < w.μ →
      (∀ i y, y ∈ w.domain → fr.kind i = .ordinary → 0 ≤ fr.cutoff i y ∧ fr.cutoff i y ≤ 1) →
      (∀ i, fr.kind i = .ordinary → JetBudget J DonorGramJets.nativeScale w.domain w.observations (fr.cutoff i) cut) →
      JetBudget J DonorGramJets.nativeScale w.domain w.observations (terminalCarrierReader w fr) read →
      JetBudget J DonorGramJets.nativeScale w.domain w.observations
        (fun y => (terminalCarrierFrame w fr y).comp (nativeHeldReciprocal fr w.C y))
        (nativeTerminalSynthesisJetPrice n k q J C cut read large) := by
  classical
  let inverse := exists_native_held_inverse_jet_price (n:=n) J C (1+cut) large
  let R := inverse.choose
  have buyInv := inverse.choose_spec.2
  let insert (i : Fin q) : Eu k →L[ℝ] (Eu q →L[ℝ] Eu k) :=
    ContinuousLinearMap.smulRightL ℝ (Eu q) (Eu k) (EuclideanSpace.proj i)
  let price := fun i : Fin q => ‖insert i‖ * ((2:ℝ)^J*R*((2:ℝ)^J*R*read))
  intro op sub positive cutRange cutoff reader
  let inv := fun i y => (fr.gain w.C i y)⁻¹
  let col := terminalCarrierColumn w fr
  let atom := fun i y => insert i (inv i y • (inv i y • col i y))
  have largeW : 1 ≤ w.C := fixed.symm ▸ large
  have reciprocal (i : Fin q) : JetBudget J DonorGramJets.nativeScale w.domain w.observations (inv i) R := by
    apply buyInv w.domain w.observations (fr.gain w.C i) op sub
    · intro y hy
      rw [← fixed]
      exact native_held_gain_lower fr w.C largeW y i (cutRange i y hy)
    · exact oldFrame_gain_budget fr w.C largeW i op sub cutNN (cutoff i)
  have cols := terminal_carrier_column_budget w fr J positive op sub reader
  have atoms (i : Fin q) : JetBudget J DonorGramJets.nativeScale w.domain w.observations (atom i) (price i) :=
    native_terminal_linear_jet_price op sub (insert i)
      (JetBudget.smul op sub (reciprocal i) (JetBudget.smul op sub (reciprocal i) (cols i)))
  have total := native_terminal_jet_sum op sub atom price atoms
  have same : EqOn (fun y => (terminalCarrierFrame w fr y).comp (nativeHeldReciprocal fr w.C y))
      (fun y => ∑ i, atom i y) w.domain := by
    intro y hy
    ext v : 1
    change terminalCarrierFrame w fr y (nativeHeldReciprocal fr w.C y v) = (∑ i, atom i y) v
    unfold nativeHeldReciprocal OldFrame.reciprocalReader
    rw [ContinuousLinearMap.sum_apply,map_sum,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    let e := EuclideanSpace.basisFun (Fin q) ℝ i
    have gainPos := (inv_pos.mpr (zero_lt_one.trans_le largeW)).trans_le
      (native_held_gain_lower fr w.C largeW y i (cutRange i y hy))
    have column : col i y = terminalCarrierFrame w fr y (fr.gain w.C i y • e) := by
      have eq := congrArg (terminalCarrierFrame w fr y) (terminalHeldStrength_basis fr w.C y i)
      simpa only [col,terminalCarrierColumn,e,EuclideanSpace.basisFun_apply] using eq
    change terminalCarrierFrame w fr y (inner ℝ e v • ((fr.gain w.C i y)⁻¹ • e)) =
      v i • ((fr.gain w.C i y)⁻¹ • ((fr.gain w.C i y)⁻¹ • col i y))
    rw [column,EuclideanSpace.basisFun_inner]
    simp only [map_smul,smul_smul]
    congr 1
    field_simp [gainPos.ne']
  refine ⟨total.1.congr (fun _ hy => same hy),total.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact total.2.2 j hj y hy


end AppliedMeanChart

#print axioms exists_native_held_inverse_jet_price
#print axioms native_terminal_linear_jet_price
#print axioms native_terminal_tensor_jet_price
#print axioms native_terminal_jet_sum
#print axioms nativeTerminalSynthesisJetPrice
#print axioms native_terminal_synthesis_jet_budget

end CriticalEmbedding.Installation.TerminalSampledShape
