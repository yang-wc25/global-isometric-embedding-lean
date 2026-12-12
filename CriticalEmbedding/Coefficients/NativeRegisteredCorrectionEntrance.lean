import CriticalEmbedding.Coefficients.NativeFundedTerminalMapRegularity
import CriticalEmbedding.Coefficients.NativeElectedWorkingWindow
import CriticalEmbedding.Coefficients.NativeOriginalPreterminalPayment
import CriticalEmbedding.Coefficients.NativeInstalledAnalyticTail

/-! The installed correction entrance for the elected pulse and funded
terminal map on the original atlas. A native window uses the outer
cutoff support itself and the material preimage of its working collar.
The only late terminal estimates required from the finite schedule are
the primitive window estimates and their scalar history bound. -/

noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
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

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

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


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) registeredFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

namespace RegisteredChart
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
private abbrev EntryScale := {r : ℝ // 0<r}

section TwoSlotInvoice

variable {n m k : ℕ} {M Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- Pull the terminal portion of the four-part invoice back through the
actual inverse chart. The master phases are the same registered integer
readings in both charts. Off-diagonal test arguments are independent. -/
theorem terminalPullback (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) (sep : T.RowSeparation «D»)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (A : ℝ) (z : Eu n) (hz : z∈e.target) (p q : Eu n) :
    let inv := (e.symm : Eu n → M)
    let I := inverseChartTangent e z
    terminalDebit (terminalFourierChartData T inv) (terminalDebitChartData «D» inv) A z p q =
      formalTrigMean (T.residualGram «D» A (inv z) (I p) (I q)) +
        ∑ i∈«D».axes, formalTrigMean (T.masterGram «D» A i (inv z) (I p) (I q)) := by
  intro inv I
  let T' := terminalFourierChartData T inv
  let localDebit := terminalDebitChartData «D» inv
  have sep' : T'.RowSeparation localDebit := ⟨sep.master,sep.masterOpp,sep.residual,sep.residualOpp⟩
  have registered (row : Reg → ℤ) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (T.read row) := by
    change ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun x => ∑ i : Reg, (row i : ℝ) * T.slow x i)
    apply ContMDiff.sum
    intro i _
    exact (show ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (row i : ℝ)) from contMDiff_const).mul
      ((contMDiff_pi_module_iff.mp slow) i)
  have pull (row : Reg → ℤ) (v : Eu n) :
      mvfderiv (IM n) (T'.read row) z v=mvfderiv (IM n) (T.read row) (inv z) (I v) := by
    rw [mvfderiv_eq_fderiv]
    exact (chartPhase_apply (T.read row) (registered row) e he z hz v).symm
  have residual : formalTrigMean (T'.residualGram localDebit A z p q)=
      formalTrigMean (T.residualGram «D» A (inv z) (I p) (I q)) := by
    rw [T'.residualMean_of_separated localDebit A z p q sep'.residual sep'.residualOpp,
      T.residualMean_of_separated «D» A (inv z) (I p) (I q) sep.residual sep.residualOpp]
    apply congrArg (fun a : ℝ => A^2 * a)
    apply Finset.sum_congr rfl
    intro j _
    change _ * (mvfderiv (IM n) (T'.read (T.residualRow j)) z p *
      mvfderiv (IM n) (T'.read (T.residualRow j)) z q) = _
    simp only [pull] <;> rfl
  have master (i : Ax) (hi : i∈«D».axes) : formalTrigMean (T'.masterGram localDebit A i z p q)=
      formalTrigMean (T.masterGram «D» A i (inv z) (I p) (I q)) := by
    rw [T'.masterMean_of_axis_separation localDebit A i z p q (sep'.master i hi) (sep'.masterOpp i hi),
      T.masterMean_of_axis_separation «D» A i (inv z) (I p) (I q) (sep.master i hi) (sep.masterOpp i hi)]
    apply congrArg (fun a : ℝ => A^2 * a)
    apply Finset.sum_congr rfl
    intro pair _
    rw [T'.masterPhase_eq_integerRead localDebit,T.masterPhase_eq_integerRead «D»,pull,pull] <;> rfl
  have subtractBackground (b r m : ℝ) : (b+r+m)-b=r+m := by ring
  calc
    _ = formalTrigMean (T'.residualGram localDebit A z p q)+
        ∑ i∈localDebit.axes, formalTrigMean (T'.masterGram localDebit A i z p q) := subtractBackground _ _ _
    _ = _ := congrArg₂ (·+·) residual (Finset.sum_congr rfl master)

theorem prefixPurchase (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ) (s : EntryScale) (μp : ℝ)
    (φ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.phase j)) (ψ : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (z : Eu n) (hz : z∈e.target) (p q : Eu n) :
    fundedPrefixDebits recipe bank raw r σ μp e z p q =
      ∑ j∈Finset.range (m+1), historyDebit (n:=n) recipe bank raw r σ s μp j (e.symm z)
        (inverseChartTangent e z p) (inverseChartTangent e z q) := by
  rw [Finset.sum_range_succ,← Fin.sum_univ_eq_sum_range
    (fun j => historyDebit (n:=n) recipe bank raw r σ s μp j (e.symm z)
      (inverseChartTangent e z p) (inverseChartTangent e z q)) m]
  simp only [fundedPrefixDebits,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    exact (historyDebit_ordinary_chart recipe bank raw r σ s μp i e he z hz (φ i) p q).symm
  · have h := historyDebit_pulse_chart recipe bank raw r σ s μp e he z hz ψ p q
    simp only [realize, if_pos (Nat.le_refl m)] at h
    exact h.symm

theorem twoSlotPayment (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M) (sep : T.RowSeparation «D»)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k) (raw : M → Eu (criticalDim n))
    (r : Fin m → EntryScale) (σ : Fin m → ℝ) (s : EntryScale) (μp A : ℝ)
    (φ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.phase j)) (ψ : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (book : ∀ x v w, «D».family A x v w -
      (∑ j∈Finset.range (m+1),historyDebit (n:=n) recipe bank raw r σ s μp j x v w)=
      formalTrigMean (T.residualGram «D» A x v w)+∑ i∈«D».axes,formalTrigMean (T.masterGram «D» A i x v w))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (z : Eu n) (hz : z∈e.target) (p q : Eu n) :
    «D».family A (e.symm z) (inverseChartTangent e z p) (inverseChartTangent e z q)=
      fundedPrefixDebits recipe bank raw r σ μp e z p q +
      terminalDebit (terminalFourierChartData T (e.symm : Eu n → M)) (terminalDebitChartData «D» (e.symm : Eu n → M)) A z p q := by
  rw [prefixPurchase recipe bank raw r σ s μp φ ψ e he z hz,
    terminalPullback T «D» sep slow e he A z hz]
  exact (sub_eq_iff_eq_add.mp (book _ _ _)).trans (add_comm _ _)

end TwoSlotInvoice

section InstalledGram

variable {n m k : ℕ} {M Reg Res Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]


private theorem chartGram_original (G : M → Eu (criticalDim n)) (sg : ContMDiff (IM n) (IM (criticalDim n)) ∞ G)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (z : Eu n) (hz : z∈e.target) (p q : Eu n) :
    nativeChartGramForm (fderiv ℝ (G ∘ (e.symm : Eu n → M)) z) p q =
      inducedMetric (I:=IM n) G (e.symm z) (inverseChartTangent e z p) (inverseChartTangent e z q) := by
  change inner ℝ (fderiv ℝ (G ∘ (e.symm : Eu n → M)) z p) (fderiv ℝ (G ∘ (e.symm : Eu n → M)) z q)=_
  rw [fderiv_chart_repr_apply G e he hz ((sg _).mdifferentiableAt (by simp)) p,
    fderiv_chart_repr_apply G e he hz ((sg _).mdifferentiableAt (by simp)) q]
  rfl

/-- Equality of the three native tensor fields on the *open* terminal
window. The change in centering of the final position is a constant.
The sign of both purchased Gram errors is negative. -/
theorem windowBalance (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M) (sep : T.RowSeparation «D»)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ) (pulse : EntryScale) (μp A : ℝ)
    (φ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.phase j)) (ψ : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (book : ∀ x v w, «D».family A x v w -
      (∑ j∈Finset.range (m+1),historyDebit (n:=n) recipe bank raw r σ pulse μp j x v w)=
      formalTrigMean (T.residualGram «D» A x v w)+∑ i∈«D».axes,formalTrigMean (T.masterGram «D» A i x v w))
    (g g' : Reference.Draft.Metric n M) (u : M → Eu (2*n-1))
    (hraw : ContMDiff (IM n) (IM (criticalDim n)) ∞ raw)
    (background : ∀ x p q, originalResidual g raw x p q=g'.inner x p q-inducedMetric (I:=IM n) u x p q)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (w : Window Reg (physicalTerminalLabels «D») Donor Copy n (criticalDim n) (criticalDim n))
    (last : M → Eu (criticalDim n)) (offset : Eu (criticalDim n))
    (hnew : ContMDiff (IM n) (IM (criticalDim n)) ∞ last)
    (opened : IsOpen w.domain) (target : MapsTo w.point w.domain e.target) (positive : 0<w.μ)
    (paid : ∀ y∈w.domain, ∀ p q, w.μ^2*w.main.mean (w.point y) p q=
      terminalDebit (terminalFourierChartData T (e.symm : Eu n → M))
        (terminalDebitChartData «D» (e.symm : Eu n → M)) A (w.point y) p q) :
    let pre := historyMap (n:=n) recipe bank raw r σ pulse μp (m+1)
    let H := «D».family (n:=n) A
    ContMDiff (IM n) (IM (criticalDim n)) ∞ pre →
    EqOn (nativePosition (pre ∘ (e.symm : Eu n → M)) w.center w.scale) w.old w.domain →
    EqOn (nativePosition (last ∘ (e.symm : Eu n → M)) w.center w.scale)
      (fun y => (w.old+w.Z) y-offset) w.domain →
    EqOn (fun y => chartHistoryTensor g w.μ last e (w.point y))
      (fun y => (w.μ^2)⁻¹ • initialSlowDefectCoordinates g' H u e (w.point y) -
        (w.μ^2)⁻¹ • fundedPrefixGramError recipe bank raw r σ pulse μp e (w.point y) - w.residual y) w.domain := by
  intro pre H reg old next y hy
  let z := w.point y
  let x := e.symm z
  let I := inverseChartTangent e z
  have zmem := target hy
  have oldD : fderiv ℝ (nativePosition (pre ∘ (e.symm : Eu n → M)) w.center w.scale) y =
      fderiv ℝ w.old y := (old.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq
  have newD : fderiv ℝ (nativePosition (last ∘ (e.symm : Eu n → M)) w.center w.scale) y =
      fderiv ℝ (fun z => (w.old+w.Z) z-offset) y := (next.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq
  rw [fderiv_sub_const] at newD
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousLinearMap.ext
  intro q
  have preW : inner ℝ (fderiv ℝ (nativePosition (pre ∘ (e.symm : Eu n → M)) w.center w.scale) y p)
      (fderiv ℝ (nativePosition (pre ∘ (e.symm : Eu n → M)) w.center w.scale) y q)=
      inducedMetric (I:=IM n) pre x (I p) (I q) := native_inducedMetric_apply pre reg e he w.center w.scale y zmem p q
  have lastW : inner ℝ (fderiv ℝ (nativePosition (last ∘ (e.symm : Eu n → M)) w.center w.scale) y p)
      (fderiv ℝ (nativePosition (last ∘ (e.symm : Eu n → M)) w.center w.scale) y q)=
      inducedMetric (I:=IM n) last x (I p) (I q) := native_inducedMetric_apply last hnew e he w.center w.scale y zmem p q
  rw [oldD] at preW
  rw [newD] at lastW
  have oldGram := chartGram_original raw hraw e he z zmem p q
  have preGram := chartGram_original pre reg e he z zmem p q
  have buy := twoSlotPayment T «D» sep slow recipe bank raw r σ pulse μp A φ ψ book e he z zmem p q
  have payment := paid y hy p q
  have graph := background x (I p) (I q)
  change g.inner x (I p) (I q)-inducedMetric (I:=IM n) raw x (I p) (I q)=_ at graph
  change H x (I p) (I q)=_+_ at buy
  change w.μ^2*w.main.mean z p q = terminalDebit (terminalFourierChartData T (e.symm : Eu n → M))
    (terminalDebitChartData «D» (e.symm : Eu n → M)) A z p q at payment
  rw [← payment] at buy
  change (w.μ^2)⁻¹*(g.inner x (I p) (I q)-inducedMetric (I:=IM n) last x (I p) (I q)) =
    (w.μ^2)⁻¹*(g'.inner x (I p) (I q)-H x (I p) (I q)-inducedMetric (I:=IM n) u x (I p) (I q)) -
    (w.μ^2)⁻¹*(nativeChartGramForm (fderiv ℝ (pre ∘ (e.symm : Eu n → M)) z) p q -
      nativeChartGramForm (fderiv ℝ (raw ∘ (e.symm : Eu n → M)) z) p q - fundedPrefixDebits recipe bank raw r σ μp e z p q) -
    ((w.μ^2)⁻¹*(inner ℝ (fderiv ℝ (w.old+w.Z) y p) (fderiv ℝ (w.old+w.Z) y q)-
      inner ℝ (fderiv ℝ w.old y p) (fderiv ℝ w.old y q))-w.main.mean z p q)
  rw [oldGram,preGram,lastW,preW,buy]
  have algebra (a b c d f h j k μ : ℝ) (ne : μ ≠ 0) (hg : a-b=c-d) :
      (μ^2)⁻¹*(a-f) = (μ^2)⁻¹*(c-(h+μ^2*j)-d) - (μ^2)⁻¹*(k-b-h) -
        ((μ^2)⁻¹*(f-k)-j) := by
    field_simp [ne]
    linarith only [hg]
  exact algebra _ _ _ _ _ _ _ _ _ positive.ne' graph
end InstalledGram

section Centered
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]

/-- Transfer a physical weighted jet to any smaller sampling radius,
including order zero. The center and the sampled point are arbitrary. -/
private theorem entry_affine_price {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : Eu n → Z) (c : Eu n) (s r : EntryScale) (down : (s:ℝ)≤r) (z : Eu n) (j : ℕ) (B : ℝ)
    (bill : (r:ℝ)^j*‖iteratedFDeriv ℝ j v (c+(s:ℝ) • z)‖≤B) :
    ‖iteratedFDeriv ℝ j (fun y => v (c+(s:ℝ) • y)) z‖≤B := by
  have pull := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling v c (inv_ne_zero s.property.ne') j z
  simp only [inv_inv] at pull
  rw [pull,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s.property.le j)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le down j) (norm_nonneg _)).trans bill

private theorem entry_scaled_price {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : Eu n → Z) (y : Eu n) (j : ℕ) (μ prior : ℝ) (hp : 0 < μ)
    (reg : ContDiffAt ℝ j v y) (cost : ‖iteratedFDeriv ℝ j v y‖ ≤ prior * μ^2) :
    ‖iteratedFDeriv ℝ j ((μ^2)⁻¹ • v) y‖ ≤ prior := by
  rw [iteratedFDeriv_const_smul_apply reg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left cost (inv_nonneg.mpr (sq_nonneg _))).trans_eq (by field_simp [hp.ne'])

/-- Here the purchased window is already centered at the observation
origin. Its domain is open, so the balance can be differentiated there
without extending a pointwise equality off the observation set. -/
theorem priceAtCenter (g : Reference.Draft.Metric n M) (last : M → Eu (criticalDim n))
    (reg : ContMDiff (IM n) (IM (criticalDim n)) ∞ last)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e ∈ IsManifold.maximalAtlas (IM n) ∞ M)
    (μ : ℝ) (μpos : 0<μ) (c y : Eu n) (s rp : EntryScale) (width : (s:ℝ)≤rp)
    (U O K : Set (Eu n)) (opened : IsOpen U) (wOpen : IsOpen O)
    (seen : y∈K) (inside : K ⊆ O) (zMem : c+(s:ℝ) • y ∈ U)
    (zt : c+(s:ℝ) • y ∈ e.target)
    (slow early residual : Eu n → ChartForm (Eu n)) (J j : ℕ) (hj : j≤J)
    (prior tail goal : ℝ)
    (slowJet : ‖iteratedFDeriv ℝ j (fun z => slow (c+(s:ℝ) • z)) y‖≤goal)
    (earlyPrice : JetBudget J rp U U early (prior*μ^2))
    (finalPrice : JetBudget J nativeScale O K residual tail)
    (balance : EqOn (fun z => chartHistoryTensor g μ last e (c+(s:ℝ) • z))
      (fun z => slow (c+(s:ℝ) • z)-(μ^2)⁻¹ • early (c+(s:ℝ) • z)-residual z) O) :
    ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((s:ℝ)*μ) last (nativeChart e c s)) y‖ ≤ goal+prior+tail := by
  let physical := fun z : Eu n => c+(s:ℝ) • z
  have aff : ContDiff ℝ ∞ physical := contDiff_const.add (contDiff_id.const_smul _)
  have oldAt := earlyPrice.1.contDiffAt (opened.mem_nhds zMem)
  let S := slow ∘ physical
  let P := fun z => (μ^2)⁻¹ • early (physical z)
  let H := chartHistoryTensor g μ last e ∘ physical
  have regP : ContDiffAt ℝ j P y := ((oldAt.comp y (aff.contDiffAt.of_le (by simp))).const_smul _).of_le (by exact_mod_cast hj)
  have regE : ContDiffAt ℝ j residual y :=
    (finalPrice.1.contDiffAt (wOpen.mem_nhds (inside seen))).of_le (by exact_mod_cast hj)
  have regH : ContDiffAt ℝ j H y := (((chartHistoryTensor_contDiffOn g μ last reg e he).contDiffAt
    (e.open_target.mem_nhds zt)).comp y aff.contDiffAt).of_le (by simp)
  have equal : H =ᶠ[𝓝 y] S-P-residual := balance.eventuallyEq_of_mem (wOpen.mem_nhds (inside seen))
  have smoothS : ContDiffAt ℝ j S y := ((regH.add regE).add regP).congr_of_eventuallyEq (by
    filter_upwards [equal] with z hz
    change S z=(H z+residual z)+P z
    change H z=S z-P z-residual z at hz
    rw [hz]
    abel)
  have earlyBound := entry_affine_price early c s rp width y j (prior*μ^2) (earlyPrice.2.2 j hj _ zMem)
  have pricedP : ‖iteratedFDeriv ℝ j P y‖≤prior :=
    entry_scaled_price (early ∘ physical) y j μ prior μpos
      ((oldAt.comp y (aff.contDiffAt.of_le (by simp))).of_le (by exact_mod_cast hj)) earlyBound
  have pricedE : ‖iteratedFDeriv ℝ j residual y‖≤tail := by
    simpa only [nativeScale,one_pow,one_mul] using finalPrice.2.2 j hj _ seen
  rw [physicalMultiplier_nativeHistory_jet g last μ e he c s (show y∈(nativeChart e c s).target from zt) j]
  change ‖iteratedFDeriv ℝ j H y‖≤_
  have smoothSP : ContDiffAt ℝ j (S - P) y := smoothS.sub regP
  rw [(equal.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_sub_apply smoothSP regE,
    iteratedFDeriv_sub_apply smoothS regP]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add slowJet pricedP)) pricedE)

end Centered
end RegisteredChart

private theorem registeredStrictZero {X : Type*} [SeminormedAddCommGroup X] {r : ℝ}
    (hr : 0 < r) (v : X) (hz : v = 0) : ‖v‖ < r := by
  rw [hz, norm_zero]
  exact hr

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
open scoped Manifold
open NativeStress
private abbrev entryRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (entryRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (entryRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "ThEnergy" t:arg => TreadEnergy B energySpray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable {energySpray}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev entryWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => entryWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "tableEnergy" => ThEnergy time
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength
local notation "invoiceEnergy" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  tableEnergy lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "FoutEnergy" => terminalInstalledMap tableEnergy H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoiceEnergy pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev entryChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => entryChartPull atlas i
local notation "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))
local notation "workAtEnergy" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData tableEnergy (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev registeredFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "grade" => registeredFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (entrySpec).1 (entrySpec).2.1
local notation "Prefix" a:arg => fundedPrefixGramError innerData paid physical width α pulseWidth αp (atlas.chart a)
local notation "receipt" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := entryRawDecode (n:=n) q)
    (atlas := atlas) i grade U (fun _ => charge) hist c₀ c₁ held
local notation "receiptEnergy" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAtOfEnergy («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (energySpray := energySpray) (q := entryRawDecode (n:=n) q)
    (atlas := atlas) i grade U (fun _ => charge) hist c₀ c₁ held

include hα rawSmooth core copies in
/-- The bound on all copy charges and the lower threshold on the held
strength precede the history prices. The tolerance for the sum of
the three remaining errors follows those prices. -/
theorem original_funded_entry_allowance
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | χ j x=1})
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target) :
    ∃ charge>0,∃ minimum≥(1:ℝ),∀ held≥minimum,∀ hist : «ι» → HistoryPrices,
      ∃ budget>0,∃ c₀ c₁ : ℝ,
        (∀ a,receipt a (U a) charge (hist a) c₀ c₁ held) ∧
        ∀ error≤budget,c₀/held^2+c₁*error≤entry/4 := by
  obtain ⟨charge,hcharge,_,c₀,_,first⟩ := elected_funded_atlas_receipt
    (atlas := atlas) (seed := seed) (B := B) (spray := spray) (q := entryRawDecode (n:=n) q)
    (σ := χ) (weight := weight) (weak := weak) (fields := fields) (core := core) (copies := copies)
    rawSmooth hsf hds hd marked hn hz grade U opened seen target
  obtain ⟨minimum,one,limit⟩ := terminal_receipt_error_allowance c₀ entry (entrySpec).1
  refine ⟨charge,hcharge,minimum,one,?_⟩
  intro held big hist
  obtain ⟨c₁,pos,paidAt⟩ := first held (one.trans big) hist
  obtain ⟨budget,small,works⟩ := limit held big c₁ pos
  exact ⟨budget,small,c₀,c₁,paidAt,works⟩

include hα rawSmooth core copies in
/-- The bound on all copy charges and the lower threshold on the held
strength precede the history prices. The tolerance for the sum of
the three remaining errors follows those prices. -/
theorem original_funded_entry_allowanceOfEnergy
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (marked : ∀ j,tsupport (d j)⊆interior {x | χ j x=1})
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target) :
    ∃ charge>0,∃ minimum≥(1:ℝ),∀ held≥minimum,∀ hist : «ι» → HistoryPrices,
      ∃ budget>0,∃ c₀ c₁ : ℝ,
        (∀ a,receiptEnergy a (U a) charge (hist a) c₀ c₁ held) ∧
        ∀ error≤budget,c₀/held^2+c₁*error≤entry/4 := by
  obtain ⟨charge,hcharge,_,c₀,_,first⟩ := elected_funded_atlas_receiptOfEnergy
    (atlas := atlas) (seed := seed) (B := B) (energySpray := energySpray) (q := entryRawDecode (n:=n) q)
    (σ := χ) (weight := weight) (weak := weak) (fields := fields) (core := core) (copies := copies)
    rawSmooth hsf hds hd marked hn hz grade U opened seen target
  obtain ⟨minimum,one,limit⟩ := terminal_receipt_error_allowance c₀ entry (entrySpec).1
  refine ⟨charge,hcharge,minimum,one,?_⟩
  intro held big hist
  obtain ⟨c₁,pos,paidAt⟩ := first held (one.trans big) hist
  obtain ⟨budget,small,works⟩ := limit held big c₁ pos
  exact ⟨budget,small,c₀,c₁,paidAt,works⟩

/-- Align a registered base window at the actual material center; its
observations are the full original cutoff support in those coordinates. -/
def alignNativeWindow {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (c : CriticalEmbedding.E n')
    (s : Installation.FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    center := c,scale := s,μ := μ,C := held,
    domain := (fun y => c+(s:ℝ) • y) ⁻¹' U,observations := (fun y => c+(s:ℝ) • y) ⁻¹' K}

private theorem registeredMeanBook
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (x : M) (v w : TangentSpace IM x) :
    (H₁).family (n:=n) A x v w -
      (∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData paid physical width α pulseWidth αp j x v w) =
      formalTrigMean ((table).residualGram H₁ A x v w) +
        ∑ i∈(H₁).axes,formalTrigMean ((table).masterGram H₁ A i x v w) := by
  have paidAt := original_elected_terminal_means (hh:=hh) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) width pulseWidth doors hn hz x v w
  have transfer :
      (∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData paid physical width α pulseWidth αp j x v w) =
      ∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData columns initial width α pulseWidth αp j x v w := by
    apply Finset.sum_congr rfl
    intro j _
    rw [critical_history_debit «D» h₇ innerData columns u height s width α pulseWidth αp j]
  rw [transfer]
  exact paidAt

private theorem registeredMeanBookOfEnergy
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (x : M) (v w : TangentSpace IM x) :
    (H₁).family (n:=n) A x v w -
      (∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData paid physical width α pulseWidth αp j x v w) =
      formalTrigMean ((tableEnergy).residualGram H₁ A x v w) +
        ∑ i∈(H₁).axes,formalTrigMean ((tableEnergy).masterGram H₁ A i x v w) := by
  have paidAt := original_elected_terminal_meansOfEnergy (hh:=hh) (place:=place) (seed:=seed)
    (energySpray:=energySpray) (q:=q) width pulseWidth doors hn hz x v w
  have transfer :
      (∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData paid physical width α pulseWidth αp j x v w) =
      ∑ j∈Finset.range (bCount+1),historyDebit (n:=n) innerData columns initial width α pulseWidth αp j x v w := by
    apply Finset.sum_congr rfl
    intro j _
    rw [critical_history_debit «D» h₇ innerData columns u height s width α pulseWidth αp j]
  rw [transfer]
  exact paidAt

variable (centers : «ι» → CriticalEmbedding.E n) (U : «ι» → Set (CriticalEmbedding.E n))
local notation "aligned" src:arg i:arg => alignNativeWindow (src i) (centers i) terminalWidth αt strength (U i)
  (tsupport (atlas.cutoff i))
local notation "work" src:arg rates:arg radii:arg i:arg => workAt i (aligned src i) (rates i) (radii i)
local notation "workEnergy" src:arg rates:arg radii:arg i:arg => workAtEnergy i (aligned src i) (rates i) (radii i)

/-- In the native correction entrance the former smoothness,
identification of local maps, scaled mean, center offset, residual
jet bound and observation coverage now follow from the registered
window on this very inventory graph. -/
theorem registered_original_correction_entry
    (base : «ι» → Local) (fund : ∀ i,(chartBill i).Entry → ℝ)
    (rad : ∀ i,(chartBill i).Entry → Installation.FiniteInstallationFamily.Scale)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap)
    (slopePos : 0<αt) (unit : αt≤1) (down : (terminalWidth:ℝ)≤pulseWidth) (small : (terminalWidth:ℝ)≤1)
    (slowRadius : ℝ) (within : (terminalWidth:ℝ)≤slowRadius)
    (tables : RawHorizontalNativeTables atlas g₀ ((H₁).family A) u αt entry grade slowRadius)
    (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a) (target : ∀ a,U a⊆(atlas.chart a).target)
    (cost : ℝ) (low : cost≤entry/4) (early : ∀ a,JetBudget grade pulseWidth (U a) (U a) (Prefix a) (cost*αt^2))
    (hist : «ι» → HistoryPrices) (charge budget c₀ c₁ : ℝ)
    (reserved : ∀ a,receipt a (U a) charge (hist a) c₀ c₁ strength)
    (allowance : ∀ e≤budget,c₀/strength^2+c₁*e≤entry/4)
    (validWindow : ∀ a,(work base fund rad a).Valid grade (tsupport (atlas.cutoff a)) (U a) (fun _ => charge))
    (covered : ∀ a,(hist a).Covers (work base fund rad a)) (lastError : ∀ a,(work base fund rad a).eOld+(work base fund rad a).t+(work base fund rad a).μ≤budget) :
    (∀ a y,y∈atlas.observationSet centers terminalWidth a → ∀ j≤grade,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout (atlas.nativeCharts centers terminalWidth a)) y‖≤entry) ∧
    BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt))
      PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
      (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
    CurrentPhysicalEllipticity g Fout ∧ (start₀).low atlas centers terminalWidth=0 ∧ ‖(start₀).low atlas centers terminalWidth‖<guard := by
  have finalReg : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout := (original_funded_terminal_map_smooth.{_, _, 0} (hh := hh) (place := place) (seed := seed) (q := q) (spray := spray)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (width := width) (pulseWidth := pulseWidth)
    (doors := doors) (terminalWidth := terminalWidth) (atlas := atlas)
    refSmooth refImm regular ranged hsf hds hd hs solved slopePos.le unit U opened seen target (fun _ _ => charge)
    (fun a => (base a).mainPrices) (fun a => (base a).tangentPrices) (fun a => (hist a).columnPositive)).2.2.2.1
  have prefixReg := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solved (bCount+1) le_rfl
  have sep : (table).RowSeparation H₁ :=
    (HistoryCoordinates.innerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
      (fun _ _ => 1) ratios rp rt strength orderₚ B spray (entryRawDecode (n:=n) q) time hn hz).1
  have timed : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have phases := contMDiff_pi_module_iff.mp solved.2.1
  have book := registeredMeanBook (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    width pulseWidth doors hn hz
  have samples (a : «ι») (y : Model) (hy : y∈atlas.observationSet centers terminalWidth a)
      (j : ℕ) (hj : j≤grade) :
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) Fout
        (atlas.nativeCharts centers terminalWidth a)) y‖≤entry := by
    have mem : centers a+(terminalWidth:ℝ) • y ∈ tsupport (atlas.cutoff a) := by
      change y∈tsupport (nativeOuterCutoff (atlas.cutoff a) (centers a) terminalWidth) at hy
      rwa [nativeOuterCutoff_tsupport] at hy
    let w := work base fund rad a
    have good : w.Valid grade (tsupport (atlas.cutoff a)) (U a) (fun _ => charge) := validWindow a
    have read := original_working_window_readings (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (place:=place)
      (width:=width) (pulseWidth:=pulseWidth) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (terminalWidth:=terminalWidth) (atlas:=atlas) (a:=a)
      (window:=aligned base a) (fund:=fund a) (paint:=rad a) refSmooth refImm regular ranged hs solved
      grade (U a) (opened a) (target a) (fun _ => charge) (hist a) c₀ c₁ (reserved a) rfl rfl rfl good (covered a)
    obtain ⟨_,_,old,_,offset,jets,mean⟩ := read
    let shift := (w.scale:ℝ)⁻¹ • (Fout-pre) ((pull a) w.center)
    have balance := RegisteredChart.windowBalance table H₁ sep timed innerData paid physical
      width α pulseWidth αp A (fun i => phases i.castSucc) (phases (Fin.last bCount)) book
      g g₀ u place.graph_smooth place.tensor (atlas.chart a) (atlas.smoothChart a) w Fout shift
      finalReg good.openDomain (fun _ hz => target a (good.material hz)) slopePos mean
      prefixReg.1 (fun z _ => congrFun old.symm z) offset
    let S := fun z => (αt^2)⁻¹ • initialSlowDefectCoordinates g₀ ((H₁).family A) u (atlas.chart a) z
    let tail := c₀/strength^2+c₁*(w.eOld+w.t+w.μ)
    have paidTail : tail≤entry/4 := allowance _ (lastError a)
    have priceAt := RegisteredChart.priceAtCenter g Fout finalReg (atlas.chart a) (atlas.smoothChart a)
      αt slopePos (centers a) y terminalWidth pulseWidth down (U a) w.domain w.observations
      (opened a) good.openDomain mem good.observed (seen a mem) (target a (seen a mem)) S
      (Prefix a) w.residual grade j hj cost tail (entry/2)
      (tables.tensor a (centers a) terminalWidth within y mem j hj) (early a) jets balance
    exact priceAt.trans (by linarith only [low,paidTail])
  let h := entry
  have seedBound := entrySpec
  let start := start₀
  have std : PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
      ((terminalWidth:ℝ)*αt) 0 start := by
    apply physicalIterationStandard_first atlas centers terminalWidth small blocks.block g Fout
      ((terminalWidth:ℝ)*αt) finalReg h seedBound.1 seedBound.2.1
    intro a y hy j hj
    exact samples a y (atlas.native_window_subset_cutoff centers terminalWidth small a (subset_closure hy)) j hj
  have zero : start.low atlas centers terminalWidth=0 :=
    PhysicalIterationState.first_low atlas centers terminalWidth h seedBound.1 seedBound.2.1
  have metricBound : start.amplitude≤metricCap := seedBound.2.2.trans
    ((finiteExitCap_le_uniform atlas blocks analytic guard hg 0).trans ((min_le_left _ _).trans first))
  have elliptic := geom centers terminalWidth small blocks.block Fout αt slopePos unit 0 start std metricBound
  have sameMap : installedPosition Fout start.position ((terminalWidth:ℝ)*αt)=Fout := by
    funext x
    simp only [start,PhysicalIterationState.first,installedPosition,smul_zero,add_zero]
  rw [sameMap] at elliptic
  refine ⟨samples,⟨std,seedBound.1,seedBound.2.1,seedBound.2.2,?_⟩,elliptic,zero,?_⟩
  · rw [zero]; simp
  · exact registeredStrictZero hg (start.low atlas centers terminalWidth) zero

theorem registered_original_correction_entryOfEnergy
    (base : «ι» → Local) (fund : ∀ i,(chartBill i).Entry → ℝ)
    (rad : ∀ i,(chartBill i).Entry → Installation.FiniteInstallationFamily.Scale)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (metricCap : ℝ) (geom : WeightMetricAllowance g atlas metricCap) (first : analytic 0≤metricCap)
    (slopePos : 0<αt) (unit : αt≤1) (down : (terminalWidth:ℝ)≤pulseWidth) (small : (terminalWidth:ℝ)≤1)
    (slowRadius : ℝ) (within : (terminalWidth:ℝ)≤slowRadius)
    (tables : RawHorizontalNativeTables atlas g₀ ((H₁).family A) u αt entry grade slowRadius)
    (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a) (target : ∀ a,U a⊆(atlas.chart a).target)
    (cost : ℝ) (low : cost≤entry/4) (early : ∀ a,JetBudget grade pulseWidth (U a) (U a) (Prefix a) (cost*αt^2))
    (hist : «ι» → HistoryPrices) (charge budget c₀ c₁ : ℝ)
    (reserved : ∀ a,receiptEnergy a (U a) charge (hist a) c₀ c₁ strength)
    (allowance : ∀ e≤budget,c₀/strength^2+c₁*e≤entry/4)
    (validWindow : ∀ a,(workEnergy base fund rad a).Valid grade (tsupport (atlas.cutoff a)) (U a) (fun _ => charge))
    (covered : ∀ a,(hist a).Covers (workEnergy base fund rad a)) (lastError : ∀ a,(workEnergy base fund rad a).eOld+(workEnergy base fund rad a).t+(workEnergy base fund rad a).μ≤budget) :
    (∀ a y,y∈atlas.observationSet centers terminalWidth a → ∀ j≤grade,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) FoutEnergy (atlas.nativeCharts centers terminalWidth a)) y‖≤entry) ∧
    BlockEntrance (PhysicalIterationStandard atlas centers terminalWidth small blocks.block g FoutEnergy ((terminalWidth:ℝ)*αt))
      PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers terminalWidth) 0
      (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
    CurrentPhysicalEllipticity g FoutEnergy ∧ (start₀).low atlas centers terminalWidth=0 ∧ ‖(start₀).low atlas centers terminalWidth‖<guard := by
  have finalReg : ContMDiff IM 𝓘(ℝ,Target) ∞ FoutEnergy := (original_funded_terminal_map_smoothOfEnergy.{_, _, 0} (hh := hh) (place := place) (seed := seed) (q := q) (energySpray := energySpray)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (width := width) (pulseWidth := pulseWidth)
    (doors := doors) (terminalWidth := terminalWidth) (atlas := atlas)
    refSmooth refImm regular ranged hsf hds hd hs solved slopePos.le unit U opened seen target (fun _ _ => charge)
    (fun a => (base a).mainPrices) (fun a => (base a).tangentPrices) (fun a => (hist a).columnPositive)).2.2.2.1
  have prefixReg := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solved (bCount+1) le_rfl
  have sep : (tableEnergy).RowSeparation H₁ :=
    (HistoryCoordinates.innerDebit_meanOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
      (fun _ _ => 1) ratios rp rt strength orderₚ B energySpray (entryRawDecode (n:=n) q) time hn hz).1
  have timed : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (tableEnergy).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have phases := contMDiff_pi_module_iff.mp solved.2.1
  have book := registeredMeanBookOfEnergy (hh:=hh) (place:=place) (seed:=seed) (energySpray:=energySpray) (q:=q)
    width pulseWidth doors hn hz
  have samples (a : «ι») (y : Model) (hy : y∈atlas.observationSet centers terminalWidth a)
      (j : ℕ) (hj : j≤grade) :
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((terminalWidth:ℝ)*αt) FoutEnergy
        (atlas.nativeCharts centers terminalWidth a)) y‖≤entry := by
    have mem : centers a+(terminalWidth:ℝ) • y ∈ tsupport (atlas.cutoff a) := by
      change y∈tsupport (nativeOuterCutoff (atlas.cutoff a) (centers a) terminalWidth) at hy
      rwa [nativeOuterCutoff_tsupport] at hy
    let w := workEnergy base fund rad a
    have good : w.Valid grade (tsupport (atlas.cutoff a)) (U a) (fun _ => charge) := validWindow a
    have read := original_working_window_readingsOfEnergy (hh:=hh) (seed:=seed) (energySpray:=energySpray) (q:=q) (place:=place)
      (width:=width) (pulseWidth:=pulseWidth) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (terminalWidth:=terminalWidth) (atlas:=atlas) (a:=a)
      (window:=aligned base a) (fund:=fund a) (paint:=rad a) refSmooth refImm regular ranged hs solved
      grade (U a) (opened a) (target a) (fun _ => charge) (hist a) c₀ c₁ (reserved a) rfl rfl rfl good (covered a)
    obtain ⟨_,_,old,_,offset,jets,mean⟩ := read
    let shift := (w.scale:ℝ)⁻¹ • (FoutEnergy-pre) ((pull a) w.center)
    have balance := RegisteredChart.windowBalance tableEnergy H₁ sep timed innerData paid physical
      width α pulseWidth αp A (fun i => phases i.castSucc) (phases (Fin.last bCount)) book
      g g₀ u place.graph_smooth place.tensor (atlas.chart a) (atlas.smoothChart a) w FoutEnergy shift
      finalReg good.openDomain (fun _ hz => target a (good.material hz)) slopePos mean
      prefixReg.1 (fun z _ => congrFun old.symm z) offset
    let S := fun z => (αt^2)⁻¹ • initialSlowDefectCoordinates g₀ ((H₁).family A) u (atlas.chart a) z
    let tail := c₀/strength^2+c₁*(w.eOld+w.t+w.μ)
    have paidTail : tail≤entry/4 := allowance _ (lastError a)
    have priceAt := RegisteredChart.priceAtCenter g FoutEnergy finalReg (atlas.chart a) (atlas.smoothChart a)
      αt slopePos (centers a) y terminalWidth pulseWidth down (U a) w.domain w.observations
      (opened a) good.openDomain mem good.observed (seen a mem) (target a (seen a mem)) S
      (Prefix a) w.residual grade j hj cost tail (entry/2)
      (tables.tensor a (centers a) terminalWidth within y mem j hj) (early a) jets balance
    exact priceAt.trans (by linarith only [low,paidTail])
  let h := entry
  have seedBound := entrySpec
  let start := start₀
  have std : PhysicalIterationStandard atlas centers terminalWidth small blocks.block g FoutEnergy
      ((terminalWidth:ℝ)*αt) 0 start := by
    apply physicalIterationStandard_first atlas centers terminalWidth small blocks.block g FoutEnergy
      ((terminalWidth:ℝ)*αt) finalReg h seedBound.1 seedBound.2.1
    intro a y hy j hj
    exact samples a y (atlas.native_window_subset_cutoff centers terminalWidth small a (subset_closure hy)) j hj
  have zero : start.low atlas centers terminalWidth=0 :=
    PhysicalIterationState.first_low atlas centers terminalWidth h seedBound.1 seedBound.2.1
  have metricBound : start.amplitude≤metricCap := seedBound.2.2.trans
    ((finiteExitCap_le_uniform atlas blocks analytic guard hg 0).trans ((min_le_left _ _).trans first))
  have elliptic := geom centers terminalWidth small blocks.block FoutEnergy αt slopePos unit 0 start std metricBound
  have sameMap : installedPosition FoutEnergy start.position ((terminalWidth:ℝ)*αt)=FoutEnergy := by
    funext x
    simp only [start,PhysicalIterationState.first,installedPosition,smul_zero,add_zero]
  rw [sameMap] at elliptic
  refine ⟨samples,⟨std,seedBound.1,seedBound.2.1,seedBound.2.2,?_⟩,elliptic,zero,?_⟩
  · rw [zero]; simp
  · exact registeredStrictZero hg (start.low atlas centers terminalWidth) zero

#print axioms original_funded_entry_allowance
#print axioms registered_original_correction_entry
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
