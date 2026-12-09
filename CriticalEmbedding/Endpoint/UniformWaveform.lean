import CriticalEmbedding.Endpoint.FeedbackSourceEndpoint
import CriticalEmbedding.Endpoint.PulseWaveformSource
import CriticalEmbedding.Installation.TerminalShapeBudget

/-!
# The terminal strength before the installation ratios

The last operation has its own slope equal to the terminal slope.
Consequently its divided metric allowance is independent of all the
backward ratios. The earlier operations keep their individual squared
slope allowances. The terminal Gram and shape constants are obtained
for one fixed inventory of characters and phases. Ordinary weights,
pulse amplitude and energy, and the ratios of the three kinds of stages
are filled in after choosing the strength and the history class.
-/

noncomputable section
open Set Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation
open Installation.DonorGramJets Installation.NativeAccelerationJets
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket
open Installation.TerminalShapeBudget
open Installation.FiniteStageMetricBudget

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "MetricData" => Reference.Draft.Metric n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) uniformWaveformChartNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

@[reducible] private local instance (priority := 2500) uniformWaveformRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- The data filled in after the leading strength is held. The terminal
ratio is the *common* one for the final operation on every chart. -/
structure TerminalBackground (Ord «D» : Type*) where
  weight : Ord → «D» → ℝ
  pulseAmplitude : «D» → ℝ
  pulseEnergy : «D» → ℝ
  ordinaryRatio : Ord → ℝ
  pulseRatio : ℝ

variable {Ord Res Ax Mode Site Reg Donor Copy Labels : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Labels]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]

def TerminalBackground.install (p : TerminalBackground Ord X)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X) (rFinal : ℝ) :
    SlowDebit.FourPartData Ord Res Ax Mode Site X :=
  { base with
    ordinaryWeight := p.weight
    pulseAmplitude := p.pulseAmplitude
    pulseEnergy := p.pulseEnergy
    ordinaryRatio := p.ordinaryRatio
    pulseRatio := p.pulseRatio
    terminalRatio := rFinal }

/-- The measured phases and their finite Fourier inventory depend only
on the held geometry. The subsequent ordinary weights and strength
ratios leave these material inputs definitionally available. -/
def terminalMaterialWithBackground {T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»}
    {base : SlowDebit.FourPartData Ord Res Ax Mode Site X} (S : FourPartEntryMaterial (W := «W») T base)
    (p : TerminalBackground Ord X) (rFinal : ℝ) : FourPartEntryMaterial (W := «W») T (p.install base rFinal) where
  compact := S.compact
  openSet := S.openSet
  initial := S.initial
  separated := ⟨S.separated.master,S.separated.masterOpp,S.separated.residual,S.separated.residualOpp⟩
  isCompact := S.isCompact
  isOpen := S.isOpen
  included := S.included
  phases := by
    have rows : baseRow T (p.install base rFinal) = baseRow T base := by
      funext i
      cases i <;> rfl
    have phases : materialPhase T (p.install base rFinal) = materialPhase T base := by
      funext i x
      simp only [materialPhase,rows]
    intro i
    rw [phases]
    exact S.phases i
  eventPhases := by
    have rows : baseRow T (p.install base rFinal) = baseRow T base := by
      funext i
      cases i <;> rfl
    have phases : materialEventPhase T (p.install base rFinal) = materialEventPhase T base := by
      funext o x
      cases o <;> simp only [materialEventPhase,rows]
    intro o
    rw [phases]
    exact S.eventPhases o
  ceiling := S.ceiling

theorem terminal_self_ratio_share (m : ℕ) (η : ℝ) {r : ℝ} (hr : r ≠ 0) :
    installationRatioShare r r m η = η/((m : ℝ)+1) := by
  simp only [installationRatioShare,div_self hr,one_pow,one_mul]

/-- At a genuinely earlier operation the terminal-to-stage ratio can be
arbitrarily small. A positive leading price cannot be held below every
such tolerance with fixed finite strength. -/
theorem earlier_ratio_share_can_be_smaller (m : ℕ) {η rStage floor : ℝ}
    (hη : 0 < η) (hs : 0 < rStage) (hf : 0 < floor) :
    ∃ rFinal : ℝ, 0 < rFinal ∧ rFinal ≤ rStage ∧ installationRatioShare rFinal rStage m η < floor := by
  let B := η/((m : ℝ)+1)
  have hB : 0 < B := div_pos hη (by positivity)
  let t := min (1/2 : ℝ) (floor/(2*B))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hf (by positivity))
  have hth : t ≤ 1/2 := min_le_left _ _
  have ht₁ : t ≤ 1 := by linarith
  have budget : t*(2*B) ≤ floor := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (min_le_right _ _)
  refine ⟨t*rStage,mul_pos ht hs,mul_le_of_le_one_left hs.le ht₁,?_⟩
  change ((t*rStage)/rStage)^2*B < floor
  rw [mul_div_cancel_right₀ _ hs.ne']
  have square : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  linarith [mul_le_mul_of_nonneg_right square hB.le]

/-- The shape bound is a reading of the updated physical graph. An
independent cutoff price can be used in the limiting multiplier row
without requiring any inverse of that limiting multiplier. -/
def TerminalShapeReadingAt.{shapeU} {Lab : Type*} [Fintype Lab] {q J : ℕ}
    {K Ω : Set X} {initial : MainPacket.Event Lab (criticalDim n) → ℝ} {history : ShapePrices}
    {w : Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)}
    (frame : OldFrame n (criticalDim n) q) (h : ShapeInputs J K Ω initial history w frame)
    (C shapeTolerance gainPrice gainTolerance : ℝ) (modelLevel : Type shapeU := PUnit.{shapeU+1}) : Prop :=
  JetBudget J nativeScale w.domain w.observations (shapeResidual w frame) shapeTolerance ∧
  ReadsTrueShape.{shapeU} h.physicalOld w.old (w.μ⁻¹ • w.Z) w.center w.scale w.μ h.stageSlope (frame.reader C) w.domain ∧
  (∀ y ∈ w.domain, (terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y).comp
    (Installation.PolarGap.firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection =
      terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y) ∧
  ∀ i : Fin q, JetBudget J nativeScale w.domain w.observations (frame.cutoff i) gainPrice →
    JetBudget J nativeScale w.domain w.observations (fun y ↦ frame.gain C i y - frame.limitingGain i y) gainTolerance

/-- The shape response radii are chosen from the fixed history classes.
Their positive common lower bound also works for an empty chart list. -/
private theorem common_response_radius {L : Type*} [Fintype L] (r : L → ℝ) (hr : ∀ l, 0 < r l) :
    ∃ v : ℝ, 0 < v ∧ ∀ l, v ≤ r l := by
  classical
  let B := 1+∑ l, (r l)⁻¹
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun l _ ↦ (inv_pos.mpr (hr l)).le)
  refine ⟨1/B,one_div_pos.mpr hB,?_⟩
  intro l
  have hn : (r l)⁻¹ ≤ B := (Finset.single_le_sum
    (fun l _ ↦ (inv_pos.mpr (hr l)).le) (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one)
  apply (div_le_iff₀ hB).mpr
  simpa only [mul_inv_cancel₀ (hr l).ne'] using mul_le_mul_of_nonneg_left hn (hr l).le

/-- Quantitative receipts for any subsequent background, common terminal
ratio and amplitude. The returned divided residual and ordered debit
reading use the same terminal window as the optional physical shape
reading. The latter uses the independently measured old frame. -/
def UniformTerminalReceipt.{shapeU,debitU} (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (base l)) (J q m : ℕ)
    (C δ η shapeTolerance gainPrice gainTolerance : ℝ)
    (hist : Labels → HistoryPrices) (shapeHist : Labels → ShapePrices)
    (modelLevel : Type shapeU := PUnit.{shapeU+1})
    (debitLevel : Type debitU := PUnit.{debitU+1}) : Prop :=
  ∀ (p : Labels → TerminalBackground Ord X) (rFinal : ℝ) (a : ℝ), 0 < rFinal → 0 < a → a*rFinal ≤ δ →
    ∀ l, let data := (p l).install (base l) rFinal
    ∀ w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n),
      FourPartEntryWindow (terminalMaterialWithBackground (S l) (p l) rFinal) J C (hist l) w a →
      w.eOld ≤ δ → w.t ≤ δ →
      JetBudget J nativeScale w.domain w.observations w.residual (η/((m : ℝ)+1)) ∧
      Window.ReadsDebit.{_,_,_,_,debitU} w (terminalDebit (T l) data a) ∧
      ∀ (frame : OldFrame n (criticalDim n) q)
        (h : ShapeInputs J (S l).compact (S l).openSet (S l).initial (shapeHist l) w frame),
        TerminalShapeReadingAt frame h C shapeTolerance gainPrice gainTolerance (modelLevel:=modelLevel)

/-- The common leading strength is fixed ahead of both history classes,
the background and all three ratios. The positive cutoff includes the
physical shape response radius as well as both slow remainder prices. -/
theorem exists_uniform_terminal_receipt.{shapeU,debitU} (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (base l)) (J q m : ℕ)
    (η shapeTolerance gainPrice gainTolerance : ℝ)
    (hη : 0 < η) (hshape : 0 < shapeTolerance) (hgain : 0 < gainTolerance)
    (modelLevel : Type shapeU := PUnit.{shapeU+1})
    (debitLevel : Type debitU := PUnit.{debitU+1}) :
    ∃ C : ℝ, 1 ≤ C ∧ gainPrice/C ≤ gainTolerance ∧
      ∀ (hist : Labels → HistoryPrices) (shapeHist : Labels → ShapePrices), ∃ δ : ℝ,
        0 < δ ∧ δ ≤ 1 ∧ UniformTerminalReceipt (Donor:=Donor) (Copy:=Copy) T base S J q m
          C δ η shapeTolerance gainPrice gainTolerance hist shapeHist (modelLevel:=modelLevel) (debitLevel:=debitLevel) := by
  classical
  choose M hM metric using fun l ↦ exists_four_part_terminal_metric_budget_uniform_ratios
    (κ:=Donor) (G:=Copy) J (T l) (base l) (S l).separated (S l).initial (S l).compact (S l).openSet
    (S l).isCompact (S l).isOpen (S l).included (S l).phases (S l).eventPhases (S l).ceiling
  choose N hN shape using fun l ↦ TerminalShapeBudget.InstalledPacket.exists_four_part_terminal_shape_budget_uniform_ratios
    (κ:=Donor) (G:=Copy) (q:=q) J (T l) (base l) (S l).initial (S l).compact (S l).openSet
    (S l).isCompact (S l).isOpen (S l).included (S l).phases (S l).eventPhases (S l).ceiling
  let τ := min (η/((m : ℝ)+1)) shapeTolerance
  have hτ : 0 < τ := lt_min (div_pos hη (by positivity)) hshape
  let leading := fun l ↦ max (M l) (N l)
  obtain ⟨C₀,hC₀,held⟩ := exists_common_terminal_strength leading (fun _ ↦ τ)
    (fun l ↦ (hM l).le.trans (le_max_left _ _)) (fun _ ↦ hτ)
  let C := max C₀ (gainPrice/gainTolerance)
  have grow : C₀ ≤ C := le_max_left _ _
  have hC := hC₀.trans grow
  have positive := lt_of_lt_of_le zero_lt_one hC
  have gain : gainPrice/C ≤ gainTolerance := by
    apply (div_le_iff₀ positive).mpr
    have := (div_le_iff₀ hgain).mp (show gainPrice/gainTolerance ≤ C from le_max_right _ _)
    linarith only [this,mul_comm C gainTolerance]
  have lead (l : Labels) : leading l / C ^ 2 ≤ τ/2 := by
    apply le_trans _ (held l)
    exact div_le_div_of_nonneg_left ((hM l).le.trans (le_max_left _ _))
      (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hC₀)) (pow_le_pow_left₀ (by linarith) grow 2)
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  choose K hK readM using fun l ↦ metric l C hC (hist l)
  choose radius posRadius B hB readS using fun l ↦ shape l C hC (shapeHist l)
  obtain ⟨response,hr,hresp⟩ := common_response_radius radius posRadius
  obtain ⟨d,hd,hd₁,slow⟩ := exists_common_terminal_cutoff (fun l ↦ max (K l) (B l)) (fun _ ↦ τ)
    (fun l ↦ (hK l).trans_le (le_max_left _ _)) (fun _ ↦ hτ)
  let δ := min response d
  refine ⟨δ,lt_min hr hd,(min_le_right _ _).trans hd₁,?_⟩
  intro p rFinal a rpos apos small l data w geo old size
  have hμ : w.μ ≤ δ := by rw [geo.amplitude]; exact small
  have hsum := add_nonneg (add_nonneg geo.valid.oldError_nonneg geo.valid.t_nonneg) geo.valid.μ_pos.le
  have rest := slow l w.eOld w.t w.μ (old.trans (min_le_right _ _)) (size.trans (min_le_right _ _))
    (hμ.trans (min_le_right _ _))
  have pay (x y : ℝ) (leadBound : x ≤ leading l) (slowBound : y ≤ max (K l) (B l)) :
      x / C ^ 2+y*(w.eOld+w.t+w.μ) ≤ τ :=
    (add_le_add ((div_le_div_of_nonneg_right leadBound (sq_nonneg _)).trans (lead l))
      ((mul_le_mul_of_nonneg_right slowBound hsum).trans rest)).trans_eq (by ring)
  have out := readM l (p l).weight (p l).pulseAmplitude (p l).pulseEnergy (p l).ordinaryRatio
    (p l).pulseRatio rFinal w a geo.cosine geo.sine geo.frame geo.axis geo.size geo.receivingPhase
    geo.energy geo.actual geo.receivingSize geo.receivingFirsts geo.strength geo.amplitude
    geo.orthonormal geo.perpendicular geo.valid geo.covered
  refine ⟨out.1.le ((pay _ _ (le_max_left _ _) (le_max_left _ _)).trans (min_le_left _ _)),out.2.2.2.2,?_⟩
  intro frame inputs
  have next := readS l (p l).weight (p l).pulseAmplitude (p l).pulseEnergy (p l).ordinaryRatio
    (p l).pulseRatio rFinal w frame a geo.cosine geo.sine geo.frame geo.axis geo.size geo.receivingPhase
    geo.energy geo.actual geo.receivingSize geo.receivingFirsts geo.strength geo.amplitude
    (hμ.trans ((min_le_left _ _).trans (hresp l))) (fun y hy i ↦ (geo.orthonormal _ ⟨y,hy,rfl⟩).norm_eq_one i) inputs
  exact ⟨next.1.le ((pay _ _ (le_max_right _ _) (le_max_right _ _)).trans (min_le_right _ _)),
    next.2.2.2.2,next.2.2.1,fun i table ↦ (next.2.2.2.1 i gainPrice table).le gain⟩

variable {T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»}
  {base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site (CriticalEmbedding.E n)}
  {S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (base l)}

/-- Read the received derivatives of the actual last stage. The ratio
cancels because its applied slope equals the terminal slope. The chart
dilation at positive derivative order can only improve this row. -/
theorem UniformTerminalReceipt.last_stage.{shapeU} {J q m Jpos : ℕ} {C δ η shapeTol gainPrice gainTol : ℝ}
    {hist : Labels → HistoryPrices} {shapeHist : Labels → ShapePrices}
    {modelLevel : Type shapeU}
    (read : UniformTerminalReceipt (Donor:=Donor) (Copy:=Copy) T base S J q m C δ η
      shapeTol gainPrice gainTol hist shapeHist (modelLevel:=modelLevel) (debitLevel:=M))
    (p : Labels → TerminalBackground Ord X) {rFinal a : ℝ} (hr : 0 < rFinal) (ha : 0 < a)
    (small : a*rFinal ≤ δ) (hη : 0 ≤ η) {F : ℕ → M → V} {«D» : ℕ → Debit} {slope : ℕ → ℝ} {i : ℕ}
    {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
    (window : JointTerminalObservation (Donor:=Donor) (Copy:=Copy) T
      (fun l ↦ (p l).install (base l) rFinal) (fun l ↦ terminalMaterialWithBackground (S l) (p l) rFinal)
      hist J Jpos C δ a F «D» slope i e c s z) :
    ∀ k ≤ J, ‖iteratedFDeriv ℝ k (nativeInstallationStage F «D» slope i e c s) z‖ ≤
      initialStageTolerance (a*rFinal) slope m η i := by
  obtain ⟨l,w,⟨geo⟩,_,old,size,applied,smaller,observed⟩ := window
  obtain ⟨metric,debit,_⟩ := read p rFinal a hr ha small l w geo old size
  have same : slope i = a*rFinal := applied.strength.trans geo.amplitude
  intro k hk
  rw [initialStageTolerance_commonAmplitude slope m i ha.ne' same,terminal_self_ratio_share m η hr.ne']
  have received := applied.jet debit geo.valid.openDomain geo.valid.observed metric c s z observed k hk
  have ratio := (div_le_one w.scale.property).2 smaller
  exact received.trans (mul_le_of_le_one_left (div_nonneg hη (by positivity))
    (pow_le_one₀ (div_nonneg s.property.le w.scale.property.le) ratio))

/-- The preceding m operations may use a quarter of the entrance price.
After adjoining the true terminal operation there are m+1 stages. This
arithmetic charges every preceding operation to the very same slope. -/
theorem earlier_tolerance_with_last (μ : ℝ) (slope : ℕ → ℝ) (m i : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    initialStageTolerance μ slope m (h/4) i ≤ initialStageTolerance μ slope (m+1) (h/2) i := by
  unfold initialStageTolerance
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [Nat.cast_add,Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) hh]

/-- The receiving radius equals the final prefix product, including
the very last ratio. A preterminal stage uses its own prefix product. -/
def fullTerminalRatio {m : ℕ} (τ : ℝ) (t : Fin m → ℝ) (i : ℕ) : ℝ :=
  if hi : i < m then prefixRatio t ⟨i,hi⟩ else totalRatio τ t

theorem fullTerminalRatio_positive_unit {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (t : Fin m → ℝ) (positive : ∀ i, 0 < t i) (unit : ∀ i, t i ≤ 1) (i : ℕ) :
    0 < fullTerminalRatio τ t i ∧ fullTerminalRatio τ t i ≤ 1 := by
  unfold fullTerminalRatio
  split
  · exact ⟨Finset.prod_pos (fun k _ ↦ positive k),
      Finset.prod_le_one₀ (fun k _ ↦ (positive k).le) (fun k _ ↦ unit k)⟩
  · exact ⟨mul_pos hτ (Finset.prod_pos (fun k _ ↦ positive k)),
      (mul_le_of_le_one_right hτ.le
        (Finset.prod_le_one₀ (fun k _ ↦ (positive k).le) (fun k _ ↦ unit k))).trans hτ₁⟩

/-- The separated terminal strength and shape response are already held
when choosing the penultimate-to-terminal ratio. This cutoff bounds the
old error obtained by the H6 recurrence and the actual geometry ratio. -/
theorem exists_preterminal_cutoff {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (m : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ ∧ τ^2*η/((m : ℝ)+1) ≤ δ := by
  let τ := min 1 (δ/(1+η))
  have ht : 0 < τ := lt_min zero_lt_one (div_pos hδ (by linarith))
  have unit : τ ≤ 1 := min_le_left _ _
  have paid : τ*(1+η) ≤ δ := (le_div_iff₀ (by linarith : 0 < 1+η)).mp (min_le_right _ _)
  have small : τ ≤ δ := by nlinarith [mul_nonneg ht.le hη]
  have sq : τ^2 ≤ τ := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr unit)]
  have after : τ^2*η ≤ δ := by linarith [mul_le_mul_of_nonneg_right sq hη]
  refine ⟨τ,ht,unit,small,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) hδ.le]

/-- Choose the earlier ratios only after the terminal cutoff. The last
old error is produced by the H6 recurrence. Each actual earlier local
chart, at its own width, gives a paid physical row at the final width.
The argument takes no terminal error measurement as an input. -/
theorem exists_preterminal_metric_rows_after_cutoff (A : BufferedScalarAtlas «ι» n M)
    (J m : ℕ) (K η δ : ℝ) (hK : 0 ≤ K) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ ∧
    let d := η/(((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ d*(tailRatio τ t i)^2) ∧ 0 < totalRatio τ t ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ r₀ : Scale,
      ∃ (width : Fin m → Scale) (s : Scale), (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧
        (s : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧ (∀ i, (s : ℝ) ≤ width i) ∧
        ∀ (c : «ι» → X) (F : ℕ → M → V) («D» : ℕ → Debit) (slope e : ℕ → ℝ),
          (∀ i : Fin m, slope i.val = a*prefixRatio t i) → 0 ≤ e 0 → e 0 ≤ d*(totalRatio τ t)^2 →
          (∀ i : Fin m, e (i.val+1) ≤ K*(e i.val+t i+slope i.val)) →
          e m ≤ δ ∧
          ((∀ j, ∀ z ∈ A.observationSet c s j, ∀ i : Fin m, Nonempty
            (NativeStageMetricWindow J F «D» slope i.val (A.chart j) (c j) s (width i) z
              (K*(e i.val+t i+slope i.val)))) →
            InstalledStageMetricRows A J m c s F «D» slope (a*totalRatio τ t) η) := by
  classical
  obtain ⟨τ,hτ,unit,small,terminal⟩ := exists_preterminal_cutoff hδ hη.le m
  refine ⟨τ,hτ,unit,small,?_⟩
  intro d
  obtain ⟨t,ratios,positive,plan⟩ := exists_finite_stage_metric_budget_with_terminal_error
    (n:=n) (M:=M) J m K η τ hK hη hτ unit
  refine ⟨t,ratios,positive,?_⟩
  intro a ha ha₁ r₀
  obtain ⟨width,s,own,finalWidth,_,_,sizes,read⟩ := plan a ha ha₁ r₀
  refine ⟨width,s,own,finalWidth,fun i ↦ (sizes i).2,?_⟩
  intro c F «D» slope e strength nonnegative start next
  obtain ⟨last,metric⟩ := read F «D» slope e strength nonnegative start next
  refine ⟨last.trans terminal,?_⟩
  intro windows
  have atPoint (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) :
      (∀ i : Fin m, ∀ k ≤ J, ‖iteratedFDeriv ℝ k (nativeInstallationStage F «D» slope i.val (A.chart j) (c j) s) z‖
        ≤ initialStageTolerance (a*totalRatio τ t) slope m η i.val) ∧
      (∀ k ≤ J, ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i : Fin m, (slope i.val/(a*totalRatio τ t))^2 •
        nativeInstallationStage F «D» slope i.val (A.chart j) (c j) s y) z‖ ≤ η) := by
    let leaf := fun i : Fin m ↦ (windows j z hz i).some
    let point := fun i : Fin m ↦ terminalObservation (leaf i).origin (width i) (c j) s
    let O := ⋂ i : Fin m, (point i) ⁻¹' (leaf i).domain
    have send (i) : MapsTo (point i) O (leaf i).domain := fun _ h ↦ Set.mem_iInter.mp h i
    have observe (i) : MapsTo (point i) {z} (leaf i).observed := by
      intro y hy
      have eq : y = z := Set.mem_singleton_iff.mp hy
      subst y
      exact (leaf i).sample
    have openO : IsOpen O := by
      apply isOpen_iInter_of_finite
      intro i
      apply (leaf i).openDomain.preimage
      change Continuous (fun y : CriticalEmbedding.E n ↦
        ((width i : ℝ)⁻¹ • (c j-(leaf i).origin)) + ((s : ℝ)/(width i : ℝ)) • y)
      exact continuous_const.add (by fun_prop)
    have included : {z} ⊆ O := fun y hy ↦ Set.mem_iInter.mpr
      (fun i ↦ (leaf i).included (observe i hy))
    obtain ⟨each,all⟩ := metric (A.chart j) (fun i ↦ (leaf i).origin) (c j) (fun i ↦ (leaf i).domain)
      (fun i ↦ (leaf i).observed) O {z} openO included send observe (fun i ↦ (leaf i).metric)
    refine ⟨fun i k hk ↦ ?_,fun k hk ↦ ?_⟩
    · change ‖iteratedFDeriv ℝ k (fun y : CriticalEmbedding.E n ↦
          chartTensorField (A.chart j) (ActualMetricHistory.stageError F «D» slope i.val) (c j+(s:ℝ) • y)) z‖ ≤ _
      simpa only [nativeScale,one_pow,one_mul,initialStageTolerance] using
        (each i).2.2 k hk z (Set.mem_singleton z)
    · change ‖iteratedFDeriv ℝ k (fun y : CriticalEmbedding.E n ↦ ∑ i : Fin m,
          (slope i.val/(a*totalRatio τ t))^2 • chartTensorField (A.chart j)
            (ActualMetricHistory.stageError F «D» slope i.val) (c j+(s:ℝ) • y)) z‖ ≤ _
      simpa only [nativeScale,one_pow,one_mul] using all.2.2 k hk z (Set.mem_singleton z)
  exact ⟨fun i hi j z hz ↦ (atPoint j z hz).1 ⟨i,hi⟩,fun j z hz ↦ (atPoint j z hz).2⟩

/-- One actual final chart. Its old error comes from the measured H6
history, its physical radius is the installed terminal radius, and the
old frame is read at the immediately preceding physical radius. -/
structure AppliedLastWaveform (T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : FourPartEntryMaterial (W := «W») T data)
    (hist : HistoryPrices) (shapeHist : ShapePrices) (J q m : ℕ) (C a anchorFee oldError oldWidth : ℝ)
    (F : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ)
    (e : OpenPartialHomeomorph M X) (c z : X) (s : Scale) where
  window : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n)
  frame : OldFrame n (criticalDim n) q
  geometry : FourPartEntryWindow S J C hist window a
  position : TerminalPositionInputs window J S.compact S.openSet S.initial
  shape : ShapeInputs J S.compact S.openSet S.initial shapeHist window frame
  previousError : window.eOld ≤ oldError
  previousWidth : (shape.previousWidth : ℝ) = oldWidth
  finalWidth : window.scale = s
  applied : TerminalStageReading window (terminalDebit T data a) F «D» slope m e
  sample : terminalObservation window.center window.scale c s z ∈ window.observations
  anchor : TerminalWaveformAnchor window F slope m e anchorFee

/-- Assemble the final chart from the physical displacement on its native
domain. The observed sample supplies a point of that domain, where the
actual map difference gives a zero-price absolute position reading. -/
def AppliedLastWaveform.of_applied_displacement
    {T₀ : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site X} {S₀ : FourPartEntryMaterial (W := «W») T₀ data}
    {hist : HistoryPrices} {shapeHist : ShapePrices} {J q m : ℕ} {C a oldError oldWidth : ℝ}
    {F : ℕ → M → V} {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale} (fee : ℝ≥0)
    (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n))
    (frame : OldFrame n (criticalDim n) q) (geometry : FourPartEntryWindow S₀ J C hist w a)
    (position : TerminalPositionInputs w J S₀.compact S₀.openSet S₀.initial)
    (shape : ShapeInputs J S₀.compact S₀.openSet S₀.initial shapeHist w frame)
    (previousError : w.eOld ≤ oldError) (previousWidth : (shape.previousWidth : ℝ) = oldWidth)
    (finalWidth : w.scale = s) (applied : TerminalStageReading w (terminalDebit T₀ data a) F «D» slope m e)
    (sample : terminalObservation w.center w.scale c s z ∈ w.observations)
    (displacement : ∀ y ∈ w.domain, (F (m+1)-F m) (e.symm (w.point y)) = (w.scale : ℝ) • w.Z y) :
    AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T₀ data S₀ hist shapeHist J q m C a fee oldError oldWidth
      F «D» slope e c z s := by
  refine ⟨w,frame,geometry,position,shape,previousError,previousWidth,finalWidth,applied,sample,?_⟩
  let y := terminalObservation w.center w.scale c s z
  have inside : y ∈ w.domain := geometry.valid.observed sample
  have actual : F (m+1) (e.symm (w.point y)) = F m (e.symm (w.point y)) + (w.scale : ℝ) • w.Z y :=
    (sub_eq_iff_eq_add.mp (displacement y inside)).trans (add_comm _ _)
  obtain ⟨z₀,hz₀,paid⟩ := terminalWaveformAnchor_of_applied_position
    (w:=w) (F:=F) (slope:=slope) (i:=m) (e:=e) applied.strength y inside actual
  exact ⟨z₀,hz₀,paid.trans fee.property⟩

open Correction.Phase1 Installation.NativeCircleJets CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  CriticalEmbedding.NewBatch09 in
/-- The physical displacement and the old chart reading determine the new
position up to the measured displacement of the chart center. The same
displacement at the observed sample pays the absolute anchor. -/
def AppliedLastWaveform.of_physical_stage
    {T₀ : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site X} {S₀ : FourPartEntryMaterial (W := «W») T₀ data}
    {hist : HistoryPrices} {shapeHist : ShapePrices} {J q m : ℕ} {C a oldError oldWidth : ℝ}
    {F : ℕ → M → V} {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale} (fee : ℝ≥0)
    (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n))
    (frame : OldFrame n (criticalDim n) q) (geometry : FourPartEntryWindow S₀ J C hist w a)
    (position : TerminalPositionInputs w J S₀.compact S₀.openSet S₀.initial)
    (shape : ShapeInputs J S₀.compact S₀.openSet S₀.initial shapeHist w frame)
    (previousError : w.eOld ≤ oldError) (previousWidth : (shape.previousWidth : ℝ) = oldWidth)
    (finalWidth : w.scale = s) (strength : slope m = w.μ)
    (smoothOld : ContMDiff IM IV ∞ (F m)) (smoothNew : ContMDiff IM IV ∞ (F (m+1)))
    (maximal : e ∈ IsManifold.maximalAtlas IM ∞ M) (insideChart : MapsTo w.point w.domain e.target)
    (old : EqOn (nativePosition (F m ∘ (e.symm : X → M)) w.center w.scale) w.old w.domain)
    (purchased : ∀ y ∈ w.domain, ∀ v t : X, «D» m (e.symm (w.point y))
      (inverseChartTangent e (w.point y) v) (inverseChartTangent e (w.point y) t) =
        terminalDebit T₀ data a (w.point y) v t)
    (sample : terminalObservation w.center w.scale c s z ∈ w.observations)
    (displacement : ∀ y ∈ w.domain, (F (m+1)-F m) (e.symm (w.point y)) = (w.scale : ℝ) • w.Z y) :
    AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T₀ data S₀ hist shapeHist J q m C a fee oldError oldWidth
      F «D» slope e c z s := by
  let center := e.symm w.center
  have reading : TerminalStageReading w (terminalDebit T₀ data a) F «D» slope m e := by
    refine ⟨strength,smoothOld,smoothNew,maximal,insideChart,old,?_,purchased⟩
    refine ⟨(w.scale : ℝ)⁻¹ • (F (m+1) center - F m center),?_⟩
    intro y hy
    change nativePosition (F (m+1) ∘ (e.symm : X → M)) w.center w.scale y =
      w.old y + w.Z y - (w.scale : ℝ)⁻¹ • (F (m+1) center - F m center)
    rw [← old hy]
    let point := e.symm (w.point y)
    have moved : F (m+1) point = F m point + (w.scale : ℝ) • w.Z y :=
      (sub_eq_iff_eq_add.mp (displacement y hy)).trans (add_comm _ _)
    change (w.scale : ℝ)⁻¹ • (F (m+1) point - F (m+1) center) =
      (w.scale : ℝ)⁻¹ • (F m point - F m center) + w.Z y -
        (w.scale : ℝ)⁻¹ • (F (m+1) center - F m center)
    rw [moved]
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ w.scale.property.ne', one_smul] <;> abel
  exact AppliedLastWaveform.of_applied_displacement fee w frame geometry position shape previousError
    previousWidth finalWidth reading sample displacement

/-- The performed physical stage already contains the terminal position
inputs in its valid material geometry. Construct that record from the
same window before reading its actual new position and absolute anchor. -/
def AppliedLastWaveform.of_valid_physical_stage
    {T₀ : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site X} {S₀ : FourPartEntryMaterial (W := «W») T₀ data}
    {hist : HistoryPrices} {shapeHist : ShapePrices} {J q m : ℕ} {C a oldError oldWidth : ℝ}
    {F : ℕ → M → V} {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale} (fee : ℝ≥0)
    (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n))
    (frame : OldFrame n (criticalDim n) q) (geometry : FourPartEntryWindow S₀ J C hist w a)
    (shape : ShapeInputs J S₀.compact S₀.openSet S₀.initial shapeHist w frame)
    (previousError : w.eOld ≤ oldError) (previousWidth : (shape.previousWidth : ℝ) = oldWidth)
    (finalWidth : w.scale = s) (strength : slope m = w.μ)
    (smoothOld : ContMDiff IM IV ∞ (F m)) (smoothNew : ContMDiff IM IV ∞ (F (m+1)))
    (maximal : e ∈ IsManifold.maximalAtlas IM ∞ M) (insideChart : MapsTo w.point w.domain e.target)
    (old : EqOn (nativePosition (F m ∘ (e.symm : X → M)) w.center w.scale) w.old w.domain)
    (purchased : ∀ y ∈ w.domain, ∀ v t : X, «D» m (e.symm (w.point y))
      (inverseChartTangent e (w.point y) v) (inverseChartTangent e (w.point y) t) =
        terminalDebit T₀ data a (w.point y) v t)
    (sample : terminalObservation w.center w.scale c s z ∈ w.observations)
    (displacement : ∀ y ∈ w.domain, (F (m+1)-F m) (e.symm (w.point y)) = (w.scale : ℝ) • w.Z y) :
    AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T₀ data S₀ hist shapeHist J q m C a fee oldError oldWidth
      F «D» slope e c z s := by
  exact AppliedLastWaveform.of_physical_stage fee w frame geometry
    (TerminalPositionInputs.of_valid geometry.valid) shape previousError previousWidth finalWidth
    strength smoothOld smoothNew maximal insideChart old purchased sample displacement


/-- Reading the final-to-previous radius from the actual shape input
recovers the elected terminal ratio, before applying either estimator. -/
theorem AppliedLastWaveform.width_ratio {T₀ : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site X} {S₀ : FourPartEntryMaterial (W := «W») T₀ data}
    {hist : HistoryPrices} {shapeHist : ShapePrices} {J q m : ℕ} {C a fee old oldWidth : ℝ}
    {F : ℕ → M → V} {«D» : ℕ → Debit} {slope : ℕ → ℝ} {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
    (w : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T₀ data S₀ hist shapeHist J q m C a fee old oldWidth
      F «D» slope e c z s) (τ : ℝ) (size : (s : ℝ) = τ*oldWidth) : w.window.t = τ := by
  have nonzero : oldWidth ≠ 0 := w.previousWidth ▸ w.shape.previousWidth.property.ne'
  calc
    w.window.t = (w.window.scale : ℝ)/(w.shape.previousWidth : ℝ) := w.shape.ratio
    _ = (s : ℝ)/oldWidth := by rw [w.finalWidth,w.previousWidth]
    _ = τ := by rw [size,mul_div_cancel_right₀ _ nonzero]

/-- The same local full metric window supplies any earlier derivative order. -/
def NativeStageMetricWindow.lowerGrade {J j : ℕ} {F : ℕ → M → V} {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    {i : ℕ} {chart : OpenPartialHomeomorph M X} {c z : X} {s r : Scale} {price : ℝ}
    (w : NativeStageMetricWindow J F «D» slope i chart c s r z price) (below : j ≤ J) :
    NativeStageMetricWindow j F «D» slope i chart c s r z price :=
  ⟨w.origin,w.domain,w.observed,w.openDomain,w.included,w.sample,
    ⟨w.metric.1.of_le (by exact_mod_cast below),w.metric.2.1,fun k hk ↦ w.metric.2.2 k (hk.trans below)⟩⟩

section Output
variable [CompactSpace M] [T2Space M]
variable {aDim : ℕ} {Harm Channel Leaves Pulses : Type*} [Fintype Leaves] [Fintype Pulses]

/-- Outcome at the *same* late background and scale. The four-part window
also returns the true shape of the new graph in its old-frame reading.
The local terminal witnesses are quantified individually to preserve
which graph, readers, frame and physical coefficient appear in that row. -/
def UniformInstalledWaveform (A : BufferedScalarAtlas «ι» n M) (b : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (positive : ∀ i, 0 < analytic i)
    (g auxiliary : MetricData) (R : V →L[ℝ] E aDim) (cb db : ℝ)
    (J q m : ℕ) (C δ shapeTol gainPrice gainTol : ℝ) (hist : Labels → HistoryPrices)
    (shapeHist : Labels → ShapePrices) (p : Labels → TerminalBackground Ord X) (rFinal a err oldWidth : ℝ)
    (anchorFee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) : Prop :=
  TerminalInstallationEntrance A b analytic ρ hρ positive g (F (m+1)) (a*rFinal) c s hs ∧
  WaveformInstalledHeight auxiliary R F P (m+1) s slope (a*rFinal) cb db ∧
  NativeReferenceSecondThird A c s (1/2) (F (m+1)) ∧
  (∀ i < m+1, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ J,
    ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
      referenceJetStageQuarter (m+1) (slope i)) ∧
  ∀ (l : Labels) j z, ∀ w : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) (T l) ((p l).install (base l) rFinal)
    (terminalMaterialWithBackground (S l) (p l) rFinal) (hist l) (shapeHist l) J q m C a (anchorFee l) err oldWidth
    F «D» slope (A.chart j) (c j) z s, w.window.eOld ≤ δ ∧ w.window.t ≤ δ ∧
    TerminalShapeReadingAt w.frame w.shape C shapeTol gainPrice gainTol (modelLevel:=PUnit.{u+1})

/-- Source data already obtained on the performed path at the common amplitude. -/
structure PerformedWaveformSource (A : BufferedScalarAtlas «ι» n M) (F P : ℕ → M → V)
    (count J : ℕ) (s : Scale) (μ h : ℝ) : Prop where
  amplitude_pos : 0 < μ
  amplitude_le_one : μ ≤ 1
  initial_smooth : ContMDiff IM IV ∞ (F 0)
  increment_smooth : ∀ i < count, ContMDiff IM IV ∞ (P i)
  initial_jets : NativeSourcePositiveJets A (F 0) μ h (J+1) s

/-- Unweighted positive derivatives of the installed reference on its native
chart, with the terminal slope retained in their common price. -/
def TerminalReferenceSlopeJets (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Scale)
    (F : M → V) (μ : ℝ) (J : ℕ) (price : ℝ) : Prop :=
  ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 1 ≤ k → k ≤ J →
    ‖iteratedFDeriv ℝ (k+1) (nativeReferenceMap A c s F j) z‖ ≤ μ*price

/-- Select the strength, histories, cutoff, H6 prices and backward ratios,
then fill in the ordinary weights, pulse energy and all strength ratios.
Only after this selection are the common amplitude and initial geometric
radius used. The earlier metric inputs are material-priced local stage
errors and their H6 recurrence. The last input is the actually applied
terminal chart with the immediately preceding shape and width. -/
theorem exists_late_background_waveform_source_with_slope_jets (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (b : ℕ → TransferBlock) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (positive : ∀ i, 0 < analytic i)
    (R : V →L[ℝ] E aDim) (cb db : ℝ) (hcb : 0 < cb) (hdb : 0 < db)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W») (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (base l)) (J q m : ℕ) (hJ : 2 ≤ J)
    (grade : (b 0).grade ≤ (b 1).grade+1) (hfirst : (b 0).grade ≤ J) (hnext : (b 1).grade ≤ J)
    (shapeTol gainPrice gainTol : ℝ) (hshape : 0 < shapeTol) (hgain : 0 < gainTol) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let h := physicalInitialAmplitude A b analytic ρ hρ
    ∃ C : ℝ, 1 ≤ C ∧ gainPrice/C ≤ gainTol ∧
    ∀ (hist : Labels → HistoryPrices) (shapeHist : Labels → ShapePrices), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (pulse : Pulses → FinitePulseMaterial n) (other : ℝ), ∃ K : ℝ, 0 < K ∧ other ≤ K ∧
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ ∧
    let d := (h/4)/(((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ d*(tailRatio τ t i)^2) ∧
    let rFinal := totalRatio τ t
    0 < rFinal ∧ ∀ (p : Labels → TerminalBackground Ord X) (anchorFee : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    ∃ jetPrice : ℝ, 0 ≤ jetPrice ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ r₀ : Scale, (r₀ : ℝ) ≤ 1 →
    ∃ (width : Fin m → Scale) (s : Scale) (hs : (s : ℝ) ≤ 1),
      (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*rFinal ∧
      ∀ (hn : 7 ≤ n) (g' : MetricData) (b₀ : M → E (2*n+1)) (δgraph : ℝ)
        (f fRef u : M → E (2*n-1)) (debit : Debit) (Cs sprayAmplitude ηs : ℝ),
      PhysicalSpraySource hn g g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs →
      RealizedSprayNativeClass A g' debit fRef u (initialCriticalGraph hn δgraph u b₀) (a*rFinal) h (J+1) s →
      ∀ (c : «ι» → X) (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) (e : ℕ → ℝ≥0),
        F 0 = initialCriticalGraph hn δgraph u b₀ → (∀ i < m+1, slope i = a*fullTerminalRatio τ t i) →
        (∀ i < m+1, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ i < m+1, ContMDiff IM IV ∞ (P i)) →
        (∀ i < m+1, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
        (∀ x v w, (∑ i ∈ Finset.range (m+1), «D» i x v w) = debit x v w) →
        Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
        (e 0 : ℝ) ≤ d*rFinal^2 → (∀ i : Fin m, (e (i.val+1) : ℝ) ≤ K*((e i.val : ℝ)+t i+slope i.val)) →
        (∀ i : Fin m, ∀ j, ∀ z ∈ A.observationSet c s j,
          (∃ (l : Pulses) (oldWidth : Scale), (oldWidth : ℝ) = (r₀ : ℝ)*stagePrecedingRatio t i ∧
            Nonempty (FinitePulseChart (pulse l) J F «D» slope i.val (A.chart j) (c j) s (width i) oldWidth z
              (a/(r₀ : ℝ)) (e i.val))) ∨
          Nonempty (NativeStageMetricWindow (b 0).grade F «D» slope i.val (A.chart j) (c j) s (width i) z
            (other*((e i.val : ℝ)+t i+slope i.val))) ∧
          StrongPositionObservation strong J (F i.val) (F (i.val+1)) (slope i.val) (A.chart j) (c j) s z) →
        (∀ j, ∀ z ∈ A.observationSet c s j, ∃ l, Nonempty
          (AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) (T l) ((p l).install (base l) rFinal)
            (terminalMaterialWithBackground (S l) (p l) rFinal) (hist l) (shapeHist l)
            J q m C a (anchorFee l) (e m) ((r₀ : ℝ)*(∏ i, t i)) F «D» slope (A.chart j) (c j) z s)) →
        (UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
          A b analytic ρ hρ positive g auxiliary R cb db J q m C δ shapeTol gainPrice gainTol
          hist shapeHist p rFinal a (e m) ((r₀ : ℝ)*(∏ i, t i)) anchorFee c s hs F P «D» slope ∧
          PerformedWaveformSource A F P (m+1) J s (a*rFinal) h) ∧
        TerminalReferenceSlopeJets A c s (F (m+1)) (a*rFinal) J jetPrice := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
  let h := physicalInitialAmplitude A b analytic ρ hρ
  have bounds := physicalInitialAmplitude_spec A b analytic ρ hρ positive
  have hp : 0 < h := bounds.1
  obtain ⟨C,hC,gain,quote⟩ := exists_uniform_terminal_receipt (modelLevel:=PUnit.{u+1}) (debitLevel:=M) (Donor:=Donor) (Copy:=Copy)
    T base S J q (m+1) (h/2) shapeTol gainPrice gainTol (half_pos hp) hshape hgain
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  obtain ⟨δ,hδ,hδ₁,receipt⟩ := quote hist shapeHist
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro pulse other
  obtain ⟨pulsePrice,feePos,pulseRead⟩ := exists_finite_pulse_metric_price (M:=M) pulse J
  let K := max pulsePrice other
  have hK : 0 < K := feePos.trans_le (le_max_left _ _)
  refine ⟨K,hK,le_max_right _ _,?_⟩
  obtain ⟨τ,hτ,unit,small,t,ratios,hr,plan⟩ := exists_preterminal_metric_rows_after_cutoff
    A (b 0).grade m K (h/4) δ hK.le (by positivity) hδ
  refine ⟨τ,hτ,unit,small,?_⟩
  intro d
  refine ⟨t,ratios,?_⟩
  intro rFinal
  refine ⟨hr,?_⟩
  intro p anchorFee strong
  let actual := fun l ↦ (p l).install (base l) rFinal
  let material := fun l ↦ terminalMaterialWithBackground (S l) (p l) rFinal
  obtain ⟨allowance,hallow,assembleHeight⟩ := exists_waveform_height_allowance auxiliary A R cb db hcb hdb
  obtain ⟨positionPrice,hB,readPosition⟩ := exists_mixed_waveform_position_price
    (M:=M) (W:=«W») (Donor:=Donor) (Copy:=Copy) T actual material hist anchorFee strong pulse J
  let ratio := fullTerminalRatio τ t
  have ratios₁ (i : ℕ) := fullTerminalRatio_positive_unit hτ unit t (fun i ↦ (ratios i).1)
    (fun i ↦ (ratios i).2.1) i
  have rUnit : rFinal ≤ 1 := by
    simpa only [fullTerminalRatio,dif_neg (Nat.lt_irrefl m)] using (ratios₁ m).2
  have paidJets := installed_reference_jets_at_terminal_slope A (m+1) J ratio rFinal h positionPrice hr hp.le hB.le
  obtain ⟨a₀,apos,acap,readSamples⟩ := exists_waveform_source_cap_of_position_samples
    A J (m+1) hJ ratio (fun i _ ↦ (ratios₁ i).1) positionPrice (min (δ/rFinal) 1) allowance
    hB.le (lt_min (div_pos hδ hr) zero_lt_one) hallow
  refine ⟨_,paidJets.1,min 1 a₀,lt_min zero_lt_one apos,?_⟩
  intro a ha cap r₀ oldUnit
  have ha₁ : a ≤ 1 := cap.trans (min_le_left _ _)
  have hμ : 0 < a*rFinal := mul_pos ha hr
  have paidμ : a*rFinal ≤ δ := (le_div_iff₀ hr).mp ((cap.trans (min_le_right _ _)).trans (acap.trans (min_le_left _ _)))
  obtain ⟨width,s,own,finalSize,sizes,read⟩ := plan a ha ha₁ r₀
  have hs : (s : ℝ) ≤ 1 := by
    rw [finalSize]
    exact (mul_le_of_le_one_right r₀.property.le rUnit).trans oldUnit
  refine ⟨width,s,hs,own,finalSize,?_⟩
  intro hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e start strengths step smooth tensors split
    rawHeight e₀ recur preterminal last
  have oldStrength (i : Fin m) : slope i.val = a*prefixRatio t i := by
    simpa only [fullTerminalRatio,dif_pos i.isLt] using strengths i.val (by omega)
  obtain ⟨lastError,earlierRows⟩ := read c F «D» slope (fun i ↦ (e i : ℝ)) oldStrength (e 0).property e₀ recur
  have stageScale := backward_stage_physical_units t (fun i ↦ (ratios i).1) (fun i ↦ (ratios i).2.1)
    r₀ oldUnit a width own
  have hF (i : ℕ) (hi : i ≤ m+1) : ContMDiff IM IV ∞ (F i) := by
    induction i with
    | zero => rw [start]; exact spray.raw.graphSmooth
    | succ i ih =>
      have hi' : i < m+1 := by omega
      rw [step i hi']
      exact (ih (by omega)).add ((show ContDiff ℝ ∞ (fun x : V ↦ ((s : ℝ)*slope i) • x) from
        contDiff_id.const_smul _).contMDiff.comp (smooth i hi'))
  have previous (i : Fin m) (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) :
      Nonempty (NativeStageMetricWindow (b 0).grade F «D» slope i.val (A.chart j) (c j) s (width i) z
        (K*((e i.val : ℝ)+t i+slope i.val))) ∧
      (AppliedPulseObservation pulse J F «D» slope i.val (A.chart j) (c j) s z ∨
        StrongPositionObservation strong J (F i.val) (F (i.val+1)) (slope i.val) (A.chart j) (c j) s z) := by
    have str := (oldStrength i).trans (stageScale i).2.2.2
    have slopeUnit : slope i.val ≤ 1 := by
      rw [strengths i.val (by omega)]
      exact (mul_le_of_le_one_right ha.le (ratios₁ i.val).2).trans ha₁
    have slopePos : 0 < slope i.val := by rw [str]; exact mul_pos (div_pos ha r₀.property) (width i).property
    have weight := add_nonneg (add_nonneg (e i.val).property (ratios i).1.le) slopePos.le
    rcases preterminal i j z hz with spare | ordinary
    · obtain ⟨l,oldWidth,widthMatches,⟨w⟩⟩ := spare
      have oldEq : oldWidth = stagePrecedingWidth t (fun i ↦ (ratios i).1) r₀ i := Subtype.ext widthMatches
      subst oldWidth
      have received := pulseRead l F «D» slope i.val (A.chart j) (c j) s (width i) _ z _ (e i.val)
        (stageScale i).2.1 (stageScale i).1 (div_pos ha r₀.property) str slopeUnit (e i.val).property
        (hF i.val (by omega)) (hF (i.val+1) (by omega)) w
      rw [(stageScale i).2.2.1] at received
      exact ⟨received.map (fun x ↦ (x.lowerGrade hfirst).raise
        (mul_le_mul_of_nonneg_right (le_max_left _ _) weight)),
        Or.inl ⟨l,width i,_,_,_,sizes i,(stageScale i).2.1,(stageScale i).1,⟨w⟩⟩⟩
    · exact ⟨ordinary.1.map (fun x ↦ x.raise (mul_le_mul_of_nonneg_right (le_max_right _ _) weight)),
        Or.inr ordinary.2⟩
  have earlier := earlierRows (fun j z hz i ↦ (previous i j z hz).1)
  have scale : (s : ℝ) = τ*((r₀ : ℝ)*∏ i, t i) := by
    rw [finalSize]
    change (r₀ : ℝ)*(τ*∏ i, t i) = τ*((r₀ : ℝ)*∏ i, t i)
    ring
  have terminal (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) :
      AnchoredTerminalObservation (Donor:=Donor) (Copy:=Copy) T actual material hist anchorFee J J C δ a
        F «D» slope m (A.chart j) (c j) s z := by
    obtain ⟨l,⟨w⟩⟩ := last j z hz
    exact ⟨l,w.window,⟨w.geometry⟩,w.position,w.previousError.trans lastError,
      (w.width_ratio τ scale).le.trans small,w.applied,w.finalWidth.ge,w.sample,w.anchor⟩
  have raw : ContMDiff IM IV ∞ (F 0) := by rw [start]; exact spray.raw.graphSmooth
  have graph : NativeSourcePositiveJets A (F 0) (a*rFinal) h (J+1) s := by rw [start]; exact native.graphJets
  have slopeRange (i : ℕ) (hi : i < m+1) : 0 < slope i ∧ slope i ≤ 1 := by
    rw [strengths i hi]
    exact ⟨mul_pos ha (ratios₁ i).1,(mul_le_of_le_one_right ha.le (ratios₁ i).2).trans ha₁⟩
  have samples (i : ℕ) (hi : i < m+1) (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) :
      Nonempty (WaveformPositionSample J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z positionPrice) := by
    apply readPosition J C δ a F «D» slope i (A.chart j) (c j) s z (slopeRange i hi).1 (slopeRange i hi).2
    by_cases hprev : i < m
    · rcases (previous ⟨i,hprev⟩ j z hz).2 with pulse | strong
      · exact Or.inl pulse
      · exact Or.inr (Or.inr strong)
    · have eq : i = m := by omega
      subst i
      exact Or.inr (Or.inl (terminal j z hz))
  obtain ⟨steps,derivative,value,rows,lowTable⟩ := readSamples a ha (cap.trans (min_le_right _ _))
    c s F P slope strengths step raw smooth samples
  have height := assembleHeight F P (m+1) s (a*rFinal) slope positionPrice rawHeight
    (fun i hi ↦ (slopeRange i hi).1.le) step steps derivative value
  have low := lowTable (a*rFinal) h hμ (paidμ.trans hδ₁) hp.le bounds.2.1 graph
  have terminalJets := paidJets.2 a ha c s F P slope strengths step raw smooth graph (by
    intro i hi j z hz k hk
    obtain ⟨w⟩ := samples i hi j z hz
    have factor : ((s : ℝ)/(w.width : ℝ))^k ≤ 1 :=
      pow_le_one₀ (div_nonneg s.property.le w.width.property.le) ((div_le_one w.width.property).2 w.receiving)
    exact (w.receiving_jet (P i) (slopeRange i hi).1.ne' (step i hi) k hk).trans
      (mul_le_of_le_one_left hB.le factor))
  have nativeLow : RealizedSprayNativeClass A g' debit fRef u (initialCriticalGraph hn δgraph u b₀)
      (a*rFinal) h ((b 1).grade+1) s := by
    have le := Nat.add_le_add_right hnext 1
    exact ⟨⟨fun j d r size z hz k hk ↦ native.horizontal.tensor j d r size z hz k (hk.trans le),
      fun j d r size z hz k hk hi ↦ native.horizontal.horizontal j d r size z hz k hk (hi.trans le)⟩,
      fun j d r size z hz k hk hi ↦ native.referenceJets j d r size z hz k hk (hi.trans le),
      fun j d r size z hz k hk hi ↦ native.graphJets j d r size z hz k hk (hi.trans le)⟩
  refine ⟨⟨?_,hμ,paidμ.trans hδ₁,raw,smooth,graph⟩,terminalJets⟩
  refine ⟨PhysicalSpraySource.install_at_scale hn A b g g' analytic ρ hρ positive b₀ δgraph f fRef u debit
    Cs sprayAmplitude ηs spray (a*rFinal) hμ (paidμ.trans hδ₁) grade c s hs nativeLow F P «D» slope (m+1) start step split
    (fun i hi ↦ by rw [strengths i hi]; exact mul_pos ha (ratios₁ i).1) smooth tensors ?_ ?_,height,low,rows,?_⟩
  · intro i hi j z hz k hk
    by_cases hprev : i < m
    · exact (earlier.stage i hprev j z hz k hk).trans (earlier_tolerance_with_last _ _ _ _ hp.le)
    · have eq : i = m := by omega
      subst i
      exact receipt.last_stage p hr ha paidμ (half_pos hp).le (terminal j z hz).joint k (hk.trans hfirst)
  · intro i hi j z hz k hk hg
    have one := Real.rpow_le_one hp.le (bounds.2.1.trans (by norm_num)) (b 0).ε_pos.le
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.rpow_nonneg hp.le _) one)).trans
      (rows i hi j z hz k (hg.trans hnext))
  · intro l j z w
    have old := w.previousError.trans lastError
    have sized := (w.width_ratio τ scale).le.trans small
    exact ⟨old,sized,(receipt p rFinal a hr ha paidμ l w.window w.geometry old sized).2.2 w.frame w.shape⟩

/-- Forget the slope price and retain the installation and its source
at the same strength, amplitude cap, scale and terminal map. -/
theorem exists_late_background_waveform_source (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (b : ℕ → TransferBlock) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (positive : ∀ i, 0 < analytic i)
    (R : V →L[ℝ] E aDim) (cb db : ℝ) (hcb : 0 < cb) (hdb : 0 < db)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W») (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (base l)) (J q m : ℕ) (hJ : 2 ≤ J)
    (grade : (b 0).grade ≤ (b 1).grade+1) (hfirst : (b 0).grade ≤ J) (hnext : (b 1).grade ≤ J)
    (shapeTol gainPrice gainTol : ℝ) (hshape : 0 < shapeTol) (hgain : 0 < gainTol) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let h := physicalInitialAmplitude A b analytic ρ hρ
    ∃ C : ℝ, 1 ≤ C ∧ gainPrice/C ≤ gainTol ∧
    ∀ (hist : Labels → HistoryPrices) (shapeHist : Labels → ShapePrices), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (pulse : Pulses → FinitePulseMaterial n) (other : ℝ), ∃ K : ℝ, 0 < K ∧ other ≤ K ∧
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ ∧
    let d := (h/4)/(((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ d*(tailRatio τ t i)^2) ∧
    let rFinal := totalRatio τ t
    0 < rFinal ∧ ∀ (p : Labels → TerminalBackground Ord X) (anchorFee : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ r₀ : Scale, (r₀ : ℝ) ≤ 1 →
    ∃ (width : Fin m → Scale) (s : Scale) (hs : (s : ℝ) ≤ 1),
      (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*rFinal ∧
      ∀ (hn : 7 ≤ n) (g' : MetricData) (b₀ : M → E (2*n+1)) (δgraph : ℝ)
        (f fRef u : M → E (2*n-1)) (debit : Debit) (Cs sprayAmplitude ηs : ℝ),
      PhysicalSpraySource hn g g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs →
      RealizedSprayNativeClass A g' debit fRef u (initialCriticalGraph hn δgraph u b₀) (a*rFinal) h (J+1) s →
      ∀ (c : «ι» → X) (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) (e : ℕ → ℝ≥0),
        F 0 = initialCriticalGraph hn δgraph u b₀ → (∀ i < m+1, slope i = a*fullTerminalRatio τ t i) →
        (∀ i < m+1, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ i < m+1, ContMDiff IM IV ∞ (P i)) →
        (∀ i < m+1, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
        (∀ x v w, (∑ i ∈ Finset.range (m+1), «D» i x v w) = debit x v w) →
        Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
        (e 0 : ℝ) ≤ d*rFinal^2 → (∀ i : Fin m, (e (i.val+1) : ℝ) ≤ K*((e i.val : ℝ)+t i+slope i.val)) →
        (∀ i : Fin m, ∀ j, ∀ z ∈ A.observationSet c s j,
          (∃ (l : Pulses) (oldWidth : Scale), (oldWidth : ℝ) = (r₀ : ℝ)*stagePrecedingRatio t i ∧
            Nonempty (FinitePulseChart (pulse l) J F «D» slope i.val (A.chart j) (c j) s (width i) oldWidth z
              (a/(r₀ : ℝ)) (e i.val))) ∨
          Nonempty (NativeStageMetricWindow (b 0).grade F «D» slope i.val (A.chart j) (c j) s (width i) z
            (other*((e i.val : ℝ)+t i+slope i.val))) ∧
          StrongPositionObservation strong J (F i.val) (F (i.val+1)) (slope i.val) (A.chart j) (c j) s z) →
        (∀ j, ∀ z ∈ A.observationSet c s j, ∃ l, Nonempty
          (AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) (T l) ((p l).install (base l) rFinal)
            (terminalMaterialWithBackground (S l) (p l) rFinal) (hist l) (shapeHist l)
            J q m C a (anchorFee l) (e m) ((r₀ : ℝ)*(∏ i, t i)) F «D» slope (A.chart j) (c j) z s)) →
        UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
          A b analytic ρ hρ positive g auxiliary R cb db J q m C δ shapeTol gainPrice gainTol
          hist shapeHist p rFinal a (e m) ((r₀ : ℝ)*(∏ i, t i)) anchorFee c s hs F P «D» slope ∧
        PerformedWaveformSource A F P (m+1) J s (a*rFinal) h := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨C,hC,gain,quote⟩ := exists_late_background_waveform_source_with_slope_jets
    (Donor:=Donor) (Copy:=Copy) (Leaves:=Leaves) (Pulses:=Pulses) (Harm:=Harm) (Channel:=Channel)
    g auxiliary A b analytic ρ hρ positive R cb db hcb hdb T base S J q m hJ grade hfirst hnext
    shapeTol gainPrice gainTol hshape hgain
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  obtain ⟨δ,hδ,unit,chooseK⟩ := quote hist shapeHist
  refine ⟨δ,hδ,unit,?_⟩
  intro pulse other
  obtain ⟨K,hK,big,τ,hτ,τunit,τsmall,chooseRatios⟩ := chooseK pulse other
  refine ⟨K,hK,big,τ,hτ,τunit,τsmall,?_⟩
  intro d
  obtain ⟨t,ratios,hr,chooseAmplitude⟩ := chooseRatios
  refine ⟨t,ratios,?_⟩
  intro rFinal
  refine ⟨hr,?_⟩
  intro p anchorFee strong
  obtain ⟨_,_,a₀,ha₀,chooseWidth⟩ := chooseAmplitude p anchorFee strong
  refine ⟨a₀,ha₀,?_⟩
  intro a ha small r₀ unit₀
  obtain ⟨width,s,hs,own,terminal,install⟩ := chooseWidth a ha small r₀ unit₀
  refine ⟨width,s,hs,own,terminal,?_⟩
  intro hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height init recur preterm last
  exact (install hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height init recur preterm last).1

/-- The waveform entrance with its original choice of strength, cutoff, radii and
amplitude. Project the installation at the same finite path. -/
theorem exists_late_background_waveform_entrance (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (b : ℕ → TransferBlock) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (positive : ∀ i, 0 < analytic i)
    (R : V →L[ℝ] E aDim) (cb db : ℝ) (hcb : 0 < cb) (hdb : 0 < db)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W») (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (base l)) (J q m : ℕ) (hJ : 2 ≤ J)
    (grade : (b 0).grade ≤ (b 1).grade+1) (hfirst : (b 0).grade ≤ J) (hnext : (b 1).grade ≤ J)
    (shapeTol gainPrice gainTol : ℝ) (hshape : 0 < shapeTol) (hgain : 0 < gainTol) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let h := physicalInitialAmplitude A b analytic ρ hρ
    ∃ C : ℝ, 1 ≤ C ∧ gainPrice/C ≤ gainTol ∧
    ∀ (hist : Labels → HistoryPrices) (shapeHist : Labels → ShapePrices), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (pulse : Pulses → FinitePulseMaterial n) (other : ℝ), ∃ K : ℝ, 0 < K ∧ other ≤ K ∧
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ ∧
    let d := (h/4)/(((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ d*(tailRatio τ t i)^2) ∧
    let rFinal := totalRatio τ t
    0 < rFinal ∧ ∀ (p : Labels → TerminalBackground Ord X) (anchorFee : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ r₀ : Scale, (r₀ : ℝ) ≤ 1 →
    ∃ (width : Fin m → Scale) (s : Scale) (hs : (s : ℝ) ≤ 1),
      (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*rFinal ∧
      ∀ (hn : 7 ≤ n) (g' : MetricData) (b₀ : M → E (2*n+1)) (δgraph : ℝ)
        (f fRef u : M → E (2*n-1)) (debit : Debit) (Cs sprayAmplitude ηs : ℝ),
      PhysicalSpraySource hn g g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs →
      RealizedSprayNativeClass A g' debit fRef u (initialCriticalGraph hn δgraph u b₀) (a*rFinal) h (J+1) s →
      ∀ (c : «ι» → X) (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) (e : ℕ → ℝ≥0),
        F 0 = initialCriticalGraph hn δgraph u b₀ → (∀ i < m+1, slope i = a*fullTerminalRatio τ t i) →
        (∀ i < m+1, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ i < m+1, ContMDiff IM IV ∞ (P i)) →
        (∀ i < m+1, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
        (∀ x v w, (∑ i ∈ Finset.range (m+1), «D» i x v w) = debit x v w) →
        Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
        (e 0 : ℝ) ≤ d*rFinal^2 → (∀ i : Fin m, (e (i.val+1) : ℝ) ≤ K*((e i.val : ℝ)+t i+slope i.val)) →
        (∀ i : Fin m, ∀ j, ∀ z ∈ A.observationSet c s j,
          (∃ (l : Pulses) (oldWidth : Scale), (oldWidth : ℝ) = (r₀ : ℝ)*stagePrecedingRatio t i ∧
            Nonempty (FinitePulseChart (pulse l) J F «D» slope i.val (A.chart j) (c j) s (width i) oldWidth z
              (a/(r₀ : ℝ)) (e i.val))) ∨
          Nonempty (NativeStageMetricWindow (b 0).grade F «D» slope i.val (A.chart j) (c j) s (width i) z
            (other*((e i.val : ℝ)+t i+slope i.val))) ∧
          StrongPositionObservation strong J (F i.val) (F (i.val+1)) (slope i.val) (A.chart j) (c j) s z) →
        (∀ j, ∀ z ∈ A.observationSet c s j, ∃ l, Nonempty
          (AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) (T l) ((p l).install (base l) rFinal)
            (terminalMaterialWithBackground (S l) (p l) rFinal) (hist l) (shapeHist l)
            J q m C a (anchorFee l) (e m) ((r₀ : ℝ)*(∏ i, t i)) F «D» slope (A.chart j) (c j) z s)) →
        UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
          A b analytic ρ hρ positive g auxiliary R cb db J q m C δ shapeTol gainPrice gainTol
          hist shapeHist p rFinal a (e m) ((r₀ : ℝ)*(∏ i, t i)) anchorFee c s hs F P «D» slope := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨C,hC,gain,quote⟩ := exists_late_background_waveform_source
    (Donor:=Donor) (Copy:=Copy) (Leaves:=Leaves) (Pulses:=Pulses) (Harm:=Harm) (Channel:=Channel)
    g auxiliary A b analytic ρ hρ positive R cb db hcb hdb T base S J q m hJ grade hfirst hnext
    shapeTol gainPrice gainTol hshape hgain
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  obtain ⟨δ,hδ,unit,chooseK⟩ := quote hist shapeHist
  refine ⟨δ,hδ,unit,?_⟩
  intro pulse other
  obtain ⟨K,hK,big,τ,hτ,τunit,τsmall,chooseRatios⟩ := chooseK pulse other
  refine ⟨K,hK,big,τ,hτ,τunit,τsmall,?_⟩
  intro d
  obtain ⟨t,ratios,hr,chooseAmplitude⟩ := chooseRatios
  refine ⟨t,ratios,?_⟩
  intro rFinal
  refine ⟨hr,?_⟩
  intro p anchorFee strong
  obtain ⟨a₀,ha₀,chooseWidth⟩ := chooseAmplitude p anchorFee strong
  refine ⟨a₀,ha₀,?_⟩
  intro a ha small r₀ unit₀
  obtain ⟨width,s,hs,own,terminal,install⟩ := chooseWidth a ha small r₀ unit₀
  refine ⟨width,s,hs,own,terminal,?_⟩
  intro hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height init recur preterm last
  exact (install hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height init recur preterm last).1

open Correction.Phase1

/-- Pass the installation and its source directly to the feedback schedule.
The chosen history supplies the same terminal map, physical amplitude,
chart centres and scale to the recorded series and its finite solves. -/
theorem feedback_source_of_uniform_waveform
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ} {initial β : ℕ → ℝ}
    {g auxiliary : MetricData} {R : V →L[ℝ] E aDim} {cb db ρ : ℝ} {hρ : 0 < ρ}
    {reserve L α firstCap metricCap LW αW radius : ℝ} {K fee : ℕ → Fin 4 → ℝ≥0}
    (useSeries : WaveformRecordedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (within : ρ ≤ reserve) (quoteSource : FeedbackFiniteSourceQuote A B orders g L α firstCap ρ hρ)
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) LW αW radius)
    (withinRadius : ρ ≤ radius) (positive : ∀ r, 0 < initial r) (capped : ∀ r, initial r ≤ metricCap)
    (firstSmall : initial 0 ≤ firstCap) (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    {J q m : ℕ} (order : orders 0 ≤ J) {C δ shapeTol gainPrice gainTol rFinal a err oldWidth : ℝ}
    {hist : Labels → HistoryPrices} {shapeHist : Labels → ShapePrices} {p : Labels → TerminalBackground Ord X}
    {anchorFee : Labels → ℝ≥0} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {F P : ℕ → M → V} {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    (performed : UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (T:=T) (base:=base) (S:=S)
      A B.block (finiteExitCap A B initial ρ hρ) ρ hρ
      (fun r ↦ (finiteExitCap_spec A B c s hs initial positive ρ hρ r).1)
      g auxiliary R cb db J q m C δ shapeTol gainPrice gainTol hist shapeHist p rFinal a err oldWidth
      anchorFee c s hs F P «D» slope ∧
      PerformedWaveformSource A F P (m+1) J s (a*rFinal) (installedQuarticAmplitude A B initial ρ hρ)) :
    FeedbackSourcePreparation A B orders g (F (m+1)) (a*rFinal) c s hs K fee initial β positive ρ hρ L α := by
  obtain ⟨⟨terminal,height,low,rows,_⟩,source⟩ := performed
  have step (i : ℕ) (hi : i < m+1) : F (i+1) = F i + ((s : ℝ)*slope i) • P i := by
    obtain ⟨I,_,_,differences,applied,_⟩ := height
    have difference := applied i hi
    rw [differences] at difference
    exact (sub_eq_iff_eq_add.mp difference).trans (add_comm _ _)
  have smooth := installed_maps_smooth F P (m+1) s slope source.initial_smooth source.increment_smooth
    step (m+1) le_rfl
  have entered := waveform_weight_entrance_of_terminal metric guard withinRadius positive capped
    (F (m+1)) smooth (a*rFinal) source.amplitude_pos source.amplitude_le_one c s hs
    (fun r ↦ (finiteExitCap_spec A B c s hs initial positive ρ hρ r).1) terminal low
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  have weight := Real.rpow_le_one seed.1.le seed.2.1.le (B.block 0).ε_pos.le
  apply feedback_source_preparation_of_installation useSeries within quoteSource positive firstSmall hβ₀ hβ
    F P (m+1) slope c s hs (a*rFinal) source.amplitude_pos source.amplitude_le_one source.initial_smooth
    source.increment_smooth step height entered low
  · intro j d r hr z hz k hk hk'
    exact source.initial_jets j d r hr z hz k hk (hk'.trans (Nat.add_le_add_right order 1))
  · intro i hi j z hz k _ hk
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.rpow_nonneg seed.1.le _) weight)).trans
      (rows i hi j z hz k (hk.trans order))

end Output
end CriticalEmbedding.Endpoint
