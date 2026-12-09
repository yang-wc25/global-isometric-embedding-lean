import CriticalEmbedding.Convergence.PhysicalCarrierGeometry
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets

/-!
# The first feedback reference and its extra Hessian derivative

The true strong and terminal waveforms are priced through N+2.
At order three the displacement needs one power of the first smoothing
width. From order four onwards the normalized shape row needs three
fewer powers than the derivative order. The resulting single table
pays the position gradient and the raw Hessian of the same terminal map.
-/

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Convergence
open Installation Smoothing Endpoint Installation.DonorGramJets Installation.NativeAccelerationJets

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M «ι» L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Scale" => {r : ℝ // 0 < r}

/-- Positive derivatives of the actual successive stage fields, evaluated
at the exact receiving centers and scale. -/
def FeedbackStageJetQuarters (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Scale)
    (P : ℕ → M → Y) (slope : ℕ → ℝ) (m N : ℕ) (w : ℝ) : Prop :=
  ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ l, 3 ≤ l → l ≤ N+2 →
    w^(max 1 (l-3)) * ‖iteratedFDeriv ℝ l (P i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
      referenceJetStageQuarter m (slope i)

/-- The gradient requests position order j+1 and loses one width in its
gradient estimate. At order three the single table is an equality of prices. -/
theorem FeedbackStageJetQuarters.firstArray {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : Scale}
    {P : ℕ → M → Y} {slope : ℕ → ℝ} {m N : ℕ} {w : ℝ}
    (paid : FeedbackStageJetQuarters A c s P slope m N w) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ N →
      w^(j-1)*‖iteratedFDeriv ℝ (j+1) (P i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i) := by
  intro i hi a z hz j hj hN
  have e : max 1 (j+1-3) ≤ j-1 := max_le (by omega) (by omega)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hw hw1 e) (norm_nonneg _)).trans
    (paid i hi a z hz (j+1) (by omega) (by omega))

/-- The shape row costs j+2 actual position derivatives, and its power
j−1 is exactly the power paid by the common table for j≥2. -/
theorem FeedbackStageJetQuarters.hessian {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : Scale}
    {P : ℕ → M → Y} {slope : ℕ → ℝ} {m N : ℕ} {w : ℝ}
    (paid : FeedbackStageJetQuarters A c s P slope m N w) :
    ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ N →
      w^(j-1)*‖iteratedFDeriv ℝ (j+2) (P i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i) := by
  intro i hi a z hz j hj hN
  have e : max 1 (j+2-3) = j-1 := by rw [show j+2-3 = j-1 by omega,max_eq_right (by omega)]
  simpa only [e] using paid i hi a z hz (j+2) (by omega) (by omega)

/-- Test the numerical waveform budget at half the block exponent. The
waveform estimate is simultaneous in the testing exponent after the
amplitude cap has been chosen. The actual smoothing width stays h^ε. -/
private theorem feedback_weight_le_test {h ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (he : 0 < ε)
    (l : ℕ) (hl : 3 ≤ l) : (h^ε)^(max 1 (l-3)) ≤ (h^(ε/2))^(l-2) := by
  let t := h^(ε/2)
  have ht : 0 ≤ t := Real.rpow_nonneg hh.le _
  have ht1 : t ≤ 1 := Real.rpow_le_one hh.le hh1 (by positivity)
  have square : h^ε = t^2 := by
    calc
      h^ε = h^((ε/2)*(2 : ℝ)) := by rw [show ε/2*2 = ε by ring]
      _ = t^2 := Real.rpow_mul_natCast hh.le (ε/2) 2
  have power : l-2 ≤ 2 * max 1 (l-3) := by
    by_cases small : l = 3
    · subst l
      decide
    · rw [max_eq_right (by omega : 1 ≤ l-3)]
      omega
  rw [square,← pow_mul]
  exact pow_le_pow_of_le_one ht ht1 power

/-- Both budgets for a repeat of the first block are measured at its
actual width. They include the two unweighted low Hessian derivatives. -/
def FeedbackReferenceTables (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Scale)
    (F : M → Y) (h₀ ε : ℝ) (N : ℕ) : Prop :=
  ∀ (h u : ℝ), 0 < h → h ≤ h₀ → 0 < u → u ≤ 1 →
    ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j ≤ N,
      (2 ≤ j → (u*h^ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F a)) z‖ ≤ 1/2) ∧
      (u*h^ε)^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart a).symm : X → M)) (c a) s)) z‖ ≤ 1/2

theorem FeedbackStageJetQuarters.installed_tables (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : Scale) (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (F P : ℕ → M → Y) (slope : ℕ → ℝ) (m N : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (P i))
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (graph : NativeSourcePositiveJets A (F 0) μ (physicalInitialAmplitude A B initial ρ hρ) (N+2) s)
    (low : NativeReferenceSecondThird A c s (1/2) (F m))
    (paid : FeedbackStageJetQuarters A c s P slope m N ((physicalInitialAmplitude A B initial ρ hρ)^(B 0).ε)) :
    FeedbackReferenceTables A c s (F m) (physicalInitialAmplitude A B initial ρ hρ) (B 0).ε N := by
  let h₀ := physicalInitialAmplitude A B initial ρ hρ
  let ε := (B 0).ε
  have hp := physicalInitialAmplitude_spec A B initial ρ hρ hi
  have width : 0 ≤ h₀^ε := Real.rpow_nonneg hp.1.le _
  have unit : h₀^ε ≤ 1 := Real.rpow_le_one hp.1.le (hp.2.1.trans (by norm_num)) (B 0).ε_pos.le
  have smaller : NativeSourcePositiveJets A (F 0) μ h₀ (N+1) s :=
    fun a d r hr z hz k hk hN ↦ graph a d r hr z hz k hk (by omega)
  have first := installed_correctionSource_half A c s B initial hi ρ hρ F P slope m N
    step raw smooth μ hμ hμ1 smaller (paid.firstArray width unit)
  have allSmooth (i : ℕ) (hit : i ≤ m) : ContMDiff IM IY ∞ (F i) := by
    induction i with
    | zero => exact raw
    | succ i ih =>
      have lt : i < m := by omega
      rw [step i lt]
      exact (ih lt.le).add ((show ContDiff ℝ ∞ (fun v : Y ↦ ((s : ℝ)*slope i) • v) from
        contDiff_id.const_smul _).contMDiff.comp (smooth i lt))
  have second := installed_carrier_reference_hessian A c s F P slope m N step raw smooth (allSmooth m le_rfl)
    μ h₀ ε hμ hμ1 hp.1 hp.2.1 (B 0).ε_pos (1/2) low graph paid.hessian
  intro h u hh hle hu hu1 a z hz j hj
  have hw : u*h^ε ≤ h₀^ε := (mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) hu1).trans
    (Real.rpow_le_rpow hh.le hle (B 0).ε_pos.le)
  exact ⟨fun htwo ↦ first h u hh hle hu hu1 a j htwo hj z hz,by
    simpa only [max_self] using second (u*h^ε) (mul_nonneg hu.le (Real.rpow_nonneg hh.le _))
      hw a z hz j hj⟩

section Waves
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket
variable {Ord Res Ax Mode Site Reg Donor Copy Harm Channel Leaves : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype L] [Fintype Leaves]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

/-- The cap precedes the amplitude and all stage observations. The strong
harmonics and the integrated four-slot terminal waveform are tested at
order N+1, so their actual displacement is priced through N+2. -/
theorem exists_terminal_feedback_stage_quarters {Donor Copy : Type*} [Fintype Donor] [Fintype Copy]
    (A : BufferedScalarAtlas «ι» n M)
    (T : L → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W») (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l)) (hist : L → HistoryPrices)
    (strong : Leaves → StrongPositionMaterial n Harm Channel) (g N m : ℕ) (hN : 1 ≤ N)
    (C rFinal : ℝ) (hf : 0 < rFinal) (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i)
    {metricCap : ℝ} (cap : 0 < metricCap) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ metricCap ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → a*rFinal ≤ 1 ∧
      ∀ (c : «ι» → X) (s : Scale) (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ),
      (∀ i < m, slope i = a*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        StrongPositionObservation strong (N+1) (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∨
        TerminalPositionObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist g (N+1) C a F «D» slope
          i (A.chart j) (c j) s z) →
      ∀ h ε : ℝ, 0 < h → h ≤ 1/2 → 0 < ε → ContMDiff IM IY ∞ (F 0) →
        (∀ i < m, ContMDiff IM IY ∞ (P i)) → NativeSourcePositiveJets A (F 0) (a*rFinal) h (N+2) s →
        FeedbackStageJetQuarters A c s P slope m N (h^ε) ∧ NativeReferenceSecondThird A c s (1/2) (F m) := by
  obtain ⟨a₀,positive,below,read⟩ := exists_terminal_reference_quarters_and_low
    (W := «W») (Donor := Donor) (Copy := Copy) A T data S hist strong g (N+1) m (by omega) C rFinal hf ratio hr
    (lt_min cap (one_div_pos.mpr hf))
  refine ⟨a₀,positive,below.trans (min_le_left _ _),?_⟩
  intro a ha hbound
  refine ⟨(le_div_iff₀ hf).mp (hbound.trans (below.trans (min_le_right _ _))),?_⟩
  intro c s F P «D» slope slopes step obs h ε hh hhalf hε raw smooth graph
  obtain ⟨jets,low⟩ := read a ha hbound c s F P «D» slope slopes step obs h (ε/2) hh hhalf
    (half_pos hε) raw smooth graph
  refine ⟨?_,low⟩
  intro i hi j z hz l hl hN₂
  have use := jets i hi j z hz (l-1) (by omega) (by omega)
  rw [show l-1+1 = l by omega,show l-1-1 = l-2 by omega] at use
  exact (mul_le_mul_of_nonneg_right (feedback_weight_le_test hh (hhalf.trans (by norm_num)) hε l hl)
    (norm_nonneg _)).trans use

/-- The first feedback tables, the absolute low rows and the actual
terminal installation entrance are obtained from the same observations.
The metric grade is independent of the higher selected feedback grade.
The held C and the history determine δ; the cap for a is chosen after
the material packet price and before the actual receiving radius. -/
theorem exists_waveform_feedback_reference_entrance {Donor Copy : Type*} [Fintype Donor] [Fintype Copy]
    (A : BufferedScalarAtlas «ι» n M)
    (B : ℕ → TransferBlock) (N : ℕ) (enough : (B 1).grade ≤ N) (hN : 1 ≤ N)
    (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r)
    (T : L → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W») (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l)) (m : ℕ) {rFinal : ℝ} (hf : 0 < rFinal)
    (ht : ∀ l, 0 < (data l).terminalRatio) (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i) :
    let h₀ := physicalInitialAmplitude A B initial ρ hρ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : L → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ strong : Leaves → StrongPositionMaterial n Harm Channel, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (hn : 7 ≤ n) (g g' : Reference.Draft.Metric n M)
      (b : M → E (2*n+1)) (δgraph : ℝ) (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
      PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
      (B 0).grade ≤ (B 1).grade+1 → ∀ (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1),
      RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a*rFinal) h₀ (N+2) s →
      ∀ (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ), F 0 = initialCriticalGraph hn δgraph u b →
      (∀ i < m, slope i = a*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
      (∀ i < m, ContMDiff IM IY ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        JointTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist (B 0).grade (N+1) C δ a F «D» slope
          i (A.chart j) (c j) s z ∨
        StrongPositionObservation strong (N+1) (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
        let Z := ((s : ℝ)*slope i) • P i
        ∀ k ≤ (B 0).grade,
          ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
            (a*rFinal)^2*((h₀/4)/((m:ℝ)+1)) ∧
          ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
            nativeInstallationDebit («D» i) (A.chart j) (c j) s) z‖ ≤ (a*rFinal)^2*((h₀/4)/((m:ℝ)+1))) →
      TerminalInstallationEntrance A B initial ρ hρ hi g (F m) (a*rFinal) c s hs ∧
      NativeReferenceSecondThird A c s (1/2) (F m) ∧ FeedbackStageJetQuarters A c s P slope m N (h₀^(B 0).ε) ∧
      FeedbackReferenceTables A c s (F m) h₀ (B 0).ε N := by
  intro h₀
  obtain ⟨C,hC,metric⟩ := exists_physicalTerminalEntry (W := «W») (Donor := Donor) (Copy := Copy)
    A B initial ρ hρ hi T data S m hf ht
  refine ⟨C,hC,?_⟩
  intro hist
  obtain ⟨δ,hδ,hδ1,cap,hcap,entrance⟩ := metric hist
  refine ⟨δ,hδ,hδ1,?_⟩
  intro strong
  obtain ⟨a₀,ha₀,below,price⟩ := exists_terminal_feedback_stage_quarters (W := «W») (Donor := Donor) (Copy := Copy)
    A T data S hist strong (B 0).grade N m hN C rFinal hf ratio hr hcap
  refine ⟨a₀,ha₀,?_⟩
  intro a ha hbound hn g g' b δgraph f fRef u H Cgraph aGraph η source grade c s hs native F P «D» slope
    start slopes step split smooth tensor observations
  have hp := physicalInitialAmplitude_spec A B initial ρ hρ hi
  have raw : ContMDiff IM IY ∞ (F 0) := by rw [start]; exact source.raw.graphSmooth
  have graph : NativeSourcePositiveJets A (F 0) (a*rFinal) h₀ (N+2) s := by rw [start]; exact native.graphJets
  obtain ⟨hμ1,read⟩ := price a ha hbound
  have position (i : ℕ) (hit : i < m) (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) :
      StrongPositionObservation strong (N+1) (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∨
      TerminalPositionObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist (B 0).grade (N+1) C a F «D» slope
        i (A.chart j) (c j) s z := by
    rcases observations i hit j z hz with terminal | prior
    · obtain ⟨l,w,geo,high,_,_,actual,size,covered⟩ := terminal
      exact Or.inr ⟨l,w,geo,high,actual,size,covered⟩
    · exact Or.inl prior.1
  obtain ⟨paid,low⟩ := read c s F P «D» slope slopes step position h₀ (B 0).ε hp.1 hp.2.1 (B 0).ε_pos
    raw smooth graph
  have width : 0 ≤ h₀^(B 0).ε := Real.rpow_nonneg hp.1.le _
  have unit : h₀^(B 0).ε ≤ 1 := Real.rpow_le_one hp.1.le (hp.2.1.trans (by norm_num)) (B 0).ε_pos.le
  have first := paid.firstArray width unit
  have trunc : (B 1).grade+1 ≤ N+2 := by omega
  have nativeLow : RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a*rFinal) h₀
      ((B 1).grade+1) s :=
    ⟨⟨fun j d r hsize z hz k hk ↦ native.horizontal.tensor j d r hsize z hz k (hk.trans trunc),
        fun j d r hsize z hz k hk hi' ↦ native.horizontal.horizontal j d r hsize z hz k hk (hi'.trans trunc)⟩,
      fun j d r hsize z hz k hk hi' ↦ native.referenceJets j d r hsize z hz k hk (hi'.trans trunc),
      fun j d r hsize z hz k hk hi' ↦ native.graphJets j d r hsize z hz k hk (hi'.trans trunc)⟩
  refine ⟨entrance a ha (hbound.trans below) hn g g' b δgraph f fRef u H Cgraph aGraph η source grade c s hs
    nativeLow F P «D» slope start step split (fun i hit ↦ by rw [slopes i hit]; exact mul_pos ha (hr i hit))
    smooth tensor ?_ (fun i hit j z hz k hk htop ↦ first i hit j z hz k hk (htop.trans enough)),
    low,paid,FeedbackStageJetQuarters.installed_tables A c s B initial hi ρ hρ F P slope m N step raw smooth
      (a*rFinal) (mul_pos ha hf) hμ1 graph low paid⟩
  intro i hit j z hz
  rcases observations i hit j z hz with terminal | prior
  · obtain ⟨l,w,geo,_,older,scale,actual,size,covered⟩ := terminal
    exact Or.inl ⟨l,w,geo,older,scale,actual,size,covered⟩
  · exact Or.inr prior.2

end Waves

end CriticalEmbedding.Convergence
end
