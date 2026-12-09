import CriticalEmbedding.Convergence.PhysicalTerminalEntry
import CriticalEmbedding.Convergence.PhysicalComparisonLowJets
import CriticalEmbedding.Endpoint.StrongInstallationAssembly

/-!
# Position prices for the same finite installation

A native waveform for a physical increment is divided by its own width t
and stage slope. The displacement P used at the receiving scale s is divided
by s and the same slope. Its positive jet of order j therefore has the
factor (s/t)^(j-1). In particular the low absolute reference rows and the
high weighted rows can use one amplitude cap when s ≤ t.

Each finite family of strong harmonic packets is priced from its material
phases, coefficient ceilings and frame ceilings. The old higher coefficient
costs enter only the allowable ratio of widths. The construction uses the
germ of the true successive map difference throughout.
-/

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Convergence
open Installation Smoothing Endpoint Installation.DonorGramJets Installation.NativeAccelerationJets

variable {n : ℕ} {M «ι» L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Scale" => {r : ℝ // 0 < r}

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) terminalReferenceChartNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- Express the actual displacement at the receiving scale in the waveform
coordinates. The target prefactor t/s comes from the physical increment,
whereas the source dilation has the reciprocal factor. -/
theorem installationDisplacement_recenter (F G P : M → Y) (e : OpenPartialHomeomorph M X)
    (c d : X) (s t : Scale) {μ : ℝ} (hμ : μ ≠ 0) (step : G = F + ((s : ℝ)*μ) • P) :
    P ∘ ((nativeChart e c s).symm : X → M) =
      ((t : ℝ)/(s : ℝ)) • ((nativeInstallationDisplacement (G-F) e d t μ) ∘ terminalObservation d t c s) := by
  funext y
  have point : d + (t : ℝ) • terminalObservation d t c s y = c + (s : ℝ) • y := by
    unfold terminalObservation
    rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ t.property.ne',one_smul,
      show (t : ℝ)*((s : ℝ)/(t : ℝ)) = (s : ℝ) by field_simp [t.property.ne']]
    abel
  rw [step]
  change P (e.symm (c + (s : ℝ) • y)) =
    ((t : ℝ)/(s : ℝ)) • (((t : ℝ)*μ)⁻¹ •
      ((F (e.symm (d + (t : ℝ) • terminalObservation d t c s y)) +
        ((s : ℝ)*μ) • P (e.symm (d + (t : ℝ) • terminalObservation d t c s y))) -
        F (e.symm (d + (t : ℝ) • terminalObservation d t c s y))))
  rw [point,add_sub_cancel_left]
  simp only [smul_smul]
  calc
    _ = (1 : ℝ) • P (e.symm (c + (s : ℝ) • y)) := (one_smul ℝ _).symm
    _ = _ := by congr 1 <;> field_simp [hμ,s.property.ne',t.property.ne'] <;> ring

/-- The factor is exact for every positive derivative. No value bound on
the position itself is transferred through t/s. -/
theorem installationDisplacement_jet_at_receiving_scale (F G P : M → Y) (e : OpenPartialHomeomorph M X)
    (c d : X) (s t : Scale) {μ : ℝ} (hμ : μ ≠ 0) (step : G = F + ((s : ℝ)*μ) • P)
    (packet : X → Y) (y : X) (k : ℕ)
    (same : nativeInstallationDisplacement (G-F) e d t μ =ᶠ[𝓝 (terminalObservation d t c s y)] packet)
    (smooth : ContDiffAt ℝ (k+1 : ℕ) packet (terminalObservation d t c s y)) :
    ‖iteratedFDeriv ℝ (k+1) (P ∘ ((nativeChart e c s).symm : X → M)) y‖ =
      ((s : ℝ)/(t : ℝ))^k * ‖iteratedFDeriv ℝ (k+1) packet (terminalObservation d t c s y)‖ := by
  let obs := terminalObservation d t c s
  let r := (s : ℝ)/(t : ℝ)
  have hr : 0 < r := div_pos s.property t.property
  have smoothObs : ContDiff ℝ ∞ obs :=
    contDiff_const.add (contDiff_id.const_smul r)
  have germ : (nativeInstallationDisplacement (G-F) e d t μ) ∘ obs =ᶠ[𝓝 y] packet ∘ obs :=
    same.comp_tendsto smoothObs.continuous.continuousAt
  have pair : ((t : ℝ)/(s : ℝ)) • ((nativeInstallationDisplacement (G-F) e d t μ) ∘ obs) =ᶠ[𝓝 y]
      ((t : ℝ)/(s : ℝ)) • (packet ∘ obs) := germ.mono (fun z hz ↦ congrArg (fun v : Y ↦ ((t : ℝ)/(s : ℝ)) • v) hz)
  rw [installationDisplacement_recenter F G P e c d s t hμ step,
    (pair.iteratedFDeriv ℝ (k+1)).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (smooth.comp y (smoothObs.contDiffAt.of_le (by simp)))]
  have rescale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling packet
    ((t : ℝ)⁻¹ • (c-d)) (inv_ne_zero hr.ne') (k+1) y
  simp only [inv_inv] at rescale
  change ‖((t : ℝ)/(s : ℝ)) • iteratedFDeriv ℝ (k+1)
    (fun z ↦ packet ((t : ℝ)⁻¹ • (c-d)+r • z)) y‖ = _
  rw [rescale,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (div_pos t.property s.property),abs_of_nonneg (pow_nonneg hr.le _)]
  change (t : ℝ)/(s : ℝ) * (r^(k+1)*_) = r^k * _
  rw [pow_succ]
  have cancel : (t : ℝ)/(s : ℝ)*r = 1 := by dsimp [r]; field_simp [s.property.ne',t.property.ne']
  calc
    _ = ((t : ℝ)/(s : ℝ)*r) * (r^k * ‖iteratedFDeriv ℝ (k+1) packet (obs y)‖) := by
      dsimp only [obs,terminalObservation,r]
      ring
    _ = _ := by rw [cancel,one_mul]

section Strong
variable {Harm Channel : Type*}

/-- These are the physical quantities that actually precede the common
amplitude. Old derivative prices of slow coefficients may be chosen later. -/
structure StrongPositionMaterial (n : ℕ) (Harm Channel : Type*) where
  terms : Finset Harm
  channels : Finset Channel
  phase : Harm → E n → ℝ
  compact : Set (E n)
  domain : Set (E n)
  compactBody : IsCompact compact
  openDomain : IsOpen domain
  inside : compact ⊆ domain
  phaseSmooth : ∀ h ∈ terms, ContDiffOn ℝ ∞ (phase h) domain
  ceiling : Harm → ℝ
  ceiling_nonneg : ∀ h ∈ terms, 0 ≤ ceiling h
  framePrice : Channel → ℝ
  framePrice_nonneg : ∀ q ∈ channels, 0 ≤ framePrice q

/-- An actual waveform in a material chart. The germ is supplied separately
by the installation, so the very same window can be used for its geometry. -/
structure StrongPositionWindow (S : StrongPositionMaterial n Harm Channel) (J : ℕ)
    (oldCost : Channel → Harm → ℝ) (d : X) (t : Scale) where
  oldWidth : Harm → Scale
  radius : (t : ℝ) ≤ 1
  ratio : ∀ h ∈ S.terms, (t : ℝ)/(oldWidth h : ℝ) ≤
    (1 + ∑ h ∈ S.terms, ∑ q ∈ S.channels, oldCost q h)⁻¹
  openSet : Set X
  observed : Set X
  openBuffer : IsOpen openSet
  inside : observed ⊆ openSet
  material : MapsTo (fun y ↦ d + (t : ℝ) • y) openSet S.domain
  compactMaterial : MapsTo (fun y ↦ d + (t : ℝ) • y) observed S.compact
  coeff : Channel → Harm → X → ℝ
  angle : Channel → Harm → ℝ
  frame : Channel → X → Y
  smooth : ∀ q ∈ S.channels, ∀ h ∈ S.terms, ContDiffOn ℝ (J+1 : ℕ) (coeff q h) S.domain
  values : ∀ q ∈ S.channels, ∀ h ∈ S.terms, ∀ z ∈ (fun y ↦ d + (t : ℝ) • y) '' observed,
    |coeff q h z| ≤ S.ceiling h
  derivatives : ∀ q ∈ S.channels, ∀ h ∈ S.terms, ∀ k, 1 ≤ k → k ≤ J+1 →
    ∀ z ∈ (fun y ↦ d + (t : ℝ) • y) '' observed,
      (oldWidth h : ℝ)^k * ‖iteratedFDeriv ℝ k (coeff q h) z‖ ≤ oldCost q h
  columns : ∀ q ∈ S.channels, JetBudget (J+1) nativeScale openSet observed (frame q) (S.framePrice q)

def StrongPositionWindow.field {S : StrongPositionMaterial n Harm Channel} {J : ℕ}
    {Q : Channel → Harm → ℝ} {d : X} {t : Scale} (w : StrongPositionWindow S J Q d t) : X → Y :=
  Endpoint.nativeStrongFramePacket S.channels S.terms S.phase w.coeff w.angle w.frame d t

theorem StrongPositionMaterial.exists_price (S : StrongPositionMaterial n Harm Channel) (J : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : Channel → Harm → ℝ, (∀ q ∈ S.channels, ∀ h ∈ S.terms, 0 ≤ Q q h) →
      ∀ d t, ∀ w : StrongPositionWindow S J Q d t, JetBudget (J+1) nativeScale w.openSet w.observed w.field B := by
  obtain ⟨B,hB,read⟩ := exists_native_strong_frame_budget (N := criticalDim n)
    J S.channels S.terms S.phase S.compact S.domain S.compactBody S.openDomain S.inside S.phaseSmooth
    S.ceiling S.ceiling_nonneg S.framePrice S.framePrice_nonneg
  refine ⟨B,hB,?_⟩
  intro Q hQ d t w
  obtain ⟨δ,_,hδ,_,bound⟩ := read Q hQ
  exact bound d t w.oldWidth w.radius (fun h hh ↦ by rw [hδ]; exact w.ratio h hh) w.openSet w.observed
    w.coeff w.angle w.frame w.openBuffer w.inside w.material w.compactMaterial
    w.smooth w.values w.derivatives w.columns

end Strong

/-- Pay the positive jet ceiling in the stage's slope units. The final
cap can only decrease the already available metric amplitude cap. -/
theorem exists_referenceJet_quarter_cap (m : ℕ) (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i)
    (B : ℝ) (hB : 0 ≤ B) (metricCap : ℝ) (hcap : 0 < metricCap) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ metricCap ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ i < m,
      B ≤ referenceJetStageQuarter m (a*ratio i) := by
  let τ := (1/4 : ℝ)/((m : ℝ)+1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨b,hb,paid⟩ := exists_common_installation_amplitude
    (fun i : Fin m ↦ ratio i*B) (fun i ↦ mul_nonneg (hr i i.isLt).le hB) hτ
  refine ⟨min metricCap b,lt_min hcap hb,min_le_left _ _,?_⟩
  intro a ha hab i hi
  have p := paid a ha.le (hab.trans (min_le_right _ _)) ⟨i,hi⟩
  change B ≤ τ / |a*ratio i|
  rw [abs_of_pos (mul_pos ha (hr i hi))]
  exact (le_div_iff₀ (mul_pos ha (hr i hi))).mpr (by change a*(ratio i*B) ≤ τ at p; linarith)

/-- The absolute D²,D³ reference bound is prepaid as one half. Each of
the two raw jets costs at most one quarter and the entire finite sum of
increments costs at most one quarter. -/
theorem nativeReferenceSecondThird_of_stage_quarters (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : Scale) (F P : ℕ → M → Y) (slope : ℕ → ℝ) (m J : ℕ) (hJ : 3 ≤ J)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (P i))
    (μ h : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hh : 0 ≤ h) (hhalf : h ≤ 1/2)
    (graph : NativeSourcePositiveJets A (F 0) μ h J s)
    (paid : ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ 3 →
      ‖iteratedFDeriv ℝ k (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤ referenceJetStageQuarter m (slope i)) :
    NativeReferenceSecondThird A c s (1/2) (F m) := by
  have all (i : ℕ) (hi : i ≤ m) : ContMDiff IM IY ∞ (F i) := by
    induction i with
    | zero => exact raw
    | succ i ih =>
      have lt : i < m := by omega
      rw [step i lt]
      exact (ih lt.le).add ((show ContDiff ℝ ∞ (fun v : Y ↦ ((s : ℝ)*slope i) • v) from
        contDiff_id.const_smul _).contMDiff.comp (smooth i lt))
  intro j z hz
  have bound (k : ℕ) (hk : 1 ≤ k) (hk₂ : k ≤ 2) :
      ‖iteratedFDeriv ℝ (k+1) (nativePosition (F m ∘ ((A.chart j).symm : X → M)) (c j) s) z‖ ≤ 1/2 := by
    rw [← nativeReferenceMap_eq_centered_jet A c s (F m) (all m le_rfl) j z hz (k+1) (by omega),
      nativeReferenceMap_installed_jet A c s F P slope m step raw smooth j z hz (k+1)]
    have base := raw_firstArray_jet_share A c s (F 0) raw μ h hμ J graph j z hz k hk (by omega) 1 zero_le_one le_rfl
    simp only [one_pow,one_mul] at base
    have basePaid : (h/2)*μ ≤ 1/4 := (mul_le_of_le_one_right (by positivity) hμ1).trans (by linarith)
    have sums : (∑ i ∈ Finset.range m, ‖slope i • iteratedFDeriv ℝ (k+1)
        (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖) ≤ 1/4 := by
      apply (Finset.sum_le_sum (g := fun i ↦ |slope i| * referenceJetStageQuarter m (slope i)) ?_).trans
        (referenceJetStageQuarter_sum m slope)
      intro i hi
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (paid i (Finset.mem_range.mp hi) j z hz (k+1) (by omega) (by omega)) (abs_nonneg _)
    exact ((norm_add_le _ _).trans (add_le_add (base.trans basePaid) ((norm_sum_le _ _).trans sums))).trans
      (by norm_num)
  exact ⟨bound 1 (by omega) (by omega),bound 2 (by omega) (by omega)⟩

section Families
variable {Harm Channel : Type*} [Fintype L]

/-- A real native packet represents the complete consecutive difference at
the observed point. Every scalar, frame and derivative on this window is
the one whose material prices are supplied by the chosen leaf. -/
def StrongPositionObservation (S : L → StrongPositionMaterial n Harm Channel) (J : ℕ)
    (F G : M → Y) (μ : ℝ) (e : OpenPartialHomeomorph M X) (c : X) (s : Scale) (y : X) : Prop :=
  ∃ (l : L) (Q : Channel → Harm → ℝ) (d : X) (t : Scale) (w : StrongPositionWindow (S l) J Q d t),
    (∀ q ∈ (S l).channels, ∀ h ∈ (S l).terms, 0 ≤ Q q h) ∧ (s : ℝ) ≤ t ∧
    terminalObservation d t c s y ∈ w.observed ∧
    nativeInstallationDisplacement (G-F) e d t μ =ᶠ[𝓝 (terminalObservation d t c s y)] w.field

end Families

section TerminalWave
open Installation.TerminalMetricBudget Installation.NativeCircleJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.NewBatch09
variable {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy] {d : ℕ}

/-- Price the integrated masked four-mode position itself from the three
slow material arrays and their widths. The same assertion applies to the
tangential lift with its own labels and its own material prices. -/
private theorem exists_masked_position_price (J : ℕ) (φ : Label → X → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (inside : K ⊆ Ω) (smooth : ∀ l, ContDiffOn ℝ ∞ (φ l) Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : MainPacket Reg Label n d (criticalDim n)), p.phase = φ →
      ∀ (pr : PacketPrices Label) (c : X) (s : Scale) (O S : Set X) (t : ℝ),
      (s : ℝ) ≤ 1 → t ≤ 1 → IsOpen O → S ⊆ O →
      MapsTo (fun z ↦ c + (s : ℝ) • z) O Ω → MapsTo (fun z ↦ c + (s : ℝ) • z) S K →
      pr.Valid p J Ω S c s t → JetBudget (J+1) nativeScale O S (p.position c s) (B*pr.total) := by
  classical
  choose cost hc use using fun l ↦
    ThirdBatch07.MaskedFourModeFinitePosition.exists_masked_fourModePrimitive_finite_position_budget
      (d := d) (N := criticalDim n) J (φ l) K Ω hK hΩ inside (smooth l)
  let B := 1 + ∑ l, cost l
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ ↦ (hc l).le)
  have lower (l : Label) : cost l ≤ B :=
    (Finset.single_le_sum (fun l _ ↦ (hc l).le) (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨B,hB,?_⟩
  intro p phase pr c s O S t hs ht openO obs mat comp valid
  let point := fun y : X ↦ c + (s : ℝ) • y
  let field := fun l y ↦ p.mask l (point y) • p.transport l (point y)
    (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (p.accel l (point y)).1 (p.accel l (point y)).2 (nativePhase (p.phase l) c s y))
  let budget := fun l ↦ pr.mask l * pr.transport l * pr.accel l
  have order_eq : TerminalFourierData.harmonicOrder = (fun i : Fin 2 => (i.val : ℤ) + 1) := rfl
  have width (r : Scale) (h : (s : ℝ)/(r : ℝ) ≤ t) : (s : ℝ) ≤ r := by
    simpa only [one_mul] using (div_le_iff₀ r.property).mp (h.trans ht)
  have rows (l : Label) : JetBudget (J+1) nativeScale O S (field l) (B*budget l) := by
    have u := use l (pr.mask l) (pr.transport l) (pr.accel l) c s (pr.rMask l) (pr.rTransport l)
      (pr.rAccel l) hs (width _ (valid.widths l).1) (width _ (valid.widths l).2.1)
      (width _ (valid.widths l).2.2) O S (p.mask l) (p.transport l) (p.accel l)
      openO obs mat comp (valid.masks l) (valid.transports l) (valid.accelerations l) 0
    have paid : JetBudget (J+1) nativeScale O S (field l) (cost l*pr.mask l*pr.transport l*pr.accel l) := by
      simpa only [field,point,phase,order_eq,zero_add] using u
    apply JetBudget.le paid
    calc
      _ ≤ B*pr.mask l*pr.transport l*pr.accel l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (lower l) (valid.masks l).2.1) (valid.transports l).2.1)
            (valid.accelerations l).2.1
      _ = _ := by dsimp [budget]; ring
  change JetBudget (J+1) nativeScale O S (fun y ↦ ∑ l, field l y) (B*∑ l, budget l)
  rw [Finset.mul_sum]
  exact nativeJetBudget_finset_sum openO obs Finset.univ field _ (fun l _ ↦ rows l)

/-- A signed occurrence is one harmonic coefficient times the actual
donor column. Its price is independent of the late higher coefficient
price Q, because Q controls the ratio of the two real widths. -/
private theorem exists_signed_column_price (J : ℕ) (φ : X → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (inside : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (value col : ℝ) (hv : 0 ≤ value) (hc : 0 ≤ col) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : X) (s r : Scale) (O S : Set X) (q : X → ℝ) (f : X → Y)
      (sinTag : Bool) (Q : ℝ), 0 ≤ Q → (s : ℝ) ≤ 1 → (s : ℝ)/(r : ℝ) ≤ (1+Q)⁻¹ →
      IsOpen O → S ⊆ O → MapsTo (fun y ↦ d + (s : ℝ) • y) O Ω → MapsTo (fun y ↦ d + (s : ℝ) • y) S K →
      ContDiffOn ℝ (J+1 : ℕ) q Ω → (∀ z ∈ (fun y ↦ d + (s : ℝ) • y) '' S, |q z| ≤ value) →
      (∀ k, 1 ≤ k → k ≤ J+1 → ∀ z ∈ (fun y ↦ d + (s : ℝ) • y) '' S, (r : ℝ)^k * ‖iteratedFDeriv ℝ k q z‖ ≤ Q) →
      JetBudget (J+1) nativeScale O S f col →
      JetBudget (J+1) nativeScale O S (fun y ↦
        (q (d + (s : ℝ) • y) * (if sinTag then Real.sin (nativePhase φ d s y)
          else Real.cos (nativePhase φ d s y))) • f y) B := by
  classical
  obtain ⟨B,hB,receipt⟩ := _root_.CriticalEmbedding.Endpoint.exists_native_strong_frame_budget (N := criticalDim n) J
    (Finset.univ : Finset Unit) (Finset.univ : Finset Unit) (fun _ ↦ φ) K Ω hK hΩ inside
    (fun _ _ ↦ hφ) (fun _ ↦ value) (fun _ _ ↦ hv) (fun _ ↦ col) (fun _ _ ↦ hc)
  refine ⟨B,hB,?_⟩
  intro d s r O S q f tag Q hQ hs ratio hO hS mat comp reg val deriv frame
  obtain ⟨δ,_,formula,_,use⟩ := receipt (fun _ _ ↦ Q) (fun _ _ _ _ ↦ hQ)
  have hδ : δ = (1+Q)⁻¹ := by simpa using formula
  let angle : ℝ := if tag then -(Real.pi/2) else 0
  have got := use d s (fun _ ↦ r) hs (fun _ _ ↦ by rw [hδ]; exact ratio) O S (fun _ _ ↦ q) (fun _ _ ↦ angle)
    (fun _ ↦ f) hO hS mat comp (fun _ _ _ _ ↦ reg) (fun _ _ _ _ ↦ val)
    (fun _ _ _ _ ↦ deriv) (fun _ _ ↦ frame)
  have harmonic (x : ℝ) :
      Real.cos (angle + x) = if tag then Real.sin x else Real.cos x := by
    cases tag
    · change Real.cos (0 + x) = Real.cos x
      rw [zero_add]
    · change Real.cos (-(Real.pi/2) + x) = Real.sin x
      rw [add_comm, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  have packet :
      _root_.CriticalEmbedding.Endpoint.nativeStrongFramePacket (Finset.univ : Finset Unit)
        (Finset.univ : Finset Unit) (fun _ => φ) (fun _ _ => q) (fun _ _ => angle) (fun _ => f) d s =
        fun y => (q (d + (s:ℝ) • y) *
          (if tag then Real.sin (nativePhase φ d s y) else Real.cos (nativePhase φ d s y))) • f y := by
    funext y
    simp [_root_.CriticalEmbedding.Endpoint.nativeStrongFramePacket,
      _root_.CriticalEmbedding.Endpoint.nativeStrongCoefficient,harmonic]
  rw [← packet]
  exact got

/-- The high-order inputs used for the position calculation. The order for
these data can exceed that needed by the metric and shape calculation. -/
structure TerminalPositionInputs (w : Window Reg Label Donor Copy n d (criticalDim n)) (J : ℕ)
    (K Ω : Set X) (value : MainPacket.Event Label d → ℝ) : Prop where
  openDomain : IsOpen w.domain
  observed : w.observations ⊆ w.domain
  material : MapsTo w.point w.domain Ω
  compactMaterial : MapsTo w.point w.observations K
  scale_le : (w.scale : ℝ) ≤ 1
  μ_pos : 0 < w.μ
  μ_le : w.μ ≤ 1
  C_ge : 1 ≤ w.C
  t_le : w.t ≤ 1
  regularMain : w.mainPrices.Valid w.main J Ω w.observations w.center w.scale w.t
  regularTangent : w.tangentPrices.Valid w.tangent J Ω w.observations w.center w.scale w.t
  regularDonor : ∀ j, ContDiffOn ℝ (J+1 : ℕ) (w.donorColumn j) w.domain
  donorUnit : ∀ j y, y ∈ w.observations → ‖w.donorColumn j y‖ ≤ 1
  nonnegColumn : ∀ j, 0 ≤ w.columnPrice j
  slowColumn : ∀ j, positiveJets J w.observations (w.donorColumn j) (w.t*w.columnPrice j)
  regularAmplitude : ∀ e, ContDiffOn ℝ (J+1 : ℕ) (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) Ω
  boundedAmplitude : ∀ e z, z ∈ w.point '' w.observations →
    |w.plan.slowCharge (w.main.amplitude w.receiverSize) e z| ≤ value e.1
  positiveAmplitudePrice : ∀ e, 0 ≤ w.amplitudePrice e
  slowAmplitude : ∀ e k, 1 ≤ k → k ≤ J+1 → ∀ z ∈ w.point '' w.observations,
    (w.amplitudeWidth e : ℝ)^k * ‖iteratedFDeriv ℝ k (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) z‖ ≤ w.amplitudePrice e
  amplitudeRatio : ∀ e, (w.scale : ℝ)/(w.amplitudeWidth e : ℝ) ≤ (1+w.amplitudePrice e)⁻¹

theorem TerminalPositionInputs.of_valid {w : Window Reg Label Donor Copy n d (criticalDim n)} {J : ℕ}
    {K Ω : Set X} {value : MainPacket.Event Label d → ℝ} (v : w.Valid J K Ω value) :
    TerminalPositionInputs w J K Ω value :=
  ⟨v.openDomain,v.observed,v.material,v.compactMaterial,v.scale_le,v.μ_pos,v.μ_le,v.C_ge,v.t_le,
    v.regularMain,v.regularTangent,v.regularDonor,v.donorUnit,v.nonnegColumn,v.slowColumn,
    v.regularAmplitude,v.boundedAmplitude,v.positiveAmplitudePrice,v.slowAmplitude,v.amplitudeRatio⟩

/-- A single absolute price for the *entire* divided physical terminal
position. Main, named donor and tangential positions all come from w.Z.
The term involving the tangent lift retains one power of the actual μ
after division. The history class is held before this price is selected. -/
theorem exists_terminal_divided_position_price (J : ℕ) (φ : Label → X → ℝ)
    (ψ : MainPacket.Event Label d → X → ℝ) (value : MainPacket.Event Label d → ℝ)
    (K Ω : Set X) (hK : IsCompact K) (hΩ : IsOpen Ω) (inside : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω)
    (hv : ∀ o, 0 ≤ value o) (hist : HistoryPrices) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : Window Reg Label Donor Copy n d (criticalDim n),
      w.main.phase = φ → w.main.eventPhase = ψ → TerminalPositionInputs w J K Ω value → hist.Covers w →
      JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B := by
  classical
  obtain ⟨Bm,hm,getM⟩ := exists_masked_position_price (Reg := Reg) (d := d) J φ K Ω hK hΩ inside hφ
  obtain ⟨Bt,ht,getT⟩ := exists_masked_position_price (Reg := Reg) (d := n) J ψ K Ω hK hΩ inside hψ
  let col := 1 + (hist.columnPositive : ℝ)
  have hcol : 0 ≤ col := by dsimp [col]; positivity
  choose price hprice receipt using fun o ↦ exists_signed_column_price J (ψ o) K Ω hK hΩ inside
    (hψ o) (value o) col (hv o) hcol
  let Bstrong := ∑ o : MainPacket.Event Label d, ∑ _g : Copy, (5 : ℝ)*price o
  have hsprice : 0 ≤ Bstrong := Finset.sum_nonneg (fun o _ ↦ Finset.sum_nonneg (fun _ _ ↦
    mul_nonneg (by norm_num) (hprice o).le))
  let B := 1 + (Bm*hist.main + Bstrong + Bt*hist.tangent)
  have hb : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,hb,?_⟩
  intro w ph pe v cov
  have main := getM w.main ph w.mainPrices w.center w.scale w.domain w.observations w.t
    v.scale_le v.t_le v.openDomain v.observed v.material v.compactMaterial v.regularMain
  have tangent := getT w.tangent pe w.tangentPrices w.center w.scale w.domain w.observations w.t
    v.scale_le v.t_le v.openDomain v.observed v.material v.compactMaterial v.regularTangent
  have column (j : Donor) : JetBudget (J+1) nativeScale w.domain w.observations (w.donorColumn j) col := by
    refine ⟨v.regularDonor j,hcol,?_⟩
    intro k hk y hy
    simp only [nativeScale,one_pow,one_mul]
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]; exact (v.donorUnit j y hy).trans (le_add_of_nonneg_right hist.columnPositive.property)
    | succ k =>
      have p := (v.slowColumn j).2 k (by omega) y hy
      have e : w.t*w.columnPrice j ≤ w.columnPrice j := mul_le_of_le_one_left (v.nonnegColumn j) v.t_le
      exact p.trans (e.trans ((cov.2.2.2.1 j).trans (by dsimp [col]; linarith)))
  let field (e : w.plan.Entry) (y : X) := (w.plan.slowCharge (w.main.amplitude w.receiverSize) e (w.point y) *
    w.main.carrier e.1 w.center w.scale y) • w.donorColumn (w.plan.payName e) y
  have atom (e : w.plan.Entry) : JetBudget (J+1) nativeScale w.domain w.observations (field e) (price e.1) := by
    have u := receipt e.1 w.center w.scale (w.amplitudeWidth e) w.domain w.observations
      (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) (w.donorColumn (w.plan.payName e))
      (MainPacket.eventSine e.1) (w.amplitudePrice e) (v.positiveAmplitudePrice e) v.scale_le
      (v.amplitudeRatio e) v.openDomain v.observed v.material v.compactMaterial
      (v.regularAmplitude e) (v.boundedAmplitude e) (v.slowAmplitude e) (column (w.plan.payName e))
    rw [← pe] at u
    exact u
  have donors := nativeJetBudget_finset_sum v.openDomain v.observed Finset.univ field
    (fun e ↦ price e.1) (fun e _ ↦ atom e)
  have priceCap : (∑ e : w.plan.Entry, price e.1) ≤ Bstrong := by
    change (∑ e : w.plan.Entry, price e.1) ≤ ∑ o, ∑ _g : Copy, (5 : ℝ)*price o
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro o _
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro g _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have count : (w.plan.scheme o g).count ≤ 5 := by cases w.plan.scheme o g <;> simp [Funding.count]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (hprice o).le
  have same : packetPosition Finset.univ w.b w.donorColumn = fun y ↦ ∑ e, field e y := by
    funext y
    change (∑ j : Donor, (∑ e : w.plan.Entry, if w.plan.payName e = j then
      w.plan.slowCharge (w.main.amplitude w.receiverSize) e (w.point y) *
        w.main.carrier e.1 w.center w.scale y else 0) • w.donorColumn j y) = _
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    calc
      _ = ∑ j : Donor, if w.plan.payName e = j then field e y else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases name : w.plan.payName e = j
        · subst j; simp [field]
        · simp [name]
      _ = _ := by simp
  have donor : JetBudget (J+1) nativeScale w.domain w.observations
      (packetPosition Finset.univ w.b w.donorColumn) Bstrong := by rw [same]; exact JetBudget.le donors priceCap
  have split : w.μ⁻¹ • w.Z = w.main.position w.center w.scale +
      (2*w.C)⁻¹ • packetPosition Finset.univ w.b w.donorColumn + w.μ • w.tangent.position w.center w.scale := by
    change w.μ⁻¹ • (w.μ • _ + (w.μ/(2*w.C)) • _ + w.μ^2 • _) = _
    rw [smul_add,smul_add,smul_smul,inv_mul_cancel₀ v.μ_pos.ne',one_smul,smul_smul,smul_smul,
      show w.μ⁻¹*(w.μ/(2*w.C)) = (2*w.C)⁻¹ by rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ v.μ_pos.ne',one_mul],
      show w.μ⁻¹*w.μ^2 = w.μ by field_simp [v.μ_pos.ne']]
  have invNonneg : 0 ≤ (2*w.C)⁻¹ := inv_nonneg.mpr (by linarith [v.C_ge])
  have invSmall : (2*w.C)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith [v.C_ge] : 0 < 2*w.C)).mpr
    (by linarith [v.C_ge])
  rw [split]
  apply JetBudget.le (JetBudget.add v.openDomain v.observed (JetBudget.add v.openDomain v.observed main
    (JetBudget.const_smul v.openDomain v.observed (2*w.C)⁻¹ donor))
    (JetBudget.const_smul v.openDomain v.observed w.μ tangent))
  rw [abs_of_nonneg invNonneg,abs_of_pos v.μ_pos]
  have m' := mul_le_mul_of_nonneg_left cov.1 hm.le
  have t' := mul_le_mul_of_nonneg_left cov.2.1 ht.le
  have d' := mul_le_of_le_one_left hsprice invSmall
  have l' := mul_le_of_le_one_left tangent.2.1 v.μ_le
  dsimp only [B]
  linarith

end TerminalWave

section InstalledTerminal
open Installation.TerminalMetricBudget
variable {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy] {d : ℕ}
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

/-- Recover the whole normalized map difference from the same old and new
positions used to read the stage debit. The basepoint shift is an explicitly
constant vector and drops out of every positive derivative. -/
theorem TerminalStageReading.position_eqOn
    {w : Window Reg Label Donor Copy n d (criticalDim n)} {F : ℕ → M → Y} {H : ℕ → Debit}
    {slope : ℕ → ℝ} {i : ℕ} {debit : X → X → X → ℝ} {e : OpenPartialHomeomorph M X}
    (r : TerminalStageReading w debit F H slope i e) :
    ∃ b : Y, EqOn (nativeInstallationDisplacement (F (i+1)-F i) e w.center w.scale (slope i))
      (fun y ↦ w.μ⁻¹ • w.Z y + b) w.domain := by
  obtain ⟨off,next⟩ := r.newPosition
  let b₀ := (((w.scale : ℝ)*w.μ)⁻¹) • ((F (i+1)-F i) (e.symm w.center))
  refine ⟨b₀ - w.μ⁻¹ • off,?_⟩
  intro y hy
  have center : nativeInstallationDisplacement (F (i+1)-F i) e w.center w.scale (slope i) y =
      w.μ⁻¹ • (nativePosition (F (i+1) ∘ (e.symm : X → M)) w.center w.scale y -
        nativePosition (F i ∘ (e.symm : X → M)) w.center w.scale y) + b₀ := by
    rw [r.strength]
    change (((w.scale : ℝ)*w.μ)⁻¹) • (F (i+1) (e.symm (w.point y)) - F i (e.symm (w.point y))) =
      w.μ⁻¹ • ((w.scale : ℝ)⁻¹ • (F (i+1) (e.symm (w.point y)) - F (i+1) (e.symm w.center)) -
        (w.scale : ℝ)⁻¹ • (F i (e.symm (w.point y)) - F i (e.symm w.center))) +
      (((w.scale : ℝ)*w.μ)⁻¹) • (F (i+1) (e.symm w.center) - F i (e.symm w.center))
    simp only [mul_inv_rev,smul_sub,smul_smul]
    abel
  rw [center,next hy,r.old hy]
  simp only [Pi.add_apply,smul_sub,smul_add]
  abel

theorem TerminalStageReading.position_jet {w : Window Reg Label Donor Copy n d (criticalDim n)}
    {F P : ℕ → M → Y} {H : ℕ → Debit} {slope : ℕ → ℝ} {i J : ℕ}
    {debit : X → X → X → ℝ} {e : OpenPartialHomeomorph M X}
    (r : TerminalStageReading w debit F H slope i e) (hμ : w.μ ≠ 0) {B : ℝ}
    (openO : IsOpen w.domain) (obs : w.observations ⊆ w.domain)
    (cost : JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B)
    (c : X) (s : Scale) (step : F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (size : (s : ℝ) ≤ w.scale) (y : X) (seen : terminalObservation w.center w.scale c s y ∈ w.observations)
    (k : ℕ) (hk : k ≤ J) :
    ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((nativeChart e c s).symm : X → M)) y‖ ≤ B := by
  let z := terminalObservation w.center w.scale c s y
  let q := w.μ⁻¹ • w.Z
  obtain ⟨b,same⟩ := r.position_eqOn
  have jet : ContDiffAt ℝ (k+1 : ℕ) q z :=
    (cost.1.contDiffAt (openO.mem_nhds (obs seen))).of_le (by exact_mod_cast Nat.add_le_add_right hk 1)
  have germ : nativeInstallationDisplacement (F (i+1)-F i) e w.center w.scale (slope i) =ᶠ[𝓝 z]
      q + fun _ ↦ b := same.eventuallyEq_of_mem (openO.mem_nhds (obs seen))
  have hσ : slope i ≠ 0 := by rw [r.strength]; exact hμ
  rw [installationDisplacement_jet_at_receiving_scale (F i) (F (i+1)) (P i) e c w.center s w.scale
    hσ step (q + fun _ ↦ b) y k germ (jet.add contDiffAt_const),
    iteratedFDeriv_add_apply jet contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : k+1 ≠ 0) b,
    Pi.zero_apply,add_zero]
  have scale : (s : ℝ)/(w.scale : ℝ) ≤ 1 := (div_le_iff₀ w.scale.property).mpr (by simpa using size)
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (div_nonneg s.property.le w.scale.property.le) scale)).trans
  simpa only [nativeScale,one_pow,one_mul] using cost.2.2 (k+1) (by omega) z seen

end InstalledTerminal

section Final
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket
variable {Ord Res Ax Mode Site Reg Donor Copy Harm Channel Leaves : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype L] [Fintype Leaves]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

/-- The metric window and its centered map identities may be reused at the
higher position order with only the corresponding extra component rows. -/
def TerminalPositionObservation (T : L → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l)) (hist : L → HistoryPrices)
    (g J : ℕ) (C a : ℝ) (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ)
    (i : ℕ) (e : OpenPartialHomeomorph M X) (c : X) (s : Scale) (z : X) : Prop :=
  ∃ (l : L) (w : Window Reg (Label (data l)) Donor Copy n (criticalDim n) (criticalDim n)),
    Nonempty (FourPartEntryWindow (S l) g C (hist l) w a) ∧
    TerminalPositionInputs w J (S l).compact (S l).openSet (S l).initial ∧
    TerminalStageReading w (terminalDebit (T l) (data l) a) F «D» slope i e ∧
    (s : ℝ) ≤ w.scale ∧ terminalObservation w.center w.scale c s z ∈ w.observations

/-- For the already held metric price class, intersect the metric cap with
the true finite position prices. Each observed operation uses either a native
transported strong frame or the full main/donor/tangential terminal update.
The conclusion pays the quarter rows in all orders through J, as well as the
absolute reference bound 1/2 independently of the resulting material scale. -/
theorem exists_terminal_reference_quarters_and_low (A : BufferedScalarAtlas «ι» n M)
    (T : L → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l)) (hist : L → HistoryPrices)
    (strong : Leaves → StrongPositionMaterial n Harm Channel) (g J m : ℕ) (hJ : 2 ≤ J)
    (C rFinal : ℝ) (hf : 0 < rFinal) (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i) {metricCap : ℝ} (cap : 0 < metricCap) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ metricCap ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ (c : «ι» → X) (s : Scale) (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ),
      (∀ i < m, slope i = a*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∨
        TerminalPositionObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist g J C a F «D» slope
          i (A.chart j) (c j) s z) →
      ∀ h ε : ℝ, 0 < h → h ≤ 1/2 → 0 < ε →
      ContMDiff IM IY ∞ (F 0) → (∀ i < m, ContMDiff IM IY ∞ (P i)) →
      NativeSourcePositiveJets A (F 0) (a*rFinal) h (J+1) s →
        (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ J →
          (h^ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
            referenceJetStageQuarter m (slope i)) ∧ NativeReferenceSecondThird A c s (1/2) (F m) := by
  classical
  choose priceS posS useS using fun l ↦ (strong l).exists_price J
  choose priceT posT useT using fun l ↦ exists_terminal_divided_position_price
    (Reg := Reg) (Donor := Donor) (Copy := Copy) J (materialPhase (T l) (data l))
    (materialEventPhase (T l) (data l)) (S l).initial (S l).compact (S l).openSet
    (S l).isCompact (S l).isOpen (S l).included (S l).phases (S l).eventPhases (S l).ceiling (hist l)
  let B := (∑ l, priceS l) + ∑ l, priceT l
  have hsums : 0 ≤ ∑ l, priceS l := Finset.sum_nonneg (fun l _ ↦ (posS l).le)
  have hsumt : 0 ≤ ∑ l, priceT l := Finset.sum_nonneg (fun l _ ↦ (posT l).le)
  obtain ⟨a₀,ha₀,hcap,pay⟩ := exists_referenceJet_quarter_cap m ratio hr B (add_nonneg hsums hsumt) metricCap cap
  refine ⟨min a₀ (1/rFinal),lt_min ha₀ (one_div_pos.mpr hf),(min_le_left _ _).trans hcap,?_⟩
  intro a ha hac c s F P «D» slope str step wave h ε hp hhalf hε raw smooth graph
  have hμ1 : a*rFinal ≤ 1 := (le_div_iff₀ hf).mp (hac.trans (min_le_right _ _))
  have row (i : ℕ) (hi : i < m) (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) (k : ℕ) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤ referenceJetStageQuarter m (slope i) := by
    apply le_trans (b := B) ?_ (by rw [str i hi]; exact pay a ha (hac.trans (min_le_left _ _)) i hi)
    rcases wave i hi j z hz with strongObs | full
    · obtain ⟨l,Q,d,t,w,hQ,size,seen,germ⟩ := strongObs
      have jet := useS l Q hQ d t w
      have reg := (jet.1.contDiffAt (w.openBuffer.mem_nhds (w.inside seen))).of_le
        (show ((k+1 : ℕ) : ℕ∞ω) ≤ (J+1 : ℕ) by exact_mod_cast Nat.add_le_add_right hk 1)
      have hσ : slope i ≠ 0 := by rw [str i hi]; exact (mul_pos ha (hr i hi)).ne'
      rw [installationDisplacement_jet_at_receiving_scale (F i) (F (i+1)) (P i) (A.chart j)
        (c j) d s t hσ (step i hi) w.field z k germ reg]
      have small : (s : ℝ)/(t : ℝ) ≤ 1 := (div_le_iff₀ t.property).mpr (by simpa using size)
      apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (div_nonneg s.property.le t.property.le) small)).trans
      have bound : ‖iteratedFDeriv ℝ (k+1) w.field (terminalObservation d t (c j) s z)‖ ≤ priceS l := by
        simpa only [nativeScale,one_pow,one_mul] using jet.2.2 (k+1) (by omega) _ seen
      exact bound.trans ((Finset.single_le_sum (fun l _ ↦ (posS l).le) (Finset.mem_univ l)).trans
        (le_add_of_nonneg_right hsumt))
    · obtain ⟨l,w,⟨geo⟩,high,realized,size,seen⟩ := full
      have ph : w.main.phase = materialPhase (T l) (data l) := by
        rw [geo.actual]; funext o x; cases o <;> rfl
      have pe : w.main.eventPhase = materialEventPhase (T l) (data l) := by
        rw [geo.actual]; funext o x; cases o <;> rfl
      have jets := useT l w ph pe high geo.covered
      exact (realized.position_jet high.μ_pos.ne' high.openDomain high.observed jets (c j) s (step i hi)
        size z seen k hk).trans ((Finset.single_le_sum (fun l _ ↦ (posT l).le) (Finset.mem_univ l)).trans
          (le_add_of_nonneg_left hsums))
  constructor
  · intro i hi j z hz k _ hk
    have one := Real.rpow_le_one hp.le (hhalf.trans (by norm_num)) hε.le
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.rpow_nonneg hp.le _) one)).trans (row i hi j z hz k hk)
  · apply nativeReferenceSecondThird_of_stage_quarters A c s F P slope m (J+1) (by omega) step raw smooth
      (a*rFinal) h (mul_pos ha hf) hμ1 hp.le hhalf graph
    intro i hi j z hz k hk hmax
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact row i hi j z hz v (by omega)

/-- One window on the true terminal update supplies both the metric-grade
shape estimate and the extra position-grade rows. -/
def JointTerminalObservation (T : L → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l)) (hist : L → HistoryPrices)
    (g J : ℕ) (C δ a : ℝ) (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ)
    (i : ℕ) (e : OpenPartialHomeomorph M X) (c : X) (s : Scale) (z : X) : Prop :=
  ∃ (l : L) (w : Window Reg (Label (data l)) Donor Copy n (criticalDim n) (criticalDim n)),
    Nonempty (FourPartEntryWindow (S l) g C (hist l) w a) ∧
    TerminalPositionInputs w J (S l).compact (S l).openSet (S l).initial ∧ w.eOld ≤ δ ∧ w.t ≤ δ ∧
    TerminalStageReading w (terminalDebit (T l) (data l) a) F «D» slope i e ∧
    (s : ℝ) ≤ w.scale ∧ terminalObservation w.center w.scale c s z ∈ w.observations

/-- Fix the correction-source order before choosing the metric and waveform
prices. The common amplitude then pays all actual installation increments
through this order, along with the absolute second and third reference jets.
The same maps and radius supply the physical entrance. -/
theorem exists_waveform_terminal_entrance_at_order (A : BufferedScalarAtlas «ι» n M) (blocks : ℕ → TransferBlock)
    (J : ℕ) (hgrade : (blocks 1).grade ≤ J) (hJ : 2 ≤ J)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ j, 0 < analytic j)
    (T : L → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) {rFinal : ℝ} (hf : 0 < rFinal) (ht : ∀ l, 0 < (data l).terminalRatio)
    (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i) :
    let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : L → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ strong : Leaves → StrongPositionMaterial n Harm Channel, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (hn : 7 ≤ n) (g g' : Reference.Draft.Metric n M)
      (b : M → E (2*n+1)) (δgraph : ℝ) (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
      PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
      (blocks 0).grade ≤ (blocks 1).grade+1 →
      ∀ (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1),
      RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a*rFinal) h₀ (J+1) s →
      ∀ (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ),
      F 0 = initialCriticalGraph hn δgraph u b →
      (∀ i < m, slope i = a*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
      (∀ i < m, ContMDiff IM IY ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        JointTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist (blocks 0).grade J C δ a F «D» slope
          i (A.chart j) (c j) s z ∨
        StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
        let Z := ((s : ℝ)*slope i) • P i
        ∀ k ≤ (blocks 0).grade,
          ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
            (a*rFinal)^2 * ((h₀/4)/((m:ℝ)+1)) ∧
          ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
            nativeInstallationDebit («D» i) (A.chart j) (c j) s) z‖ ≤ (a*rFinal)^2 * ((h₀/4)/((m:ℝ)+1))) →
      TerminalInstallationEntrance A blocks analytic ρ hρ ha g (F m) (a*rFinal) c s hs ∧
      NativeReferenceSecondThird A c s (1/2) (F m) ∧
      ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ J →
        (h₀^(blocks 0).ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
          referenceJetStageQuarter m (slope i) := by
  intro h₀
  have paid := _root_.CriticalEmbedding.Convergence.exists_physicalTerminalEntry
    (n := n) (M := M) (W := «W») (Donor := Donor) (Copy := Copy) A blocks analytic ρ hρ ha
    T data S m hf ht
  dsimp only at paid
  obtain ⟨C,hC,metric⟩ := paid
  refine ⟨C,hC,?_⟩
  intro hist
  obtain ⟨δ,hδ,hδ1,metricCap,hcap,entrance⟩ := metric hist
  refine ⟨δ,hδ,hδ1,?_⟩
  intro strong
  obtain ⟨a₀,ha₀,cap,compute⟩ := exists_terminal_reference_quarters_and_low (W := «W») (Donor := Donor) (Copy := Copy)
    A T data S hist strong (blocks 0).grade J m hJ C rFinal hf ratio hr hcap
  refine ⟨a₀,ha₀,?_⟩
  intro a apos acap hn g g' b δgraph f fRef u H Cgraph aGraph η source grade c s hs native F P «D» slope start
    str step split smooth hD windows
  have hp := physicalInitialAmplitude_spec A blocks analytic ρ hρ ha
  have raw : ContMDiff IM IY ∞ (F 0) := by rw [start]; exact source.raw.graphSmooth
  have graph : NativeSourcePositiveJets A (F 0) (a*rFinal) h₀ (J+1) s := by rw [start]; exact native.graphJets
  have posWaves : ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
      StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∨
      TerminalPositionObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist (blocks 0).grade J C a F «D» slope
        i (A.chart j) (c j) s z := by
    intro i hi j z hz
    rcases windows i hi j z hz with full | rest
    · obtain ⟨l,w,geo,high,_,_,read,size,seen⟩ := full
      exact Or.inr ⟨l,w,geo,high,read,size,seen⟩
    · exact Or.inl rest.1
  obtain ⟨quarters,low⟩ := compute a apos acap c s F P «D» slope str step posWaves h₀ (blocks 0).ε
    hp.1 hp.2.1 (blocks 0).ε_pos raw smooth graph
  have lower : (blocks 1).grade+1 ≤ J+1 := Nat.add_le_add_right hgrade 1
  have lowNative : RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b)
      (a*rFinal) h₀ ((blocks 1).grade+1) s :=
    ⟨⟨fun j d r size z hz k hk ↦ native.horizontal.tensor j d r size z hz k (hk.trans lower),
        fun j d r size z hz k hk hi ↦ native.horizontal.horizontal j d r size z hz k hk (hi.trans lower)⟩,
      fun j d r size z hz k hk hi ↦ native.referenceJets j d r size z hz k hk (hi.trans lower),
      fun j d r size z hz k hk hi ↦ native.graphJets j d r size z hz k hk (hi.trans lower)⟩
  refine ⟨entrance a apos (acap.trans cap) hn g g' b δgraph f fRef u H Cgraph aGraph η source grade c s hs
    lowNative F P «D» slope start step split (fun i hi ↦ by rw [str i hi]; exact mul_pos apos (hr i hi))
    smooth hD ?_ (fun i hi j z hz k hk hi' ↦ quarters i hi j z hz k hk (hi'.trans hgrade)),low,quarters⟩
  intro i hi j z hz
  rcases windows i hi j z hz with full | prev
  · obtain ⟨l,w,geo,_,he,ht',read,size,seen⟩ := full
    exact Or.inl ⟨l,w,geo,he,ht',read,size,seen⟩
  · exact Or.inr prev.2

/-- The same amplitude, installation and radius enter both the scheduling
class and the stronger analytic class. The raw graph supplies its jets
through the order needed by the correction source. The actual waveform
supplies every later position row, including the absolute low rows. -/
theorem exists_waveform_terminal_entrance (A : BufferedScalarAtlas «ι» n M) (blocks : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ j, 0 < analytic j)
    (T : L → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) {rFinal : ℝ} (hf : 0 < rFinal) (ht : ∀ l, 0 < (data l).terminalRatio)
    (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i) :
    let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
    let J := (blocks 1).grade+3
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : L → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ strong : Leaves → StrongPositionMaterial n Harm Channel, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (hn : 7 ≤ n) (g g' : Reference.Draft.Metric n M)
      (b : M → E (2*n+1)) (δgraph : ℝ) (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
      PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
      (blocks 0).grade ≤ (blocks 1).grade+1 →
      ∀ (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1),
      RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a*rFinal) h₀ (J+1) s →
      ∀ (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ),
      F 0 = initialCriticalGraph hn δgraph u b →
      (∀ i < m, slope i = a*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
      (∀ i < m, ContMDiff IM IY ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        JointTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist (blocks 0).grade J C δ a F «D» slope
          i (A.chart j) (c j) s z ∨
        StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
        let Z := ((s : ℝ)*slope i) • P i
        ∀ k ≤ (blocks 0).grade,
          ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
            (a*rFinal)^2 * ((h₀/4)/((m:ℝ)+1)) ∧
          ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
            nativeInstallationDebit («D» i) (A.chart j) (c j) s) z‖ ≤ (a*rFinal)^2 * ((h₀/4)/((m:ℝ)+1))) →
      TerminalInstallationEntrance A blocks analytic ρ hρ ha g (F m) (a*rFinal) c s hs ∧
      NativeReferenceSecondThird A c s (1/2) (F m) ∧
      ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ J →
        (h₀^(blocks 0).ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
          referenceJetStageQuarter m (slope i) := by
  exact exists_waveform_terminal_entrance_at_order (W := «W») (Donor := Donor) (Copy := Copy)
    (Leaves := Leaves) (Harm := Harm) (Channel := Channel) A blocks ((blocks 1).grade+3)
    (by omega) (by omega) analytic ρ hρ ha T data S m hf ht ratio hr

end Final

#print axioms installationDisplacement_jet_at_receiving_scale
#print axioms exists_terminal_divided_position_price
#print axioms exists_terminal_reference_quarters_and_low
#print axioms exists_waveform_terminal_entrance_at_order
#print axioms exists_waveform_terminal_entrance

end CriticalEmbedding.Convergence
end

