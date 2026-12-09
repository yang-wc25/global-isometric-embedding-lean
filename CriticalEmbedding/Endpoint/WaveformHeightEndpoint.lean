import CriticalEmbedding.Endpoint.TerminalReferenceJets

/-!
# Height of the actual finite waveform installation

A terminal reading fixes the centred map up to a translation. An absolute
reading at one point of its material window pays this translation for
every position on that window. Strong windows already represent the full
map difference. Their width can depend on the material chart and observation.
A common upper width gives a single stage account without identifying local
widths. The installed reference, its height, the incoming correction reader
and the positive-jet budget all use the same finite history.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation
open Installation.DonorGramJets Installation.NativeAccelerationJets
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket

universe u v

variable {n d a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "MetricData" => Reference.Draft.Metric n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev waveformHeightDualSeminorm (d : ℕ) : SeminormedAddCommGroup (E d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E d) (F := ℝ)

attribute [local instance 2300] waveformHeightDualSeminorm

@[reducible] private local instance (priority := 2500) waveformHeightRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

private abbrev waveformHeightFormSeminorm (d : ℕ) : SeminormedAddCommGroup (ChartForm (E d)) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E d) (F := E d →L[ℝ] ℝ)

attribute [local instance 2300] waveformHeightFormSeminorm

section AbsolutePosition

variable {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- An absolute reading of the applied increment at one source point.
Its price is in divided position units and can be zero. -/
def TerminalWaveformAnchor (w : Window Reg Lab Donor Copy n d (criticalDim n))
    (F : ℕ → M → V) (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph M X) (fee : ℝ) : Prop :=
  ∃ z ∈ w.domain, ‖nativeInstallationDisplacement (F (i+1)-F i) e w.center w.scale (slope i) z -
      w.μ⁻¹ • w.Z z‖ ≤ fee

/-- An uncentred installation formula gives the zero-price anchor. Only
one physical equality is used, even for an extended observation set. -/
theorem terminalWaveformAnchor_of_applied_position {w : Window Reg Lab Donor Copy n d (criticalDim n)}
    {F : ℕ → M → V} {slope : ℕ → ℝ} {i : ℕ} {e : OpenPartialHomeomorph M X}
    (strength : slope i = w.μ) (z : X) (inside : z ∈ w.domain)
    (applied : F (i+1) (e.symm (w.point z)) = F i (e.symm (w.point z)) + (w.scale : ℝ) • w.Z z) :
    TerminalWaveformAnchor w F slope i e 0 := by
  refine ⟨z,inside,?_⟩
  change ‖(((w.scale : ℝ)*slope i)⁻¹) •
    (F (i+1) (e.symm (w.point z)) - F i (e.symm (w.point z))) - w.μ⁻¹ • w.Z z‖ ≤ 0
  rw [applied,add_sub_cancel_left,strength,smul_smul,mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ w.scale.property.ne',mul_one,sub_self,norm_zero]

/-- If the global amplitude-times-waveform operation has been performed,
one value of its own physical direction fixes the common translation.
The source width and the material width are allowed to differ. -/
theorem terminalWaveformAnchor_of_physical_operation {w : Window Reg Lab Donor Copy n d (criticalDim n)}
    {F P : ℕ → M → V} {slope : ℕ → ℝ} {i : ℕ} {e : OpenPartialHomeomorph M X}
    (s : Scale) (hμ : slope i ≠ 0) (strength : slope i = w.μ)
    (step : F (i+1) = F i + ((s : ℝ)*slope i) • P i) (z : X) (inside : z ∈ w.domain)
    (formula : P i (e.symm (w.point z)) =
      ((w.scale : ℝ)/((s : ℝ)*slope i)) • w.Z z) :
    TerminalWaveformAnchor w F slope i e 0 := by
  apply terminalWaveformAnchor_of_applied_position strength z inside
  rw [step]
  change F i (e.symm (w.point z)) + ((s : ℝ)*slope i) • P i (e.symm (w.point z)) = _
  rw [formula,smul_smul,show ((s : ℝ)*slope i)*((w.scale : ℝ)/((s : ℝ)*slope i)) = w.scale by
    field_simp [s.property.ne',hμ]]

/-- A common zero of the supported update and its recorded packet also
supplies the absolute anchor. Neither its position nor the centre need
belong to the observation set as long as the reading holds there. -/
theorem terminalWaveformAnchor_of_common_zero {w : Window Reg Lab Donor Copy n d (criticalDim n)}
    {F : ℕ → M → V} {slope : ℕ → ℝ} {i : ℕ} {e : OpenPartialHomeomorph M X}
    (strength : slope i = w.μ) (z : X) (inside : z ∈ w.domain)
    (unchanged : F (i+1) (e.symm (w.point z)) = F i (e.symm (w.point z))) (vanishes : w.Z z = 0) :
    TerminalWaveformAnchor w F slope i e 0 := by
  apply terminalWaveformAnchor_of_applied_position strength z inside
  simpa only [vanishes,smul_zero,add_zero] using unchanged

private theorem translated_waveform_germ {Z U : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {source packet : Z → U} {domain : Set Z} {y : Z} {B fee : ℝ}
    (around : domain ∈ 𝓝 y)
    (shift : ∃ b : U, EqOn source (fun z ↦ packet z + b) domain)
    (anchor : ∃ z ∈ domain, ‖source z - packet z‖ ≤ fee)
    (regular : ContDiffAt ℝ 1 packet y)
    (prices : ‖packet y‖ ≤ B ∧ ‖fderiv ℝ packet y‖ ≤ B) :
    ∃ f : Z → U, source =ᶠ[𝓝 y] f ∧ ContDiffAt ℝ 1 f y ∧
      ‖f y‖ ≤ B+fee ∧ ‖fderiv ℝ f y‖ ≤ B := by
  obtain ⟨b, same⟩ := shift
  obtain ⟨z, hz, paid⟩ := anchor
  have hb : ‖b‖ ≤ fee := by simpa only [same hz, add_sub_cancel_left] using paid
  refine ⟨fun z ↦ packet z + b, same.eventuallyEq_of_mem around,
    regular.add contDiffAt_const, (norm_add_le _ _).trans (add_le_add prices.1 hb), ?_⟩
  rw [((regular.differentiableAt (by simp)).hasFDerivAt.add_const b).fderiv]
  exact prices.2

/-- The unknown translation in the centred terminal reading is exactly
the disparity measured at the anchor. Its fee is charged only to the
value row; the derivative price remains the original waveform price. -/
theorem terminalWaveform_position_germ {w : Window Reg Lab Donor Copy n d (criticalDim n)}
    {F : ℕ → M → V} {H : ℕ → Debit} {slope : ℕ → ℝ} {i J : ℕ}
    {debit : X → X → X → ℝ} {e : OpenPartialHomeomorph M X}
    (reading : TerminalStageReading w debit F H slope i e) {fee B : ℝ}
    (anchor : TerminalWaveformAnchor w F slope i e fee) (openO : IsOpen w.domain)
    (inside : w.observations ⊆ w.domain) (y : X) (seen : y ∈ w.observations)
    (jets : JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B) :
    ∃ f : X → V, nativeInstallationDisplacement (F (i+1)-F i) e w.center w.scale (slope i) =ᶠ[𝓝 y] f ∧
      ContDiffAt ℝ 1 f y ∧ ‖f y‖ ≤ B+fee ∧ ‖fderiv ℝ f y‖ ≤ B := by
  let packet : X → V := w.μ⁻¹ • w.Z
  let source := nativeInstallationDisplacement (F (i+1)-F i) e w.center w.scale (slope i)
  have around : w.domain ∈ 𝓝 y := openO.mem_nhds (inside seen)
  have shifted : ∃ b : V, EqOn source (fun z ↦ packet z + b) w.domain :=
    reading.position_eqOn
  have paid : ‖packet y‖ ≤ B ∧ ‖fderiv ℝ packet y‖ ≤ B :=
    nativeJetBudget_value_derivative jets (by omega) seen
  have regular : ContDiffAt ℝ 1 packet y :=
    (jets.1.contDiffAt around).of_le (by exact_mod_cast (show 1 ≤ J+1 by omega))
  exact translated_waveform_germ around shifted anchor regular paid

end AbsolutePosition

/-- A buffered atlas observation through each physical point, at any
preselected common scale. This uses the actual partition and cutoff. -/
theorem exists_waveform_height_observation (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : Scale) (p : M) :
    ∃ j, p ∈ A.observationBody j ∧ p ∈ (A.chart j).source ∧
      (s : ℝ)⁻¹ • (A.chart j p - c j) ∈ A.observationSet c s j := by
  obtain ⟨j,pos⟩ := A.part.exists_pos_of_mem (mem_univ p)
  have supported : p ∈ tsupport (A.part j) := subset_tsupport _ pos.ne'
  have hsrc := A.subordinate j supported
  have one : A.cutoff j (A.chart j p) = 1 := A.plateau j p supported (Metric.mem_ball_self A.radius_pos)
  have observed := subset_tsupport (A.cutoff j) (one.trans_ne one_ne_zero)
  refine ⟨j,⟨A.chart j p,observed,(A.chart j).left_inv hsrc⟩,hsrc,?_⟩
  change (s : ℝ)⁻¹ • (A.chart j p - c j) ∈ tsupport (nativeOuterCutoff (A.cutoff j) (c j) s)
  rw [nativeOuterCutoff_tsupport]
  change c j + (s : ℝ) • ((s : ℝ)⁻¹ • (A.chart j p - c j)) ∈ tsupport (A.cutoff j)
  rwa [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul,
    show c j + (A.chart j p - c j) = A.chart j p by abel]

theorem waveform_source_sample (x c d : X) (s t : Scale) :
    terminalObservation d t c s ((s : ℝ)⁻¹ • (x-c)) = (t : ℝ)⁻¹ • (x-d) := by
  have cancel : ((s : ℝ)/(t : ℝ))*(s : ℝ)⁻¹ = (t : ℝ)⁻¹ := by field_simp [s.property.ne',t.property.ne']
  rw [terminalObservation,smul_smul,cancel,← smul_add]
  congr 1
  abel

/-- A pointwise source packet supplies the installation germ at a single
accounting width `r` shared by the stage. Passing from `t` to `r` multiplies
the value by `t/r`; the first derivative has width exponent zero. The
widths of different packet windows therefore need not agree. -/
def waveform_height_germ_of_native_packet (A : BufferedScalarAtlas «ι» n M) (f : M → V)
    (smooth : ContMDiff IM IV ∞ f) (i : «ι») (p : M) (member : p ∈ A.observationBody i)
    (d : X) (r t : Scale) (size : (t : ℝ) ≤ r) (μ : ℝ) (hμ : μ ≠ 0) (packet : X → V) (B : ℝ)
    (same : nativeInstallationDisplacement f (A.chart i) d t μ =ᶠ[𝓝 ((t : ℝ)⁻¹ • (A.chart i p - d))] packet)
    (regular : ContDiffAt ℝ 1 packet ((t : ℝ)⁻¹ • (A.chart i p-d)))
    (val : ‖packet ((t : ℝ)⁻¹ • (A.chart i p-d))‖ ≤ B)
    (der : ‖fderiv ℝ packet ((t : ℝ)⁻¹ • (A.chart i p-d))‖ ≤ B) :
    InstallationDisplacementGerm A f r μ B p := by
  let e := A.chart i
  let y := (r : ℝ)⁻¹ • (e p-d)
  let z := (t : ℝ)⁻¹ • (e p-d)
  let P : M → V := ((r : ℝ)*μ)⁻¹ • f
  have step : f = (0 : M → V) + ((r : ℝ)*μ) • P := by
    simp only [P,zero_add,smul_smul,mul_inv_cancel₀ (mul_ne_zero r.property.ne' hμ),one_smul]
  have point : terminalObservation d t d r y = z := waveform_source_sample (e p) d d r t
  have paired : nativeInstallationDisplacement (f-0) e d t μ =ᶠ[𝓝 (terminalObservation d t d r y)] packet := by
    simpa only [sub_zero,point] using same
  have reg : ContDiffAt ℝ (0+1 : ℕ) packet (terminalObservation d t d r y) := by rwa [point]
  have jet := installationDisplacement_jet_at_receiving_scale 0 f P e d d r t hμ step packet y 0 paired reg
  change ‖iteratedFDeriv ℝ 1 (P ∘ ((nativeChart e d r).symm : X → M)) y‖ =
    ((r : ℝ)/(t : ℝ))^0 * ‖iteratedFDeriv ℝ 1 packet (terminalObservation d t d r y)‖ at jet
  rw [pow_zero, one_mul, point, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at jet
  have recenter := congrFun (installationDisplacement_recenter 0 f P e d d r t hμ step) y
  change (P ∘ ((nativeChart e d r).symm : X → M)) y =
    ((t : ℝ)/(r : ℝ)) • nativeInstallationDisplacement (f-0) e d t μ (terminalObservation d t d r y) at recenter
  rw [sub_zero,point,same.eq_of_nhds] at recenter
  apply installationDisplacementGerm_of_coordinates A f smooth r μ B hμ p i member d
  · change ‖(P ∘ ((nativeChart e d r).symm : X → M)) y‖ ≤ B
    rw [recenter,norm_smul,Real.norm_of_nonneg (div_nonneg t.property.le r.property.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one r.property).mpr size)).trans val
  · change ‖fderiv ℝ (P ∘ ((nativeChart e d r).symm : X → M)) y‖ ≤ B
    exact jet.le.trans der

section Materials

variable {Ord Res Ax Mode Site Reg Donor Copy Labels Harm Channel Leaves : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Labels] [Fintype Leaves]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]

/-- The geometry, history and strength checks belong to the same terminal
window as the anchor. The anchor can be taken at any point of its domain.
-/
def AnchoredTerminalObservation (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (hist : Labels → HistoryPrices) (anchorFee : Labels → ℝ≥0)
    (g J : ℕ) (C δ a : ℝ) (F : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ)
    (i : ℕ) (e : OpenPartialHomeomorph M X) (c : X) (s : Scale) (z : X) : Prop :=
  ∃ (l : Labels) (w : Window Reg (Label (data l)) Donor Copy n (criticalDim n) (criticalDim n)),
    Nonempty (FourPartEntryWindow (S l) g C (hist l) w a) ∧
    TerminalPositionInputs w J (S l).compact (S l).openSet (S l).initial ∧ w.eOld ≤ δ ∧ w.t ≤ δ ∧
    TerminalStageReading w (terminalDebit (T l) (data l) a) F «D» slope i e ∧
    (s : ℝ) ≤ w.scale ∧ terminalObservation w.center w.scale c s z ∈ w.observations ∧
    TerminalWaveformAnchor w F slope i e (anchorFee l)

theorem AnchoredTerminalObservation.joint
    {T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»} {data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X}
    {S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l)} {hist : Labels → HistoryPrices} {anchorFee : Labels → ℝ≥0}
    {g J : ℕ} {C δ a : ℝ} {F : ℕ → M → V} {«D» : ℕ → Debit} {slope : ℕ → ℝ}
    {i : ℕ} {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
    (obs : AnchoredTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist anchorFee
      g J C δ a F «D» slope i e c s z) :
    JointTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist g J C δ a F «D» slope i e c s z := by
  obtain ⟨l,w,geo,high,old,width,applied,size,seen,_⟩ := obs
  exact ⟨l,w,geo,high,old,width,applied,size,seen⟩

/-- Price all the actual material positions before the next amplitude.
The strong price comes from its finite harmonic frame table. The terminal
price is B's sum of the main, donor and tangential positions at this
history class, with one absolute translation allowance. -/
theorem exists_waveform_height_stage_price (A : BufferedScalarAtlas «ι» n M)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (hist : Labels → HistoryPrices) (anchorFee : Labels → ℝ≥0)
    (strong : Leaves → StrongPositionMaterial n Harm Channel) (J : ℕ) :
    ∃ price : ℝ, 0 < price ∧ ∀ (g : ℕ) (C δ a : ℝ) (m : ℕ) (c : «ι» → X) (s : Scale)
      (F : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ),
      (∀ i < m, slope i ≠ 0) → (∀ i < m, ContMDiff IM IV ∞ (F (i+1)-F i)) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        AnchoredTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist anchorFee g J C δ a F «D» slope
          i (A.chart j) (c j) s z ∨
        StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z) →
      FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) := by
  classical
  choose priceS positiveS useS using fun l ↦ (strong l).exists_price J
  choose priceT positiveT useT using fun l ↦ exists_terminal_divided_position_price
    (Reg := Reg) (Donor := Donor) (Copy := Copy) J (materialPhase (T l) (data l))
    (materialEventPhase (T l) (data l)) (S l).initial (S l).compact (S l).openSet
    (S l).isCompact (S l).isOpen (S l).included (S l).phases (S l).eventPhases (S l).ceiling (hist l)
  let term := fun l ↦ priceT l+(anchorFee l : ℝ)
  let price := 1 + ((∑ l, priceS l) + ∑ l, term l)
  have hn (l) : 0 ≤ term l := add_nonneg (positiveT l).le (anchorFee l).property
  have sumS : 0 ≤ ∑ l, priceS l := Finset.sum_nonneg (fun l _ ↦ (positiveS l).le)
  have sumT : 0 ≤ ∑ l, term l := Finset.sum_nonneg (fun l _ ↦ hn l)
  have ht (l) : term l ≤ price := by
    have h := Finset.single_le_sum (fun l _ ↦ hn l) (Finset.mem_univ l)
    dsimp [price]
    linarith
  have hstrong (l) : priceS l ≤ price := by
    have h := Finset.single_le_sum (fun l _ ↦ (positiveS l).le) (Finset.mem_univ l)
    dsimp [price]
    linarith
  have hp : 0 < price := by dsimp [price]; linarith
  refine ⟨price,hp,?_⟩
  intro g C δ a m c s F «D» slope nonzero smooth windows i hi
  refine ⟨hp.le,?_⟩
  intro p
  obtain ⟨j,member,_,obs⟩ := exists_waveform_height_observation A c s p
  let y := (s : ℝ)⁻¹ • (A.chart j p-c j)
  rcases windows i hi j y obs with terminal | preceding
  · obtain ⟨l,w,⟨geo⟩,high,_,_,applied,_,seen,anchor⟩ := terminal
    have ph : w.main.phase = materialPhase (T l) (data l) := by
      rw [geo.actual]; funext o x; cases o <;> rfl
    have pe : w.main.eventPhase = materialEventPhase (T l) (data l) := by
      rw [geo.actual]; funext o x; cases o <;> rfl
    have native := useT l w ph pe high geo.covered
    have point : terminalObservation w.center w.scale (c j) s y = (w.scale : ℝ)⁻¹ • (A.chart j p-w.center) :=
      waveform_source_sample _ _ _ _ _
    rw [point] at seen
    obtain ⟨packet,same,regular,hval,hder⟩ := terminalWaveform_position_germ applied anchor high.openDomain
      high.observed _ seen native
    refine ⟨waveform_height_germ_of_native_packet A _ (smooth i hi) j p member w.center ⟨1,zero_lt_one⟩
      w.scale high.scale_le (slope i) (nonzero i hi) packet price same regular (hval.trans (ht l)) ?_⟩
    exact hder.trans ((le_add_of_nonneg_right (anchorFee l).property).trans (ht l))
  · obtain ⟨l,Q,d,t,w,nonneg,_,seen,same⟩ := preceding
    have point : terminalObservation d t (c j) s y = (t : ℝ)⁻¹ • (A.chart j p-d) :=
      waveform_source_sample _ _ _ _ _
    rw [point] at seen same
    have jets := useS l Q nonneg d t w
    have regular : ContDiffAt ℝ 1 w.field ((t : ℝ)⁻¹ • (A.chart j p-d)) :=
      (jets.1.contDiffAt (w.openBuffer.mem_nhds (w.inside seen))).of_le (by exact_mod_cast (show 1 ≤ J+1 by omega))
    have prices := nativeJetBudget_value_derivative jets (by omega) seen
    exact ⟨waveform_height_germ_of_native_packet A _ (smooth i hi) j p member d ⟨1,zero_lt_one⟩ t
      w.radius (slope i) (nonzero i hi) w.field price same regular
      (prices.1.trans (hstrong l)) (prices.2.trans (hstrong l))⟩

/-- Both finite height accounts use the same actual stage slopes. At
accounting width one the value account has the same total cost. This
common amplitude cap is independent of any subsequently chosen windows. -/
theorem exists_waveform_height_amplitude (m : ℕ) (ratio : ℕ → ℝ)
    (hr : ∀ i < m, 0 < ratio i) (price allowance : ℝ) (hp : 0 ≤ price) (hallow : 0 < allowance) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ a₀ → ∀ slope : ℕ → ℝ,
      (∀ i < m, slope i = a*ratio i) →
      installationDerivativeCost slope (fun _ ↦ price) m ≤ allowance ∧
      installationValueCost (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) m ≤ allowance := by
  let total := ∑ i ∈ Finset.range m, ratio i*price
  have hn : 0 ≤ total := Finset.sum_nonneg (fun i hi ↦ mul_nonneg (hr i (Finset.mem_range.mp hi)).le hp)
  refine ⟨allowance/(1+total),div_pos hallow (by linarith),?_⟩
  intro a ha small slope applied
  have exactTotal : installationDerivativeCost slope (fun _ ↦ price) m = a*total := by
    dsimp only [installationDerivativeCost,total]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [applied i (Finset.mem_range.mp hi),mul_assoc])
  have pay : a*total ≤ allowance :=
    (mul_le_mul_of_nonneg_left (by linarith : total ≤ 1+total) ha).trans
      ((le_div_iff₀ (by linarith : 0 < 1+total)).mp small)
  refine ⟨exactTotal.le.trans pay,?_⟩
  simpa only [installationValueCost,installationDerivativeCost,one_mul] using (show installationDerivativeCost slope (fun _ ↦ price) m ≤
    allowance from exactTotal.le.trans pay)

variable [CompactSpace M] [T2Space M]

/-- The installed height certificate identifies both the recorded full
sequence and each of its performed physical increments. The terminal
map in the projected height expression is the same one as in the first
correction state. -/
def WaveformInstalledHeight (auxiliary : MetricData) (R : V →L[ℝ] E a)
    (F P : ℕ → M → V) (m : ℕ) (s : Scale) (slope : ℕ → ℝ) (μ cb db : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
  ∃ I : FiniteInstallationTo auxiliary (R ∘ F 0) R (F m) (cb/2) (db/4),
    I.K = m ∧ I.F = F ∧ I.U = (fun i ↦ F (i+1)-F i) ∧
      (∀ i < m, I.U i = ((s : ℝ)*slope i) • P i) ∧
      Reference.Draft.heightMargins (fun x ↦ R (installedPosition (F m) (fun _ ↦ 0) ((s : ℝ)*μ) x))
        dist (cb/2) (db/2)

/-- The projected height allowance precedes all stage prices. The
actual finite sum certifies the map and the physical displacement in
each executed stage, and the two strict height margins pay their finite
losses at the same terminal source. -/
theorem exists_waveform_height_allowance (auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (R : V →L[ℝ] E a) (cb db : ℝ) (hcb : 0 < cb) (hdb : 0 < db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ allowance : ℝ, 0 < allowance ∧ ∀ (F P : ℕ → M → V) (m : ℕ) (s : Scale) (μ : ℝ) (slope : ℕ → ℝ)
      (price : ℝ), Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
      (∀ i < m, 0 ≤ slope i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) →
      installationDerivativeCost slope (fun _ ↦ price) m ≤ allowance →
      installationValueCost (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) m ≤ allowance →
      WaveformInstalledHeight auxiliary R F P m s slope μ cb db := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro dist
  obtain ⟨K,hK,assemble⟩ := exists_finite_installation_to_of_native_steps auxiliary A a
  have project : 0 ≤ K*‖R‖ := mul_nonneg hK.le (norm_nonneg _)
  obtain ⟨allowance,hallowance,hder,hval⟩ := exists_projected_height_allowance project (half_pos hcb) (half_pos hdb)
  refine ⟨allowance,hallowance,?_⟩
  intro F P m s μ slope price rawHeight nonneg step measured derivative value
  obtain ⟨I,length,maps,changes⟩ := assemble R F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) (cb/2) (db/4)
    nonneg measured ((mul_le_mul_of_nonneg_left derivative project).trans hder.le)
    (by linarith only [mul_le_mul_of_nonneg_left value project,hval])
  refine ⟨I,length,maps,changes,?_,?_⟩
  · intro i hi
    rw [changes]
    change F (i+1)-F i = _
    rw [step i hi,add_sub_cancel_left]
  · have endHeight := I.zeroCorrectionHeight ((s : ℝ)*μ) rawHeight (by linarith only [hcb]) (by linarith only [hdb])
    simpa only [show cb - cb/2 = cb/2 by ring,show db-2*(db/4) = db/2 by ring] using endHeight

/-- Select the endpoint's quadratic price, then the actual history
class and cutoff, then the strong material and the final positive
amplitude cap. The amplitude simultaneously pays both height accounts,
the actual waveform reference jets and its metric entrance. A history
class must cover the same chosen terminal windows used by the stage
readings. All quantities after that selection can depend on the returned
prices subject to these recorded windows and the one absolute anchor. -/
theorem exists_anchored_waveform_height_endpoint_at_order (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    {metricCap L α radius : ℝ} (metric : WeightMetricAllowance g A metricCap)
    (guard : UniformPhysicalComparisonLowJets g A (1/2) L α radius)
    (B : PhysicalTransferBlocks A) (J : ℕ) (hgrade : (B.block 1).grade ≤ J) (hJ : 2 ≤ J)
    (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (capped : ∀ r, initial r ≤ metricCap) (ρ : ℝ) (hρ : 0 < ρ) (within : ρ ≤ radius)
    (R : V →L[ℝ] E a) (cb db : ℝ) (hcb : 0 < cb) (hdb : 0 < db)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) {rFinal : ℝ} (hf : 0 < rFinal) (ht : ∀ l, 0 < (data l).terminalRatio)
    (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let h := installedQuarticAmplitude A B initial ρ hρ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : Labels → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (strong : Leaves → StrongPositionMaterial n Harm Channel) (anchorFee : Labels → ℝ≥0),
      ∃ price a₀ : ℝ, 0 < price ∧ 0 < a₀ ∧ ∀ a' : ℝ, 0 < a' → a' ≤ a₀ →
      ∀ (hn : 7 ≤ n) (g' : MetricData) (b : M → E (2*n+1)) (δgraph : ℝ)
        (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
        PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
        (B.block 0).grade ≤ (B.block 1).grade+1 →
        ∀ (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1),
        RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a'*rFinal) h (J+1) s →
        ∀ (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ),
        F 0 = initialCriticalGraph hn δgraph u b → Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
        (∀ i < m, slope i = a'*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
        (∀ i < m, ContMDiff IM IV ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
        (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
          AnchoredTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist anchorFee (B.block 0).grade
            J C δ a' F «D» slope i (A.chart j) (c j) s z ∨
          StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
          let Z := ((s : ℝ)*slope i) • P i
          ∀ k ≤ (B.block 0).grade,
            ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
              (a'*rFinal)^2 * ((h/4)/((m:ℝ)+1)) ∧
            ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
              nativeInstallationDebit («D» i) (A.chart j) (c j) s) z‖ ≤ (a'*rFinal)^2 * ((h/4)/((m:ℝ)+1))) →
        FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) ∧
        WaveformInstalledHeight auxiliary R F P m s slope (a'*rFinal) cb db ∧
        WaveformWeightEntrance A B g (F m) (a'*rFinal) c s hs initial positive ρ hρ L α ∧
        NativeReferenceSecondThird A c s (1/2) (F m) ∧
        ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ J →
          (h^(B.block 0).ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
            referenceJetStageQuarter m (slope i) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro dist h
  obtain ⟨allowance,hallow,height⟩ := exists_waveform_height_allowance auxiliary A R cb db hcb hdb
  have purchased := _root_.CriticalEmbedding.Endpoint.exists_waveform_installed_weight_entrance_at_order
    (n := n) (M := M) (W := «W») (Donor := Donor) (Copy := Copy)
    (Leaves := Leaves) (Harm := Harm) (Channel := Channel) metric guard B J hgrade hJ initial positive capped ρ hρ within
    T data S m hf ht ratio hr
  dsimp only at purchased
  obtain ⟨C,hC,geometry⟩ := purchased
  refine ⟨C,hC,?_⟩
  intro hist
  obtain ⟨δ,hδ,hδ1,materials⟩ := geometry hist
  refine ⟨δ,hδ,hδ1,?_⟩
  intro strong anchorFee
  obtain ⟨aMetric,apos,serve⟩ := materials strong
  obtain ⟨price,hprice,measure⟩ := exists_waveform_height_stage_price (W := «W») (Donor := Donor) (Copy := Copy)
    A T data S hist anchorFee strong J
  obtain ⟨aHeight,bpos,pay⟩ := exists_waveform_height_amplitude m ratio hr price allowance hprice.le hallow
  refine ⟨price,min aMetric aHeight,hprice,lt_min apos bpos,?_⟩
  intro a' ha small hn g' b δgraph f fRef u H Cgraph aGraph η src grade c s hs graph F P «D» slope
    start rawHeight prices step split regular debits windows
  have slopes (i : ℕ) (hi : i < m) : 0 < slope i := by rw [prices i hi]; exact mul_pos ha (hr i hi)
  have smooth (i : ℕ) (hi : i < m) : ContMDiff IM IV ∞ (F (i+1)-F i) := by
    rw [step i hi,add_sub_cancel_left]
    exact contMDiff_const_rescale _ (regular i hi) _
  have steps := measure (B.block 0).grade C δ a' m c s F «D» slope (fun i hi ↦ (slopes i hi).ne') smooth
    (fun i hi j z hz ↦ (windows i hi j z hz).imp id And.left)
  have budgets := pay a' ha.le (small.trans (min_le_right _ _)) slope prices
  have installed := height F P m s (a'*rFinal) slope price rawHeight
    (fun i hi ↦ (slopes i hi).le) step steps budgets.1 budgets.2
  obtain ⟨entry,low,quarters⟩ := serve a' ha (small.trans (min_le_left _ _)) hn g' b δgraph f fRef u H
    Cgraph aGraph η src grade c s hs graph F P «D» slope start prices step split regular debits
    (fun i hi j z hz ↦ (windows i hi j z hz).imp (fun full ↦ full.joint) id)
  exact ⟨steps,installed,entry,low,quarters⟩

/-- The one-correction height endpoint specializes the derivative order before the history and its cutoff. -/
theorem exists_anchored_waveform_height_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    {metricCap L α radius : ℝ} (metric : WeightMetricAllowance g A metricCap)
    (guard : UniformPhysicalComparisonLowJets g A (1/2) L α radius)
    (B : PhysicalTransferBlocks A) (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (capped : ∀ r, initial r ≤ metricCap) (ρ : ℝ) (hρ : 0 < ρ) (within : ρ ≤ radius)
    (R : V →L[ℝ] E a) (cb db : ℝ) (hcb : 0 < cb) (hdb : 0 < db)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) {rFinal : ℝ} (hf : 0 < rFinal) (ht : ∀ l, 0 < (data l).terminalRatio)
    (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let h := installedQuarticAmplitude A B initial ρ hρ
    let J := (B.block 1).grade+3
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : Labels → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (strong : Leaves → StrongPositionMaterial n Harm Channel) (anchorFee : Labels → ℝ≥0),
      ∃ price a₀ : ℝ, 0 < price ∧ 0 < a₀ ∧ ∀ a' : ℝ, 0 < a' → a' ≤ a₀ →
      ∀ (hn : 7 ≤ n) (g' : MetricData) (b : M → E (2*n+1)) (δgraph : ℝ)
        (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
        PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
        (B.block 0).grade ≤ (B.block 1).grade+1 →
        ∀ (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1),
        RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a'*rFinal) h (J+1) s →
        ∀ (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ),
        F 0 = initialCriticalGraph hn δgraph u b → Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
        (∀ i < m, slope i = a'*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
        (∀ i < m, ContMDiff IM IV ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
        (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
          AnchoredTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist anchorFee (B.block 0).grade
            J C δ a' F «D» slope i (A.chart j) (c j) s z ∨
          StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
          let Z := ((s : ℝ)*slope i) • P i
          ∀ k ≤ (B.block 0).grade,
            ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
              (a'*rFinal)^2 * ((h/4)/((m:ℝ)+1)) ∧
            ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
              nativeInstallationDebit («D» i) (A.chart j) (c j) s) z‖ ≤ (a'*rFinal)^2 * ((h/4)/((m:ℝ)+1))) →
        FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) ∧
        WaveformInstalledHeight auxiliary R F P m s slope (a'*rFinal) cb db ∧
        WaveformWeightEntrance A B g (F m) (a'*rFinal) c s hs initial positive ρ hρ L α ∧
        NativeReferenceSecondThird A c s (1/2) (F m) ∧
        ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ J →
          (h^(B.block 0).ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
            referenceJetStageQuarter m (slope i) :=
  exists_anchored_waveform_height_endpoint_at_order (Donor := Donor) (Copy := Copy)
    (Harm := Harm) (Channel := Channel) (Leaves := Leaves) g auxiliary A metric guard B ((B.block 1).grade+3)
    (by omega) (by omega) initial positive capped ρ hρ within R cb db hcb hdb T data S m hf ht ratio hr

end Materials
end CriticalEmbedding.Endpoint
