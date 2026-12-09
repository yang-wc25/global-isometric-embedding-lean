import CriticalEmbedding.Endpoint.FiniteStageBudgetAssembly
import CriticalEmbedding.Endpoint.WaveformHeightEndpoint

/-!
# Height and positive position jets of an applied spare pulse

At its own width the full divided displacement is the normal primitive
plus the stage slope times the tangential primitive. Both are components
of the same periodic material field. Its slow and angular derivative
tables supply one further position derivative, at the order already
paid by the pulse metric window. The applied physical map fixes the
absolute value, even when its value at the stage centre is nonzero.

Different kinds of performed stages can occur in one finite history.
The pulse, the strong frame and the terminal four-mode operation enter
through their respective position formulas. All measurements are made
on the actual consecutive maps and at the same terminal observation.
-/

noncomputable section
open Set Filter Metric Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation
open Installation.PulseStageMetricBudget Installation.NativeCircleJets
open Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket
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

@[reducible] private local instance (priority := 2500) pulseWaveformRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

section PulseChartPosition

variable {mat : FinitePulseMaterial n} {J i : ℕ} {F : ℕ → M → CriticalEmbedding.E (criticalDim n)}
  {«D» : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
  {slope : ℕ → ℝ} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {c z : CriticalEmbedding.E n} {s r oldWidth : Scale} {L err : ℝ}
  (w : FinitePulseChart mat J F «D» slope i e c s r oldWidth z L err)

def FinitePulseChart.physicalMaterials (x : X) : Materials V mat.modes :=
  ((w.reserveVector x,(fun j ↦ w.weights j x),(fun j ↦ w.weights j x • w.directions j x),w.amplitude x),
    TangentPrimitive.coefficient w.old (fderiv ℝ mat.phase) x)

def FinitePulseChart.jointField (y : X) : V × V :=
  jointPosition (w.physicalMaterials (w.center+(r : ℝ) • y),nativePhase mat.phase w.center r y)

/-- Full divided displacement. The tangent component has exactly one
remaining power of the slope after division by the physical width and slope. -/
def FinitePulseChart.dividedPosition (y : X) : V := (w.jointField y).1 + slope i • (w.jointField y).2

/-- The absolute physical increment is known throughout the applied
chart. No translation is selected at a single observation or inferred
from the positive derivatives. -/
theorem FinitePulseChart.dividedPosition_eqOn (positive : slope i ≠ 0) :
    EqOn (nativeInstallationDisplacement (F (i+1)-F i) e w.center r (slope i))
      w.dividedPosition w.domain := by
  intro y hy
  let x := w.center + (r : ℝ) • y
  let μ := slope i
  let θ := nativePhase mat.phase w.center r y
  let k := pulseAcceleration w.reserveVector w.weights w.directions
  let Z := PulseStage.normalPosition (2*Real.pi) k w.amplitude
    (fun q ↦ (r : ℝ)⁻¹ • mat.phase q) x
  let Y := ParameterizedTangent.position w.old (fderiv ℝ mat.phase)
    (PulseStage.companion (2*Real.pi) k w.amplitude) (fun q ↦ (r : ℝ)⁻¹ • mat.phase q) x
  have fields : w.jointField y = (Z,Y) := by
    change ((PulseProfileBudget.fields ((w.physicalMaterials x).1,θ)).1,
      (PulseProfileBudget.fields ((w.physicalMaterials x).1,θ)).2 • (w.physicalMaterials x).2) = _
    simp only [FinitePulseChart.physicalMaterials,Prod.fst,Prod.snd,PulseProfileBudget.fields_actual] <;> rfl
  have hx : x ∈ w.coordinates := w.onChart hy
  have old : F i (e.symm x) = w.old x := w.representsOld hx
  have next : F (i+1) (e.symm x) = w.old x + ((r : ℝ)*μ) • Z + ((r : ℝ)*μ^2) • Y :=
    w.representsNew hx
  change ((r : ℝ)*μ)⁻¹ • (F (i+1) (e.symm x) - F i (e.symm x)) =
    (w.jointField y).1 + μ • (w.jointField y).2
  rw [next,old,fields]
  have cancel : ((r : ℝ)*μ)⁻¹*((r : ℝ)*μ^2) = μ := by
    field_simp [r.property.ne',positive,μ] <;> ring
  rw [show w.old x + ((r : ℝ)*μ) • Z + ((r : ℝ)*μ^2) • Y - w.old x =
    ((r : ℝ)*μ) • Z + ((r : ℝ)*μ^2) • Y by abel]
  have invert : ((r:ℝ)*μ)⁻¹*((r:ℝ)*μ)=1 :=
    inv_mul_cancel₀ (mul_ne_zero r.property.ne' (show μ≠0 from positive))
  simp only [smul_add,smul_smul,invert,cancel,one_smul]

end PulseChartPosition

/-- A budget for the position and for its full first derivative yields
a budget of order one higher without any extra old-width material row. -/
private theorem joint_succ_budget {J : ℕ} {O S : Set X} (openO : IsOpen O) (inside : S ⊆ O)
    {f : X → V × V} {slow fast : X → X →L[ℝ] V × V} {H t : ℝ}
    (unit : t ≤ 1) (positive : 0 ≤ H) (regular : ContDiffOn ℝ ∞ f O)
    (value : JetBudget J nativeScale O S f H)
    (material : JetBudget J nativeScale O S slow (H*t))
    (angular : JetBudget J nativeScale O S fast H)
    (chain : EqOn (fderiv ℝ f) (slow+fast) O) :
    JetBudget (J+1) nativeScale O S f (2*H) := by
  have deriv := JetBudget.add openO inside material angular
  refine ⟨regular.of_le (by simp),by positivity,?_⟩
  intro k hk y hy
  cases k with
  | zero =>
    exact (value.2.2 0 (Nat.zero_le _) y hy).trans (by linarith)
  | succ k =>
    have high := deriv.2.2 k (by omega) y hy
    have pair := (chain.eventuallyEq_of_mem (openO.mem_nhds (inside hy))).iteratedFDeriv ℝ k
    rw [← pair.eq_of_nhds] at high
    simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using
      high.trans (by linarith [mul_le_of_le_one_right positive unit] : H*t+H ≤ 2*H)

/-- One material price for the whole divided position through order J+1.
The raw input is the same order-J pulse metric chart, with its measured
weighted weak vectors and old first derivative at the preceding width. -/
theorem exists_pulse_divided_position_price (mat : FinitePulseMaterial n) (J : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ)
      (e : OpenPartialHomeomorph M X) (c : X) (s r oldWidth : Scale) (z : X) (L err : ℝ)
      (w : FinitePulseChart mat J F «D» slope i e c s r oldWidth z L err),
      (r : ℝ) ≤ oldWidth → (oldWidth : ℝ) ≤ 1 → 0 ≤ slope i → slope i ≤ 1 →
      JetBudget (J+1) nativeScale w.domain w.observed w.dividedPosition B := by
  obtain ⟨C,hC,lift⟩ := exists_material_lift_price (n:=n) (N:=criticalDim n)
    J mat.modes mat.phase mat.body mat.region mat.compactBody mat.openRegion mat.enclosed
    mat.smoothPhase mat.firstBound mat.floor mat.sourcePrice mat.positiveFloor mat.sourceNonnegative
  obtain ⟨H,hH,buy⟩ := exists_joint_prices (jD:=criticalDim n) J mat.modes mat.phase mat.body mat.region
    mat.compactBody mat.openRegion mat.enclosed mat.smoothPhase C hC.le
  refine ⟨4*H,by positivity,?_⟩
  intro F «D» slope i e c s r oldWidth z L err w ordered oldUnit nonnegative unit
  let pt := fun y : X ↦ w.center + (r : ℝ) • y
  let raw : X → PulseProfileBudget.Raw V mat.modes := fun x ↦ (w.physicalMaterials x).1
  obtain ⟨smooth,weighted⟩ := lift w.old raw w.center r oldWidth w.observed w.onBody oldUnit
    w.oldSmooth w.columnsSmooth w.first w.derivativeBudget w.columnsBudget
  obtain ⟨value,material,angular,chain⟩ := buy w.center r oldWidth w.domain w.observed
    w.physicalMaterials w.openDomain w.observedDomain w.inMaterial w.onBody ordered oldUnit smooth weighted
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have phase : ContDiffOn ℝ ∞ (nativePhase mat.phase w.center r) w.domain :=
    (mat.smoothPhase.comp aff.contDiffOn w.inMaterial).const_smul _
  have reg : ContDiffOn ℝ ∞ w.jointField w.domain :=
    (jointPosition_smooth (jD:=criticalDim n) mat.modes).comp_contDiffOn
      ((smooth.comp aff.contDiffOn w.inMaterial).prodMk phase)
  have full : JetBudget (J+1) nativeScale w.domain w.observed w.jointField (2*H) :=
    joint_succ_budget w.openDomain w.observedDomain ((div_le_one oldWidth.property).mpr ordered)
      hH.le reg value material angular chain
  let proj : (V × V) →L[ℝ] V := ContinuousLinearMap.fst ℝ V V + slope i • ContinuousLinearMap.snd ℝ V V
  have bound : ‖proj‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 2)
    intro v
    change ‖v.1+slope i • v.2‖ ≤ 2*‖v‖
    have left : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
    have right : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
    have mul := mul_le_of_le_one_left (norm_nonneg v.2) unit
    have sum := norm_add_le v.1 (slope i • v.2)
    rw [norm_smul,Real.norm_of_nonneg nonnegative] at sum
    linarith
  change JetBudget (J+1) nativeScale w.domain w.observed (proj ∘ w.jointField) (4*H)
  refine ⟨proj.contDiff.comp_contDiffOn full.1,by positivity,?_⟩
  intro k hk y hy
  have dec : (k : ℕ∞ω) ≤ (J+1 : ℕ) := by exact_mod_cast hk
  have comp := proj.norm_iteratedFDeriv_comp_left
    (full.1.contDiffAt (w.openDomain.mem_nhds (w.observedDomain hy))) dec
  have row := full.2.2 k hk y hy
  simp only [nativeScale,one_pow,one_mul] at row ⊢
  exact comp.trans ((mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans (by linarith))

/-- The source and the receiving observation refer to the same physical
point. A single receipt records both the whole position (including its
value) and the order-J+1 material jets in its own units. -/
structure WaveformPositionSample (J : ℕ) (F G : M → V) (μ : ℝ) (e : OpenPartialHomeomorph M X)
    (c : X) (s : Scale) (z : X) (price : ℝ) where
  center : X
  width : Scale
  domain : Set X
  observed : Set X
  field : X → V
  openDomain : IsOpen domain
  inside : observed ⊆ domain
  receiving : (s : ℝ) ≤ width
  unit : (width : ℝ) ≤ 1
  seen : terminalObservation center width c s z ∈ observed
  applied : nativeInstallationDisplacement (G-F) e center width μ =ᶠ[
    𝓝 (terminalObservation center width c s z)] field
  budget : JetBudget (J+1) nativeScale domain observed field price

/-- The physical map itself supplies the absolute anchor, with zero fee,
regardless of the value of the primitive at the chosen centre. -/
def FinitePulseChart.positionSample {mat : FinitePulseMaterial n} {J i : ℕ} {F : ℕ → M → V}
    {«D» : ℕ → Debit} {slope : ℕ → ℝ} {e : OpenPartialHomeomorph M X} {c z : X}
    {s r oldWidth : Scale} {L err B : ℝ} (w : FinitePulseChart mat J F «D» slope i e c s r oldWidth z L err)
    (hμ : slope i ≠ 0) (hs : (s : ℝ) ≤ r) (hr : (r : ℝ) ≤ 1)
    (paid : JetBudget (J+1) nativeScale w.domain w.observed w.dividedPosition B) :
    WaveformPositionSample J (F i) (F (i+1)) (slope i) e c s z B :=
  ⟨w.center,r,w.domain,w.observed,w.dividedPosition,w.openDomain,w.observedDomain,hs,hr,w.sample,
    (w.dividedPosition_eqOn hμ).eventuallyEq_of_mem (w.openDomain.mem_nhds (w.observedDomain w.sample)),paid⟩

/-- Exact cost after changing from the performed width to the receiving
width. The first derivative costs no width factor, and every next order
gains one additional power of the same ratio. -/
theorem WaveformPositionSample.receiving_jet {J : ℕ} {F G : M → V} {μ price : ℝ}
    {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale} (w : WaveformPositionSample J F G μ e c s z price)
    (P : M → V) (hμ : μ ≠ 0) (step : G = F + ((s : ℝ)*μ) • P) (k : ℕ) (order : k ≤ J) :
    ‖iteratedFDeriv ℝ (k+1) (P ∘ ((nativeChart e c s).symm : X → M)) z‖ ≤
      ((s : ℝ)/(w.width : ℝ))^k*price := by
  have reg := w.budget.1.contDiffAt (w.openDomain.mem_nhds (w.inside w.seen))
  have below : (k+1 : ℕ) ≤ J+1 := Nat.add_le_add_right order 1
  rw [installationDisplacement_jet_at_receiving_scale F G P e c w.center s w.width hμ step w.field z k
    w.applied (reg.of_le (by exact_mod_cast below))]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg s.property.le w.width.property.le) _)
  simpa only [nativeScale,one_pow,one_mul] using w.budget.2.2 (k+1) below _ w.seen

/-- Reading a complete pulse metric chart on a backward installation
family retains its performed width, and the multiplier is exactly the
corresponding terminal-to-stage slope quotient. -/
theorem exists_backward_pulse_position_price (mat : FinitePulseMaterial n) (J : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m : ℕ) (t : Fin m → ℝ) (positive : ∀ i, 0 < t i) (unit : ∀ i, t i ≤ 1)
      (r₀ : Scale) (width : Fin m → Scale), (r₀ : ℝ) ≤ 1 →
      (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) →
      ∀ (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ)
        (i : Fin m) (e : OpenPartialHomeomorph M X) (c z : X) (s : Scale) (err : ℝ),
        (s : ℝ) ≤ width i → slope i.val = a*prefixRatio t i →
        F (i.val+1) = F i.val + ((s : ℝ)*slope i.val) • P i.val →
        ∀ w : FinitePulseChart mat J F «D» slope i.val e c s (width i) (stagePrecedingWidth t positive r₀ i)
          z (a/(r₀ : ℝ)) err,
        Nonempty (WaveformPositionSample J (F i.val) (F (i.val+1)) (slope i.val) e c s z B) ∧
        ∀ k ≤ J, ‖iteratedFDeriv ℝ (k+1) (P i.val ∘ ((nativeChart e c s).symm : X → M)) z‖ ≤
          (((a/(r₀ : ℝ))*(s : ℝ))/slope i.val)^k*B := by
  obtain ⟨B,hB,buy⟩ := exists_pulse_divided_position_price (M:=M) mat J
  refine ⟨B,hB,?_⟩
  intro m t positive unit r₀ width oldUnit ofPrefix a ha ha₁ F P «D» slope i e c z s err size same step w
  have scales := backward_stage_physical_units t positive unit r₀ oldUnit a width ofPrefix i
  have strength : slope i.val = (a/(r₀ : ℝ))*(width i : ℝ) := same.trans scales.2.2.2
  have hμ : 0 < slope i.val := by
    rw [strength]
    exact mul_pos (div_pos ha r₀.property) (width i).property
  have small : slope i.val ≤ 1 := by
    rw [same]
    exact (mul_le_of_le_one_right ha.le
      (Finset.prod_le_one₀ (fun j _ ↦ (positive j).le) (fun j _ ↦ unit j))).trans ha₁
  let paid := buy F «D» slope i.val e c s (width i) (stagePrecedingWidth t positive r₀ i) z _ err w
    scales.2.1 scales.1 hμ.le small
  let reading := w.positionSample hμ.ne' size (scales.2.1.trans scales.1) paid
  refine ⟨⟨reading⟩,?_⟩
  intro k hk
  have eq : ((a/(r₀ : ℝ))*(s : ℝ))/slope i.val = (s : ℝ)/(width i : ℝ) := by
    rw [strength,mul_div_mul_left _ _ (div_ne_zero ha.ne' r₀.property.ne')]
  rw [eq]
  exact reading.receiving_jet (P i.val) hμ.ne' step k hk

section Mixed

variable {Ord Res Ax Mode Site Reg Donor Copy Labels Harm Channel Leaves Pulses : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Labels] [Fintype Leaves] [Fintype Pulses]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]

/-- A pulse reading refers to the same chart as the metric stage and
carries its own previous radius. It is independent of the combinatorial
labels and harmonic supports used by the other two operations. -/
def AppliedPulseObservation (materials : Pulses → FinitePulseMaterial n) (J : ℕ) (F : ℕ → M → V)
    («D» : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph M X)
    (c : X) (s : Scale) (z : X) : Prop :=
  ∃ (l : Pulses) (r oldWidth : Scale) (L err : ℝ), (s : ℝ) ≤ r ∧ (r : ℝ) ≤ oldWidth ∧
    (oldWidth : ℝ) ≤ 1 ∧ Nonempty (FinitePulseChart (materials l) J F «D» slope i e c s r oldWidth z L err)

private theorem add_anchor_budget {J : ℕ} {O S : Set X} (openO : IsOpen O) (inside : S ⊆ O)
    {f : X → V} {B fee : ℝ} (fBudget : JetBudget (J+1) nativeScale O S f B)
    (b : V) (anchor : ‖b‖ ≤ fee) :
    JetBudget (J+1) nativeScale O S (f + fun _ ↦ b) (B+fee) := by
  have nonnegative : 0 ≤ fee := (norm_nonneg b).trans anchor
  refine ⟨fBudget.1.add contDiffOn_const,add_nonneg fBudget.2.1 nonnegative,?_⟩
  intro k hk y hy
  have paid := fBudget.2.2 k hk y hy
  simp only [nativeScale,one_pow,one_mul] at paid ⊢
  have h := fBudget.1.contDiffAt (openO.mem_nhds (inside hy))
  cases k with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,Pi.add_apply] at paid ⊢
    exact (norm_add_le _ _).trans (add_le_add paid anchor)
  | succ k =>
    have atOrder : ContDiffAt ℝ (k+1 : ℕ) f y := h.of_le (by exact_mod_cast hk)
    rw [iteratedFDeriv_add_apply atOrder contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : k+1 ≠ 0) b,Pi.zero_apply,add_zero]
    exact paid.trans (le_add_of_nonneg_right nonnegative)

/-- All prices are selected at the specified order after acquiring the
history class and strong materials. Subsequent physical windows may use
the pulse, the terminal four-mode expression with its measured anchor,
or the transported strong frame. The sum is over finite material lists;
the number of installation stages is not used in this price. -/
theorem exists_mixed_waveform_position_price
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W:=«W») (T l) (data l)) (hist : Labels → HistoryPrices)
    (anchorFee : Labels → ℝ≥0) (strong : Leaves → StrongPositionMaterial n Harm Channel)
    (pulse : Pulses → FinitePulseMaterial n) (J : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : ℕ) (C δ a : ℝ) (F : ℕ → M → V) («D» : ℕ → Debit)
      (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph M X) (c : X) (s : Scale) (z : X),
      0 < slope i → slope i ≤ 1 →
      (AppliedPulseObservation pulse J F «D» slope i e c s z ∨
        AnchoredTerminalObservation (W:=«W») (Donor:=Donor) (Copy:=Copy) T data S hist anchorFee
          g J C δ a F «D» slope i e c s z ∨
        StrongPositionObservation strong J (F i) (F (i+1)) (slope i) e c s z) →
      Nonempty (WaveformPositionSample J (F i) (F (i+1)) (slope i) e c s z B) := by
  classical
  choose pulseFee hp useP using fun l ↦ exists_pulse_divided_position_price (M:=M) (pulse l) J
  choose strongFee hs useS using fun l ↦ (strong l).exists_price J
  choose terminalFee ht useT using fun l ↦ exists_terminal_divided_position_price
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) J (materialPhase (T l) (data l))
    (materialEventPhase (T l) (data l)) (S l).initial (S l).compact (S l).openSet
    (S l).isCompact (S l).isOpen (S l).included (S l).phases (S l).eventPhases (S l).ceiling (hist l)
  let tf := fun l ↦ terminalFee l+(anchorFee l : ℝ)
  let B := 1 + (∑ l, pulseFee l) + (∑ l, strongFee l) + ∑ l, tf l
  have p₀ : 0 ≤ ∑ l, pulseFee l := Finset.sum_nonneg fun l _ ↦ (hp l).le
  have s₀ : 0 ≤ ∑ l, strongFee l := Finset.sum_nonneg fun l _ ↦ (hs l).le
  have t₀l (l) : 0 ≤ tf l := add_nonneg (ht l).le (anchorFee l).property
  have t₀ : 0 ≤ ∑ l, tf l := Finset.sum_nonneg fun l _ ↦ t₀l l
  have paidP (l) : pulseFee l ≤ B := by
    have h := Finset.single_le_sum (fun l _ ↦ (hp l).le) (Finset.mem_univ l)
    dsimp only [B]
    linarith
  have paidS (l) : strongFee l ≤ B := by
    have h := Finset.single_le_sum (fun l _ ↦ (hs l).le) (Finset.mem_univ l)
    dsimp only [B]
    linarith
  have paidT (l) : terminalFee l+(anchorFee l : ℝ) ≤ B := by
    have h := Finset.single_le_sum (fun l _ ↦ t₀l l) (Finset.mem_univ l)
    change tf l ≤ _
    dsimp only [B]
    linarith
  refine ⟨B,by dsimp only [B]; linarith,?_⟩
  intro g C δ a F «D» slope i e c s z positive small alternatives
  rcases alternatives with spare | four | frame
  · obtain ⟨l,r,old,L,err,size,ordered,unit,⟨w⟩⟩ := spare
    have jets := useP l F «D» slope i e c s r old z L err w ordered unit positive.le small
    exact ⟨w.positionSample positive.ne' size (ordered.trans unit) (jets.le (paidP l))⟩
  · obtain ⟨l,w,⟨geo⟩,high,_,_,applied,size,seen,anchor⟩ := four
    have ph : w.main.phase = materialPhase (T l) (data l) := by
      rw [geo.actual]; funext o x; cases o <;> rfl
    have pe : w.main.eventPhase = materialEventPhase (T l) (data l) := by
      rw [geo.actual]; funext o x; cases o <;> rfl
    have jets := useT l w ph pe high geo.covered
    obtain ⟨b,same⟩ := applied.position_eqOn
    obtain ⟨y,hy,anchorBound⟩ := anchor
    rw [same hy,add_sub_cancel_left] at anchorBound
    have full := add_anchor_budget high.openDomain high.observed jets b anchorBound
    exact ⟨⟨w.center,w.scale,w.domain,w.observations,_,high.openDomain,high.observed,size,high.scale_le,seen,
      same.eventuallyEq_of_mem (high.openDomain.mem_nhds (high.observed seen)),full.le (paidT l)⟩⟩
  · obtain ⟨l,Q,d,r,w,nonnegative,size,seen,same⟩ := frame
    have jets := useS l Q nonnegative d r w
    exact ⟨⟨d,r,w.openSet,w.observed,w.field,w.openBuffer,w.inside,size,w.radius,seen,same,
      jets.le (paidS l)⟩⟩

end Mixed

/-- Height and the positive reference table are obtained in one pass over
the actual finite list. The amplitude cap uses the prescribed prefix
strengths. At a point different stages and charts can select different
representatives of their performed operation. -/
theorem exists_waveform_source_cap_of_position_samples (A : BufferedScalarAtlas «ι» n M)
    (J m : ℕ) (order : 2 ≤ J) (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i)
    (price metricCap allowance : ℝ) (hp : 0 ≤ price) (hm : 0 < metricCap) (ha : 0 < allowance) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ metricCap ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ (c : «ι» → X) (s : Scale) (F P : ℕ → M → V) (slope : ℕ → ℝ),
        (∀ i < m, slope i = a*ratio i) →
        (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        ContMDiff IM IV ∞ (F 0) → (∀ i < m, ContMDiff IM IV ∞ (P i)) →
        (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
          Nonempty (WaveformPositionSample J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z price)) →
        FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) ∧
        installationDerivativeCost slope (fun _ ↦ price) m ≤ allowance ∧
        installationValueCost (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) m ≤ allowance ∧
        (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ J,
          ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
            referenceJetStageQuarter m (slope i)) ∧
        ∀ μ h : ℝ, 0 < μ → μ ≤ 1 → 0 ≤ h → h ≤ 1/2 →
          NativeSourcePositiveJets A (F 0) μ h (J+1) s → NativeReferenceSecondThird A c s (1/2) (F m) := by
  obtain ⟨q,hq,cap,quarter⟩ := exists_referenceJet_quarter_cap m ratio hr price hp metricCap hm
  obtain ⟨v,hv,height⟩ := exists_waveform_height_amplitude m ratio hr price allowance hp ha
  refine ⟨min q v,lt_min hq hv,(min_le_left _ _).trans cap,?_⟩
  intro a pos small c s F P slope strengths step raw smooth samples
  have hn (i : ℕ) (hi : i < m) : 0 < slope i := by rw [strengths i hi]; exact mul_pos pos (hr i hi)
  have increments (i : ℕ) (hi : i < m) : ContMDiff IM IV ∞ (F (i+1)-F i) := by
    rw [step i hi,add_sub_cancel_left]
    exact (show ContDiff ℝ ∞ (fun x : V ↦ ((s : ℝ)*slope i) • x) from contDiff_id.const_smul _).contMDiff.comp
      (smooth i hi)
  have steps : FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) := by
    intro i hi
    refine ⟨hp,?_⟩
    intro p
    obtain ⟨j,body,_,observed⟩ := exists_waveform_height_observation A c s p
    let z := (s : ℝ)⁻¹ • (A.chart j p-c j)
    obtain ⟨w⟩ := samples i hi j z observed
    have point : terminalObservation w.center w.width (c j) s z =
        (w.width : ℝ)⁻¹ • (A.chart j p-w.center) := waveform_source_sample _ _ _ _ _
    have seen := w.seen
    have same := w.applied
    rw [point] at seen same
    have regular : ContDiffAt ℝ 1 w.field ((w.width : ℝ)⁻¹ • (A.chart j p-w.center)) :=
      (w.budget.1.contDiffAt (w.openDomain.mem_nhds (w.inside seen))).of_le
        (by exact_mod_cast (show 1 ≤ J+1 by omega))
    have low := nativeJetBudget_value_derivative w.budget (by omega) seen
    exact ⟨waveform_height_germ_of_native_packet A _ (increments i hi) j p body w.center ⟨1,zero_lt_one⟩
      w.width w.unit (slope i) (hn i hi).ne' w.field price same regular low.1 low.2⟩
  have paid (i : ℕ) (hi : i < m) (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) (k : ℕ) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i) := by
    obtain ⟨w⟩ := samples i hi j z hz
    have smallRatio := (div_le_one w.width.property).2 w.receiving
    have factor : ((s : ℝ)/(w.width : ℝ))^k ≤ 1 :=
      pow_le_one₀ (div_nonneg s.property.le w.width.property.le) smallRatio
    have charge := (w.receiving_jet (P i) (hn i hi).ne' (step i hi) k hk).trans (mul_le_of_le_one_left hp factor)
    apply charge.trans
    rw [strengths i hi]
    exact quarter a pos (small.trans (min_le_left _ _)) i hi
  have sums := height a pos.le (small.trans (min_le_right _ _)) slope strengths
  refine ⟨steps,sums.1,sums.2,paid,?_⟩
  intro μ h hμ hμ₁ hh hhalf graph
  apply nativeReferenceSecondThird_of_stage_quarters A c s F P slope m (J+1) (by omega)
    step raw smooth μ h hμ hμ₁ hh hhalf graph
  intro i hi j z hz k low high
  cases k with
  | zero => omega
  | succ k => exact paid i hi j z hz k (by omega)

section History

variable [CompactSpace M] [T2Space M]
variable {a : ℕ} {Ord Res Ax Mode Site Reg Donor Copy Labels Harm Channel Leaves Pulses : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Labels] [Fintype Leaves] [Fintype Pulses]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]

/-- Choose a common positive amplitude for the actual mixed installation
after the material history and the previously selected terminal cutoff.
The output contains the projected height installation with its full map
sequence, all positive source rows, and the absolute low reference price
at the terminal width. The raw source and physical windows are supplied
on the attained path. -/
theorem exists_mixed_pulse_waveform_height_source (auxiliary : Reference.Draft.Metric n M)
    (A : BufferedScalarAtlas «ι» n M) (R : V →L[ℝ] E a) (cb db : ℝ) (hcb : 0 < cb) (hdb : 0 < db)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (W:=«W») (T l) (data l)) (pulse : Pulses → FinitePulseMaterial n)
    (J : ℕ) (hJ : 2 ≤ J) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∀ (g : ℕ) (C : ℝ) (hist : Labels → HistoryPrices) (δ : ℝ) (anchorFee : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    ∃ B : ℝ, 0 < B ∧ ∀ (m : ℕ) (ratio : ℕ → ℝ), (∀ i < m, 0 < ratio i ∧ ratio i ≤ 1) →
      ∀ metricCap : ℝ, 0 < metricCap → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ metricCap ∧ ∀ amplitude : ℝ,
        0 < amplitude → amplitude ≤ a₀ →
        ∀ (c : «ι» → X) (s : Scale) (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) (μ h : ℝ),
          (∀ i < m, slope i = amplitude*ratio i) →
          (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
          ContMDiff IM IV ∞ (F 0) → (∀ i < m, ContMDiff IM IV ∞ (P i)) →
          0 < μ → μ ≤ 1 → 0 ≤ h → h ≤ 1/2 →
          NativeSourcePositiveJets A (F 0) μ h (J+1) s →
          Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
          (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
            AppliedPulseObservation pulse J F «D» slope i (A.chart j) (c j) s z ∨
            AnchoredTerminalObservation (W:=«W») (Donor:=Donor) (Copy:=Copy) T data S hist anchorFee
              g J C δ amplitude F «D» slope i (A.chart j) (c j) s z ∨
            StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z) →
          FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ B) ∧
          WaveformInstalledHeight auxiliary R F P m s slope μ cb db ∧
          (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ J,
            ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
              referenceJetStageQuarter m (slope i)) ∧
          NativeReferenceSecondThird A c s (1/2) (F m) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro dist g C hist δ anchorFee strong
  obtain ⟨allowance,hallow,finish⟩ := exists_waveform_height_allowance auxiliary A R cb db hcb hdb
  obtain ⟨B,hB,buy⟩ := exists_mixed_waveform_position_price (M:=M) (W:=«W») (Donor:=Donor) (Copy:=Copy)
    T data S hist anchorFee strong pulse J
  refine ⟨B,hB,?_⟩
  intro m ratio ratios metricCap hcap
  obtain ⟨a₀,positive,small,read⟩ := exists_waveform_source_cap_of_position_samples A J m hJ ratio
    (fun i hi ↦ (ratios i hi).1) B (min metricCap 1) allowance hB.le (lt_min hcap zero_lt_one) hallow
  refine ⟨a₀,positive,small.trans (min_le_left _ _),?_⟩
  intro amplitude ha below c s F P «D» slope μ h same step raw smooth hμ hμ₁ hh hhalf graph rawHeight windows
  have h₁ : amplitude ≤ 1 := below.trans (small.trans (min_le_right _ _))
  have hs (i : ℕ) (hi : i < m) : 0 < slope i ∧ slope i ≤ 1 := by
    rw [same i hi]
    exact ⟨mul_pos ha (ratios i hi).1,(mul_le_of_le_one_right ha.le (ratios i hi).2).trans h₁⟩
  obtain ⟨steps,derivative,value,quarters,reference⟩ := read amplitude ha below c s F P slope same step raw smooth
    (fun i hi j z hz ↦ buy g C δ amplitude F «D» slope i (A.chart j) (c j) s z (hs i hi).1 (hs i hi).2
      (windows i hi j z hz))
  exact ⟨steps,finish F P m s μ slope B rawHeight (fun i hi ↦ (hs i hi).1.le) step steps derivative value,
    quarters,reference μ h hμ hμ₁ hh hhalf graph⟩

end History

/-- If the performed list consists of pulses, use each performed width
as the actual width in the height account. The same witnesses give the
signed metric windows at that radius, with exactly the backward ratio
and the measured error of that stage. -/
theorem exists_performed_pulse_height_and_metric_windows {Labels : Type*} [Fintype Labels]
    (A : BufferedScalarAtlas «ι» n M) (materials : Labels → FinitePulseMaterial n) (J : ℕ) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ (m : ℕ) (t : Fin m → ℝ) (positive : ∀ i, 0 < t i)
      (unit : ∀ i, t i ≤ 1) (r₀ : Scale) (width : ℕ → Scale), (r₀ : ℝ) ≤ 1 →
      (∀ i : Fin m, (width i.val : ℝ) = (r₀ : ℝ)*prefixRatio t i) →
      ∀ (amplitude : ℝ), 0 < amplitude → amplitude ≤ 1 → ∀ (c : «ι» → X) (s : Scale)
        (F : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) (err : ℕ → ℝ≥0),
        (∀ i : Fin m, slope i.val = amplitude*prefixRatio t i) →
        (∀ i ≤ m, ContMDiff IM IV ∞ (F i)) →
        (∀ (i : Fin m) j, ∀ z ∈ A.observationSet c s j, ∃ l : Labels, Nonempty
          (FinitePulseChart (materials l) J F «D» slope i.val (A.chart j) (c j) s (width i.val)
            (stagePrecedingWidth t positive r₀ i) z (amplitude/(r₀ : ℝ)) (err i.val))) →
        FiniteInstallationNativeSteps A F m width slope (fun _ ↦ B) ∧
        ∀ (i : Fin m) j, ∀ z ∈ A.observationSet c s j, Nonempty
          (NativeStageMetricWindow J F «D» slope i.val (A.chart j) (c j) s (width i.val) z
            (K*((err i.val : ℝ)+t i+slope i.val))) := by
  classical
  obtain ⟨K,hK,meter⟩ := exists_finite_pulse_metric_price (M:=M) materials J
  choose fee positiveFee buy using fun l ↦ exists_pulse_divided_position_price (M:=M) (materials l) J
  let B := 1+∑ l, fee l
  have sum₀ : 0 ≤ ∑ l, fee l := Finset.sum_nonneg fun l _ ↦ (positiveFee l).le
  have hB : 0 < B := by dsimp [B]; linarith
  have enlarged (l) : fee l ≤ B :=
    (Finset.single_le_sum (fun l _ ↦ (positiveFee l).le) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨B,K,hB,hK,?_⟩
  intro m t positive unit r₀ width oldUnit ofPrefix amplitude ha ha₁ c s F «D» slope err strengths smooth windows
  have scales := backward_stage_physical_units t positive unit r₀ oldUnit amplitude
    (fun i : Fin m ↦ width i.val) ofPrefix
  have strength (i : Fin m) : slope i.val = (amplitude/(r₀ : ℝ))*(width i.val : ℝ) :=
    (strengths i).trans (scales i).2.2.2
  have hμ (i : Fin m) : 0 < slope i.val := by
    rw [strength i]
    exact mul_pos (div_pos ha r₀.property) (width i.val).property
  have small (i : Fin m) : slope i.val ≤ 1 := by
    rw [strengths i]
    exact (mul_le_of_le_one_right ha.le (Finset.prod_le_one₀
      (fun j _ ↦ (positive j).le) (fun j _ ↦ unit j))).trans ha₁
  constructor
  · apply finiteInstallationNativeSteps_of_high_native_tables A F m width slope (fun _ ↦ B) (fun _ ↦ J) smooth
      (fun i hi ↦ (hμ ⟨i,hi⟩).ne') (fun _ _ ↦ hB.le)
    intro i hi p
    let stage : Fin m := ⟨i,hi⟩
    obtain ⟨j,member,_,observed⟩ := exists_waveform_height_observation A c s p
    let z := (s : ℝ)⁻¹ • (A.chart j p-c j)
    obtain ⟨l,⟨w⟩⟩ := windows stage j z observed
    have jets := buy l F «D» slope i (A.chart j) (c j) s (width i) (stagePrecedingWidth t positive r₀ stage) z
      (amplitude/(r₀ : ℝ)) (err i) w (scales stage).2.1 (scales stage).1 (hμ stage).le (small stage)
    have sample := w.sample
    have point : terminalObservation w.center (width i) (c j) s z =
      (width i : ℝ)⁻¹ • (A.chart j p-w.center) := waveform_source_sample _ _ _ _ _
    rw [point] at sample
    refine ⟨j,w.center,w.domain,w.observed,w.dividedPosition,member,sample,?_,jets.le (enlarged l)⟩
    exact (w.dividedPosition_eqOn (hμ stage).ne').eventuallyEq_of_mem (w.openDomain.mem_nhds (w.observedDomain sample))
  · intro i j z hz
    obtain ⟨l,⟨w⟩⟩ := windows i j z hz
    have result := meter l F «D» slope i.val (A.chart j) (c j) s (width i.val) (stagePrecedingWidth t positive r₀ i)
      z (amplitude/(r₀ : ℝ)) (err i.val) (scales i).2.1 (scales i).1 (div_pos ha r₀.property) (strength i)
      (small i) (err i.val).property (smooth i.val i.isLt.le) (smooth (i.val+1) (by omega)) w
    rwa [(scales i).2.2.1] at result

end CriticalEmbedding.Endpoint
