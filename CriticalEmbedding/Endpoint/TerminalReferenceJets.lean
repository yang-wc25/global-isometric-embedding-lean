import CriticalEmbedding.Endpoint.ImmersedWeightEndpoint
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets

/-!
# Unweighted terminal reference jets from finite installation displacements

Every applied increment is measured in its own native chart coordinates. A
terminal observation at scale `s` samples this chart at the same physical
point. At derivative order `k+1` the contribution is the signed slope times
the width ratio to power (k). The finite installation and the subsequent
weight reader thus share an absolute second/third derivative budget chosen
before the number of stages, their centres, and the installed reference.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
  GlobalEmbedding.Continuation
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type v} [Fintype ι]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev referenceJetDualSeminorm (d : ℕ) : SeminormedAddCommGroup (E d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E d) (F := ℝ)

attribute [local instance 2300] referenceJetDualSeminorm

private abbrev referenceJetFormSeminorm (d : ℕ) : SeminormedAddCommGroup (ChartForm (E d)) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E d) (F := E d →L[ℝ] ℝ)

attribute [local instance 2300] referenceJetFormSeminorm

section ChangeOfWidth

private theorem terminalObservation_point (c d : X) (s r : {x : ℝ // 0 < x}) (z : X) :
    d + (r : ℝ) • terminalObservation d r c s z = c + (s : ℝ) • z := by
  have ratio : (r : ℝ) * ((s : ℝ)/(r : ℝ)) = s := by field_simp [r.property.ne']
  rw [terminalObservation,smul_add,smul_smul,smul_smul,mul_inv_cancel₀ r.property.ne',one_smul,ratio]
  abel

/-- Constant range scaling, translation in the source and the genuine
scalar dilation. Regularity is needed at just the source sample. -/
private theorem terminal_affine_jet (f : X → V) (d : X) (q b : ℝ) (hq : q ≠ 0)
    (j : ℕ) (z : X) (hf : ContDiffAt ℝ j f (d + q • z)) :
    iteratedFDeriv ℝ j (fun y ↦ b • f (d + q • y)) z =
      (b * q^j) • iteratedFDeriv ℝ j f (d + q • z) := by
  have affine : ContDiff ℝ j (fun y : X ↦ d + q • y) := contDiff_const.add (contDiff_id.const_smul q)
  have regular : ContDiffAt ℝ j (fun y : X ↦ f (d + q • y)) z := hf.comp z affine.contDiffAt
  have tensor := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f d (inv_ne_zero hq) j z
  simp only [inv_inv] at tensor
  rw [iteratedFDeriv_const_smul_apply' regular,tensor,smul_smul]

/-- The uncentred terminal position of one displacement, including its
constant value. This equality holds globally for the defined chart maps. -/
theorem terminalStageDisplacement_eq (f : M → V) (e : OpenPartialHomeomorph M X)
    (c d : X) (s r : {x : ℝ // 0 < x}) («λ₀» : ℝ) (hλ : «λ₀» ≠ 0) :
    (fun z ↦ (s : ℝ)⁻¹ • f (e.symm (c + (s : ℝ) • z))) =
      fun z ↦ (((r : ℝ)*«λ₀»)/(s : ℝ)) • nativeInstallationDisplacement f e d r «λ₀»
        (terminalObservation d r c s z) := by
  let P : M → V := ((s : ℝ)*«λ₀»)⁻¹ • f
  have step : f = (0 : M → V) + ((s : ℝ)*«λ₀») • P := by
    simp only [P,zero_add,smul_smul,mul_inv_cancel₀ (mul_ne_zero s.property.ne' hλ),one_smul]
  have recenter := installationDisplacement_recenter (0 : M → V) f P e c d s r hλ step
  rw [sub_zero] at recenter
  have sourceWeight : «λ₀» * ((s : ℝ)*«λ₀»)⁻¹ = (s : ℝ)⁻¹ := by
    field_simp [s.property.ne',hλ] <;> ring
  have targetWeight : «λ₀» * ((r : ℝ)/(s : ℝ)) = ((r : ℝ)*«λ₀»)/(s : ℝ) := by ring
  funext z
  have atPoint := congrFun recenter z
  change ((s : ℝ)*«λ₀»)⁻¹ • f (e.symm (c + (s : ℝ) • z)) =
    ((r : ℝ)/(s : ℝ)) • nativeInstallationDisplacement f e d r «λ₀» (terminalObservation d r c s z) at atPoint
  simpa only [smul_smul,sourceWeight,targetWeight] using congrArg (fun v : V ↦ «λ₀» • v) atPoint

/-- Signed multilinear tensor at every positive order. The range scaling
cancels one inverse power of the terminal-to-stage width ratio. -/
theorem terminalStageDisplacement_jet (f : M → V) (e : OpenPartialHomeomorph M X)
    (c d : X) (s r : {x : ℝ // 0 < x}) («λ₀» : ℝ) (hλ : «λ₀» ≠ 0) (k : ℕ) (z : X)
    (regular : ContDiffAt ℝ (k+1 : ℕ) (nativeInstallationDisplacement f e d r «λ₀»)
      (terminalObservation d r c s z)) :
    iteratedFDeriv ℝ (k+1) (fun y ↦ (s : ℝ)⁻¹ • f (e.symm (c + (s : ℝ) • y))) z =
      («λ₀» * ((s : ℝ)/(r : ℝ))^k) • iteratedFDeriv ℝ (k+1) (nativeInstallationDisplacement f e d r «λ₀»)
        (terminalObservation d r c s z) := by
  rw [terminalStageDisplacement_eq f e c d s r «λ₀» hλ]
  let q := (s : ℝ)/(r : ℝ)
  let b := (r : ℝ)*«λ₀»/(s : ℝ)
  have cancel : b*q = «λ₀» := by dsimp [b,q]; field_simp [r.property.ne',s.property.ne'] <;> ring
  have power : b*q^(k+1) = «λ₀»*q^k := by rw [pow_succ,← cancel]; ring
  change iteratedFDeriv ℝ (k+1) (fun y ↦ b • nativeInstallationDisplacement f e d r «λ₀»
    ((r : ℝ)⁻¹ • (c-d) + q • y)) z = _
  rw [terminal_affine_jet _ _ q b (div_ne_zero s.property.ne' r.property.ne') (k+1) z regular,power] <;> rfl

end ChangeOfWidth

variable [CompactSpace M] [T2Space M]
variable {A : BufferedScalarAtlas ι n M} {g : Reference.Draft.Metric n M}
  {raw : M → CriticalEmbedding.E (criticalDim n)}
  {grade : ℕ} {h allowance : ℝ}

/-- Every terminal sample belongs to the physical chart target. This is
enough to differentiate the full displacement at its own native sample,
even when the centre depends on the observation point. -/
private theorem stage_sample_regular (A : BufferedScalarAtlas ι n M) (f : M → V)
    (smooth : ContMDiff IM IV ∞ f) (c : ι → X) (s r : {x : ℝ // 0 < x})
    (a : ι) (z d : X) (hz : z ∈ A.observationSet c s a) («λ₀» : ℝ) :
    ContDiffAt ℝ ∞ (nativeInstallationDisplacement f (A.chart a) d r «λ₀»)
      (terminalObservation d r (c a) s z) := by
  let w := terminalObservation d r (c a) s z
  have support : c a + (s : ℝ) • z ∈ tsupport (A.cutoff a) := by
    change z ∈ tsupport (nativeOuterCutoff (A.cutoff a) (c a) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  have target : d + (r : ℝ) • w ∈ (A.chart a).target := by
    rw [show d + (r : ℝ) • w = c a + (s : ℝ) • z from terminalObservation_point _ _ _ _ _]
    exact A.supportCutoff a support
  have chart : ContDiffAt ℝ ∞ (f ∘ ((A.chart a).symm : X → M)) (d + (r : ℝ) • w) :=
    (smooth.contMDiffAt.comp _ (contMDiffAt_symm_of_mem_maximalAtlas (A.smoothChart a) target)).contDiffAt
  have affine : ContDiff ℝ ∞ (fun y : X ↦ d + (r : ℝ) • y) :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  exact (chart.comp w affine.contDiffAt).const_smul _

/-- The displacement actually applied at stage `i`, in the physical
units of the endpoint's single observation scale. -/
def QuarticInstallationPath.terminalIncrement (T : QuarticInstallationPath A g raw grade h allowance)
    (i : ℕ) : M → V := (T.s : ℝ)⁻¹ • (T.F (i+1) - T.F i)

theorem QuarticInstallationPath.terminalIncrement_step
    (T : QuarticInstallationPath A g raw grade h allowance) (i : ℕ) :
    T.F (i+1) = T.F i + ((T.s : ℝ)*1) • T.terminalIncrement i := by
  have cancel : (T.s : ℝ) * (T.s : ℝ)⁻¹ = 1 := mul_inv_cancel₀ T.s.property.ne'
  change T.F (i+1) = T.F i + ((T.s : ℝ)*1) • ((T.s : ℝ)⁻¹ • (T.F (i+1)-T.F i))
  rw [mul_one,smul_smul,cancel,one_smul]
  abel

private theorem QuarticInstallationPath.stage_smooth (T : QuarticInstallationPath A g raw grade h allowance)
    (hraw : ContMDiff IM IV ∞ raw) (i : ℕ) (hi : i < T.m) : ContMDiff IM IV ∞ (T.F (i+1) - T.F i) := by
  have first : ContMDiff IM IV ∞ (T.F 0) := by rw [T.first]; exact hraw
  have initialMaps := T.steps.smooth_prefix first
  exact (initialMaps (i+1) (by omega)).sub (initialMaps i hi.le)

theorem QuarticInstallationPath.terminalIncrement_smooth
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw)
    (i : ℕ) (hi : i < T.m) : ContMDiff IM IV ∞ (T.terminalIncrement i) :=
  contMDiff_const_rescale _ (T.stage_smooth hraw i hi) (T.s : ℝ)⁻¹

/-- The tensor of one physical increment sampled at its stage centre and
width. Centres can depend on the terminal observation; differentiation
takes place with that centre held fixed. -/
def QuarticInstallationPath.stageJet (T : QuarticInstallationPath A g raw grade h allowance)
    (i : ℕ) (a : ι) (d z : X) (j : ℕ) :=
  iteratedFDeriv ℝ j (nativeInstallationDisplacement (T.F (i+1) - T.F i) (A.chart a)
    d (T.width i) (T.slope i)) (terminalObservation d (T.width i) (T.c a) T.s z)

/-- Read one unweighted derivative from its own native chart and width,
including the exact signed conversion in the common terminal chart. -/
theorem QuarticInstallationPath.terminalIncrement_jet
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw)
    (i : ℕ) (hi : i < T.m) (a : ι) (z : X) (hz : z ∈ A.observationSet T.c T.s a) (d : X) (k : ℕ) :
    iteratedFDeriv ℝ (k+1) (T.terminalIncrement i ∘ ((A.nativeCharts T.c T.s a).symm : X → M)) z =
      (T.slope i * ((T.s : ℝ)/(T.width i : ℝ))^k) • T.stageJet i a d z (k+1) := by
  have regular := stage_sample_regular A _ (T.stage_smooth hraw i hi) T.c T.s (T.width i) a z d hz (T.slope i)
  exact terminalStageDisplacement_jet (T.F (i+1) - T.F i) (A.chart a) (T.c a) d T.s (T.width i)
    (T.slope i) (T.slope_pos i hi).ne' k z (regular.of_le (by simp))

/-- The actual signed finite telescoping sum, in the centred native
position convention on both end maps. It holds independently of any norm
estimates, and includes the empty installation. -/
theorem QuarticInstallationPath.centered_terminal_jet
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw)
    (d : ℕ → X) (a : ι) (z : X) (hz : z ∈ A.observationSet T.c T.s a) (k : ℕ) :
    iteratedFDeriv ℝ (k+1) (nativePosition (T.F T.m ∘ ((A.chart a).symm : X → M)) (T.c a) T.s) z =
      iteratedFDeriv ℝ (k+1) (nativePosition (raw ∘ ((A.chart a).symm : X → M)) (T.c a) T.s) z +
        ∑ i ∈ Finset.range T.m, (T.slope i * ((T.s : ℝ)/(T.width i : ℝ))^k) • T.stageJet i a (d i) z (k+1) := by
  have first : ContMDiff IM IV ∞ (T.F 0) := by rw [T.first]; exact hraw
  have last := T.steps.smooth_prefix first T.m le_rfl
  have rawEquality : iteratedFDeriv ℝ (k+1) (nativeReferenceMap A T.c T.s (T.F 0) a) z =
      iteratedFDeriv ℝ (k+1) (nativePosition (raw ∘ ((A.chart a).symm : X → M)) (T.c a) T.s) z := by
    rw [nativeReferenceMap_eq_centered_jet A T.c T.s _ first a z hz (k+1) (by omega),T.first]
  rw [← nativeReferenceMap_eq_centered_jet A T.c T.s _ last a z hz (k+1) (by omega),
    nativeReferenceMap_installed_jet A T.c T.s T.F T.terminalIncrement (fun _ ↦ 1) T.m
      (fun i _ ↦ T.terminalIncrement_step i) first (T.terminalIncrement_smooth hraw) a z hz (k+1),rawEquality]
  congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [one_smul,T.terminalIncrement_jet hraw i (Finset.mem_range.mp hi) a z hz (d i) k]

/-- A finite prefix estimate at arbitrary positive order. Prices can be
local to this one terminal observation. No width comparison or bound on
the number of stages enters the estimate. -/
theorem QuarticInstallationPath.terminal_position_jet_budget
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw)
    (a : ι) (z : X) (hz : z ∈ A.observationSet T.c T.s a) (k : ℕ) (rawPrice : ℝ) (cost : ℕ → ℝ)
    (initial : ‖iteratedFDeriv ℝ (k+1)
      (nativePosition (raw ∘ ((A.chart a).symm : X → M)) (T.c a) T.s) z‖ ≤ rawPrice)
    (stages : ∀ i < T.m, ∃ d : X, ‖T.stageJet i a d z (k+1)‖ ≤ cost i) :
    ‖iteratedFDeriv ℝ (k+1)
      (nativePosition (T.F T.m ∘ ((A.chart a).symm : X → M)) (T.c a) T.s) z‖ ≤
      rawPrice + ∑ i ∈ Finset.range T.m, |T.slope i| * ((T.s : ℝ)/(T.width i : ℝ))^k * cost i := by
  classical
  let center (i : ℕ) : X := if hi : i < T.m then (stages i hi).choose else 0
  have row (i : ℕ) (hi : i < T.m) : ‖T.stageJet i a (center i) z (k+1)‖ ≤ cost i := by
    simpa only [center,dif_pos hi] using (stages i hi).choose_spec
  rw [T.centered_terminal_jet hraw center a z hz k]
  apply (norm_add_le _ _).trans (add_le_add initial _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have nonnegative := pow_nonneg (div_nonneg T.s.property.le (T.width i).property.le) k
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg nonnegative]
  exact mul_le_mul_of_nonneg_left (row i (Finset.mem_range.mp hi)) (mul_nonneg (abs_nonneg _) nonnegative)

/-- Only two rows of the true position are charged. The centre belongs to
the measured stage, and the same centre and sample serve both rows. -/
def QuarticInstallationPath.StageSecondThird (T : QuarticInstallationPath A g raw grade h allowance)
    (cost : ℕ → ℝ) : Prop :=
  ∀ i < T.m, ∀ a, ∀ z ∈ A.observationSet T.c T.s a, ∃ d : X,
    ‖T.stageJet i a d z 2‖ ≤ cost i ∧ ‖T.stageJet i a d z 3‖ ≤ cost i

/-- Prices for the raw graph and the two distinct weighted finite sums.
In particular, a narrow installation stage can still be used by paying
its actual, possibly larger, change-of-width price. -/
theorem QuarticInstallationPath.terminal_reference_of_ratio_budgets
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw)
    (rawPrice total : ℝ) (cost : ℕ → ℝ) (rawRows : NativeReferenceSecondThird A T.c T.s rawPrice raw)
    (rows : T.StageSecondThird cost)
    (second : (∑ i ∈ Finset.range T.m, |T.slope i| * ((T.s : ℝ)/(T.width i : ℝ))^1 * cost i) ≤ total)
    (third : (∑ i ∈ Finset.range T.m, |T.slope i| * ((T.s : ℝ)/(T.width i : ℝ))^2 * cost i) ≤ total) :
    NativeReferenceSecondThird A T.c T.s (rawPrice+total) (T.F T.m) := by
  intro a z hz
  have secondRow (i : ℕ) (hi : i < T.m) : ∃ d : X, ‖T.stageJet i a d z 2‖ ≤ cost i := by
    obtain ⟨d,b,_⟩ := rows i hi a z hz
    exact ⟨d,b⟩
  have thirdRow (i : ℕ) (hi : i < T.m) : ∃ d : X, ‖T.stageJet i a d z 3‖ ≤ cost i := by
    obtain ⟨d,_,b⟩ := rows i hi a z hz
    exact ⟨d,b⟩
  have rawBound := rawRows a z hz
  have bound₂ := T.terminal_position_jet_budget hraw a z hz 1 rawPrice cost rawBound.1 secondRow
  have bound₃ := T.terminal_position_jet_budget hraw a z hz 2 rawPrice cost rawBound.2 thirdRow
  exact ⟨bound₂.trans (add_le_add_left second rawPrice),bound₃.trans (add_le_add_left third rawPrice)⟩

/-- For widths no smaller than the terminal width, one absolutely
weighted stage budget pays all positive powers of the width ratio. -/
private theorem stage_ratio_total_le (T : QuarticInstallationPath A g raw grade h allowance)
    (cost : ℕ → ℝ) (nonneg : ∀ i < T.m, 0 ≤ cost i)
    (widths : ∀ i < T.m, (T.s : ℝ) ≤ (T.width i : ℝ)) (k : ℕ) :
    (∑ i ∈ Finset.range T.m, |T.slope i| * ((T.s : ℝ)/(T.width i : ℝ))^k * cost i) ≤
      ∑ i ∈ Finset.range T.m, |T.slope i| * cost i := by
  apply Finset.sum_le_sum
  intro i hi
  have index := Finset.mem_range.mp hi
  have nonnegative := (div_pos T.s.property (T.width i).property).le
  have small := (div_le_one (T.width i).property).mpr (widths i index)
  have shrink := pow_le_one₀ nonnegative small (n := k)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right shrink (nonneg i index)

/-- The raw absolute budget plus the paid total of the actual stages
controls the unweighted terminal second and third derivatives. -/
theorem QuarticInstallationPath.terminal_reference_of_stage_rows
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw)
    (rawPrice total : ℝ) (cost : ℕ → ℝ) (rawRows : NativeReferenceSecondThird A T.c T.s rawPrice raw)
    (rows : T.StageSecondThird cost) (nonneg : ∀ i < T.m, 0 ≤ cost i)
    (widths : ∀ i < T.m, (T.s : ℝ) ≤ (T.width i : ℝ))
    (paid : (∑ i ∈ Finset.range T.m, |T.slope i| * cost i) ≤ total) :
    NativeReferenceSecondThird A T.c T.s (rawPrice+total) (T.F T.m) :=
  T.terminal_reference_of_ratio_budgets hraw rawPrice total cost rawRows rows
    ((stage_ratio_total_le T cost nonneg widths 1).trans paid)
    ((stage_ratio_total_le T cost nonneg widths 2).trans paid)

open Installation.DonorGramJets Installation.NativeAccelerationJets

/-- A complete order-three native table on a source observation, for a
packet equal as a germ to the *whole* performed displacement. The chart
is the observing chart. Its material centre, open buffer, sample set
and packet can be supplied separately at every observation. -/
def QuarticInstallationPath.StageNativeTables (T : QuarticInstallationPath A g raw grade h allowance)
    (cost : ℕ → ℝ) : Prop :=
  ∀ i < T.m, ∀ a, ∀ z ∈ A.observationSet T.c T.s a,
    ∃ (d : X) (O S : Set X) (packet : X → V),
      let w := terminalObservation d (T.width i) (T.c a) T.s z
      w ∈ S ∧ nativeInstallationDisplacement (T.F (i+1) - T.F i) (A.chart a) d (T.width i) (T.slope i)
        =ᶠ[𝓝 w] packet ∧ JetBudget 3 nativeScale O S packet (cost i)

/-- Read the measured second and third rows at a source sample from
the installed packet, using its actual germ only at that sample. -/
theorem QuarticInstallationPath.StageNativeTables.second_third
    {T : QuarticInstallationPath A g raw grade h allowance} {cost : ℕ → ℝ}
    (tables : T.StageNativeTables cost) : T.StageSecondThird cost := by
  intro i hi a z hz
  obtain ⟨d,O,S,packet,observed,same,paid⟩ := tables i hi a z hz
  let w := terminalObservation d (T.width i) (T.c a) T.s z
  have bound (j : ℕ) (hj : j ≤ 3) : ‖T.stageJet i a d z j‖ ≤ cost i := by
    rw [QuarticInstallationPath.stageJet,(Filter.EventuallyEq.iteratedFDeriv ℝ same j).eq_of_nhds]
    simpa only [nativeScale,one_pow,one_mul] using paid.2.2 j hj w observed
  exact ⟨d,bound 2 (by decide),bound 3 le_rfl⟩

/-- The stage total is reserved before the finite length and its slopes
are set. The division by the actual slope is exactly cancelled by the
finite sum charged by the endpoint. -/
theorem QuarticInstallationPath.terminal_reference_of_prepaid_tables
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw)
    (rawPrice budget : ℝ) (hb : 0 ≤ budget) (rawRows : NativeReferenceSecondThird A T.c T.s rawPrice raw)
    (widths : ∀ i < T.m, (T.s : ℝ) ≤ (T.width i : ℝ))
    (stages : T.StageNativeTables (fun i ↦ referenceJetStageShare budget T.m (T.slope i))) :
    NativeReferenceSecondThird A T.c T.s (rawPrice+budget) (T.F T.m) := by
  have nonnegative (i : ℕ) (_ : i < T.m) : 0 ≤ referenceJetStageShare budget T.m (T.slope i) := by
    unfold referenceJetStageShare
    positivity
  exact T.terminal_reference_of_stage_rows hraw rawPrice budget _ rawRows stages.second_third nonnegative
    widths (referenceJetStageShare_sum hb T.m T.slope)

/-- A raw derivative budget on fixed physical cutoff supports. It can be
recorded before the installer selects a terminal centre or width. -/
def RawPhysicalSecondThird (A : BufferedScalarAtlas ι n M) (raw : M → V) (rawPrice : ℝ) : Prop :=
  ∀ a, ∀ x ∈ tsupport (A.cutoff a),
    ‖iteratedFDeriv ℝ 2 (raw ∘ ((A.chart a).symm : X → M)) x‖ ≤ rawPrice ∧
    ‖iteratedFDeriv ℝ 3 (raw ∘ ((A.chart a).symm : X → M)) x‖ ≤ rawPrice

/-- Every positive native derivative of the raw reference comes from the
physical derivative at the same point. The raw graph has no stage slope. -/
theorem native_raw_position_jet (A : BufferedScalarAtlas ι n M) (raw : M → V)
    (hraw : ContMDiff IM IV ∞ raw) (c : ι → X) (s : {r : ℝ // 0 < r}) (a : ι)
    (z : X) (hz : z ∈ A.observationSet c s a) (k : ℕ) :
    iteratedFDeriv ℝ (k+1) (nativePosition (raw ∘ ((A.chart a).symm : X → M)) (c a) s) z =
      (s : ℝ)^k • iteratedFDeriv ℝ (k+1) (raw ∘ ((A.chart a).symm : X → M)) (c a + (s : ℝ) • z) := by
  have support : c a + (s : ℝ) • z ∈ tsupport (A.cutoff a) := by
    change z ∈ tsupport (nativeOuterCutoff (A.cutoff a) (c a) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  have chartSmooth : ContDiffAt ℝ ∞ (raw ∘ ((A.chart a).symm : X → M)) (c a + (s : ℝ) • z) :=
    (hraw.contMDiffAt.comp _ (contMDiffAt_symm_of_mem_maximalAtlas (A.smoothChart a)
      (A.supportCutoff a support))).contDiffAt
  have coef : (s : ℝ)⁻¹ * (s : ℝ)^(k+1) = (s : ℝ)^k := by
    rw [pow_succ,mul_comm ((s : ℝ)^k),← mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul]
  rw [← nativeReferenceMap_eq_centered_jet A c s raw hraw a z hz (k+1) (by omega)]
  change iteratedFDeriv ℝ (k+1) (fun y ↦ (s : ℝ)⁻¹ • (raw ∘ ((A.chart a).symm : X → M))
    (c a + (s : ℝ) • y)) z = _
  rw [terminal_affine_jet _ _ _ _ s.property.ne' (k+1) z (chartSmooth.of_le (by simp)),coef]

/-- The same raw physical budget works on every allowed terminal chart,
including ones selected after the finite history is known. -/
theorem RawPhysicalSecondThird.native {rawPrice : ℝ} (rows : RawPhysicalSecondThird A raw rawPrice)
    (hraw : ContMDiff IM IV ∞ raw) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) :
    NativeReferenceSecondThird A c s rawPrice raw := by
  intro a z hz
  have support : c a + (s : ℝ) • z ∈ tsupport (A.cutoff a) := by
    change z ∈ tsupport (nativeOuterCutoff (A.cutoff a) (c a) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  have initial := rows a _ support
  have compare (k : ℕ) (bound : ‖iteratedFDeriv ℝ (k+1) (raw ∘ ((A.chart a).symm : X → M))
      (c a + (s : ℝ) • z)‖ ≤ rawPrice) :
      ‖iteratedFDeriv ℝ (k+1) (nativePosition (raw ∘ ((A.chart a).symm : X → M)) (c a) s) z‖ ≤ rawPrice := by
    rw [native_raw_position_jet A raw hraw c s a z hz k,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg s.property.le k)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le hs)).trans bound
  exact ⟨compare 1 initial.1,compare 2 initial.2⟩

section Reader

variable {B : PhysicalTransferBlocks A} {initial : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}

/-- The incoming weight reader consumes finite stage tables, so the
solver never supplies a derivative bound on the attained terminal map.
All states, comparison maps and native charts come from the installed
path already used for the physical iteration. -/
theorem QuarticInstallationPath.weight_jet_reader_of_prepaid_tables
    {metricCap rawPrice budget L α guardRadius : ℝ}
    (metric : WeightMetricAllowance g A metricCap)
    (guard : UniformPhysicalComparisonLowJets g A (rawPrice+budget) L α guardRadius)
    (within : ρ ≤ guardRadius) (capped : ∀ r, initial r ≤ metricCap)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ) allowance)
    (positive : ∀ r, 0 < initial r) (hraw : ContMDiff IM IV ∞ raw)
    (hb : 0 ≤ budget) (rawRows : NativeReferenceSecondThird A T.c T.s rawPrice raw)
    (widths : ∀ i < T.m, (T.s : ℝ) ≤ (T.width i : ℝ))
    (stages : T.StageNativeTables (fun i ↦ referenceJetStageShare budget T.m (T.slope i)))
    (analytic : ℕ → ℝ) (smaller : ∀ r, analytic r ≤ initial r) :
    InstalledWeightJetReader A B T.c T.s T.scale_le_one g (T.F T.m) T.μ L α analytic ρ hρ :=
  T.weight_jet_reader metric guard within capped positive hraw
    (T.terminal_reference_of_prepaid_tables hraw rawPrice budget hb rawRows widths stages) analytic smaller

/-- The prescribed metric and atlas first choose their ellipticity
allowance. The two prepaid absolute amounts then determine all comparison
constants. The later finite installer is free to choose its length, chart
centres, terminal width and slopes, subject to its measured finite tables. -/
theorem exists_prepaid_stage_weight_reader (g : MetricData) (A : BufferedScalarAtlas ι n M) :
    ∃ metricCap : ℝ, 0 < metricCap ∧ metricCap ≤ 1/2 ∧
      ∀ rawPrice budget : ℝ, 0 ≤ budget →
        ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
          ∀ (B : PhysicalTransferBlocks A) (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius →
            ∀ (initial : ℕ → ℝ), (∀ r, 0 < initial r) → (∀ r, initial r ≤ metricCap) →
              ∀ (raw : M → V) (hraw : ContMDiff IM IV ∞ raw) (allowance : ℝ)
                (T : QuarticInstallationPath A g raw (B.block 0).grade
                  (installedQuarticAmplitude A B initial ρ hρ) allowance),
                RawPhysicalSecondThird A raw rawPrice →
                (∀ i < T.m, (T.s : ℝ) ≤ (T.width i : ℝ)) →
                T.StageNativeTables (fun i ↦ referenceJetStageShare budget T.m (T.slope i)) →
                ∀ analytic : ℕ → ℝ, (∀ r, analytic r ≤ initial r) →
                  InstalledWeightJetReader A B T.c T.s T.scale_le_one g (T.F T.m) T.μ L α analytic ρ hρ := by
  obtain ⟨cap,hcap,half,metric,geometry⟩ := exists_prepaid_weight_geometry g A
  refine ⟨cap,hcap,half,?_⟩
  intro rawPrice budget hb
  obtain ⟨L,α,radius,hL,hα,hr,h1,guard⟩ := geometry (rawPrice+budget)
  refine ⟨L,α,radius,hL,hα,hr,h1,?_⟩
  intro B ρ hρ within initial positive capped raw hraw allowance T rawRows widths stages analytic smaller
  exact T.weight_jet_reader_of_prepaid_tables metric guard within capped positive hraw hb
    (rawRows.native hraw T.c T.s T.scale_le_one) widths
    stages analytic smaller


/-- The first physical map and subsequent reference readers obtained from
a waveform entrance. A later analytical tail may shrink the future caps
while keeping the actual first amplitude and standard state. -/
def WaveformWeightEntrance (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ) (L α : ℝ) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  CurrentPhysicalEllipticity g Fstar ∧
    ∀ analytic : ℕ → ℝ, analytic 0 = initial 0 → (∀ r, analytic r ≤ initial r) →
      installedQuarticAmplitude A B analytic ρ hρ = h ∧
      BlockEntrance (PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 (finiteExitCap A B analytic ρ hρ)
        ρ 0 (PhysicalIterationState.first h seed.1 seed.2.1) ∧
      InstalledWeightJetReader A B c s hs g Fstar μ L α analytic ρ hρ

/-- Convert the actual scheduling entrance and its low absolute price
to the endpoint cap and weight reader, without requesting a second
installation path or its remainder/stage fields. -/
theorem waveform_weight_entrance_of_terminal {metricCap L α radius : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) L α radius)
    (within : ρ ≤ radius) (positive : ∀ r, 0 < initial r) (capped : ∀ r, initial r ≤ metricCap)
    (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (capPos : ∀ r, 0 < finiteExitCap A B initial ρ hρ r)
    (terminal : TerminalInstallationEntrance A B.block (finiteExitCap A B initial ρ hρ) ρ hρ capPos g Fstar μ c s hs)
    (low : NativeReferenceSecondThird A c s (1/2) Fstar) :
    WaveformWeightEntrance A B g Fstar μ c s hs initial positive ρ hρ L α := by
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  change CurrentPhysicalEllipticity g Fstar ∧ _
  let p : PhysicalIterationState (n := n) (M := M) := PhysicalIterationState.first (n := n) (M := M) h seed.1 seed.2.1
  have priced (analytic : ℕ → ℝ) (r : ℕ) : finiteExitCap A B analytic ρ hρ r ≤ analytic r :=
    (finiteExitCap_le_uniform A B analytic ρ hρ r).trans (min_le_left _ _)
  have first : PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) 0 p := terminal.1.1
  have ref := metric c s hs B.block Fstar μ hμ hμ1 0 p first
    (seed.2.2.trans ((priced initial 0).trans (capped 0)))
  have same : installedPosition Fstar p.position ((s : ℝ)*μ) = Fstar := by
    funext x
    simp [p,PhysicalIterationState.first,installedPosition]
  rw [same] at ref
  refine ⟨ref,?_⟩
  intro analytic atZero smaller
  refine ⟨installedQuarticAmplitude_initial_congr A B analytic initial ρ hρ atZero,
    ⟨first,seed.1,seed.2.1,?_,terminal.1.2.2.2.2⟩,?_⟩
  · rw [finiteExitCap_congr_at A B analytic initial ρ hρ 0 atZero]
    exact seed.2.2
  · intro r state standard entry lowState
    exact incoming_immersed_weight_jets_of_state metric guard B c s hs Fstar smooth ref low μ hμ hμ1
      analytic ρ hρ within r state standard entry ((priced analytic r).trans ((smaller r).trans (capped r))) lowState

section Waveform

open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket
variable {Label Ord Res Ax Mode Site Reg Donor Copy Harm Channel Leaves : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Label] [Fintype Leaves]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]

local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

/-- The physical waveform producer fixes its price, then consumes the
chosen history prices and issues a cutoff. Every later actual window is
checked against this very cutoff. It supplies both the terminal reference
rows for the weight reader and the stronger weighted rows of its own
physical displacements. -/
theorem exists_waveform_installed_weight_entrance_at_order {Donor Copy : Type*} [Fintype Donor] [Fintype Copy]
    {metricCap L α radius : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) L α radius)
    (B : PhysicalTransferBlocks A) (J : ℕ) (hgrade : (B.block 1).grade ≤ J) (hJ : 2 ≤ J)
    (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (capped : ∀ r, initial r ≤ metricCap) (ρ : ℝ) (hρ : 0 < ρ) (within : ρ ≤ radius)
    (T : Label → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Label → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) {rFinal : ℝ} (hf : 0 < rFinal) (ht : ∀ l, 0 < (data l).terminalRatio)
    (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : Label → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ strong : Leaves → StrongPositionMaterial n Harm Channel, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (hn : 7 ≤ n) (g' : MetricData)
        (b : M → E (2*n+1)) (δgraph : ℝ) (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
        PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
        (B.block 0).grade ≤ (B.block 1).grade+1 →
        ∀ (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1),
        RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a*rFinal) h (J+1) s →
        ∀ (F P : ℕ → M → V) (D : ℕ → Debit) (slope : ℕ → ℝ),
        F 0 = initialCriticalGraph hn δgraph u b →
        (∀ i < m, slope i = a*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ x v w, (∑ i ∈ Finset.range m, D i x v w) = H x v w) →
        (∀ i < m, ContMDiff IM IV ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D i)) →
        (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
          JointTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist (B.block 0).grade J C δ a F D slope
            i (A.chart j) (c j) s z ∨
          StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
          let Z := ((s : ℝ)*slope i) • P i
          ∀ k ≤ (B.block 0).grade,
            ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
              (a*rFinal)^2 * ((h/4)/((m:ℝ)+1)) ∧
            ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
              nativeInstallationDebit (D i) (A.chart j) (c j) s) z‖ ≤ (a*rFinal)^2 * ((h/4)/((m:ℝ)+1))) →
        WaveformWeightEntrance A B g (F m) (a*rFinal) c s hs initial positive ρ hρ L α ∧
        NativeReferenceSecondThird A c s (1/2) (F m) ∧
        ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ J →
          (h^(B.block 0).ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
            referenceJetStageQuarter m (slope i) := by
  intro h
  have capPos (r : ℕ) : 0 < finiteExitCap A B initial ρ hρ r :=
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl initial positive ρ hρ r).1
  obtain ⟨C,hC,windows⟩ := exists_waveform_terminal_entrance_at_order (W := «W») (Donor := Donor) (Copy := Copy)
    (Harm := Harm) (Channel := Channel) (Leaves := Leaves) A B.block J hgrade hJ (finiteExitCap A B initial ρ hρ)
    ρ hρ capPos T data S m hf ht ratio hr
  refine ⟨C,hC,?_⟩
  intro hist
  obtain ⟨δ,hδ,hδ1,materials⟩ := windows hist
  refine ⟨δ,hδ,hδ1,?_⟩
  intro strong
  obtain ⟨a₀,apos,serve⟩ := materials strong
  refine ⟨min a₀ (1/rFinal),lt_min apos (one_div_pos.mpr hf),?_⟩
  intro a ha small hn g' b δgraph f fRef u H Cgraph aGraph η source grade c s hs graph F P D slope
    first slopes step split stages debit measured
  obtain ⟨entry,low,quarters⟩ := serve a ha (small.trans (min_le_left _ _)) hn g g' b δgraph
    f fRef u H Cgraph aGraph η source grade c s hs graph F P D slope first slopes step split stages debit measured
  have hμ1 : a*rFinal ≤ 1 := (le_div_iff₀ hf).mp (small.trans (min_le_right _ _))
  have initialMaps (j : ℕ) (hj : j ≤ m) : ContMDiff IM IV ∞ (F j) := by
    induction j with
    | zero => rw [first]; exact source.raw.graphSmooth
    | succ j ih =>
      have index : j < m := by omega
      rw [step j index]
      exact (ih index.le).add (contMDiff_const_rescale _ (stages j index) _)
  exact ⟨waveform_weight_entrance_of_terminal metric guard within positive capped (F m) (initialMaps m le_rfl)
    (a*rFinal) (mul_pos ha hf) hμ1 c s hs capPos entry low,low,quarters⟩

/-- The fixed source order used for a single correction is the next block grade plus three. -/
theorem exists_waveform_installed_weight_entrance {Donor Copy : Type*} [Fintype Donor] [Fintype Copy]
    {metricCap L α radius : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A (1/2) L α radius)
    (B : PhysicalTransferBlocks A) (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (capped : ∀ r, initial r ≤ metricCap) (ρ : ℝ) (hρ : 0 < ρ) (within : ρ ≤ radius)
    (T : Label → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Label → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) {rFinal : ℝ} (hf : 0 < rFinal) (ht : ∀ l, 0 < (data l).terminalRatio)
    (ratio : ℕ → ℝ) (hr : ∀ i < m, 0 < ratio i) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let J := (B.block 1).grade+3
    ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : Label → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ strong : Leaves → StrongPositionMaterial n Harm Channel, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (hn : 7 ≤ n) (g' : MetricData)
        (b : M → E (2*n+1)) (δgraph : ℝ) (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
        PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
        (B.block 0).grade ≤ (B.block 1).grade+1 →
        ∀ (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1),
        RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a*rFinal) h (J+1) s →
        ∀ (F P : ℕ → M → V) (D : ℕ → Debit) (slope : ℕ → ℝ),
        F 0 = initialCriticalGraph hn δgraph u b →
        (∀ i < m, slope i = a*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ x v w, (∑ i ∈ Finset.range m, D i x v w) = H x v w) →
        (∀ i < m, ContMDiff IM IV ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D i)) →
        (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
          JointTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist (B.block 0).grade J C δ a F D slope
            i (A.chart j) (c j) s z ∨
          StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
          let Z := ((s : ℝ)*slope i) • P i
          ∀ k ≤ (B.block 0).grade,
            ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
              (a*rFinal)^2 * ((h/4)/((m:ℝ)+1)) ∧
            ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
              nativeInstallationDebit (D i) (A.chart j) (c j) s) z‖ ≤ (a*rFinal)^2 * ((h/4)/((m:ℝ)+1))) →
        WaveformWeightEntrance A B g (F m) (a*rFinal) c s hs initial positive ρ hρ L α ∧
        NativeReferenceSecondThird A c s (1/2) (F m) ∧
        ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ J →
          (h^(B.block 0).ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
            referenceJetStageQuarter m (slope i) :=
  exists_waveform_installed_weight_entrance_at_order (W := «W») (Donor := Donor) (Copy := Copy)
    (Harm := Harm) (Channel := Channel) (Leaves := Leaves) metric guard B ((B.block 1).grade+3)
    (by omega) (by omega) initial positive capped ρ hρ within T data S m hf ht ratio hr

end Waveform

end Reader
end CriticalEmbedding.Endpoint
