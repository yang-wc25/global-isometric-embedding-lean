import CriticalEmbedding.Convergence.PhysicalInstalledJetBalance
import CriticalEmbedding.Endpoint.FiniteAtlasHeightBudget
import CriticalEmbedding.Endpoint.LocalConstruction

/-!
# The finite physical installation as the initial correction state

For a physical installation step of spatial width `s` and slope `λ`, the
native displacement and its first derivative have physical weights `s * λ`
and `λ`. The measured displacement below is the difference of the two
successive global maps, including any change of the value at the chart
centre. The height readout acts on those same maps.

The finite sum of these costs controls the height of the terminal map.
The actual metric debit on the same finite history controls its initial
standard class in the common native chart by `exists_uniform_installed_physicalEntry`.
-/

noncomputable section

open Bundle Filter Manifold Set Topology GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation

variable {n a N : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)

/-- The two measurements on the same local representative of an installation
increment. Both the material chart and the centre may depend on the point. -/
structure InstallationDisplacementGerm (A : BufferedScalarAtlas ι n M)
    (f : M → E N) (s : {r : ℝ // 0 < r}) («λ₀» t : ℝ) (p : M) where
  chart : ι
  member : p ∈ A.observationBody chart
  center : X
  native : X → E N
  represents : f =ᶠ[𝓝 p] fun y ↦ ((s : ℝ) * «λ₀») •
    native ((s : ℝ)⁻¹ • (A.chart chart y - center))
  smooth : ContDiffAt ℝ ∞ native ((s : ℝ)⁻¹ • (A.chart chart p - center))
  value : ‖native ((s : ℝ)⁻¹ • (A.chart chart p - center))‖ ≤ t
  derivative : ‖fderiv ℝ native ((s : ℝ)⁻¹ • (A.chart chart p - center))‖ ≤ t

variable {A : BufferedScalarAtlas ι n M} {f : M → E N} {s : {r : ℝ // 0 < r}}
  {«λ₀» t : ℝ} {p : M}

/-- In particular the germ provides regularity of the actual increment. -/
theorem InstallationDisplacementGerm.contMDiffAt
    (G : InstallationDisplacementGerm A f s «λ₀» t p) : ContMDiffAt IM 𝓘(ℝ, E N) ∞ f p := by
  let scale := fun y : X ↦ (s : ℝ)⁻¹ • (y - G.center)
  have hs : ContDiff ℝ ∞ scale := by
    have shifted : ContDiff ℝ ∞ (fun y : X ↦ y - G.center) := contDiff_id.sub contDiff_const
    exact ContDiff.const_smul ((s : ℝ)⁻¹) shifted
  have native : ContDiffAt ℝ ∞ (G.native ∘ scale) (A.chart G.chart p) :=
    ContDiffAt.comp (g := G.native) (f := scale) (A.chart G.chart p) G.smooth hs.contDiffAt
  have hrep : ContDiffAt ℝ ∞ (fun y : X ↦ ((s : ℝ) * «λ₀») • G.native (scale y))
      (A.chart G.chart p) := ContDiffAt.const_smul ((s : ℝ) * «λ₀») native
  exact (hrep.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas (A.smoothChart G.chart)
    (A.observationBody_subset_source G.chart G.member))).congr_of_eventuallyEq G.represents

/-- Project the representative before passing to the manifold operator norm.
This incurs exactly the operator norm of the chosen readout on both costs. -/
def InstallationDisplacementGerm.project (G : InstallationDisplacementGerm A f s «λ₀» t p)
    (P : E N →L[ℝ] E a) : InstallationDisplacementGerm A (P ∘ f) s «λ₀» (‖P‖ * t) p where
  chart := G.chart
  member := G.member
  center := G.center
  native := P ∘ G.native
  represents := by
    filter_upwards [G.represents] with y hy
    simp only [Function.comp_apply, hy, map_smul]
  smooth := P.contDiff.contDiffAt.comp _ G.smooth
  value := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left G.value (norm_nonneg P))
  derivative := by
    have hd := (P.hasFDerivAt.comp _ (G.smooth.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hd]
    exact (P.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left G.derivative (norm_nonneg P))

/-- A single atlas price for all finite installation stages. It is chosen
before any map, slope or width, including widths varying between stages. -/
theorem exists_installation_displacement_price [CompactSpace M] [T2Space M]
    (auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → E N) (s : {r : ℝ // 0 < r}) («λ₀» t : ℝ),
      0 ≤ «λ₀» → 0 ≤ t → (∀ p, Nonempty (InstallationDisplacementGerm A f s «λ₀» t p)) →
        ∀ p, ‖f p‖ ≤ C * (((s : ℝ) * «λ₀») * t) ∧ ‖mfderiv IM 𝓘(ℝ, E N) f p‖ ≤ C * («λ₀» * t) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨C, hC, use⟩ := exists_finite_atlas_native_price auxiliary N A.chart A.smoothChart
    A.observationBody (fun i ↦ (A.compact_observationBody i).isClosed) A.observationBody_subset_source
    (fun x ↦ (chartAt X x).target) (fun x ↦ (chartAt X x).open_target)
    (fun x ↦ (chartAt X x).map_source (mem_chart_source _ _)) (fun _ ↦ 1) (fun _ ↦ 1)
  refine ⟨C, hC, ?_⟩
  intro f s «λ₀» t «hλ» ht germs
  have priced := use f s «λ₀» t s.property «hλ» ht (by
    intro x z hz
    obtain ⟨G⟩ := germs ((extChartAt IM x).symm z)
    have hback : ContinuousAt (extChartAt IM x).symm z :=
      (chartAt X x).symm.continuousOn.continuousAt ((chartAt X x).open_target.mem_nhds hz)
    exact ⟨G.chart, G.native, G.center, G.member, G.represents.comp_tendsto hback.tendsto,
      G.smooth.differentiableAt (by simp), by simpa only [one_mul,Function.comp_apply] using G.value,
      by simpa only [one_mul,Function.comp_apply] using G.derivative⟩)
  exact fun p ↦ ⟨(priced p).1, (priced p).2.1⟩

/-- The finite table only measures increments of the supplied physical path.
There is no choice of increments or recurrence associated to a second map. -/
def FiniteInstallationNativeSteps (A : BufferedScalarAtlas ι n M) (F : ℕ → M → V)
    (m : ℕ) (width : ℕ → {r : ℝ // 0 < r}) (slope cost : ℕ → ℝ) : Prop :=
  ∀ i < m, 0 ≤ cost i ∧ ∀ p, Nonempty
    (InstallationDisplacementGerm A (F (i + 1) - F i) (width i) (slope i) (cost i) p)

/-- Smoothness of every attained prefix, including the full installed map. -/
theorem FiniteInstallationNativeSteps.smooth_prefix
    {F : ℕ → M → V} {m : ℕ} {width : ℕ → {r : ℝ // 0 < r}} {slope cost : ℕ → ℝ}
    (steps : FiniteInstallationNativeSteps A F m width slope cost)
    (hraw : ContMDiff IM IV ∞ (F 0)) : ∀ j ≤ m, ContMDiff IM IV ∞ (F j) := by
  intro j
  induction j with
  | zero => exact fun _ ↦ hraw
  | succ j ih =>
    intro hj
    have hi : j < m := by omega
    have move : ContMDiff IM IV ∞ (F (j + 1) - F j) := fun x ↦
      ((steps j hi).2 x).some.contMDiffAt
    simpa only [sub_add_cancel] using move.add (ih (by omega))

/-- Projected derivative and value charges of the finite history. These are
separate, so a small spatial width buys a small height change, while the
first derivative still costs the whole stage slope. -/
def installationDerivativeCost (slope cost : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, slope i * cost i

def installationValueCost (width : ℕ → {r : ℝ // 0 < r}) (slope cost : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ((width i : ℝ) * slope i) * cost i

/-- For widths at most one, the total derivative weight also bounds the
value weight. No term beyond the actual finite history is used. -/
theorem installationValueCost_le_derivativeCost
    {width : ℕ → {r : ℝ // 0 < r}} {slope cost : ℕ → ℝ} {m : ℕ}
    (hw : ∀ i < m, (width i : ℝ) ≤ 1) (hs : ∀ i < m, 0 ≤ slope i)
    (ht : ∀ i < m, 0 ≤ cost i) :
    installationValueCost width slope cost m ≤ installationDerivativeCost slope cost m := by
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hs i h) (hw i h)) (ht i h)

/-- Construct the finite installation used in the height theorem. Its map
sequence is literally `F`, and its stored increments are the differences
in the measured native table. The two sums retain their distinct weights. -/
theorem exists_finite_installation_to_of_native_steps [CompactSpace M] [T2Space M]
    (auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : V →L[ℝ] E a) (F : ℕ → M → V) (m : ℕ)
      (width : ℕ → {r : ℝ // 0 < r}) (slope cost : ℕ → ℝ) (L η : ℝ),
      (∀ i < m, 0 ≤ slope i) → FiniteInstallationNativeSteps A F m width slope cost →
      (C * ‖P‖) * installationDerivativeCost slope cost m ≤ L →
      (C * ‖P‖) * installationValueCost width slope cost m ≤ η →
      ∃ I : FiniteInstallationTo auxiliary (P ∘ F 0) P (F m) L η,
        I.K = m ∧ I.F = F ∧ I.U = fun i ↦ F (i + 1) - F i := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨C, hC, use⟩ := exists_installation_displacement_price auxiliary A a
  refine ⟨C, hC, ?_⟩
  intro P F m width slope cost L η hs steps derivBudget valueBudget
  let U := fun j ↦ F (j + 1) - F j
  let d := fun j ↦ ((C * ‖P‖) * (slope j * cost j)).toNNReal
  let v := fun j ↦ (C * ‖P‖) * (((width j : ℝ) * slope j) * cost j)
  have hd (j : ℕ) (hj : j < m) : (d j : ℝ) = (C * ‖P‖) * (slope j * cost j) :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hC.le (norm_nonneg P))
      (mul_nonneg (hs j hj) (steps j hj).1))
  have germ (j : ℕ) (hj : j < m) (p : M) : Nonempty
      (InstallationDisplacementGerm A (P ∘ U j) (width j) (slope j) (‖P‖ * cost j) p) :=
    ((steps j hj).2 p).map fun G ↦ G.project P
  have measured (j : ℕ) (hj : j < m) := use (P ∘ U j) (width j) (slope j) (‖P‖ * cost j)
    (hs j hj) (mul_nonneg (norm_nonneg _) (steps j hj).1) (germ j hj)
  let I : FiniteInstallationTo auxiliary (P ∘ F 0) P (F m) L η := {
    K := m, F := F, U := U, lip := d, value := v
    rawHeight := fun _ ↦ rfl, installed := rfl
    step := fun j _ x ↦ by
      change F (j + 1) x = F j x + (F (j + 1) x - F j x)
      abel
    regular := fun j hj x ↦ ((germ j hj x).some.contMDiffAt).of_le (by simp)
    derivativeBound := by
      intro j hj x
      rw [hd j hj]
      exact (measured j hj x).2.trans_eq (by ring)
    valueBound := fun j hj x ↦ (measured j hj x).1.trans_eq (by dsimp [v]; ring)
    derivativeBudget := by
      calc
        _ = ∑ j ∈ Finset.range m, (C * ‖P‖) * (slope j * cost j) :=
          Finset.sum_congr rfl fun j hj ↦ hd j (Finset.mem_range.mp hj)
        _ = (C * ‖P‖) * installationDerivativeCost slope cost m := (Finset.mul_sum ..).symm
        _ ≤ L := derivBudget
    valueBudget := by
      simpa only [v, installationValueCost, Finset.mul_sum] using valueBudget }
  exact ⟨I, rfl, rfl, rfl⟩

/-- The centered coordinate representation of the *whole* increment. Its
value at zero need not vanish. This permits a table obtained from two
actual physical maps to be used without supplying a separate germ model. -/
def nativeInstallationDisplacement (f : M → E N) (e : OpenPartialHomeomorph M X)
    (c : X) (s : {r : ℝ // 0 < r}) («λ₀» : ℝ) (w : X) : E N :=
  ((s : ℝ) * «λ₀»)⁻¹ • f (e.symm (c + (s : ℝ) • w))

private theorem installation_recenter (c z : X) (s : {r : ℝ // 0 < r}) :
    c + (s : ℝ) • ((s : ℝ)⁻¹ • (z - c)) = z := by
  rw [smul_smul, mul_inv_cancel₀ s.property.ne', one_smul]
  abel

/-- Recover the material germ from measurements of the actual successive
map difference in its centered coordinates. Smoothness is only used on
the genuine chart target. -/
def installationDisplacementGerm_of_coordinates (A : BufferedScalarAtlas ι n M)
    (f : M → E N) (hf : ContMDiff IM 𝓘(ℝ, E N) ∞ f) (s : {r : ℝ // 0 < r})
    («λ₀» t : ℝ) («hλ» : «λ₀» ≠ 0) (p : M) (i : ι) (hp : p ∈ A.observationBody i) (c : X)
    (val : ‖nativeInstallationDisplacement f (A.chart i) c s «λ₀»
      ((s : ℝ)⁻¹ • (A.chart i p - c))‖ ≤ t)
    (der : ‖fderiv ℝ (nativeInstallationDisplacement f (A.chart i) c s «λ₀»)
      ((s : ℝ)⁻¹ • (A.chart i p - c))‖ ≤ t) :
    InstallationDisplacementGerm A f s «λ₀» t p := by
  let e := A.chart i
  let w := (s : ℝ)⁻¹ • (e p - c)
  have hsource : p ∈ e.source := A.observationBody_subset_source i hp
  have htarget : c + (s : ℝ) • w ∈ e.target := by
    rw [show c + (s : ℝ) • w = e p from installation_recenter c (e p) s]
    exact e.map_source hsource
  refine ⟨i, hp, c, nativeInstallationDisplacement f e c s «λ₀», ?_, ?_, val, der⟩
  · filter_upwards [e.open_source.mem_nhds hsource] with y hy
    change f y = ((s : ℝ) * «λ₀») • (((s : ℝ) * «λ₀»)⁻¹ •
      f (e.symm (c + (s : ℝ) • ((s : ℝ)⁻¹ • (e y - c)))))
    rw [installation_recenter, e.left_inv hy, smul_smul, mul_inv_cancel₀ (mul_ne_zero s.property.ne' «hλ»), one_smul]
  · have chart : ContDiffAt ℝ ∞ (f ∘ (e.symm : X → M)) (c + (s : ℝ) • w) :=
      (hf.contMDiffAt.comp _ (contMDiffAt_symm_of_mem_maximalAtlas (A.smoothChart i) htarget)).contDiffAt
    have affine : ContDiff ℝ ∞ (fun y : X ↦ c + (s : ℝ) • y) :=
      contDiff_const.add (ContDiff.const_smul (s : ℝ) (contDiff_id : ContDiff ℝ ∞ (fun y : X ↦ y)))
    exact ContDiffAt.const_smul (((s : ℝ) * «λ₀»)⁻¹ : ℝ)
      (ContDiffAt.comp (g := f ∘ (e.symm : X → M))
        (f := fun y : X ↦ c + (s : ℝ) • y) w chart affine.contDiffAt)

/-- A finite native table read directly from the physical maps. At each
stage the two numbers measured are the value and derivative of the same
centered function. This allows a different chart and centre at every point. -/
theorem finiteInstallationNativeSteps_of_coordinates (A : BufferedScalarAtlas ι n M)
    (F : ℕ → M → V) (m : ℕ) (width : ℕ → {r : ℝ // 0 < r}) (slope cost : ℕ → ℝ)
    (smooth : ∀ i ≤ m, ContMDiff IM IV ∞ (F i)) (hslope : ∀ i < m, slope i ≠ 0)
    (ht : ∀ i < m, 0 ≤ cost i)
    (measured : ∀ j < m, ∀ p : M, ∃ (i : ι) (c : X), p ∈ A.observationBody i ∧
      let u := nativeInstallationDisplacement (F (j + 1) - F j) (A.chart i) c (width j) (slope j)
      let w := (width j : ℝ)⁻¹ • (A.chart i p - c)
      ‖u w‖ ≤ cost j ∧ ‖fderiv ℝ u w‖ ≤ cost j) :
    FiniteInstallationNativeSteps A F m width slope cost := by
  intro j hj
  refine ⟨ht j hj, ?_⟩
  intro p
  obtain ⟨i, c, hp, hv, hd⟩ := measured j hj p
  exact ⟨installationDisplacementGerm_of_coordinates A _
    ((smooth (j + 1) (by omega)).sub (smooth j hj.le)) (width j) (slope j) (cost j)
    (hslope j hj) p i hp c hv hd⟩

/-- The installed height at the zero correction state for any multiplier,
including `s * μ`. This has the exact initial-map expression used by the
uniform local construction. -/
theorem FiniteInstallationTo.zeroCorrectionHeight [CompactSpace M] [T2Space M]
    {auxiliary : Reference.Draft.Metric n M} {b : M → E a} {P : V →L[ℝ] E a}
    {start : M → V} {cb db L η : ℝ} (I : FiniteInstallationTo auxiliary b P start L η)
    (σ : ℝ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    Reference.Draft.heightMargins b d cb db → L < cb → 2 * η < db →
      Reference.Draft.heightMargins (fun x ↦ P (installedPosition start (fun _ ↦ 0) σ x)) d
        (cb - L) (db - 2 * η) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro d raw hl hv
  have same : installedPosition start (fun _ ↦ 0) σ = start := by
    funext x
    simp [installedPosition]
  rw [same]
  exact I.heightMargins raw hl hv

/-- Preprice the native movement and the metric debit, and realize both at
one finite installation. The entrance amplitude and the block thresholds
are elected from the atlas, analytic budget and low radius before this
history. The terminal slope is measured in physical units; the correction
chart width is selected once after the installed map is known and the
correction multiplier at that width is `s * μ`.

The stage widths below belong to the installation history. The final
observation radius is constrained by its own positive upper bound. -/
theorem exists_finite_installation_height_and_entry [CompactSpace M] [T2Space M]
    (g auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M)
    (blocks : ℕ → TransferBlock) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ∀ r, 0 < analytic r) (a : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let h := physicalInitialAmplitude A blocks analytic ρ hρ
    let threshold := physicalUniformThreshold A blocks analytic ρ hρ
    let hp : 0 < h := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (P : V →L[ℝ] E a) (cb db : ℝ), 0 < cb → 0 < db →
      ∃ allowance : ℝ, 0 < allowance ∧ (C * ‖P‖) * allowance < cb / 2 ∧
        2 * ((C * ‖P‖) * allowance) < db / 2 ∧
      ∀ (F : ℕ → M → V) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
        (width : ℕ → {r : ℝ // 0 < r}) (slope cost : ℕ → ℝ) (m J : ℕ) (μ : ℝ),
        ContMDiff IM IV ∞ (F 0) → Reference.Draft.heightMargins (P ∘ F 0) d cb db →
        (blocks 0).grade ≤ J → 0 < μ → μ ≤ 1 → (∀ j < m, 0 < slope j) →
        (∀ j < m, (width j : ℝ) ≤ 1) → FiniteInstallationNativeSteps A F m width slope cost →
        installationDerivativeCost slope cost m ≤ allowance →
        (∀ x v, |(originalResidual g (F 0) x v v - ∑ i ∈ Finset.range m, debit i x v v) / μ ^ 2| ≤
          η * g.inner x v v) →
        (∀ i < m, ∀ x v, |ActualMetricHistory.stageError F debit slope i x v v| ≤
          initialStageTolerance μ slope m η i * g.inner x v v) →
        ∃ I : FiniteInstallationTo auxiliary (P ∘ F 0) P (F m) (cb / 2) (db / 4),
          I.K = m ∧ I.F = F ∧ I.U = (fun i ↦ F (i + 1) - F i) ∧ ContMDiff IM IV ∞ (F m) ∧
          (∀ x v, |originalResidual g (F m) x v v| ≤ (1 / 2 : ℝ) * g.inner x v v) ∧
          ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
            Reference.Draft.heightMargins (fun x ↦ P (installedPosition (F m) (fun _ ↦ 0)
              ((s : ℝ) * μ) x)) d (cb / 2) (db / 2) ∧
            ∀ c : ι → X, PhysicalEntryAtScale A c s hs blocks g (F m) μ h hp hsmall threshold ρ J := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro d h threshold hp hsmall
  obtain ⟨C, hC, height⟩ := exists_finite_installation_to_of_native_steps auxiliary A a
  obtain ⟨η, hη, entry⟩ := exists_uniform_installed_physicalEntry A blocks g analytic ρ hρ ha
  refine ⟨C, η, hC, hη, ?_⟩
  intro P cb db hcb hdb
  have hcp : 0 ≤ C * ‖P‖ := mul_nonneg hC.le (norm_nonneg _)
  obtain ⟨allowance, hr, hL, hV⟩ := exists_projected_height_allowance hcp
    (half_pos hcb) (half_pos hdb)
  refine ⟨allowance, hr, hL, hV, ?_⟩
  intro F debit width slope cost m J μ rawSmooth rawHeight grade hμ hμ1 slopes widths steps paid
    initial stages
  have deriv := mul_le_mul_of_nonneg_left paid hcp
  have val := mul_le_mul_of_nonneg_left ((installationValueCost_le_derivativeCost widths
    (fun i hi ↦ (slopes i hi).le) (fun i hi ↦ (steps i hi).1)).trans paid) hcp
  obtain ⟨I, hK, hF, hU⟩ := height P F m width slope cost (cb / 2) (db / 4)
    (fun i hi ↦ (slopes i hi).le) steps (deriv.trans hL.le) (by linarith only [val, hV])
  have smooth := steps.smooth_prefix rawSmooth m le_rfl
  obtain ⟨half, radius⟩ := entry F debit slope m J μ grade smooth hμ hμ1 slopes initial stages
  refine ⟨I, hK, hF, hU, smooth, half, ?_⟩
  intro cap hcap
  obtain ⟨s, hscap, hs, allCenters⟩ := radius cap hcap
  refine ⟨s, hscap, hs, ?_, allCenters⟩
  have installed := I.zeroCorrectionHeight ((s : ℝ) * μ) rawHeight (by linarith only [hcb])
    (by linarith only [hdb])
  simpa only [show cb - cb / 2 = cb / 2 by ring, show db - 2 * (db / 4) = db / 2 by ring] using installed

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) fixedInstallationFormSeminorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- Start at the common scale already used to observe the installation.
The physical start map, the chart centres and this scale may all have been
chosen together. Every tensor derivative needed at the first grade is paid
by the actual slow remainder and the actual finite stage errors at this
scale. In particular the estimate at order zero has its own budget.

The entrance uses `s * μ` as its multiplier. Its low coordinate is the
zero accumulated correction, while its physical height is that of `F m`.
The spatial widths of the executed pulses enter the finite height table. -/
theorem exists_finite_installation_height_and_entry_at_scale [CompactSpace M] [T2Space M]
    (g auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M)
    (b : ℕ → TransferBlock) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ∀ r, 0 < analytic r) (a : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let dist₀ := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let h := physicalInitialAmplitude A b analytic ρ hρ
    let threshold := physicalUniformThreshold A b analytic ρ hρ
    let hp : 0 < h := (physicalInitialAmplitude_spec A b analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A b analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    ∃ C : ℝ, 0 < C ∧ ∀ (P : V →L[ℝ] E a) (cb db : ℝ), 0 < cb → 0 < db →
      ∃ allowance : ℝ, 0 < allowance ∧ (C * ‖P‖) * allowance < cb / 2 ∧
        2 * ((C * ‖P‖) * allowance) < db / 2 ∧
      ∀ (F : ℕ → M → V) (H : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
        (width : ℕ → {r : ℝ // 0 < r}) (slope cost : ℕ → ℝ) (m : ℕ) (μ : ℝ)
        (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1),
        ContMDiff IM IV ∞ (F 0) → Reference.Draft.heightMargins (P ∘ F 0) dist₀ cb db →
        0 < μ → (∀ i < m, 0 < slope i) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H i)) →
        FiniteInstallationNativeSteps A F m width slope cost →
        installationDerivativeCost slope cost m ≤ allowance →
        installationValueCost width slope cost m ≤ allowance →
        (∀ i, ∀ y ∈ A.observationSet c s i, ∀ k ≤ (b 0).grade,
          ‖iteratedFDeriv ℝ k (nativeInstallationRemainder g (F 0) H m μ (A.chart i) (c i) s) y‖ ≤ h / 2) →
        (∀ j < m, ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k ≤ (b 0).grade,
          ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope j (A.chart i) (c i) s) y‖ ≤
            initialStageTolerance μ slope m (h / 2) j) →
        ∃ I : FiniteInstallationTo auxiliary (P ∘ F 0) P (F m) (cb / 2) (db / 4),
          I.K = m ∧ I.F = F ∧ I.U = (fun j ↦ F (j + 1) - F j) ∧
          ContMDiff IM IV ∞ (F m) ∧
          Reference.Draft.heightMargins (fun x ↦ P (installedPosition (F m) (fun _ ↦ 0)
            ((s : ℝ) * μ) x)) dist₀ (cb / 2) (db / 2) ∧
          BlockEntrance (PhysicalIterationStandard A c s hs b g (F m) ((s : ℝ) * μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 threshold ρ 0
            (PhysicalIterationState.first h hp hsmall) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro dist₀ h threshold hp hsmall
  obtain ⟨C, hC, height⟩ := exists_finite_installation_to_of_native_steps auxiliary A a
  refine ⟨C, hC, ?_⟩
  intro P cb db hcb hdb
  have hcp : 0 ≤ C * ‖P‖ := mul_nonneg hC.le (norm_nonneg _)
  obtain ⟨allowance, hr, hL, hV⟩ := exists_projected_height_allowance hcp (half_pos hcb) (half_pos hdb)
  refine ⟨allowance, hr, hL, hV, ?_⟩
  intro F H width slope cost m μ c s hs raw hb hμ hslope hH steps hd hv debit stages
  have deriv := (mul_le_mul_of_nonneg_left hd hcp).trans hL.le
  have val := mul_le_mul_of_nonneg_left hv hcp
  obtain ⟨I, hK, hF, hU⟩ := height P F m width slope cost (cb / 2) (db / 4)
    (fun i hi ↦ (hslope i hi).le) steps deriv (by linarith only [val, hV])
  have smooth := steps.smooth_prefix raw
  refine ⟨I, hK, hF, hU, smooth m le_rfl, ?_, ?_⟩
  · have installed := I.zeroCorrectionHeight ((s : ℝ) * μ) hb (by linarith only [hcb])
      (by linarith only [hdb])
    simpa only [show cb - cb / 2 = cb / 2 by ring, show db - 2 * (db / 4) = db / 2 by ring] using installed
  · exact uniform_physicalBlockEntrance_of_installed_jets A b g analytic ρ hρ ha
      F H slope m μ hμ hslope smooth hH c s hs debit stages

end CriticalEmbedding.Endpoint
