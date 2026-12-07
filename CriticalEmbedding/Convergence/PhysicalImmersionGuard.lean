import CriticalEmbedding.Convergence.PhysicalLowNeighbourhood
import CriticalEmbedding.Installation.NativeEllipticity
import CriticalEmbedding.Installation.PolarGap

/-!
# A common immersion and normal-space guard from the original metric

The prescribed positive metric on the compact physical observation bodies
prices the first-array coercivity before a reference map or smoothing scale
is selected. A reference satisfying the original half-relative residual
bound lands in this class. The actual finite-atlas low norm then keeps the
unfiltered position and the position from the coupled comparison in the
same smaller full-rank neighbourhood, at every physical point.

The normal comparison is the ambient polar on the actual normal spaces.
Its displacement divided by `μ` stays bounded independently of `μ`.
These are the first-array and normal-space estimates from TeX 3333–3352,
3378–3405 and 3457–3462.
-/

noncomputable section
open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped Topology ContDiff

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Installation.FirstJetClass Installation.PolarGap Smoothing

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Compare to the actual reference first array in one chart, at one point.
Both the immersion floor and the polar refer to the displayed updated map.
The estimate for positive derivatives includes the Hessian and third derivative. -/
def PhysicalImmersionGuardAt (d : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r})
    (μ B a : ℝ) (F U : M → Y) (y : X) : Prop :=
  let f := nativePosition (F ∘ (d.symm : X → M)) c s
  let f' := nativePosition (installedPosition F U ((s : ℝ)*μ) ∘ (d.symm : X → M)) c s
  let T := fderiv ℝ f y
  let T' := fderiv ℝ f' y
  (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j f' y - iteratedFDeriv ℝ j f y‖ ≤ μ*(a/12)) ∧
    T' ∈ firstJets (B + a/12) (a - a/12) ∧
    ‖(firstJetNormal T').starProjection - (firstJetNormal T).starProjection‖ ≤ μ/4 ∧
    ∃ e : firstJetNormal T ≃ₗᵢ[ℝ] firstJetNormal T',
      (∀ v, (e v : Y) = actualAmbientPolar (firstJetNormal T').starProjection (firstJetNormal T).starProjection (v : Y)) ∧
      ∀ v, ‖μ⁻¹ • ((e v : Y) - (v : Y))‖ ≤ (7/12 : ℝ)*‖v‖

private theorem installed_nativePosition (d : OpenPartialHomeomorph M X) (c : X)
    (s : {r : ℝ // 0 < r}) (μ : ℝ) (F U : M → Y) :
    let w := U ∘ ((nativeChart d c s).symm : X → M)
    nativePosition (installedPosition F U ((s : ℝ)*μ) ∘ (d.symm : X → M)) c s =
      nativePosition (F ∘ (d.symm : X → M)) c s + μ • (w - fun _ => w 0) := by
  intro w
  funext z
  change (s : ℝ)⁻¹ • ((F (d.symm (c + (s : ℝ) • z)) + ((s : ℝ)*μ) • U (d.symm (c + (s : ℝ) • z))) -
    (F (d.symm c) + ((s : ℝ)*μ) • U (d.symm c))) =
    (s : ℝ)⁻¹ • (F (d.symm (c + (s : ℝ) • z)) - F (d.symm c)) +
      μ • (U (d.symm (c + (s : ℝ) • z)) - U (d.symm (c + (s : ℝ) • (0 : X))))
  rw [smul_zero, add_zero, add_sub_add_comm, smul_add, ← smul_sub, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ s.property.ne', one_mul]

/-- The three unweighted derivatives of the actual incoming displacement
control both its installed first array and its divided polar comparison.
There is no reference-Hessian price in this variation estimate. -/
theorem physicalImmersionGuard_of_lowPosition (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) {μ B a : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : 0 < a)
    (F U : M → Y) (hF : ContMDiff IM IY ∞ F) (hU : ContMDiff IM IY ∞ U)
    (hsmall : ‖A.lowPosition c s U hU‖ ≤ a/12) (i : ι) (y : X) (hy : y ∈ A.observationSet c s i)
    (hT : fderiv ℝ (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y ∈ firstJets B a) :
    PhysicalImmersionGuardAt (A.chart i) (c i) s μ B a F U y := by
  unfold PhysicalImmersionGuardAt
  intro f f' T T'
  let q := A.nativeCharts c s i
  let w := U ∘ (q.symm : X → M)
  have hq := nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s
  have hyq : y ∈ q.target := nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s hy
  have reg (V : M → Y) (hv : ContMDiff IM IY ∞ V) : ContDiffAt ℝ ∞ (V ∘ (q.symm : X → M)) y :=
    ((hv (q.symm y)).comp y (contMDiffAt_symm_of_mem_maximalAtlas hq hyq)).contDiffAt
  have hw : ContDiffAt ℝ ∞ w y := reg U hU
  have hf : ContDiffAt ℝ ∞ f y := by
    change ContDiffAt ℝ ∞ (fun z => (s : ℝ)⁻¹ • ((F ∘ (q.symm : X → M)) z - F ((A.chart i).symm (c i)))) y
    exact ((reg F hF).sub contDiffAt_const).const_smul _
  have hlow j (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j w y‖ ≤ a/12 :=
    (A.lowPosition_norm_le_iff c s U hU (by positivity)).mp hsmall i j hj y hy
  have update : f' = f + μ • (w - fun _ => w 0) := installed_nativePosition (A.chart i) (c i) s μ F U
  have hjets (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) :
      ‖iteratedFDeriv ℝ j f' y - iteratedFDeriv ℝ j f y‖ ≤ μ*(a/12) := by
    have hwj : ContDiffAt ℝ j w y := hw.of_le (by simp)
    let centered : X → Y := w - fun _ : X => w 0
    have hwsub : ContDiffAt ℝ j centered y := hwj.sub contDiffAt_const
    rw [update]
    change ‖iteratedFDeriv ℝ j (f + fun z : X ↦ μ • centered z) y -
      iteratedFDeriv ℝ j f y‖ ≤ μ*(a/12)
    rw [iteratedFDeriv_add_apply (hf.of_le (by simp)) (hwsub.const_smul μ)]
    have scaled : iteratedFDeriv ℝ j (fun z : X ↦ μ • centered z) y =
        μ • iteratedFDeriv ℝ j centered y := by
      change iteratedFDeriv ℝ j (μ • centered : X → Y) y = _
      exact iteratedFDeriv_const_smul_apply hwsub
    rw [scaled]
    dsimp only [centered]
    rw [iteratedFDeriv_sub_apply hwj contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (w 0), Pi.zero_apply, sub_zero,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left (hlow j hj3) hμ.le
  let D := fderiv ℝ w y
  have hD : ‖D‖ ≤ a/12 := by simpa only [D, norm_iteratedFDeriv_one] using hlow 1 (by omega)
  have hfirst : T' = T + μ • D := by
    change fderiv ℝ f' y = fderiv ℝ f y + μ • fderiv ℝ w y
    rw [update]
    exact ((hf.differentiableAt (by simp)).hasFDerivAt.add
      (((hw.differentiableAt (by simp)).hasFDerivAt.sub_const (w 0)).const_smul μ)).fderiv
  have hstep : μ*‖D‖ ≤ a/12 :=
    (mul_le_mul_of_nonneg_left hD hμ.le).trans (mul_le_of_le_one_left (by positivity) hμ1)
  have hpert : ‖T-T'‖ ≤ a/12 := by
    rw [hfirst, show T - (T + μ • D) = -(μ • D) by abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    exact hstep
  let projection (V : X →L[ℝ] Y) := (firstJetNormal V).starProjection
  let transport (V : X →L[ℝ] Y) : Prop :=
    ∃ e : firstJetNormal T ≃ₗᵢ[ℝ] firstJetNormal V,
      (∀ v, (e v : Y) = actualAmbientPolar (projection V) (projection T) (v : Y)) ∧
      ∀ v, ‖μ⁻¹ • ((e v : Y)-(v : Y))‖ ≤ (7/12 : ℝ)*‖v‖
  refine ⟨hjets,mem_firstJets_of_perturbation hT hpert,?_,?_⟩
  · change ‖projection T' - projection T‖ ≤ μ/4
    rw [congrArg projection hfirst]
    apply (normal_projection_gap T D a μ ha hμ.le hT.2 (by linarith)).trans
    calc
      (μ*‖D‖)*(3/a) ≤ (μ*(a/12))*(3/a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hμ.le) (by positivity)
      _ = μ/4 := by field_simp [ha.ne'] <;> ring
  · apply (congrArg transport hfirst).mpr
    obtain ⟨e,he,hbound⟩ := exists_normal_transport_divided_bound T D a μ ha hμ hμ1 hT.2 (by linarith)
    refine ⟨e,he,?_⟩
    intro v
    apply (hbound v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    calc
      (7/a)*‖D‖ ≤ (7/a)*(a/12) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 7/12 := by field_simp [ha.ne'] <;> ring

private theorem injective_of_firstJetClass {B a : ℝ} (ha : 0 < a) {T : X →L[ℝ] Y}
    (hT : T ∈ firstJets B a) : Function.Injective T := by
  intro p q hpq
  have hd := hT.2 (p-q)
  rw [map_sub, hpq, sub_self, norm_zero] at hd
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  by_contra hne
  have hpos : 0 < ‖p-q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  exact (not_lt_of_ge hd) (mul_pos ha hpos)

/-- Positivity of the actual native first array on every observing body
implies injectivity of the true manifold differential at every point. -/
theorem mfderiv_injective_of_native_firstJets (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) {B a : ℝ} (ha : 0 < a)
    (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (hjets : ∀ i, ∀ y ∈ A.observationSet c s i,
      fderiv ℝ (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y ∈ firstJets B a) :
    ∀ x : M, Function.Injective (mfderiv IM IY F x) := by
  intro x
  obtain ⟨i,hx,hwindow⟩ := A.native_windows_cover c s x
  let e := A.chart i
  let y := A.nativeCharts c s i x
  let z := c i + (s : ℝ) • y
  have hy : y ∈ A.observationSet c s i := A.native_window_subset_cutoff c s hs i (subset_closure hwindow)
  have hz : z ∈ e.target := (A.nativeCharts c s i).map_source hx
  have hxback : e.symm z = x := (A.nativeCharts c s i).left_inv hx
  have hreg : ContDiffAt ℝ ∞ (F ∘ (e.symm : X → M)) z :=
    ((hF (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas (A.smoothChart i) hz)).contDiffAt
  have hinj := injective_of_firstJetClass ha (hjets i y hy)
  rw [nativePosition_fderiv _ _ _ _ (hreg.differentiableAt (by simp))] at hinj
  have localInj : Function.Injective (mfderiv IM IY F (e.symm z)) := by
    let J := inverseChartTangent e z
    have surj := inverseChartTangent_surjective e (A.smoothChart i) hz
    intro v w hvw
    obtain ⟨p,rfl⟩ := surj v
    obtain ⟨q,rfl⟩ := surj w
    have hpq : fderiv ℝ (F ∘ (e.symm : X → M)) z p = fderiv ℝ (F ∘ (e.symm : X → M)) z q := by
      rw [fderiv_chart_repr_apply F e (A.smoothChart i) hz ((hF _).mdifferentiableAt (by simp)) p,
        fderiv_chart_repr_apply F e (A.smoothChart i) hz ((hF _).mdifferentiableAt (by simp)) q]
      exact congrArg (tangentSpaceCastModel IY (F (e.symm z))) hvw
    exact congrArg J (hinj hpq)
  rwa [hxback] at localInj

/-- A global immersion and its quantified actual normal comparison on every
material body. Each assertion uses the same installed map. -/
def PhysicalImmersionGuard (A : BufferedScalarAtlas ι n M) (c : ι → X) (s : {r : ℝ // 0 < r})
    (μ B a : ℝ) (F U : M → Y) : Prop :=
  (∀ i, ∀ y ∈ A.observationSet c s i, PhysicalImmersionGuardAt (A.chart i) (c i) s μ B a F U y) ∧
    ∀ x : M, Function.Injective (mfderiv IM IY (installedPosition F U ((s : ℝ)*μ)) x)

/-- The reference upper bound and coercivity floor have the same quantifier
order as the guard radius. The second position is the *physical* convolution
at width `s*b` from the coupled correction on the given actual tensor. -/
def UniformPhysicalImmersionGuard (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M)
    (B a ρ : ℝ) : Prop :=
  ∀ (F : M → Y), ContMDiff IM IY ∞ F →
    (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
    ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
    ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
    ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius →
    ∀ D : SymmetricTensorSection (I := IM) (M := M),
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
      PhysicalImmersionGuard A c s μ B a F W ∧ PhysicalImmersionGuard A c s μ B a F pair.1

/-- From the independently prescribed metric and one fixed buffered atlas,
choose a single positive radius for all admissible reference maps, common
scales, signed kernel orders and displacement–tensor inputs. -/
theorem exists_uniformPhysicalImmersionGuard (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) :
    ∃ B a ρ : ℝ, 0 < B ∧ 0 < a ∧ 0 < ρ ∧ ρ ≤ 1 ∧ UniformPhysicalImmersionGuard g A B a ρ := by
  obtain ⟨B,hB,a,ha,firsts⟩ := NativeEllipticity.exists_finite_native_firstJetClass g A.chart A.smoothChart
    (fun i => tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  obtain ⟨ρ,hρ,hρ1,low⟩ := A.exists_common_lowPosition_radius (F := Y) (show 0 < a/12 by positivity)
  refine ⟨B,a,ρ,hB,ha,hρ,hρ1,?_⟩
  intro F hF herr c s hs μ hμ hμ1 W hW hlow m b hb hbτ D pair
  let Wbar := A.smoothMap c s m b W
  have hWbar : ContMDiff IM IY ∞ Wbar := A.smoothMap_contMDiff c s m b hW
  have hpair : pair.1 = Wbar := (A.smoothMap_eq_physical c s m hb W).symm
  rw [hpair]
  obtain ⟨hraw,hsm⟩ := low c s hs m b hb hbτ W hW hlow
  have guard (U : M → Y) (hU : ContMDiff IM IY ∞ U) (hLU : ‖A.lowPosition c s U hU‖ ≤ a/12) :
      PhysicalImmersionGuard A c s μ B a F U := by
    have points (i : ι) (y : X) (hy : y ∈ A.observationSet c s i) :
        PhysicalImmersionGuardAt (A.chart i) (c i) s μ B a F U y := by
      have hphys : c i + (s : ℝ) • y ∈ tsupport (A.cutoff i) := by
        change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hy
        rwa [nativeOuterCutoff_tsupport] at hy
      exact physicalImmersionGuard_of_lowPosition A c s hμ hμ1 ha F U hF hU hLU i y hy
        (firsts F hF herr i (c i) s y hphys)
    refine ⟨points,?_⟩
    have scaled : ContMDiff IM IY ∞ (((s : ℝ)*μ) • U) :=
      (show ContDiff ℝ ∞ (fun v : Y => ((s : ℝ)*μ) • v) from contDiff_id.const_smul _).contMDiff.comp hU
    exact mfderiv_injective_of_native_firstJets A c s hs (show 0 < a-a/12 by linarith)
      (installedPosition F U ((s : ℝ)*μ)) (hF.add scaled) (fun i y hy => (points i y hy).2.1)
  exact ⟨guard W hW hraw.le, guard Wbar hWbar hsm.le⟩

/-- The prescribed metric on the actual compact manifold supplies the full
finite atlas and its immersion/normal-space class before any admissible map
is selected. The same cutoffs keep their unit bound for tensor gains. -/
theorem exists_compact_physicalImmersionGuard [CompactSpace M] [T2Space M] (g : Reference.Draft.Metric n M) :
    ∃ (I : Finset M) (A : BufferedScalarAtlas I n M), (∀ i w, |A.cutoff i w| ≤ 1) ∧
      ∃ B a ρ : ℝ, 0 < B ∧ 0 < a ∧ 0 < ρ ∧ ρ ≤ 1 ∧ UniformPhysicalImmersionGuard g A B a ρ := by
  obtain ⟨I,A,unit⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  exact ⟨I,A,unit,exists_uniformPhysicalImmersionGuard g A⟩

/-- A realized source debit gives the half-relative hypothesis from the
two actual decomposed quadratic estimates. This corollary retains the
unfiltered and filtered positions from the metric-priced guard. -/
theorem UniformPhysicalImmersionGuard.of_original_debit (g : Reference.Draft.Metric n M)
    (A : BufferedScalarAtlas ι n M) {B a ρ : ℝ} (guard : UniformPhysicalImmersionGuard g A B a ρ)
    (g' : Reference.Draft.Metric n M) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (H : CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (κ η : ℝ) (hsum : κ+η ≤ 1/2)
    (hcomp : ∀ x v, g'.inner x v v ≤ g.inner x v v) (hH : ∀ x v, |H x v v| ≤ κ*g'.inner x v v)
    (herr : ∀ x v, v ≠ 0 → 0 < originalResidual g F x v v-H x v v ∧
      originalResidual g F x v v-H x v v < η*g'.inner x v v)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (W : M → Y) (hW : ContMDiff IM IY ∞ W) (hw : ‖A.lowPosition c s W hW‖ ≤ ρ)
    (m : ℕ) {b : ℝ} (hb : 0 < b) (hbτ : 2*b ≤ A.radius)
    (D : SymmetricTensorSection (I := IM) (M := M)) :
    let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
    PhysicalImmersionGuard A c s μ B a F W ∧ PhysicalImmersionGuard A c s μ B a F pair.1 :=
  guard F hF (NativeEllipticity.original_residual_half_bound_of_debit g g' F H κ η hsum hcomp hH herr)
    c s hs μ hμ hμ1 W hW hw m b hb hbτ D

end CriticalEmbedding.Convergence
end
