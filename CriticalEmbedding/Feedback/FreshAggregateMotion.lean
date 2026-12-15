import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! A single movement allowance for finite signed grades on one physical
partition. The overlap count is paid once per grade, not once per sample.
The norm and all derivatives are estimates on the same aggregate field. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

set_option quotPrecheck false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

section FreshAggregateMotion

/-- One signed grade, allowing arbitrary local charts. Every occupied
point receives its value and every observer derivative from the same
placed column. The count concerns actual amplitude supports only. -/
theorem fresh_placed_grade_motion
    {I : Type*} [Fintype I] (site : Site) (owner : I → L)
    (chart : ∀ i, NormalMeanChart S h site.G (site.chart (owner i)) site.slope)
    (region : I → Set M)
    (window : ∀ i, (site.chart (owner i)).symm '' (chart i).support ⊆ site.window (owner i))
    (placed : ∀ i, region i ⊆ (site.chart (owner i)).symm '' (chart i).support)
    (cap : ℕ) (overlap : ∀ x, (Finset.univ.filter (fun i => x ∈ region i)).card ≤ cap)
    (J : ℕ) (d : Pos) (one : (d:ℝ) ≤ 1)
    (P : I → QuarticMeanField n M) (supp : ∀ i, tsupport (P i).field ⊆ region i)
    (A K : ℝ) (na : 0 ≤ A) (nk : 0 ≤ K)
    (native : ∀ i, (∀ y ∈ (chart i).domain,
        ‖(P i).field ((site.chart (owner i)).symm y)‖ ≤ A) ∧
      ForcingJet J d (chart i).domain (chart i).domain
        (fderiv ℝ ((P i).field ∘ ((site.chart (owner i)).symm : X → M))) K)
    (o : L) (z : X) (hz : z ∈ site.obs o) :
    let V := finiteNormalMean Finset.univ P
    ‖V.field ((site.chart o).symm z)‖ ≤ (cap:ℝ) * A ∧
    ∀ t ≤ J, (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1)
      (V.field ∘ ((site.chart o).symm : X → M)) z‖ ≤
        (cap:ℝ) * ((normalMeanChartPrice site J:ℝ) * K) := by
  classical
  intro V
  let e := site.chart o
  let x := e.symm z
  have pay (B : ℝ) (bn : 0 ≤ B) :
      (∑ i : I, if x ∈ region i then B else 0) ≤ (cap:ℝ) * B := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap x) bn
  constructor
  · have same : V.field x = ∑ i, (P i).field x := by
      simp only [V, finiteNormalMean, Finset.sum_apply]
    change ‖V.field x‖ ≤ _
    rw [same]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (pay A na)
    apply Finset.sum_le_sum
    intro i _
    by_cases hit : x ∈ region i
    · rw [if_pos hit]
      obtain ⟨y,hy,eqy⟩ := placed i hit
      rw [← eqy]
      exact (native i).1 y ((chart i).buffered hy)
    · have off : x ∉ tsupport (P i).field := fun hx => hit (supp i hx)
      have zero : (P i).field x = 0 := (notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
      rw [if_neg hit, zero, norm_zero]
  intro t ht
  let f := fun i => (P i).field ∘ (e.symm : X → M)
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o)
    (site.center o) site.scale hz
  have inverse := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) target
  have reg (i : I) (_ : i ∈ Finset.univ) : ContDiffAt ℝ (t+1:ℕ) (f i) z :=
    (((P i).smooth.contMDiffAt.comp z inverse).contDiffAt).of_le (by simp)
  have eqn : V.field ∘ (e.symm : X → M) = ∑ i, f i := by
    funext y
    simp only [V, finiteNormalMean, Function.comp_apply, Finset.sum_apply, f]
  change (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (V.field ∘ (e.symm : X → M)) z‖ ≤ _
  rw [eqn, iteratedFDeriv_sum_apply reg]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg d.property.le t)).trans
  rw [Finset.mul_sum]
  apply le_trans _ (pay _ (mul_nonneg (normalMeanChartPrice site J).2 nk))
  apply Finset.sum_le_sum
  intro i _
  by_cases hit : x ∈ region i
  · rw [if_pos hit]
    exact placedNormalMean_observed site (owner i) (chart i) (P i) one
      (window i) ((supp i).trans (placed i)) (native i).2 o z hz t ht
  · have off : x ∉ tsupport (P i).field := fun hx => hit (supp i hx)
    rw [if_neg hit, show iteratedFDeriv ℝ (t+1) (f i) z = 0 from
      placedNormalMean_zero_off site (P i) o z hz off t, norm_zero, mul_zero]

#print axioms fresh_placed_grade_motion

/-- The coefficients of the signed trajectory are powers of the same
width used in the native velocity bill; only one inverse width survives.
This applies before choosing any particular registered chart family. -/
theorem fresh_aggregate_motion_at_overlap
    {I : Type*} [Fintype I] (site : Site) (owner : I → L)
    (chart : ∀ i, NormalMeanChart S h site.G (site.chart (owner i)) site.slope)
    (region : I → Set M)
    (window : ∀ i, (site.chart (owner i)).symm '' (chart i).support ⊆ site.window (owner i))
    (placed : ∀ i, region i ⊆ (site.chart (owner i)).symm '' (chart i).support)
    (cap : ℕ) (overlap : ∀ x, (Finset.univ.filter (fun i => x ∈ region i)).card ≤ cap)
    (p N : ℕ) (d : Pos) (one : (d:ℝ) ≤ 1) (wide : site.δ ≤ d)
    (P : Fin (p+1) → I → QuarticMeanField n M)
    (supp : ∀ j i, tsupport (P j i).field ⊆ region i)
    (A K : Fin (p+1) → ℝ) (nnA : ∀ j, 0 ≤ A j) (nnK : ∀ j, 0 ≤ K j)
    (native : ∀ j i, (∀ y ∈ (chart i).domain,
        ‖(P j i).field ((site.chart (owner i)).symm y)‖ ≤ A j / (d:ℝ)^j.val) ∧
      ForcingJet (N+2) d (chart i).domain (chart i).domain
        (fderiv ℝ ((P j i).field ∘ ((site.chart (owner i)).symm : X → M)))
        (K j / (d:ℝ)^(j.val+1))) :
    let V := fun j => finiteNormalMean Finset.univ (P j)
    let normal := finiteNormalMean Finset.univ (fun j : Fin (p+1) =>
      (⟨(d:ℝ)^j.val • (V j).field, (show ContDiff ℝ ∞ (fun u : CriticalEmbedding.E (criticalDim n) => (d:ℝ)^j.val • u) from
      contDiff_id.const_smul _).contMDiff.comp (V j).smooth⟩ : QuarticMeanField n M))
    let value := (cap:ℝ) * ∑ j, A j
    let speed := ((cap:ℝ)*(normalMeanChartPrice site (N+2):ℝ) / (d:ℝ)) * ∑ j, K j
    ∀ o z, z ∈ site.obs o →
      meanObservationPrice (normal.field ∘ ((site.chart o).symm : X → M)) z N site.δ ≤
        max value (((N+3:ℕ):ℝ)*speed) := by
  classical
  intro V normal value speed o z hz
  let e := site.chart o
  let W := fun j : Fin (p+1) => (⟨(d:ℝ)^j.val • (V j).field,
    (show ContDiff ℝ ∞ (fun u : CriticalEmbedding.E (criticalDim n) => (d:ℝ)^j.val • u) from
      contDiff_id.const_smul _).contMDiff.comp (V j).smooth⟩ : QuarticMeanField n M)
  have price (j : Fin (p+1)) := fresh_placed_grade_motion site owner chart region
    window placed cap overlap (N+2) d one (P j) (supp j) (A j / (d:ℝ)^j.val)
    (K j / (d:ℝ)^(j.val+1)) (div_nonneg (nnA j) (pow_nonneg d.property.le _))
    (div_nonneg (nnK j) (pow_nonneg d.property.le _)) (native j) o z hz
  have position : ‖normal.field (e.symm z)‖ ≤ value := by
    have evalAt : normal.field (e.symm z) =
        ∑ j : Fin (p+1), (d:ℝ)^j.val • (V j).field (e.symm z) := by
      simp only [normal, finiteNormalMean, Finset.sum_apply, Pi.smul_apply]
    rw [evalAt]
    apply (norm_sum_le _ _).trans
    dsimp only [value]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos d.property _)]
    apply (mul_le_mul_of_nonneg_left (price j).1 (pow_nonneg d.property.le j.val)).trans_eq
    field_simp [d.property.ne'] <;> ring
  have velocity (t : ℕ) (ht : t ≤ N+2) :
      site.δ^t * ‖iteratedFDeriv ℝ (t+1) (normal.field ∘ (e.symm : X → M)) z‖ ≤ speed := by
    let fee := fun j : Fin (p+1) =>
      ((cap:ℝ)*(normalMeanChartPrice site (N+2):ℝ) / (d:ℝ)) * K j
    have hfee : speed = ∑ j, fee j := Finset.mul_sum _ _ _
    rw [hfee]
    refine finiteNormalMean_observed_jet site W o z hz t site.δ d
      (Real.rpow_nonneg site.positive.le _) wide fee ?_
    intro j
    have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o)
      (site.center o) site.scale hz
    have inverse := contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) target
    let f := (V j).field ∘ (e.symm : X → M)
    have regular : ContDiffAt ℝ (t+1:ℕ) f z :=
      (((V j).smooth.contMDiffAt.comp z inverse).contDiffAt).of_le (by simp)
    change (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (fun x => (d:ℝ)^j.val • f x) z‖ ≤ fee j
    rw [iteratedFDeriv_const_smul_apply' regular, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos d.property _), mul_left_comm]
    apply (mul_le_mul_of_nonneg_left ((price j).2 t ht) (pow_nonneg d.property.le j.val)).trans_eq
    dsimp only [fee]
    rw [pow_succ]
    field_simp [d.property.ne'] <;> ring
  unfold meanObservationPrice
  apply max_le_max position
  calc
    _ ≤ ∑ _j : Fin (N+3), speed := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_iteratedFDeriv_fderiv]
      exact velocity i.val (by have hi := i.isLt; omega)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

#print axioms fresh_aggregate_motion_at_overlap

/-- Absorb the two aggregate fees before choosing the amplitude, allowing
the position sum to grow as δ^(-9/2) and the native speed sum as δ^(-4).
There is no loss in the number of sampled sites or signed sheets. -/
theorem exists_fresh_aggregate_motion_payment (N : ℕ) (overlap chart : ℝ≥0)
    (A₀ K₀ : ℝ) :
    ∃ threshold > (0:ℝ), ∀ a > (0:ℝ), a ≤ threshold →
    ∀ δ > (0:ℝ), ∀ (C : ℝ≥0), C ≤ chart → ∀ A K : ℝ, 0 ≤ K →
      A ≤ δ^(-9/2:ℝ)*A₀ → K ≤ δ^(-4:ℝ)*K₀ →
      max ((overlap:ℝ)*A)
        (((N+3:ℕ):ℝ)*(((overlap:ℝ)*(C:ℝ)/Real.sqrt δ)*K)) ≤
      3*a^(-(1/40:ℝ))*δ^(-9/2:ℝ) := by
  let t := ((N+3:ℕ):ℝ)
  let B := max ((overlap:ℝ)*|A₀|) (t*(overlap:ℝ)*(chart:ℝ)*|K₀|)
  have bn : 0 ≤ B := (mul_nonneg overlap.2 (abs_nonneg A₀)).trans (le_max_left _ _)
  have cut := fixedSourceThreshold_spec bn (by norm_num : (0:ℝ)<1/40) (by norm_num : (0:ℝ)<1)
  refine ⟨fixedSourceThreshold B (1/40) 1,cut.1,?_⟩
  intro a ha entry δ hδ C cc A K kn av kv
  have raw := cut.2.2 a 1 ha entry one_pos le_rfl 1 le_rfl B bn le_rfl
  have paid : B ≤ a^(-(1/40:ℝ)) := by
    rw [Real.rpow_neg ha.le,← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos ha _)).mpr
    simpa only [one_mul,mul_one,pow_one,mul_comm] using raw
  have prepaid : B ≤ 3*a^(-(1/40:ℝ)) :=
    paid.trans (le_mul_of_one_le_left (Real.rpow_nonneg ha.le _) (by norm_num))
  have divide : δ^(-4:ℝ)/Real.sqrt δ = δ^(-9/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg hδ.le,← Real.rpow_add hδ]
    norm_num
  refine le_trans (max_le ?_ ?_)
    (mul_le_mul_of_nonneg_right prepaid (Real.rpow_nonneg hδ.le _))
  · have av' := av.trans (mul_le_mul_of_nonneg_left (le_abs_self A₀) (Real.rpow_nonneg hδ.le _))
    exact (mul_le_mul_of_nonneg_left av' overlap.2).trans
      ((le_of_eq (show (overlap:ℝ)*(δ^(-9/2:ℝ)*|A₀|) = ((overlap:ℝ)*|A₀|)*δ^(-9/2:ℝ) by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)))
  · have kv' := kv.trans (mul_le_mul_of_nonneg_left (le_abs_self K₀) (Real.rpow_nonneg hδ.le _))
    have c : (overlap:ℝ)*(C:ℝ)/Real.sqrt δ ≤ (overlap:ℝ)*(chart:ℝ)/Real.sqrt δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cc overlap.2) (Real.sqrt_nonneg _)
    have product := mul_le_mul c kv' kn
      (div_nonneg (mul_nonneg overlap.2 chart.2) (Real.sqrt_nonneg _))
    calc
      _ ≤ t*(((overlap:ℝ)*(chart:ℝ)/Real.sqrt δ)*(δ^(-4:ℝ)*|K₀|)) :=
        mul_le_mul_of_nonneg_left product (Nat.cast_nonneg _)
      _ = (t*(overlap:ℝ)*(chart:ℝ)*|K₀|) * (δ^(-4:ℝ)/Real.sqrt δ) := by ring
      _ ≤ _ := by
        rw [divide]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)

#print axioms exists_fresh_aggregate_motion_payment

end FreshAggregateMotion
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

