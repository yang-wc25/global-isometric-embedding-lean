import Mathlib.Topology.VectorBundle.Riemannian

/-! # Continuity of the fiber operator norm between two Riemannian bundles -/

noncomputable section

open Bundle Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch05

private theorem norm_triple_comp_le
    {U W X Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : X →L[ℝ] Z) (L : W →L[ℝ] X)
    (B : U →L[ℝ] W) {r : ℝ} (hr : 0 ≤ r) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) :
    ‖A.comp (L.comp B)‖ ≤ r ^ 2 * ‖L‖ := by
  calc
    _ ≤ ‖A‖ * ‖L.comp B‖ := A.opNorm_comp_le _
    _ ≤ r * (‖L‖ * r) := mul_le_mul hA
      ((L.opNorm_comp_le B).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg L))) (norm_nonneg _) hr
    _ = r ^ 2 * ‖L‖ := by ring

private theorem exists_factor_near_one {a b : ℝ} (hab : a < b) :
    ∃ r : ℝ, 1 < r ∧ r ^ 2 * a < b := by
  have hp : Tendsto (fun r : ℝ => r ^ 2 * a) (𝓝[>] 1) (𝓝 (1 ^ 2 * a)) := by
    apply tendsto_inf_left
    exact (tendsto_id.pow 2).mul tendsto_const_nhds
  have hpos : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  exact (hpos.and ((tendsto_order.1 hp).2 b (by simpa using hab))).exists

/-- The operator norm in the original source and target fibers varies continuously
on their Hom total space. -/
theorem continuous_hom_bundle_opNorm
    {B F G : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V E : B → Type*}
    [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]
    [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle G E] :
    Continuous (fun t : TotalSpace (F →L[ℝ] G) (fun b => V b →L[ℝ] E b) => ‖t.2‖) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let T := TotalSpace (F →L[ℝ] G) (fun b => V b →L[ℝ] E b)
  let b₀ := t₀.proj
  let e := trivializationAt F V b₀
  let d := trivializationAt G E b₀
  have he₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  have hd₀ : b₀ ∈ d.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  let C (t : T) := ContinuousLinearMap.inCoordinates F V G E b₀ t.proj b₀ t.proj t.2
  let R (t : T) := (d.symmL ℝ b₀).comp ((C t).comp (e.continuousLinearMapAt ℝ b₀))
  obtain ⟨hbase, hC⟩ := (continuousAt_hom_bundle (RingHom.id ℝ) (F₁ := F) (E₁ := V)
    (F₂ := G) (E₂ := E) (fun t : T => t) (x₀ := t₀)).mp continuousAt_id
  have hR : ContinuousAt R t₀ :=
    continuousAt_const.clm_comp ((show ContinuousAt C t₀ from hC).clm_comp continuousAt_const)
  have hanchor : R t₀ = t₀.2 := by
    ext v
    change d.symmL ℝ b₀ (d.continuousLinearMapAt ℝ b₀
      (t₀.2 (e.symmL ℝ b₀ (e.continuousLinearMapAt ℝ b₀ v)))) = t₀.2 v
    rw [d.symmL_continuousLinearMapAt hd₀, e.symmL_continuousLinearMapAt he₀]
  have hlim : Tendsto (fun t => ‖R t‖) (𝓝 t₀) (𝓝 ‖t₀.2‖) := by
    rw [← hanchor]
    exact hR.norm
  have hcompare (r : ℝ) (hr : 1 < r) : ∀ᶠ t : T in 𝓝 t₀,
      ‖R t‖ ≤ r ^ 2 * ‖t.2‖ ∧ ‖t.2‖ ≤ r ^ 2 * ‖R t‖ := by
    have hr₀ := (zero_lt_one.trans hr).le
    filter_upwards [hbase.eventually (eventually_norm_symmL_trivializationAt_self_comp_lt F V b₀ hr),
      hbase.eventually (eventually_norm_symmL_trivializationAt_comp_self_lt F V b₀ hr),
      hbase.eventually (eventually_norm_symmL_trivializationAt_self_comp_lt G E b₀ hr),
      hbase.eventually (eventually_norm_symmL_trivializationAt_comp_self_lt G E b₀ hr),
      hbase.eventually (e.open_baseSet.mem_nhds he₀), hbase.eventually (d.open_baseSet.mem_nhds hd₀)]
      with t hV₁ hV₂ hE₁ hE₂ he hd
    let vf := (e.symmL ℝ b₀).comp (e.continuousLinearMapAt ℝ t.proj)
    let vi := (e.symmL ℝ t.proj).comp (e.continuousLinearMapAt ℝ b₀)
    let ef := (d.symmL ℝ b₀).comp (d.continuousLinearMapAt ℝ t.proj)
    let ei := (d.symmL ℝ t.proj).comp (d.continuousLinearMapAt ℝ b₀)
    have forward : R t = ef.comp (t.2.comp vi) := by ext v; rfl
    have backward : t.2 = ei.comp ((R t).comp vf) := by
      ext v
      change t.2 v = d.symmL ℝ t.proj (d.continuousLinearMapAt ℝ b₀ (d.symmL ℝ b₀
        (d.continuousLinearMapAt ℝ t.proj (t.2 (e.symmL ℝ t.proj (e.continuousLinearMapAt ℝ b₀
          (e.symmL ℝ b₀ (e.continuousLinearMapAt ℝ t.proj v))))))))
      rw [e.continuousLinearMapAt_symmL he₀, e.symmL_continuousLinearMapAt he,
        d.continuousLinearMapAt_symmL hd₀, d.symmL_continuousLinearMapAt hd]
    constructor
    · calc ‖R t‖ = ‖ef.comp (t.2.comp vi)‖ := congrArg norm forward
          _ ≤ _ := norm_triple_comp_le ef t.2 vi hr₀ hE₁.le hV₂.le
    · calc ‖t.2‖ = ‖ei.comp ((R t).comp vf)‖ := congrArg norm backward
          _ ≤ _ := norm_triple_comp_le ei (R t) vf hr₀ hE₂.le hV₁.le
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨r, hr, hcut⟩ := exists_factor_near_one hl
    filter_upwards [(tendsto_order.1 hlim).1 _ hcut, hcompare r hr] with t hlow hcomp
    exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos (zero_lt_one.trans hr))).mp (hlow.trans_le hcomp.1)
  · intro u hu
    obtain ⟨r, hr, hcut⟩ := exists_factor_near_one hu
    have hupp := (tendsto_order.1 (tendsto_const_nhds.mul hlim)).2 u hcut
    filter_upwards [hupp, hcompare r hr] with t hhigh hcomp
    exact hcomp.2.trans_lt hhigh

#print axioms continuous_hom_bundle_opNorm

end CriticalEmbedding.NewBatch05
