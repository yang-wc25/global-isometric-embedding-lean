import CriticalEmbedding.ThirdBatch09.SmoothedComparisonLowGuard
import CriticalEmbedding.Installation.ShapeOperator
import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_uniform_smoothed_comparison_shape_floor
    (q L : ℕ) (P T B a R α : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (ha : 0 < a) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ : ℕ) (s : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (b τ : ℝ), 0 < b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ (F W : M → Y), ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ j ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ j (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ j ≤ 3,
          ‖iteratedFDeriv ℝ j ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ j, 1 ≤ j → j ≤ 3 →
          ‖iteratedFDeriv ℝ j ((e i) ∘ ob.symm) y‖ ≤ T^j) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      (∀ y ∈ O, fderiv ℝ f y ∈ firstJets B a ∧
        ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      ∀ ν : Fin q → X → Y,
        (∀ i, ∀ y ∈ O, DifferentiableAt ℝ (ν i) y ∧ ν i y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν i y‖ ≤ R ∧ ‖fderiv ℝ (ν i) y‖ ≤ R) →
        (∀ y ∈ O, ∀ v : E q, α * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ f ν y v‖) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      let νnew : Fin q → X → Y := fun i ↦ ShapeResponse.transportedColumn f u μ (ν i)
      ∀ y ∈ O, ∀ v : E q, (α/2) * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ fbar νnew y v‖ := by
  classical
  let R' := max R 1
  have hR₁ : 1 ≤ R' := le_max_right _ _
  have hR : R ≤ R' := le_max_left _ _
  obtain ⟨K, hK, hrow⟩ := ShapeOperator.exists_uniform_actualRow_operator_bound
    (E := X) (F := Y) (Finset.univ : Finset (Fin q)) B a R' ha (zero_le_one.trans hR₁)
  let δ := min 1 (min (a/12) (α/(2*(K+1))))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδa : δ ≤ a/12 := (min_le_right _ _).trans (min_le_left _ _)
  have hδK : δ ≤ α/(2*(K+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hcost : K * δ ≤ α/2 := by
    have hpaid := (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp hδK
    nlinarith only [hpaid, hδ.le]
  obtain ⟨ρ, hρ, hρ₁, hguard⟩ := exists_uniform_smoothed_comparison_first_jet_guard
    (n := n) (M := M) L P T B a R δ hP hT ha hδ hδa
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  intro M₀ s μ hμ hμ₁ b τ hb hτ hbτ ι _ part e he hpart θ hθ hc hsupp hplateau F W hF
    hW hraw D d hd c O hO ob htarget hcard hp ht f hreference ν hν hfloor pair Fbar fbar u νnew
  have hsmall (y : X) (hy : y ∈ O) (j : ℕ) (hj : 1 ≤ j) (hj₃ : j ≤ 3) :
      ‖iteratedFDeriv ℝ j fbar y - iteratedFDeriv ℝ j f y‖ ≤ μ*δ :=
    (hguard M₀ s μ hμ hμ₁ b τ hb hτ hbτ ι part e he hpart θ hθ hc hsupp hplateau F W
      hF hW hraw D d hd c y (htarget hy) (hcard y hy) (hp y hy) (ht y hy)
      (hreference y hy).1 (hreference y hy).2.1).1 j hj hj₃
  have hq : ob ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas hd c s
  have hsmooth : ContMDiff IM IY ∞ pair.1 := by
    have hk := smoothingKernel_spec n M₀
    change ContMDiff IM IY ∞ (chartSmoothing MeasureTheory.volume
      (GlobalEmbedding.Offline.scaledMomentKernel b (smoothingKernel n M₀)) part e θ W)
    exact chartSmoothing_contMDiff MeasureTheory.volume
      ((GlobalEmbedding.Offline.scaledMomentKernel_contDiff hk.1 b).continuous.locallyIntegrable)
      part he hpart hθ hc hsupp hW
  have nativeSmooth (G : M → Y) (hG : ContMDiff IM IY ∞ G) :
      ContDiffOn ℝ ∞ (nativePosition (G ∘ (d.symm : X → M)) c s) O := by
    intro z hz
    have hchart : ContDiffAt ℝ ∞ (G ∘ (ob.symm : X → M)) z :=
      ((hG (ob.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas hq (htarget hz))).contDiffAt
    change ContDiffWithinAt ℝ ∞ (fun t => (s : ℝ)⁻¹ •
      ((G ∘ (ob.symm : X → M)) t - G (d.symm c))) O z
    exact ((hchart.sub contDiffAt_const).const_smul _).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ f O := nativeSmooth F hF
  have hfbar : ContDiffOn ℝ ∞ fbar O := nativeSmooth Fbar (hF.add (hsmooth.const_smul _))
  have hu : ContDiffOn ℝ ∞ u O := (hfbar.sub hf).const_smul μ⁻¹
  have hupdate : f + μ • u = fbar := by
    funext z
    change f z + μ • (μ⁻¹ • (fbar z - f z)) = fbar z
    rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
    abel
  have hujet (z : X) (hz : z ∈ O) (j : ℕ) (hj : 1 ≤ j) (hj₃ : j ≤ 3) :
      ‖iteratedFDeriv ℝ j u z‖ ≤ δ := by
    have hfj : ContDiffAt ℝ j f z := (hf.contDiffAt (hO.mem_nhds hz)).of_le (by simp)
    have hbj : ContDiffAt ℝ j fbar z := (hfbar.contDiffAt (hO.mem_nhds hz)).of_le (by simp)
    change ‖iteratedFDeriv ℝ j (μ⁻¹ • (fbar - f)) z‖ ≤ δ
    rw [iteratedFDeriv_const_smul_apply (hbj.sub hfj), iteratedFDeriv_sub_apply hbj hfj,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]
    calc
      _ ≤ μ⁻¹ * (μ * δ) :=
        mul_le_mul_of_nonneg_left (hsmall z hz j hj hj₃) (inv_pos.mpr hμ).le
      _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  have hnew (i : Fin q) (z : X) (_hz : z ∈ O) :
      νnew i z ∈ firstJetNormal (fderiv ℝ fbar z) := by
    change GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ (f + μ • u) z)).starProjection
      (firstJetNormal (fderiv ℝ f z)).starProjection (ν i z) ∈ _
    rw [hupdate, GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  intro y hy v
  let Sold := NewBatch09.normalRowSynthesis μ f ν y
  let Snew := NewBatch09.normalRowSynthesis μ fbar νnew y
  have readRow (g : X → Y) (N : X → Y)
      (hn : ∀ z ∈ O, N z ∈ firstJetNormal (fderiv ℝ g z)) (v₁ v₂ : X) :
      NewBatch09.normalizedNormalShapeRow μ g N y v₁ v₂ =
        μ⁻¹ * inner ℝ (N y) (ShapeResponse.rawHessian g y v₁ v₂) := by
    exact congrArg (fun Z : X →L[ℝ] X →L[ℝ] ℝ => Z v₁ v₂)
      (NewBatch09.normalizedNormalShapeRow_eqOn_hessian μ g N hn hy)
  have hentry (i : Fin q) (v₁ v₂ : X) : ShapeResponse.dividedEntry f u μ (ν i) v₁ v₂ y =
      NewBatch09.normalizedNormalShapeRow μ fbar (νnew i) y v₁ v₂ -
        NewBatch09.normalizedNormalShapeRow μ f (ν i) y v₁ v₂ := by
    rw [readRow fbar (νnew i) (hnew i), readRow f (ν i) (fun z hz => (hν i z hz).2.1)]
    change μ⁻¹ * (inner ℝ (νnew i y) (ShapeResponse.rawHessian (f + μ • u) y v₁ v₂) -
        inner ℝ (ν i y) (ShapeResponse.rawHessian f y v₁ v₂)) = _
    rw [hupdate, mul_sub]
  have hop : ‖Snew - Sold‖ ≤ K * δ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hK.le hδ.le)
    intro t ht₁
    let scalar := fun i : Fin q => fun _ : X => t i
    have htcoord (i : Fin q) : ‖t i‖ ≤ R' :=
      (PiLp.norm_apply_le t i).trans (ht₁.le.trans hR₁)
    have hnormalNear (i : Fin q) : ∀ᶠ z in 𝓝 y, ν i z ∈ firstJetNormal (fderiv ℝ f z) := by
      filter_upwards [hO.mem_nhds hy] with z hz
      exact (hν i z hz).2.1
    have hactual := hrow f u O hO (hf.of_le (by simp)) (hu.of_le (by simp)) y hy
      (hreference y hy).1 μ δ hμ hμ₁ hδ.le hδ₁ (by linarith only [hδa, ha])
      ((ShapeResponse.raw_jet_norms f y).1.le.trans ((hreference y hy).2.1.trans hR))
      ((ShapeResponse.raw_jet_norms f y).2.le.trans ((hreference y hy).2.2.trans hR))
      (by simpa only [norm_iteratedFDeriv_one] using hujet y hy 1 (by omega) (by omega))
      ((ShapeResponse.raw_jet_norms u y).1.le.trans (hujet y hy 2 (by omega) (by omega)))
      ((ShapeResponse.raw_jet_norms u y).2.le.trans (hujet y hy 3 (by omega) (by omega)))
      ν scalar (fun i _ => ⟨(hν i y hy).1, differentiableAt_const _,
        hnormalNear i,
        (hν i y hy).2.2.1.trans hR, (hν i y hy).2.2.2.trans hR, htcoord i,
        by simpa only [scalar, fderiv_const, norm_zero] using zero_le_one.trans hR₁⟩)
    have hread : ShapeOperator.actualRow Finset.univ f u μ ν scalar y = (Snew - Sold) t := by
      ext v₁ v₂
      change ShapeOperator.actualRow Finset.univ f u μ ν scalar y v₁ v₂ =
        Snew t v₁ v₂ - Sold t v₁ v₂
      rw [ShapeOperator.actualRow_apply]
      dsimp only [Snew, Sold]
      rw [NewBatch09.normalRowSynthesis_apply, NewBatch09.normalRowSynthesis_apply]
      simp only [_root_.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hentry i v₁ v₂]
      exact mul_sub (t i) _ _
    rw [← hread]
    exact hactual.2.1
  have hdebit : ‖Sold v - Snew v‖ ≤ (α/2) * ‖v‖ := by
    rw [norm_sub_rev]
    exact ((Snew - Sold).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hop.trans hcost) (norm_nonneg v))
  have htri := norm_le_norm_sub_add (Sold v) (Snew v)
  have hold : α * ‖v‖ ≤ ‖Sold v‖ := hfloor y hy v
  change (α/2) * ‖v‖ ≤ ‖Snew v‖
  nlinarith only [hdebit, htri, hold]

end CriticalEmbedding.ThirdBatch09
end
