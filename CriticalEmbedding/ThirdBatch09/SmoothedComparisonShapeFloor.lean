import CriticalEmbedding.ThirdBatch09.SmoothedComparisonHessianJets
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse
import CriticalEmbedding.ThirdBatch09.TransportedShapeRowJets
import CriticalEmbedding.NewBatch09.Normal.ShapeFloorCoefficients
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
    exact ((hchart.sub contDiffAt_const).const_smul ((s : ℝ)⁻¹)).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ f O := nativeSmooth F hF
  have hfbar : ContDiffOn ℝ ∞ fbar O := nativeSmooth Fbar
    (hF.add ((show ContDiff ℝ ∞ (fun z : Y => ((s : ℝ) * μ) • z) from
      contDiff_id.const_smul ((s : ℝ) * μ)).contMDiff.comp hsmooth))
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
    have hdj : ContDiffAt ℝ j (fbar - f) z := hbj.sub hfj
    rw [iteratedFDeriv_const_smul_apply (a := μ⁻¹) (f := fbar - f) hdj,
      iteratedFDeriv_sub_apply (f := fbar) (g := f) hbj hfj,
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
  letI : NormedAddCommGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E q →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : Sub (E q →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.sub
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
        by
          have hzero : fderiv ℝ (scalar i) y = (0 : X →L[ℝ] ℝ) :=
            (hasFDerivAt_const (𝕜 := ℝ) (t i : ℝ) y).fderiv
          rw [hzero, norm_zero]
          exact zero_le_one.trans hR₁⟩)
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

open Installation.NativeAccelerationJets
open scoped BigOperators

theorem exists_smoothed_comparison_inImageNormalCoefficient_weightedJetBound
    (q L : ℕ) (P T B₀ a R α : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (ha : 0 < a) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ J : ℕ) (P' T' Hf : ℝ), 0 ≤ P' → 0 ≤ T' →
      ∃ KH : ℝ, 0 < KH ∧ ∃ KP : ℝ, 0 < KP ∧
      ∀ (V Rold : Fin q → ℝ) (Tf : ℝ) (s σ : {r : ℝ // 0 < r}) (μ b τ : ℝ),
        0 < μ → μ ≤ 1 → 0 < b → b ≤ 1 → (σ : ℝ) ≤ b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ F W : M → Y, ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ k (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k ≤ max 3 (J+2),
          ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ if k ≤ 3 then P else P') →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k, 1 ≤ k → k ≤ max 3 (J+2) →
          ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ (if k ≤ 3 then T else T')^k) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      (∀ y ∈ O, fderiv ℝ f y ∈ firstJets B₀ a ∧
        ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      WeightedJetBound J σ O (ShapeResponse.rawHessian f) Hf →
      ∀ ν : Fin q → X → Y, (∀ i, ContDiffOn ℝ ∞ (ν i) O) →
        (∀ i, ∀ y ∈ O, ν i y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν i y‖ ≤ R ∧ ‖fderiv ℝ (ν i) y‖ ≤ R) →
        (∀ i, WeightedJetBound J σ O (ν i) (V i)) →
        (∀ i, WeightedJetBound J σ O (NewBatch09.normalizedNormalShapeRow μ f (ν i)) (Rold i)) →
        (∀ y ∈ O, ∀ v : E q, α * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ f ν y v‖) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      let νnew := fun i : Fin q => ShapeResponse.transportedColumn f u μ (ν i)
      let Q := fun i : Fin q => 2 ^ J * KP * V i
      let Ri := fun i : Fin q => Rold i + 2 ^ J * Q i * Hf + 2 ^ J * (V i + Q i) * (KH * ρ)
      ∀ forcing : X → X →L[ℝ] X →L[ℝ] ℝ, ContDiffOn ℝ ∞ forcing O →
        WeightedJetBound J σ O forcing Tf →
        ContDiffOn ℝ ∞ (NewBatch09.inImageNormalCoefficient μ fbar νnew forcing) O ∧
          WeightedJetBound J σ O (NewBatch09.inImageNormalCoefficient μ fbar νnew forcing)
            (NewBatch09.halfCoefficientJetBudget J (α / 2)
              (Real.sqrt (n : ℝ) * ∑ i, Ri i) (Real.sqrt (n : ℝ) * Tf)) := by
  obtain ⟨ρS, hρS, hρS₁, sf⟩ := exists_uniform_smoothed_comparison_shape_floor (n := n) (M := M)
    q L P T B₀ a R α hP hT ha hα
  obtain ⟨ρL, hρL, _, lg⟩ := exists_uniform_smoothed_comparison_first_jet_guard (n := n) (M := M)
    L P T B₀ a R (a/12) hP hT ha (by positivity) le_rfl
  let ρ := min ρS ρL
  have hρ : 0 < ρ := lt_min hρS hρL
  refine ⟨ρ, hρ, (min_le_left ..).trans hρS₁, ?_⟩
  intro M₀ J P' T' Hf hP' hT'
  obtain ⟨KH, hKH, hg⟩ := exists_smoothed_comparison_hessian_jetBudget (n := n) (M := M)
    M₀ J L (max P P') (max T T') (hP'.trans (le_max_right ..)) (hT.trans (le_max_left ..))
  let Ejet := max (max B₀ Hf) (max (a/12) (KH*ρ))
  have hBjet : B₀ ≤ Ejet := (le_max_left _ _).trans (le_max_left ..)
  have hFjet : Hf ≤ Ejet := (le_max_right _ _).trans (le_max_left ..)
  have hajet : a/12 ≤ Ejet := (le_max_left _ _).trans (le_max_right ..)
  have hujet : KH*ρ ≤ Ejet := (le_max_right _ _).trans (le_max_right ..)
  have hE : 0 ≤ Ejet := (show 0 ≤ a/12 by positivity).trans hajet
  obtain ⟨KP, hKP, wp⟩ := exists_weighted_frameResponse_jets (n := n) (N := criticalDim n)
    J a Ejet ha hE
  refine ⟨KH, hKH, KP, hKP, ?_⟩
  intro V Rold Tf s σ μ b τ hμ hμ₁ hb hb₁ hσ hτ hbτ ι inst part e he hpart θ hθ hc hs
    hplateau F W hF hW hraw D d hd c O hO ob hsub hcard hp ht f hbase hHf ν hνsmooth
    hcol hν hold hfloor pair Fbar fbar u νnew Q Ri forcing hforcing hforcingJet
  have pLow (y : X) (hy : y ∈ O) (i : ι) (hi : i ∈ part.fintsupport (ob.symm y))
      (k : ℕ) (hk : k ≤ 3) : ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ P := by
    simpa only [if_pos hk] using hp y hy i hi k (hk.trans (le_max_left ..))
  have tLow (y : X) (hy : y ∈ O) (i : ι) (hi : i ∈ part.fintsupport (ob.symm y))
      (k : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ 3) : ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ T^k := by
    simpa only [if_pos hk] using ht y hy i hi k hk₁ (hk.trans (le_max_left ..))
  have pHigh (y : X) (hy : y ∈ O) (i : ι) (hi : i ∈ part.fintsupport (ob.symm y))
      (k : ℕ) (hk : k ≤ J+2) : ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ max P P' := by
    apply (hp y hy i hi k (hk.trans (le_max_right ..))).trans
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have tHigh (y : X) (hy : y ∈ O) (i : ι) (hi : i ∈ part.fintsupport (ob.symm y))
      (k : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ J+2) :
      ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ (max T T')^k := by
    apply (ht y hy i hi k hk₁ (hk.trans (le_max_right ..))).trans
    split_ifs
    · exact pow_le_pow_left₀ hT (le_max_left ..) _
    · exact pow_le_pow_left₀ hT' (le_max_right ..) _
  have huH : JetBudget J σ O O (ShapeResponse.rawHessian u) (KH*ρ) :=
    hg ρ hρ.le s σ μ b τ hμ hb hb₁ hσ hτ hbτ ι part e he hpart θ hθ hc hs hplateau
      F W hW hraw D d hd c O hO hsub hcard pHigh tHigh
  have hfloorNew := sf M₀ s μ hμ hμ₁ b τ hb hτ hbτ ι part e he hpart θ hθ hc hs hplateau
    F W hF hW (fun i j hj z hz => (hraw i j hj z hz).trans (min_le_left ..))
    D d hd c O hO hsub hcard pLow tLow hbase ν
    (fun i y hy => ⟨((hνsmooth i).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp),
      hcol i y hy⟩) hfloor
  have hpair : ContMDiff IM IY ∞ pair.1 := by
    change ContMDiff IM IY ∞ (chartSmoothing MeasureTheory.volume
      (GlobalEmbedding.Offline.scaledMomentKernel b (smoothingKernel n M₀)) part e θ W)
    exact chartSmoothing_contMDiff MeasureTheory.volume
      ((GlobalEmbedding.Offline.scaledMomentKernel_contDiff (smoothingKernel_spec n M₀).1 b).continuous.locallyIntegrable)
      part he hpart hθ hc hs hW
  have hob : ob ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas hd c s
  have nativeSmooth (G : M → Y) (hG : ContMDiff IM IY ∞ G) :
      ContDiffOn ℝ ∞ (nativePosition (G ∘ (d.symm : X → M)) c s) O := by
    intro y hy
    have hrep : ContDiffAt ℝ ∞ (G ∘ (ob.symm : X → M)) y :=
      ((hG (ob.symm y)).comp y (contMDiffAt_symm_of_mem_maximalAtlas hob (hsub hy))).contDiffAt
    change ContDiffWithinAt ℝ ∞ (fun z => (s : ℝ)⁻¹ • ((G ∘ (ob.symm : X → M)) z - G (d.symm c))) O y
    exact ((hrep.sub contDiffAt_const).const_smul ((s : ℝ)⁻¹)).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ f O := nativeSmooth F hF
  have hfbar : ContDiffOn ℝ ∞ fbar O := nativeSmooth Fbar
    (hF.add ((show ContDiff ℝ ∞ (fun z : Y => ((s : ℝ) * μ) • z) from
      contDiff_id.const_smul ((s : ℝ) * μ)).contMDiff.comp hpair))
  have hu : ContDiffOn ℝ ∞ u O := (hfbar.sub hf).const_smul μ⁻¹
  have hupdate : f + μ • u = fbar := by
    funext y
    change f y + μ • (μ⁻¹ • (fbar y - f y)) = fbar y
    rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
    abel
  have hsmall (x : X) (hx : x ∈ O) : ‖fderiv ℝ u x‖ ≤ a/12 := by
    have hinc : ‖fderiv ℝ fbar x - fderiv ℝ f x‖ ≤ μ*(a/12) :=
      (lg M₀ s μ hμ hμ₁ b τ hb hτ hbτ ι part e he hpart θ hθ hc hs hplateau F W hF hW
        (fun i j hj z hz => (hraw i j hj z hz).trans (min_le_right ..))
        D d hd c x (hsub hx) (hcard x hx) (pLow x hx) (tLow x hx)
        (hbase x hx).1 (hbase x hx).2.1).2.1
    have hdf := (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hdb := (hfbar.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    change ‖fderiv ℝ (μ⁻¹ • (fbar - f)) x‖ ≤ _
    rw [fderiv_const_smul (hdb.sub hdf), fderiv_sub hdb hdf, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hμ)]
    calc
      _ ≤ μ⁻¹ * (μ * (a/12)) := mul_le_mul_of_nonneg_left hinc (inv_pos.mpr hμ).le
      _ = a/12 := by rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  letI : SeminormedAddCommGroup (X →L[ℝ] Y) :=
    ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := Y)
  letI : SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] Y)) :=
    ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] Y)
  have firstTable (g : X → Y) (C : ℝ) (hC : C ≤ Ejet)
      (hlow : ∀ x ∈ O, ‖fderiv ℝ g x‖ ≤ Ejet)
      (hhigh : WeightedJetBound J σ O (ShapeResponse.rawHessian g) C) :
      WeightedJetBound (J+1) σ O (fderiv ℝ g) Ejet := by
    refine ⟨hE, ?_⟩
    intro i hi x hx
    cases i with
    | zero => simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hlow x hx
    | succ j =>
      have hpow : (σ : ℝ)^(j+1) ≤ (σ : ℝ)^j := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg σ.property.le _) (hσ.trans hb₁)
      have hshift : ‖iteratedFDeriv ℝ (j+1) (fderiv ℝ g) x‖ =
          ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian g) x‖ := by
        simp only [ShapeResponse.rawHessian, norm_iteratedFDeriv_fderiv]
      rw [hshift]
      exact ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
        (hhigh.2 j (by omega) x hx)).trans hC
  have bdf := firstTable f Hf hFjet (fun x hx => (hbase x hx).1.1.trans hBjet) hHf
  have bdu := firstTable u (KH*ρ) hujet (fun x hx => (hsmall x hx).trans hajet) huH.2
  let op := NormalResponse.frameResponse (fderiv ℝ f) (fderiv ℝ u) μ
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
  have hdu : ContDiffOn ℝ ∞ (fderiv ℝ u) O := hu.fderiv_of_isOpen hO (by simp)
  have bop : JetBudget J σ O O op KP := wp σ μ hμ hμ₁ O hO (fderiv ℝ f) (fderiv ℝ u)
    hdf hdu (fun x hx => (hbase x hx).1.2) hsmall bdf bdu
  have hop : ContDiffOn ℝ ∞ op O := by
    have hrem : ContDiffOn ℝ ∞ (fun x => UniformPolar.transportRemainder
        (fderiv ℝ f x, μ • fderiv ℝ u x)) O := by
      intro x hx
      have hslope : ‖μ • fderiv ℝ u x‖ ≤ a/6 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
        exact (mul_le_of_le_one_left (norm_nonneg _) hμ₁).trans ((hsmall x hx).trans (by linarith))
      exact (UniformPolar.contDiffAt_transportRemainder _ _ a ha (hbase x hx).1.2 hslope).comp_contDiffWithinAt
        x ((hdf.prodMk (hdu.const_smul μ)) x hx)
    exact hrem.const_smul μ⁻¹
  have columnEq (i : Fin q) : EqOn (NormalColumns.actualColumnResponse f u μ (ν i))
      (fun x => op x (ν i x)) O := by
    intro x hx
    have hcolumn := NormalColumns.actualColumnResponse_eventuallyEq f u (ν i) μ x
      (Filter.mem_of_superset (hO.mem_nhds hx) (fun y hy => (hcol i y hy).1))
    have hoperator := NormalResponse.actualNormalResponse_eventuallyEq f u μ O hO x hx
      (hf.of_le (by simp)) (hu.of_le (by simp))
    exact hcolumn.eq_of_nhds.trans
      (congrArg (fun P : Y →L[ℝ] Y => P (ν i x)) hoperator.eq_of_nhds)
  have hνjet (i : Fin q) : JetBudget J σ O O (ν i) (V i) :=
    ⟨(hνsmooth i).of_le (by simp), hν i⟩
  have hQ (i : Fin q) : JetBudget J σ O O (NormalColumns.actualColumnResponse f u μ (ν i)) (Q i) := by
    have heval : JetBudget J σ O O (fun x => op x (ν i x)) (Q i) :=
      JetBudget.bilinear (f := op) (g := ν i) hO Subset.rfl
        (ContinuousLinearMap.id ℝ (Y →L[ℝ] Y)) ContinuousLinearMap.norm_id_le bop (hνjet i)
    refine ⟨heval.1.congr (columnEq i), heval.2.1, ?_⟩
    intro j hj x hx
    rw [(((columnEq i).eventuallyEq_of_mem (hO.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
    exact heval.2.2 j hj x hx
  have hνnew (i : Fin q) : ContDiffOn ℝ ∞ (νnew i) O := by
    have hqSmooth : ContDiffOn ℝ ∞ (NormalColumns.actualColumnResponse f u μ (ν i)) O :=
      (hop.clm_apply (hνsmooth i)).congr (columnEq i)
    change ContDiffOn ℝ ∞ (ShapeResponse.transportedColumn f u μ (ν i)) O
    rw [ShapeResponse.transportedColumn_eq f u hμ.ne' (ν i)]
    exact (hνsmooth i).add (hqSmooth.const_smul μ)
  have hnormalNew (i : Fin q) (y : X) (_hy : y ∈ O) : νnew i y ∈ firstJetNormal (fderiv ℝ fbar y) := by
    change GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ (f + μ • u) y)).starProjection
      (firstJetNormal (fderiv ℝ f y)).starProjection (ν i y) ∈ _
    rw [hupdate, GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have hrownew (i : Fin q) : ContDiffOn ℝ ∞ (NewBatch09.normalizedNormalShapeRow μ fbar (νnew i)) O :=
    contDiffOn_infty.2 fun j => NewBatch09.contDiffOn_normalizedNormalShapeRow μ fbar (νnew i) hO j
      (hfbar.of_le (by simp)) ((hνnew i).of_le (by simp)) (hnormalNew i)
  have hHfjet : JetBudget J σ O O (ShapeResponse.rawHessian f) Hf :=
    ⟨(hdf.fderiv_of_isOpen hO (m := ∞) (by simp)).of_le (by simp), hHf⟩
  have hR (i : Fin q) : WeightedJetBound J σ O (NewBatch09.normalizedNormalShapeRow μ fbar (νnew i)) (Ri i) := by
    have holdjet : JetBudget J σ O O (NewBatch09.normalizedNormalShapeRow μ f (ν i)) (Rold i) :=
      ⟨NewBatch09.contDiffOn_normalizedNormalShapeRow μ f (ν i) hO J (hf.of_le (by simp))
        ((hνsmooth i).of_le (by simp)) (fun x hx => (hcol i x hx).1), hold i⟩
    have h := (normalizedNormalShapeRow_transport_jetBudget J σ O hO μ hμ hμ₁ f u (ν i)
      (hf.of_le (by simp)) (hu.of_le (by simp)) (fun x hx => (hcol i x hx).1)
      (V i) (Q i) (Rold i) Hf (KH*ρ) (hνjet i) (hQ i) holdjet hHfjet huH).2
    rw [hupdate] at h
    exact h
  exact NewBatch09.inImageNormalCoefficient_weightedJetBound_of_shape_floor μ fbar νnew forcing
    hO J σ (α/2) Tf Ri (by positivity) hrownew hforcing hfloorNew hR hforcingJet

end CriticalEmbedding.ThirdBatch09
end
