import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Installation.PolarGap
import GlobalEmbedding.Paper.NormalSpace
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Reference.HeightExistence
import CriticalEmbedding.Reference.ReferenceSeed

open Bundle Manifold Topology GlobalEmbedding.Paper
open CriticalEmbedding.Installation
open scoped ContDiff

namespace CriticalEmbedding.Stress

noncomputable section

/-- Measure the perturbation on the Euclidean image of the reference differential.
Only its linear source structure is used. The two output ranges remain the original ones. -/
private theorem projection_gap_of_relative_derivative
    {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (F U : V →ₗ[ℝ] E k) (hF : Function.Injective F)
    (hd : ∀ v, ‖U v - F v‖ ≤ (1/12 : ℝ) * ‖F v‖) :
    ‖U.rangeᗮ.starProjection - F.rangeᗮ.starProjection‖ ≤ (1/4 : ℝ) := by
  let S := F.range
  let e : V ≃ₗ[ℝ] S := LinearEquiv.ofInjective F hF
  let B : S →L[ℝ] E k := (U.comp e.symm.toLinearMap).toContinuousLinearMap
  let J : S →L[ℝ] E k := S.subtypeL
  have hFv (s : S) : F (e.symm s) = (s : E k) :=
    congrArg (fun a : S ↦ (a : E k)) (e.apply_symm_apply s)
  have hD : ‖B - J‖ ≤ (1/12 : ℝ) := by
    apply (B-J).opNorm_le_bound (by norm_num)
    intro s
    change ‖U (e.symm s) - (s : E k)‖ ≤ (1/12 : ℝ) * ‖(s : E k)‖
    rw [← hFv s]
    exact hd (e.symm s)
  have hrB : B.toLinearMap.range = U.range := by
    ext w
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨e.symm s, hs⟩
    · rintro ⟨v,rfl⟩
      refine ⟨e v, ?_⟩
      change U (e.symm (e v)) = U v
      rw [e.symm_apply_apply]
  have hrJ : J.toLinearMap.range = F.range := Submodule.range_subtype S
  have h := PolarGap.normal_projection_gap J (B-J) 1 1 (by norm_num) (by norm_num)
    (fun s ↦ by
      change 1 * ‖(s : E k)‖ ≤ ‖(s : E k)‖
      exact (one_mul _).le)
    (by linarith only [hD])
  have heq : J + (1 : ℝ) • (B-J) = B := by rw [one_smul]; abel
  let proj (P : Submodule ℝ (E k)) := Pᗮ.starProjection
  have hrPert : (J + (1 : ℝ) • (B - J)).toLinearMap.range = U.range :=
    (congrArg (fun A : S →L[ℝ] E k ↦ A.toLinearMap.range) heq).trans hrB
  change ‖proj (J + (1 : ℝ) • (B - J)).toLinearMap.range - proj J.toLinearMap.range‖ ≤ _ at h
  rw [congrArg proj hrPert, congrArg proj hrJ] at h
  change ‖proj U.range - proj F.range‖ ≤ _
  linarith only [h, hD]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- The prescribed Gram identifies the tangent length with the reference image length.
No change of norm on a manifold differential is needed in the projection estimate. -/
private theorem normal_gap_of_H2_derivative_bound
    [IsManifold 𝓘(ℝ,E n) ∞ M] (g' : Reference.Draft.Metric n M) (f u : M → E (2*n-1))
    (hf : Reference.Draft.c1Realizes g' f) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/12)
    (hd : ∀ x (v : TangentSpace 𝓘(ℝ,E n) x),
      ‖mvfderiv 𝓘(ℝ,E n) u x v - mvfderiv 𝓘(ℝ,E n) f x v‖^2 ≤ t^2*g'.inner x v v)
    (x : M) :
    ‖(normalSpace (I := 𝓘(ℝ,E n)) u x).starProjection -
      (normalSpace (I := 𝓘(ℝ,E n)) f x).starProjection‖ ≤ (1/4:ℝ) := by
  let F := (mvfderiv 𝓘(ℝ,E n) f x).toLinearMap
  let U := (mvfderiv 𝓘(ℝ,E n) u x).toLinearMap
  have hF : Function.Injective F := (NormedSpace.fromTangentSpace (f x)).injective.comp (hf.2.1 x)
  change ‖U.rangeᗮ.starProjection - F.rangeᗮ.starProjection‖ ≤ _
  apply projection_gap_of_relative_derivative F U hF
  intro v
  have hg := congrArg (fun b : Reference.Draft.Form n M ↦ b x v v) hf.2.2
  change inner ℝ (F v) (F v) = g'.inner x v v at hg
  rw [real_inner_self_eq_norm_sq] at hg
  have hdv := hd x v
  change ‖U v - F v‖^2 ≤ t^2 * g'.inner x v v at hdv
  rw [← hg, ← mul_pow] at hdv
  exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp hdv).trans
    (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))

private theorem half_gap_of_quarter_gaps {«D» : Type*} [NormedAddCommGroup «D»] {a b c : «D»}
    (ha : ‖a - b‖ ≤ (1/4 : ℝ)) (hc : ‖c - b‖ ≤ (1/4 : ℝ)) : ‖a - c‖ ≤ (1/2 : ℝ) := by
  calc
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
      simpa only [dist_eq_norm] using dist_triangle a b c
    _ ≤ (1/4 : ℝ) + 1/4 := add_le_add ha ((norm_sub_rev b c).le.trans hc)
    _ = 1/2 := by norm_num

/-- The zero-debit application fixes a smooth horizontal immersion before any coefficient
election. Every subsequent H2 witness indexed by the actual debit carries its own derivative,
graph residual and normal-projection gap to that same fixed reference. -/
theorem exists_referenceHorizontal_and_initialCriticalGraph_with_normal_gap
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] (hn : 7 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    ∃ fRef : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ fRef ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) fRef x)) ∧
      (∀ x, ‖fRef x - f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (v : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) fRef x v -
        mvfderiv 𝓘(ℝ,E n) f x v‖^2 ≤ (1/12:ℝ)^2 * g'.inner x v v) ∧
      ∀ K : ℝ, 0 ≤ K → ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
        ∀ H : ℝ → Phase1.CovariantTwoTensorField n M, ∀ A : ℝ,
        0 < A → A < A₀ → K*A^2 < 1 → Phase1.IsSmoothSymmetricTensor (H A) →
        (∀ x v, |H A x v v| ≤ K*A^2*g'.inner x v v) →
        ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
          ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x)) ∧
          (∀ x, ‖u x-f x‖ ≤ C*A) ∧
          (∀ x (v : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x v -
            mvfderiv 𝓘(ℝ,E n) f x v‖^2 ≤ (C*A)^2 * g'.inner x v v) ∧
          (∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) u x).starProjection -
            (normalSpace (I := 𝓘(ℝ,E n)) fRef x).starProjection‖ ≤ (1/2:ℝ)) ∧
          let F := initialCriticalGraph hn δ u b
          ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
          (∀ x v w, originalResidual g F x v w =
            g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) u x v w) ∧
          (∀ x v, v ≠ 0 → let err := originalResidual g F x v v - H A x v v
            0 < err ∧ err < η*g'.inner x v v) := by
  obtain ⟨r,c,hr,hc,pickRef⟩ := hH2 0 (by norm_num)
  let a := min r ((1/12:ℝ)/c) / 2
  have hcap : 0 < min r ((1/12:ℝ)/c) := lt_min hr (div_pos (by norm_num) hc)
  have ha : 0 < a := half_pos hcap
  have hsmall : a < min r ((1/12:ℝ)/c) := half_lt_self hcap
  have hac : c*a ≤ 1/12 := by
    have h := (lt_div_iff₀ hc).mp (hsmall.trans_le (min_le_right _ _))
    simpa only [mul_comm] using h.le
  obtain ⟨fRef,href,hiref,_,hpref,hdref⟩ :=
    pickRef a ha (hsmall.trans_le (min_le_left _ _)) g' (by simp) 1 (by norm_num)
  have hRefBound (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      ‖mvfderiv 𝓘(ℝ,E n) fRef x v - mvfderiv 𝓘(ℝ,E n) f x v‖^2 ≤
        (1/12:ℝ)^2 * g'.inner x v v := by
    have h := hdref x v
    change inner ℝ (mvfderiv 𝓘(ℝ,E n) (fRef-f) x v) (mvfderiv 𝓘(ℝ,E n) (fRef-f) x v)
      ≤ (c*a)^2*g'.inner x v v at h
    rw [real_inner_self_eq_norm_sq, mvfderiv_sub ((href x).mdifferentiableAt (by simp))
      ((hf.1 x).mdifferentiableAt (by simp)), sub_apply] at h
    have hg := congrArg (fun B : Reference.Draft.Form n M ↦ B x v v) hf.2.2
    change inner ℝ (mvfderiv 𝓘(ℝ,E n) f x v) (mvfderiv 𝓘(ℝ,E n) f x v) = g'.inner x v v at hg
    have hnon : 0 ≤ g'.inner x v v := hg ▸ real_inner_self_nonneg
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hc.le ha.le) hac 2) hnon)
  refine ⟨fRef, href, hiref, fun x ↦ (hpref x).trans hac, hRefBound, ?_⟩
  intro K hK
  obtain ⟨r',C,hr',hC,pick⟩ :=
    initialCriticalGraph_singleWitness hn hδ b hb hbInj g g' hbase f hf hH2 K hK
  refine ⟨min r' ((1/12:ℝ)/C), C, lt_min hr' (div_pos (by norm_num) hC), hC, ?_⟩
  intro H A hA hA' hKsmall hH hsize η hη
  have hCA : C*A ≤ 1/12 := by
    have h := (lt_div_iff₀ hC).mp (hA'.trans_le (min_le_right _ _))
    simpa only [mul_comm] using h.le
  obtain ⟨u,hu,hiu,hpos,hder,hgraph⟩ :=
    pick H A hA (hA'.trans_le (min_le_left _ _)) hKsmall hH hsize η hη
  refine ⟨u, hu, hiu, hpos, hder, ?_, hgraph⟩
  intro x
  have huGap := normal_gap_of_H2_derivative_bound g' f u hf (C*A)
    (mul_nonneg hC.le hA.le) hCA hder x
  have hrGap := normal_gap_of_H2_derivative_bound g' f fRef hf (1/12)
    (by norm_num) le_rfl hRefBound x
  exact half_gap_of_quarter_gaps huGap hrGap

/-- Construct the horizontal realization and its uniform approximation contract
before choosing the common smooth reference and the subsequent graph witnesses. -/
theorem exists_referenceHorizontal_and_initialCriticalGraph_of_horizontalStart
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] [T2Space M] (hn : 7 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w)
    (hstart : Reference.Draft.horizontalStart n M) :
    ∃ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f ∧
      Reference.Draft.approximationContract g' f ∧
    ∃ fRef : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ fRef ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) fRef x)) ∧
      (∀ x, ‖fRef x - f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (v : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) fRef x v -
        mvfderiv 𝓘(ℝ,E n) f x v‖^2 ≤ (1/12:ℝ)^2 * g'.inner x v v) ∧
      ∀ K : ℝ, 0 ≤ K → ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
        ∀ H : ℝ → Phase1.CovariantTwoTensorField n M, ∀ A : ℝ,
        0 < A → A < A₀ → K*A^2 < 1 → Phase1.IsSmoothSymmetricTensor (H A) →
        (∀ x v, |H A x v v| ≤ K*A^2*g'.inner x v v) →
        ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
          ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x)) ∧
          (∀ x, ‖u x-f x‖ ≤ C*A) ∧
          (∀ x (v : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x v -
            mvfderiv 𝓘(ℝ,E n) f x v‖^2 ≤ (C*A)^2 * g'.inner x v v) ∧
          (∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) u x).starProjection -
            (normalSpace (I := 𝓘(ℝ,E n)) fRef x).starProjection‖ ≤ (1/2:ℝ)) ∧
          let F := initialCriticalGraph hn δ u b
          ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
          (∀ x v w, originalResidual g F x v w =
            g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) u x v w) ∧
          (∀ x v, v ≠ 0 → let err := originalResidual g F x v v - H A x v v
            0 < err ∧ err < η*g'.inner x v v) := by
  have hn₃ : 3 ≤ n := by omega
  obtain ⟨f, hf, hH2⟩ := Reference.exists_c1_reference_of_horizontalStart hn₃ g' hstart
  exact ⟨f, hf, hH2, exists_referenceHorizontal_and_initialCriticalGraph_with_normal_gap
    hn hδ b hb hbInj g g' hbase f hf hH2⟩

/-- Elect the height before its scale and realize the reduced metric at every
smaller positive scale using the given horizontal immersion. -/
theorem exists_height_scale_and_initialCriticalGraph_of_horizontalStart
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] [T2Space M] (hn : 7 ≤ n)
    (g : Reference.Draft.Metric n M) (hstart : Reference.Draft.horizontalStart n M) :
    ∃ b : M → E (2*n+1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b ∧
      IsEmbedding b ∧ (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x)) ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ g' : Reference.Draft.Metric n M,
        (∀ x v w, g'.inner x v w = g.inner x v w -
          δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w) ∧
        (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
        ∃ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f ∧
          Reference.Draft.approximationContract g' f ∧
        ∃ fRef : M → E (2*n-1),
          ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ fRef ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) fRef x)) ∧
          (∀ x, ‖fRef x - f x‖ ≤ (1/12:ℝ)) ∧
          (∀ x (v : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) fRef x v -
            mvfderiv 𝓘(ℝ,E n) f x v‖^2 ≤ (1/12:ℝ)^2 * g'.inner x v v) ∧
          ∀ K : ℝ, 0 ≤ K → ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
            ∀ H : ℝ → Phase1.CovariantTwoTensorField n M, ∀ A : ℝ,
            0 < A → A < A₀ → K*A^2 < 1 → Phase1.IsSmoothSymmetricTensor (H A) →
            (∀ x v, |H A x v v| ≤ K*A^2*g'.inner x v v) →
            ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x)) ∧
              (∀ x, ‖u x-f x‖ ≤ C*A) ∧
              (∀ x (v : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x v -
                mvfderiv 𝓘(ℝ,E n) f x v‖^2 ≤ (C*A)^2 * g'.inner x v v) ∧
              (∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) u x).starProjection -
                (normalSpace (I := 𝓘(ℝ,E n)) fRef x).starProjection‖ ≤ (1/2:ℝ)) ∧
              let F := initialCriticalGraph hn δ u b
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
              (∀ x v w, originalResidual g F x v w =
                g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) u x v w) ∧
              (∀ x v, v ≠ 0 → let err := originalResidual g F x v v - H A x v v
                0 < err ∧ err < η*g'.inner x v v) := by
  obtain ⟨b, hb, he, hi⟩ := Reference.heightExists_of_compact (n := n) (M := M)
  obtain ⟨δ₀, h₀, hscale⟩ := Reference.exists_height_metric_scale_cap g b hb
  refine ⟨b, hb, he, hi, δ₀, h₀, ?_⟩
  intro δ hδ hδ₀
  obtain ⟨g', hbase, hlower⟩ := hscale δ hδ hδ₀
  exact ⟨g', hbase, hlower, exists_referenceHorizontal_and_initialCriticalGraph_of_horizontalStart
    hn hδ b hb he.injective g g' hbase hstart⟩

end
end CriticalEmbedding.Stress
