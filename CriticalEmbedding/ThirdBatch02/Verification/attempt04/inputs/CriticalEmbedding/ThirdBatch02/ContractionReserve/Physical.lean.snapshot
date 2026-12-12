import CriticalEmbedding.Reference.MetricReserve

noncomputable section
open Bundle Manifold
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch02
open CriticalEmbedding.Phase1

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The quantitative reserve after contracting by `1 - (1 + C + L) * p`. -/
private theorem scalar_contraction_reserve
    {C L p G H Q : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 0 ≤ p)
    (hG : 0 ≤ G) (hsmall : (1+C+L)*p ≤ 1/2)
    (hdebit : |H| ≤ L*p*G) (happrox : |Q-G| ≤ C*p*G) :
    let K := 1+C+L
    let r := 1-K*p
    p*G ≤ G-H-r^2*Q ∧ G-H-r^2*Q ≤ (2*K+C+L)*p*G ∧ G/8 ≤ r^2*Q := by
  intro K r
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hKp := mul_nonneg hK hp
  have hKpsmall : K*p ≤ 1/2 := hsmall
  have hrlo : 1/2 ≤ r := by dsimp [r]; linarith
  have hrhi : r ≤ 1 := by dsimp [r]; linarith
  have hr : 0 ≤ r := by linarith
  have hrsqlo : 1/4 ≤ r^2 := by nlinarith only [sq_nonneg (r-1/2), hrlo]
  have hrsqhi : r^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrhi) (show 0 ≤ 1+r by linarith)]
  have hleadlo : K*p*G ≤ (1-r^2)*G := by
    apply mul_le_mul_of_nonneg_right _ hG
    dsimp [r]
    nlinarith only [mul_nonneg hKp (sub_nonneg.mpr (show K*p ≤ 1 by linarith))]
  have hleadhi : (1-r^2)*G ≤ 2*K*p*G := by
    apply mul_le_mul_of_nonneg_right _ hG
    dsimp [r]
    nlinarith only [sq_nonneg (K*p)]
  have herr : |r^2*(Q-G)| ≤ C*p*G := calc
    |r^2*(Q-G)| = r^2*|Q-G| := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ 1*|Q-G| := mul_le_mul_of_nonneg_right hrsqhi (abs_nonneg _)
    _ ≤ C*p*G := by simpa only [one_mul] using happrox
  have hCp : C*p ≤ K*p := by
    apply mul_le_mul_of_nonneg_right _ hp
    dsimp [K]
    linarith
  have hQlo : G/2 ≤ Q := by
    have hCpG := mul_le_mul_of_nonneg_right (hCp.trans hKpsmall) hG
    linarith only [hCpG, (abs_le.mp happrox).1]
  refine ⟨?_, ?_, ?_⟩
  · calc
      p*G = K*p*G - L*p*G - C*p*G := by dsimp [K]; ring
      _ ≤ (1-r^2)*G - H - r^2*(Q-G) := by
        linarith only [hleadlo, (abs_le.mp hdebit).2, (abs_le.mp herr).2]
      _ = G-H-r^2*Q := by ring
  · calc
      G-H-r^2*Q = (1-r^2)*G - H - r^2*(Q-G) := by ring
      _ ≤ 2*K*p*G + L*p*G + C*p*G := by
        linarith only [hleadhi, (abs_le.mp hdebit).1, (abs_le.mp herr).1]
      _ = (2*K+C+L)*p*G := by ring
  · calc
      G/8 = (1/4)*(G/2) := by ring
      _ ≤ r^2*Q := mul_le_mul hrsqlo hQlo (by linarith) (sq_nonneg _)

/-- For the given smooth symmetric debit and the given smooth approximant, the
actual contracted map has a payable deficit comparable to `A² g'`. Its own
Gram retains a positive lower bound on every tangent fiber. -/
theorem contracted_horizontal_metric_reserve
    (g' : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H)
    (Fhat : M → E (2*n-1))
    (hFhat : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ Fhat)
    {C L A : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 < A)
    (hsmall : (1+C+L)*A^2 ≤ 1/2)
    (hdebit : ∀ x v, |H x v v| ≤ L*A^2*g'.inner x v v)
    (happrox : ∀ x v, |GlobalEmbedding.Paper.inducedMetric
        (I := 𝓘(ℝ, E n)) Fhat x v v - g'.inner x v v| ≤ C*A^2*g'.inner x v v) :
    let K := 1+C+L
    let P : M → E (2*n-1) := fun x => (1-K*A^2) • Fhat x
    let Γ := fun (Q : M → E (2*n-1)) =>
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) Q
    ∃ t : Reference.Draft.Metric n M, t.inner = g'.inner - H ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ P ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) P x)) ∧
      (∀ x v w, Γ P x v w = (1-K*A^2)^2 * Γ Fhat x v w) ∧
      ∀ x v, A^2 * g'.inner x v v ≤ t.inner x v v - Γ P x v v ∧
        t.inner x v v - Γ P x v v ≤ (2*K+C+L)*A^2*g'.inner x v v ∧
        g'.inner x v v / 8 ≤ Γ P x v v := by
  intro K P Γ
  have hLsmall : L*A^2 < 1 := by
    have hLK : L ≤ K := by dsimp [K]; linarith
    have hbound := (mul_le_mul_of_nonneg_right hLK (sq_nonneg A)).trans hsmall
    linarith
  obtain ⟨t, ht, _⟩ := Reference.exists_metric_for_debit g' H hH hLsmall hdebit
  have hsmooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ P := by
    have hs := (((1-K*A^2) • ContinuousLinearMap.id ℝ (E (2*n-1))).contMDiff (n := ∞)).comp hFhat
    apply hs.congr
    intro x
    change (1-K*A^2) • Fhat x = ((1-K*A^2) • ContinuousLinearMap.id ℝ (E (2*n-1))) (Fhat x)
    rw [smul_apply, ContinuousLinearMap.id_apply]
  have hGram (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
      Γ P x v w = (1-K*A^2)^2 * Γ Fhat x v w := by
    change inner ℝ (mvfderiv 𝓘(ℝ, E n) P x v) (mvfderiv 𝓘(ℝ, E n) P x w) =
      (1-K*A^2)^2 * inner ℝ (mvfderiv 𝓘(ℝ, E n) Fhat x v) (mvfderiv 𝓘(ℝ, E n) Fhat x w)
    simp only [P, Reference.mvfderiv_const_scale Fhat (1-K*A^2) hFhat x,
      smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  have hbounds (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
      A^2 * g'.inner x v v ≤ t.inner x v v - Γ P x v v ∧
      t.inner x v v - Γ P x v v ≤ (2*K+C+L)*A^2*g'.inner x v v ∧
      g'.inner x v v / 8 ≤ Γ P x v v := by
    have hG : 0 ≤ g'.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g'.pos x v hv).le
    have htx : t.inner x v v = g'.inner x v v - H x v v :=
      congrArg (fun B : CovariantTwoTensorField n M => B x v v) ht
    rw [htx, hGram]
    exact scalar_contraction_reserve hC hL (sq_pos_of_pos hA).le hG hsmall
      (hdebit x v) (happrox x v)
  refine ⟨t, ht, hsmooth, ?_, hGram, hbounds⟩
  intro x v w heq
  apply sub_eq_zero.mp
  by_contra hne
  have hpos := (div_pos (g'.pos x (v-w) hne) (by norm_num : (0:ℝ) < 8)).trans_le
    (hbounds x (v-w)).2.2
  have hz : mvfderiv 𝓘(ℝ, E n) P x (v-w) = 0 := by
    change mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) P x (v-w) = 0
    rw [map_sub, heq, sub_self]
  change 0 < inner ℝ (mvfderiv 𝓘(ℝ, E n) P x (v-w)) (mvfderiv 𝓘(ℝ, E n) P x (v-w)) at hpos
  rw [hz, inner_zero_left] at hpos
  exact (lt_irrefl _ hpos)

end CriticalEmbedding.ThirdBatch02
