import CriticalEmbedding.Convergence.Smoothing.UniformMomentCosts
import CriticalEmbedding.Convergence.ErrorTransferJets
import CriticalEmbedding.Installation.Bridges

/-! The actual displacement smoothing supplies the history velocity price on one observing chart. -/

noncomputable section
open Set MeasureTheory Manifold IsManifold GlobalEmbedding.Offline
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false

/-- The partition and transition jets are observed only over the supplied set. The common
price uses the same moment kernel and all its active integration balls. -/
theorem chartSmoothing_history_weightedJetBound
    {M V ι : Type*} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (d m J : ℕ) (hJm : J ≤ m) [ChartedSpace (E d) M]
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E d) M univ)
    (e : ι → OpenPartialHomeomorph M (E d))
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E d) ∞ M)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → E d → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (Wold : M → V) (hW : ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,V) ∞ Wold)
    (a : OpenPartialHomeomorph M (E d)) (ha : a ∈ maximalAtlas 𝓘(ℝ,E d) ∞ M)
    {Q : Set (E d)} (hQ : Q ⊆ a.target)
    (δ : {r : ℝ // 0 < r}) {b u h ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hu : 0 < u) (hh : 0 < h) (hbwidth : b = u * h^ε) (hratio : (δ : ℝ)/u ≤ h^ε)
    (L : ℕ) {P D B : ℝ} (hP0 : 0 ≤ P) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B)
    (hL : ∀ z ∈ Q, (π.fintsupport (a.symm z)).card ≤ L)
    (hP : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z), ∀ k ≤ J+1,
      ‖iteratedFDeriv ℝ k ((π i) ∘ a.symm) z‖ ≤ P)
    (hD : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z), ∀ k, 1 ≤ k → k ≤ J+1 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ a.symm) z‖ ≤ D^k)
    (hbuffer : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z),
      Metric.ball (e i (a.symm z)) (2*b) ⊆ (e i).target)
    (hplateau : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (e i (a.symm z)) (2*b)))
    (hsource : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z),
      ∀ w ∈ Metric.ball (e i (a.symm z)) (2*b),
        u^m * ‖iteratedFDeriv ℝ (m+3) (Wold ∘ (e i).symm) w‖ ≤ B) :
    let S := chartSmoothing volume (scaledMomentKernel b (smoothingKernel d m)) π e θ Wold
    WeightedJetBound J δ Q (fderiv ℝ (fun z => Wold (a.symm z) - S (a.symm z)))
      (uniformMomentCost m L P D 0 B * u^2 * h^(ε * ((m+2 : ℕ) : ℝ))) := by
  let C := uniformMomentCost m L P D 0 B
  have hC : 0 ≤ C :=
    (uniformMomentCost_pos m L hP0 hD0 (le_refl (0 : ℝ)) hB0).le
  have hCu : 0 ≤ C * u^2 := mul_nonneg hC (sq_nonneg u)
  dsimp only
  refine ⟨mul_nonneg hCu (Real.rpow_nonneg hh.le _), ?_⟩
  intro j hj z hz
  have hjm := hj.trans hJm
  have hj1 := Nat.succ_le_succ hj
  have hmoment := chartSmoothing_weighted_mom2 d m j hjm π e he hπ θ hθ hc hs
    Wold hW a ha (hQ hz) hb hb1 hu δ.property.le hh hbwidth L hP0 hB0 hD0
    (hL z hz) (fun i hi k hk => hP z hz i hi k (hk.trans hj1))
    (fun i hi k hk hkj => hD z hz i hi k hk (hkj.trans hj1))
    (hbuffer z hz) (hplateau z hz) (hsource z hz)
  have hcost : atlasJetCost L P D (j+1) * (2*B) ≤ C :=
    displacement_moment_cost_le_uniform m L j hjm hP0 hD0 (le_refl (0 : ℝ)) hB0
  have ht : 0 ≤ (δ : ℝ)/u := div_nonneg δ.property.le hu.le
  have hwidth := widthRatio_moment_le hh ht hratio j (m+2) (by omega)
  rw [norm_iteratedFDeriv_fderiv]
  apply hmoment.trans
  calc
    _ ≤ C * u^2 * ((δ : ℝ)/u)^j * h^(ε * ((m+2-j : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (sq_nonneg u))
          (pow_nonneg ht j)) (Real.rpow_nonneg hh.le _)
    _ = (C * u^2) * (((δ : ℝ)/u)^j * h^(ε * ((m+2-j : ℕ) : ℝ))) :=
      mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hwidth hCu

end CriticalEmbedding.NewBatch09
