import CriticalEmbedding.NewBatch09.Normal.SmoothingHistoryBudget
import CriticalEmbedding.NewBatch09.Normal.ChartHistoryGerms
import CriticalEmbedding.NewBatch09.Normal.CutoffHistoryEndpoints

noncomputable section
open Set Filter MeasureTheory Manifold IsManifold GlobalEmbedding.Offline
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false
variable {n p : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "V" => E p

theorem cutoffChartSmoothing_history_data
    (m J : ℕ) (hJm : J ≤ m)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E n) M univ)
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E n → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (Wold : M → V) (hW : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ Wold)
    (a : OpenPartialHomeomorph M (E n)) (ha : a ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    {G Q : Set (E n)} (hG : IsOpen G) (hone : EqOn ψ (fun _ => 1) G)
    (hQG : Q ⊆ G)
    (Fstar : M → V) (hFstar : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ Fstar) (μ : ℝ)
    (δ : {r : ℝ // 0 < r}) {b u h ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hu : 0 < u) (hh : 0 < h) (hbwidth : b = u * h^ε) (hratio : (δ : ℝ)/u ≤ h^ε)
    (L : ℕ) {P D B : ℝ} (hP0 : 0 ≤ P) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B)
    (hL : ∀ z ∈ Q, (part.fintsupport (a.symm z)).card ≤ L)
    (hP : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z), ∀ k ≤ J+1,
      ‖iteratedFDeriv ℝ k ((part i) ∘ a.symm) z‖ ≤ P)
    (hD : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z), ∀ k, 1 ≤ k → k ≤ J+1 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ a.symm) z‖ ≤ D^k)
    (hbuffer : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z),
      Metric.ball (e i (a.symm z)) (2*b) ⊆ (e i).target)
    (hplateau : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (e i (a.symm z)) (2*b)))
    (hsource : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z),
      ∀ w ∈ Metric.ball (e i (a.symm z)) (2*b),
        u^m * ‖iteratedFDeriv ℝ (m+3) (Wold ∘ (e i).symm) w‖ ≤ B) :
    let S := chartSmoothing volume (scaledMomentKernel b (smoothingKernel n m)) part e θ Wold
    let F := cutoffCoordinateInput a ψ (Fstar + μ • Wold)
    let Fbar := cutoffCoordinateInput a ψ (Fstar + μ • S)
    let Werr := cutoffCoordinateInput a ψ (Wold - S)
    let H := uniformMomentCost m L P D 0 B * u^2 * h^(ε * ((m+2 : ℕ) : ℝ))
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ Fbar ∧ ContDiff ℝ ∞ Werr ∧
      F - Fbar = μ • Werr ∧
      (∀ x ∈ G, F =ᶠ[𝓝 x] (Fstar + μ • Wold) ∘ (a.symm : E n → M)) ∧
      (∀ x ∈ G, Fbar =ᶠ[𝓝 x] (Fstar + μ • S) ∘ (a.symm : E n → M)) ∧
      WeightedJetBound J δ Q (fderiv ℝ Werr) H := by
  let S := chartSmoothing volume (scaledMomentKernel b (smoothingKernel n m)) part e θ Wold
  have hK : LocallyIntegrable (scaledMomentKernel b (smoothingKernel n m))
      (volume : Measure (E n)) :=
    (scaledMomentKernel_contDiff (smoothingKernel_spec n m).1 b).continuous.locallyIntegrable
  have hS : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ S :=
    chartSmoothing_contMDiff volume hK part he hpart hθ hc hs hW
  have hend := cutoffCoordinateInput_history_endpoints a ha ψ hψ hsψ hG hone
    Fstar Wold S hFstar hW hS μ
  have hQa : Q ⊆ a.target := by
    intro x hx
    apply hsψ
    apply subset_tsupport ψ
    change ψ x ≠ 0
    rw [hone (hQG hx)]
    exact one_ne_zero
  have hhistory := chartSmoothing_history_weightedJetBound n m J hJm part e he hpart
    θ hθ hc hs Wold hW a ha hQa δ hb hb1 hu hh hbwidth hratio L hP0 hD0 hB0
    hL hP hD hbuffer hplateau hsource
  have hg : ∀ x ∈ Q, cutoffCoordinateInput a ψ (Wold - S) =ᶠ[𝓝 x]
      (Wold - S) ∘ (a.symm : E n → M) := by
    intro x hx
    filter_upwards [hG.mem_nhds (hQG hx)] with y hy
    simp only [cutoffCoordinateInput, hone hy, one_smul, Function.comp_apply]
  have hvelocity := chartHistoryVelocity_weightedJetBound_of_germs a Wold S
    (cutoffCoordinateInput a ψ (Wold - S)) hg J δ hhistory
  rcases hend with ⟨hF, hFbar, hWerr, hdiff, hcur, hbar⟩
  exact ⟨hF, hFbar, hWerr, hdiff, hcur, hbar, hvelocity⟩

end CriticalEmbedding.NewBatch09
