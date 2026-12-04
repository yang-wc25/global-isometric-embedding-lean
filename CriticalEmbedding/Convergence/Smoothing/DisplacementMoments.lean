import CriticalEmbedding.Convergence.Smoothing.ChartApproximationBounds

/-!
# The actual displacement moment estimate at the iteration widths

This is TeX 3546--3557 for the same global chart-smoothing operator. The
source price is the actual (M+3)rd position derivative weighted by u^M;
the two remaining powers of u are retained, including order zero of dW.
-/

noncomputable section
open Function Set MeasureTheory Manifold IsManifold Filter GlobalEmbedding.Offline
open scoped ContDiff Topology Convolution BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

/-- The extra two source orders become the precise u² factor of mom2. -/
theorem displacement_moment_width_identity (m i : ℕ) (hi : i ≤ m) {u h : ℝ}
    (hu : 0 < u) (hh : 0 < h) (v ε C B : ℝ) :
    v^i * (C * ((B/u^m) * (u*h^ε)^(m+2-i))) =
      C * B * u^2 * (v/u)^i * h^(ε * ((m+2-i : ℕ) : ℝ)) := by
  have hden : u^m = u^i * u^(m-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  have hsub : m+2-i = (m-i)+2 := by omega
  rw [hden, hsub, mul_pow, ← Real.rpow_natCast (h^ε) ((m-i)+2),
    ← Real.rpow_mul hh.le, div_pow, pow_add]
  field_simp

variable {F N ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [TopologicalSpace N]

/-- The real moment estimate for W minus its actual global smoothing, in
an arbitrary supplied observing chart. The same partition, cutoffs and
canonical moment kernel occur in the map and every local remainder. -/
theorem chartSmoothing_weighted_mom2
    (d m i : ℕ) (hi : i ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) N univ)
    (e : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (he : ∀ j, e j ∈ maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) ∞ N)
    (hπ : π.IsSubordinate (fun j => (e j).source))
    (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) (hc : ∀ j, HasCompactSupport (θ j))
    (hs : ∀ j, tsupport (θ j) ⊆ (e j).target)
    (W : N → F) (hW : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) 𝓘(ℝ,F) ∞ W)
    (a : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (ha : a ∈ maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) ∞ N)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ a.target)
    {b u v h ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 < u)
    (hv : 0 ≤ v) (hh : 0 < h) (hbwidth : b = u*h^ε)
    (O : ℕ) {P B D : ℝ} (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hO : (π.fintsupport (a.symm z)).card ≤ O)
    (hP : ∀ j ∈ π.fintsupport (a.symm z), ∀ k ≤ i+1,
      ‖iteratedFDeriv ℝ k ((π j) ∘ a.symm) z‖ ≤ P)
    (hD : ∀ j ∈ π.fintsupport (a.symm z), ∀ k, 1 ≤ k → k ≤ i+1 →
      ‖iteratedFDeriv ℝ k ((e j) ∘ a.symm) z‖ ≤ D ^ k)
    (hchartbuffer : ∀ j ∈ π.fintsupport (a.symm z),
      Metric.ball (e j (a.symm z)) (2*b) ⊆ (e j).target)
    (hplateau : ∀ j ∈ π.fintsupport (a.symm z),
      EqOn (θ j) (fun _ => 1) (Metric.ball (e j (a.symm z)) (2*b)))
    (hsource : ∀ j ∈ π.fintsupport (a.symm z),
      ∀ w ∈ Metric.ball (e j (a.symm z)) (2*b),
        u^m * ‖iteratedFDeriv ℝ (m+3) (W ∘ (e j).symm) w‖ ≤ B) :
    let S := chartSmoothing volume (scaledMomentKernel b (smoothingKernel d m)) π e θ W
    v^i * ‖iteratedFDeriv ℝ (i+1)
      (fun t => W (a.symm t) - S (a.symm t)) z‖ ≤
      atlasJetCost O P D (i+1) * (2*B) * u^2 * (v/u)^i *
        h^(ε * ((m+2-i : ℕ) : ℝ)) := by
  let S := chartSmoothing volume (scaledMomentKernel b (smoothingKernel d m)) π e θ W
  have hraw j (hj : j ∈ π.fintsupport (a.symm z)) w
      (hw : w ∈ Metric.ball (e j (a.symm z)) (2*b)) :
      ‖iteratedFDeriv ℝ (m+3) (W ∘ (e j).symm) w‖ ≤ B/u^m :=
    (le_div_iff₀ (pow_pos hu m)).mpr (by
      simpa only [mul_comm (u^m)] using hsource j hj w hw)
  have herr := chartSmoothing_displacement_error_jet_le d m (i+1) (by omega)
    π e he hπ θ hθ hc hs W hW a ha hz hb hb1 O hP0
    (div_nonneg hB0 (pow_nonneg hu.le m)) hD0 hO hP hD hchartbuffer hplateau hraw
  have hex : m+3-(i+1) = m+2-i := by omega
  rw [hex] at herr
  have hsign : (fun t => W (a.symm t) - S (a.symm t)) =
      -(fun t => S (a.symm t) - W (a.symm t)) := by
    funext t
    exact (neg_sub _ _).symm
  change v^i * ‖iteratedFDeriv ℝ (i+1)
    (fun t => W (a.symm t) - S (a.symm t)) z‖ ≤ _
  rw [hsign, iteratedFDeriv_neg_apply, norm_neg]
  apply (mul_le_mul_of_nonneg_left herr (pow_nonneg hv i)).trans_eq
  rw [hbwidth]
  calc
    v^i * (atlasJetCost O P D (i+1) * (2*(B/u^m)*(u*h^ε)^(m+2-i))) =
        v^i * ((atlasJetCost O P D (i+1)*2) * ((B/u^m)*(u*h^ε)^(m+2-i))) := by ring
    _ = (atlasJetCost O P D (i+1)*2) * B * u^2 * (v/u)^i *
        h^(ε*((m+2-i : ℕ):ℝ)) := displacement_moment_width_identity m i hi hu hh v ε _ B
    _ = _ := by ring

#print axioms displacement_moment_width_identity
#print axioms chartSmoothing_weighted_mom2

end CriticalEmbedding.Convergence.Smoothing
