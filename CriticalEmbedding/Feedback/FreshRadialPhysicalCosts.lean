import CriticalEmbedding.Feedback.FreshRadialForwardMaterial

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4750000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open scoped NNReal

/-- Both demodulated jets paid on all normalized offsets give the
unweighted, chart-level material on the precise realized support. -/
theorem freshRadial_sampled_native (B : FixedGaussianMaterial site)
    (g : ℕ) {γ : ℝ} (hp : 0 < γ) (C : ℝ≥0)
    (live : ∀ y : X,
      ForcingJet (g+1) ⟨1,one_pos⟩ univ {y}
        (fun t => GaussianPrimary.envelope t • B.realShape t)
        ((C:ℝ)*Real.exp (-γ*‖y‖^2)) ∧
      ForcingJet (g+1) ⟨1,one_pos⟩ univ {y}
        (fun t => GaussianPrimary.envelope t • B.imagShape t)
        ((C:ℝ)*Real.exp (-γ*‖y‖^2))) :
    ∃ raw : SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal)
        (B.onManifold B.nativeImag) (B.extension.phase ∘ (B.chart.symm : X → M))
        ((B.width:ℝ)^2) g,
      raw.profile = C ∧ raw.frequency = B.frequency ∧ raw.spatial = B.width := by
  let K := GaussianPrimary.offset B.center B.width '' B.body
  have common (f : X → Y)
      (cost : ∀ y:X,ForcingJet (g+1) ⟨1,one_pos⟩ univ {y} f
        ((C:ℝ)*Real.exp (-γ*‖y‖^2))) :
      ForcingJet (g+1) ⟨1,one_pos⟩ univ K f C := by
    refine ⟨(cost 0).smooth,(cost 0).smooth.of_le (by simp),C.property,?_⟩
    intro k hk y _
    apply ((cost y).budget.2.2 k hk y (mem_singleton _)).trans
    exact mul_le_of_le_one_right C.property
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hp.le) (sq_nonneg _)))
  refine ⟨⟨B.center,B.frequency,B.width,rfl,B.realShape,B.imagShape,B.extension.buffer,univ,
    B.extension.openBuffer,isOpen_univ,B.extension.bodyIn,B.extension.domainIn,
    (fun _ _ => mem_univ _),B.extension.agrees,
    (fun y hy => (B.real_spec.2.2 y (B.extension.domainIn hy)).eq_of_nhds),
    (fun y hy => (B.imag_spec.2.2 y (B.extension.domainIn hy)).eq_of_nhds),
    C,?_,?_⟩,rfl,rfl,rfl⟩
  · exact common _ (fun y => (live y).1)
  · exact common _ (fun y => (live y).2)

/-- Transition of these very same two fields, charging zero off the
physical support rather than the enclosing chart's entire window. -/
theorem freshRadial_native_observed (B : FixedGaussianMaterial site)
    (g : ℕ) {γ : ℝ} (hp : 0 < γ) (C freq : ℝ≥0)
    (live : ∀ y : X,
      ForcingJet (g+1) ⟨1,one_pos⟩ univ {y}
        (fun t => GaussianPrimary.envelope t • B.realShape t)
        ((C:ℝ)*Real.exp (-γ*‖y‖^2)) ∧
      ForcingJet (g+1) ⟨1,one_pos⟩ univ {y}
        (fun t => GaussianPrimary.envelope t • B.imagShape t)
        ((C:ℝ)*Real.exp (-γ*‖y‖^2)))
    (width : (B.width:ℝ) ≤ 1) (band : site.δ ≤ (B.width:ℝ)^2)
    (wf : ‖B.frequency‖ ≤ freq)
    (i : L) (z : X) (hz : z∈site.obs i) :
    let cost := if (site.chart i).symm z ∈ B.chart.symm '' B.body then
      packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq C else 0
    NativePacketBound (site.chart i) z g site.δ (B.onManifold B.nativeReal) cost ∧
    NativePacketBound (site.chart i) z g site.δ (B.onManifold B.nativeImag) cost := by
  classical
  obtain ⟨raw,prof,fq,spatial⟩ := freshRadial_sampled_native B g hp C live
  have buy := spatialPrimary_observed_native site B raw (by rw [spatial]; exact width) band i z hz
  have upper : spatialPrimaryNativePrice g ‖raw.frequency‖ raw.profile ≤
      spatialPrimaryNativePrice g freq C := by
    rw [prof,fq]
    have f := pow_le_pow_left₀ (show 0 ≤ max 1 ‖B.frequency‖ by positivity)
      (max_le_max_left 1 wf) (g+1)
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by positivity)) C.property
  have nn : 0 ≤ packetTransitionPrice (site.transition g) g := by
    have ge : 0 ≤ site.transition g :=
      zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g).1
    unfold packetTransitionPrice
    positivity
  have wide {f : M → Y} {a b : ℝ}
      (h : NativePacketBound (site.chart i) z g site.δ f a) (ab : a ≤ b) :
      NativePacketBound (site.chart i) z g site.δ f b :=
    ⟨h.1.trans ab,fun k hk => (h.2 k hk).trans ab⟩
  intro cost
  have cap :
      (if (site.chart i).symm z ∈ B.chart.symm '' B.body then
        packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g
          ‖raw.frequency‖ raw.profile else 0) ≤ cost := by
    unfold cost
    split_ifs
    · exact mul_le_mul_of_nonneg_left upper nn
    · exact le_rfl
  exact ⟨wide buy.1 cap,wide buy.2 cap⟩

/-- The complete normalized collar is smaller than the original
three-cell occupancy halo; no fitted count or phase is changed. -/
theorem freshRadial_physical_coordinates (B : FixedGaussianMaterial site)
    {rad : ℝ} (hp : 0 < rad) (small : rad ≤ 1)
    (inside : B.body ⊆ Metric.closedBall B.center ((B.width:ℝ)*(2/(2*Real.sqrt rad)))) :
    ∀ y ∈ B.body, ∀ i : Fin n, |(y-B.center) i| ≤ (B.width:ℝ)*(3/rad) := by
  intro y hy i
  have unit : Real.sqrt rad ≤ 1 :=
    (Real.sqrt_le_sqrt small).trans_eq Real.sqrt_one
  have near₀ := Metric.mem_closedBall.mp (inside hy)
  rw [dist_eq_norm] at near₀
  have cmp : 2/(2*Real.sqrt rad) ≤ 3/rad := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hp)) hp]
    nlinarith only [Real.sq_sqrt hp.le,
      mul_le_mul_of_nonneg_left unit (Real.sqrt_nonneg rad),Real.sqrt_nonneg rad]
  simpa only [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (y-B.center) i).trans
      (near₀.trans (mul_le_mul_of_nonneg_left cmp B.width.property.le))

#print axioms freshRadial_physical_coordinates
#print axioms freshRadial_sampled_native
#print axioms freshRadial_native_observed
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
