import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Endpoint.FixedGaussianPlacement
import CriticalEmbedding.Endpoint.MeanSamplingAssembly
import CriticalEmbedding.Feedback.FreshGramTable

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set MeasureTheory Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option quotPrecheck false

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
  {Θ σ : Type*} [Fintype σ] [TopologicalSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Θ]
  (μ : Measure Θ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  (x : Θ → σ → ℝ) (cx : Continuous x)

local notation "X" => CriticalEmbedding.E n
local notation "ObsV" => L → X → ChartForm X

include cx in
/-- Product-precise cubature first, one law correction on actual addresses
second. The law's original labels can be read through the actual
radial address equivalence without changing any occurrence weights.
No observer, derivative, or testing map is known when the
correction is made. Its fee depends on the *total* lost mass, not on a
lower bound at each selected address or a chart-to-feature inverse. -/
theorem fresh_measured_angular_bound (p : ℕ) (lo hi : σ → ℝ) (width : ∀ i, lo i < hi i)
    (innerBox : Set.pi univ (fun i => Ioo (lo i) (hi i)) ⊆ Set.range x) :
    let m := freshMomentFeatures x p
    ∃ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ {degree slots : ℕ}, p+p ≤ degree →
      ∀ (Q : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent degree) x) slots)
        (H : Θ → ℝ),
      (∀ j, H (Q.node j) ∈ Icc (0:ℝ) 1) →
      let lost := ∑ j, Q.weight j * (1-H (Q.node j))
      lost ≤ ε →
      ∃ l : FreshMomentFeatures σ p →L[ℝ] ℝ, ‖l‖ ≤ B*lost ∧
        (∀ z, |l (m z)| ≤ 1/2) ∧
        ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
          {Ξ : Type*} (address : Θ ≃ Ξ)
          (Z : Ξ → FixedGaussianMaterial site) (mass jac α : ℝ) (intensity : Ξ → ℝ),
        0 ≤ mass → 0 ≤ jac → (∀ θ, 0 ≤ intensity θ) →
        let bill := fun θ => intensity θ * (1 + l (m (address.symm θ)))
        (∀ θ, intensity θ / 2 ≤ bill θ ∧ bill θ ≤ (3/2) * intensity θ) ∧
        let P := (((FixedGaussianMaterial.family Z).reweight
          (fun θ => jac * (α^2 * bill θ))).select (address ∘ Q.node)).reweight (fun j => mass * Q.weight j)
        ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
          (read : (ObsV) →ₗ[ℝ] Y) (linear : FreshMomentFeatures σ p →ₗ[ℝ] Y),
          let q := fun θ => intensity (address θ) •
            read (fun o => (FixedGaussianMaterial.family Z).chartMean (site.chart o) (address θ))
          ‖read (∑ j, fun o => P.chartMean (site.chart o) j) -
            (mass*jac*α^2) • linear (∫ θ, m θ ∂μ)‖ ≤
              (mass*jac*α^2) * ((3/2:ℝ) * (∑ j, Q.weight j *
                ‖q (Q.node j) - H (Q.node j) • linear (m (Q.node j))‖)) := by
  intro m
  have cm : Continuous m :=
    continuous_const.prodMk (polynomialMoments_continuous _ x cx)
  obtain ⟨ε,ep,B,bp,buy⟩ := fresh_finite_mass_repair μ m cm
    (fresh_features_span x p lo hi width innerBox)
  refine ⟨ε,ep,B,bp,?_⟩
  intro degree slots room Q H unit lost small
  have gram := fresh_table_gram_exact x μ cx Q room
  have target : (∑ j, Q.weight j • m (Q.node j)) = ∫ θ, m θ ∂μ := by
    have massOne (z : Θ) : (ContinuousLinearMap.fst ℝ ℝ (FreshBasisRows σ p))
        (freshMomentFeatures x p z) = 1 := rfl
    simpa only [massOne,one_smul] using
      gram (ContinuousLinearMap.fst ℝ ℝ (FreshBasisRows σ p))
  obtain ⟨l,fee,limit,paid⟩ := buy Q.node Q.weight H (fun j => (Q.positive j).le) unit gram small
  refine ⟨l,fee,limit,?_⟩
  intro site Ξ address Z mass jac α intensity hm hj hi bill
  have cost (θ) : intensity θ/2 ≤ bill θ ∧ bill θ ≤ (3/2)*intensity θ := by
    have r := abs_le.mp (limit (address.symm θ))
    have lo₀ := mul_le_mul_of_nonneg_left r.1 (hi θ)
    have up := mul_le_mul_of_nonneg_left r.2 (hi θ)
    dsimp only [bill]
    constructor <;> linarith
  refine ⟨cost,?_⟩
  intro P Y inst₁ inst₂ read linear q
  have nn (θ) : 0 ≤ bill θ := (div_nonneg (hi θ) (by norm_num : (0:ℝ) ≤ 2)).trans (cost θ).1
  have join :
      read (∑ i, fun o => P.chartMean (site.chart o) i) =
        (mass*jac*α^2) • ∑ i, (Q.weight i * (1 + l (m (Q.node i)))) • q (Q.node i) := by
    rw [map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq :
        (fun o => P.chartMean (site.chart o) i) =
          ((mass * Q.weight i) * (jac*(α^2*bill (address (Q.node i))))) •
            (fun o => (FixedGaussianMaterial.family Z).chartMean (site.chart o) (address (Q.node i))) := by
      funext o y
      let G := FixedGaussianMaterial.family Z
      let V := G.reweight (fun θ => jac * (α^2 * bill θ))
      let ob := site.chart o
      have row : P.chartMean ob i y =
          (mass * Q.weight i) • V.chartMean ob (address (Q.node i)) y :=
        (V.select (fun _ : Set.Icc (0:ℝ) 1 => address (Q.node i))).chartMean_reweight
          (fun _ => mass * Q.weight i) (fun _ => mul_nonneg hm (Q.positive i).le)
          ob ⟨0,le_rfl,zero_le_one⟩ y
      have gain : V.chartMean ob (address (Q.node i)) y =
          (jac * (α^2 * bill (address (Q.node i)))) • G.chartMean ob (address (Q.node i)) y :=
        (G.select (fun _ : Set.Icc (0:ℝ) 1 => address (Q.node i))).chartMean_reweight
          (fun _ => jac * (α^2 * bill (address (Q.node i))))
          (fun _ => mul_nonneg hj (mul_nonneg (sq_nonneg α) (nn (address (Q.node i)))))
          ob ⟨0,le_rfl,zero_le_one⟩ y
      change P.chartMean ob i y =
        ((mass * Q.weight i) * (jac*(α^2*bill (address (Q.node i))))) • G.chartMean ob (address (Q.node i)) y
      rw [row,gain,smul_smul]
    rw [eq,map_smul]
    unfold q
    rw [smul_smul,smul_smul]
    congr 1
    unfold bill
    rw [address.symm_apply_apply]
    ring
  have factor : 0 ≤ mass * jac * α^2 := mul_nonneg (mul_nonneg hm hj) (sq_nonneg _)
  rw [join,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg factor]
  exact mul_le_mul_of_nonneg_left (fresh_finite_test μ m Q.node Q.weight H
    (fun j => (Q.positive j).le) l limit (paid.trans target) linear (q ∘ Q.node)) factor

#print axioms fresh_measured_angular_bound
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
