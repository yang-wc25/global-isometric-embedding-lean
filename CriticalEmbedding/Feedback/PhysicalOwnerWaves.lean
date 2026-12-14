import CriticalEmbedding.Feedback.PhysicalOwnerAngles
import CriticalEmbedding.Feedback.HistoryTotalFields

/-! Compare the entire unprojected physical coefficient list with
the list read in the shared normal space. The comparison is uniform
over additive angle readings, including resonant readings. -/

noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M G : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [AddCommGroup G]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

theorem owner_lifted_waves {levels : ℕ}
    (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ) (sn : ∀ i, 0 ≤ s i)
    (ob : OpenPartialHomeomorph M X) (atlas : ob ∈ maximalAtlas IM ∞ M)
    (z : X) (seen : z ∈ ob.target) (u v : X) (K : Submodule ℝ Y) (bill : ℝ) :
    let U := total family s
    let vel := fun (e : X) (f : M → Y) => fderiv ℝ (f ∘ (ob.symm : X → M)) z e
    let term := fun (e : X) (a b : Fin U.weight.count → ℝ) j =>
      a j • vel e (U.weight.realField j) + b j • vel e (U.weight.imagField j)
    (∀ a b : Fin U.weight.count → ℝ, (∀ j, |a j| ≤ 1) → (∀ j, |b j| ≤ 1) →
      let r := term u a b
      let t := term v a b
      |∑ i, ∑ j, (inner ℝ (r i) (t j) - inner ℝ (K.starProjection (r i)) (K.starProjection (t j)))|
        ≤ bill) →
    ∀ {T : WeightCarrierTable U.weight} (C : LiftedWeightCarriers T G) (θ : G →+ ℝ),
    let projected := fun e j => (K.starProjection (realVelocityCoefficients T ob z e (some j)).1,
      K.starProjection (realVelocityCoefficients T ob z e (some j)).2)
    let table := trigGramCoefficients Finset.univ C.label
      (fun j => (projected u j).1) (fun j => (projected u j).2)
      (fun j => (projected v j).1) (fun j => (projected v j).2)
    |trigRealize θ (physicalGramCoefficients C C ob z u v)-trigRealize θ table| ≤ bill := by
  intro U vel term paired T C θ projected table
  have smooth (j : Fin U.weight.count) : ContMDiff IM IY ∞ (U.weight.imagField j) := by
    obtain ⟨_,_,imag,_,_⟩ := history_total_fields family s sn j univ (subset_univ _) (subset_univ _)
    rw [imag]
    exact contMDiff_const.smul ((family (read family j).1).primary.imagSmooth (read family j).2)
  obtain ⟨a,b,ha,hb,turn⟩ := owner_angle_rows C ob atlas z seen smooth θ
  have original : trigRealize θ (physicalGramCoefficients C C ob z u v) =
      inner ℝ (∑ j, term u a b j) (∑ j, term v a b j) := by
    rw [owner_angle_gram C rfl ob z u v θ]
    exact congrArg₂ (inner ℝ) (Finset.sum_congr rfl (fun j _ => turn u j))
      (Finset.sum_congr rfl (fun j _ => turn v j))
  have wave (e : X) : trigWave Finset.univ C.label (fun j => (projected e j).1)
      (fun j => (projected e j).2) θ = ∑ j, K.starProjection (term e a b j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    have identity := congrArg K.starProjection (turn e j)
    rw [map_add,map_smul,map_smul] at identity
    exact identity
  rw [original]
  unfold table
  rw [trigRealize_gram,wave,wave]
  simp only [sum_inner]
  simp only [inner_sum]
  have bound := paired a b ha hb
  simpa only [Finset.sum_sub_distrib] using bound

#print axioms owner_lifted_waves
end CriticalEmbedding.Feedback.PhysicalBand
