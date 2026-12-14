import CriticalEmbedding.Feedback.SmoothPhysicalGain

/-! The actual physical Gaussian profile at order zero. The gain
equation and the signed aggregate are solved together on the original
closed room and with the installed metric, before the final mesh. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal InnerProductSpace
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3800000

variable {n k : ℕ} {M «ι» P I : Type*} {S : Type}
  [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Cov" => StrongDual ℝ S
local notation "Pos" => {r:ℝ // 0<r}
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

abbrev responseSlotPrice {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : ℕ) (v : Pos) (j : ℕ) (L : X → (X [×j]→L[ℝ] Y) →L[ℝ] ℝ) (p : ℝ) : Prop :=
  ForcingJet N v univ univ L p

variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- Select the derivative depth first. The resulting price is uniform
in the mesh, the calibrated sample and every differential reading with
the given jet prices. The angular coefficient is evaluated on the supplied
law. Its symmetry is obtained from the genuine zero-width limit. -/
theorem solve_owner_freezing {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    ∃ depth : ℕ, 0 < depth ∧
    let N := registeredIntegralDepth n J J depth
    ∀ (a : I) (t : MeanIntensityField A), G.Coefficients a t →
    ∀ (z₀ : X) (w : ℝ) (pos : 0 < w), closedBall z₀ w ⊆ «D».domain →
    ∀ W : X → ℝ, ContDiff ℝ ∞ W → tsupport W ⊆ closedBall z₀ (w/2) →
    ∀ fees : Fin (J+1) → ℝ, (∀ k, 0 ≤ fees k) →
    let χ := ownerPacketWindow z₀ w pos
    let H := G.windowedOriginalTensor pol a t 0 χ
    ∃ amount ≥ (0:ℝ), ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      ∀ r d v : Pos, (r:ℝ) = (d:ℝ)*h^par.β →
        (d:ℝ) = Real.sqrt (h^(blockExponent stage+2*par.β)) →
        (v:ℝ) = Real.sqrt (h^blockExponent stage) →
      let S₀ := physicalLatticeSites (closedBall z₀ w) (isCompact_closedBall _ _) r
      ∀ B : ↥S₀ → ℝ, (∀ i, 0 < B i) →
      ∀ L : ∀ k : Fin (J+1), X → (X [×k.val]→L[ℝ] Cov) →L[ℝ] ℝ,
        (∀ k, responseSlotPrice (Y:=Cov) N v k.val (L k) (fees k)) →
        let x := fun i : ↥S₀ => physicalLatticeSite (r:ℝ) i.val
        let profile := fun (i : Fin n → ℤ) y => H (physicalLatticeSite (r:ℝ) i,y)
        let R := physicalResponse W r d S₀ profile x (fun i k => B i • L k (x i))
        let column := fun i : ↥S₀ => ((d:ℝ)^2)⁻¹ • physicalColumn W r d i.val (profile i.val)
        ∃ u : ↥S₀ → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
          (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
          WeightedJetBound J v univ (fun y => ∑ i : ↥S₀, u i • column i y) amount := by
  obtain ⟨depth,positive,solve⟩ := smooth_physical_gain (V:=Cov) par J q high
  refine ⟨depth,positive,?_⟩
  intro N a t coeff z₀ w pos inside W sw supp fees nn χ H
  let m := (N+J)+(N+J+q+1)+n+2
  have region : tsupport (χ : X → ℝ) = closedBall z₀ w := χ.tsupport_eq
  have compact : HasCompactSupport W :=
    (isCompact_closedBall z₀ (w/2)).of_isClosed_subset (isClosed_tsupport W) supp
  obtain ⟨regular,off,c,hc,M,nm,raw⟩ :=
    G.exists_windowedOriginalTensor_mixed_rows pol a t coeff 0 m χ χ.contDiff
      χ.hasCompactSupport (region.subset.trans inside)
  have away (z : X) (hz : z ∉ closedBall z₀ w) (y : X) : H (z,y) = 0 :=
    off z (fun h => hz (region.subset h)) y
  obtain ⟨P,price⟩ := growingPrimary_cutoff_price W compact sw m
  have paid : WeightedJetBound m ⟨1,one_pos⟩ univ W P := by
    refine ⟨P.2,?_⟩
    intro j hj x _
    simpa only [one_smul] using (price 1 (by simp) univ).budget.2.2 j hj x (mem_univ _)
  obtain ⟨amount,namount,cap,all⟩ := solve c hc P M P.2 nm fees nn
  refine ⟨amount,namount,cap,?_⟩
  intro h hp small r d v mesh fd fv
  exact all h hp small r d v mesh fd fv (closedBall z₀ w) (isCompact_closedBall _ _)
    H regular away (G.windowedOriginalTensor_zero_even pol a t χ) raw W sw paid

#print axioms solve_owner_freezing

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
