import CriticalEmbedding.Feedback.FundedLocalReading
import CriticalEmbedding.Feedback.FundedSumNormal

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing Installation.PolarGap
open scoped BigOperators ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 200000

section FundedSingle
variable {κ idx M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype idx] [DecidableEq κ] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
variable {site : Site} {cnt : ℕ} {summands : Fin cnt → QuarticMeanField n M}
  {K : idx → X → X → X → ℝ} {Room : Type*} [Fintype Room]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q : ℕ}

/-- Charge the derivative of the actual sum only once. The new singleton
reading is constructed in the observer chart, allowing cancellation between
the derivatives of the individual masks. -/
theorem FundedPlacementTest.combine
    (test : FundedPlacementTest site summands K)
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
    (owner : Room → OpenPartialHomeomorph M X)
    (N : ∀ l, NormalMeanChart S q site.reference (owner l) site.σ)
    (total : ∀ x : M, ∑ l, part l x = 1)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (maximal : ∀ l, owner l ∈ maximalAtlas IM ∞ M)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l)) :
    FundedPlacementTest site (fun _ : Fin 1 ↦ finiteNormalMean Finset.univ summands) K := by
  let P := finiteNormalMean Finset.univ summands
  let packed := fun _ : Fin 1 ↦ P
  have eq : (finiteNormalMean Finset.univ packed).field = P.field := by
    change ∑ i : Fin 1, (packed i).field = _
    rw [Fin.sum_univ_one]
  change FundedPlacementTest site packed K
  refine ⟨?_,?_,?_⟩
  · intro a z hz
    obtain ⟨U,op,mem,into,normal⟩ := test.sum_normal a z hz
    let d := site.chart a
    let x := d.symm z
    have live : ∃ l : Room, part l x ≠ 0 := by
      by_contra! off
      have zero : ∑ l, part l x = 0 := Finset.sum_eq_zero (fun l _ ↦ off l)
      exact one_ne_zero ((total x).symm.trans zero)
    obtain ⟨l,hl⟩ := live
    have support : x ∈ tsupport (part l) := subset_tsupport _ hl
    have point : owner l x ∈ (N l).domain := (N l).buffered (by
      rw [mapped l]
      exact ⟨x,support,rfl⟩)
    have hd : d ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
    obtain ⟨D₀,hz₀⟩ := (N l).funded_observer_frame (maximal l) hd
      (site.smooth.of_le (by simp)) (into mem) (src l support) point
    obtain ⟨O,read,hO,here,reading⟩ := (NormalMeanChart.fundedDivided site a D₀).funded_local_reading
      dim hd (funded_divided_chart_injective site imm a) P op normal mem hz₀
    exact ⟨O,fun _ ↦ read,hO,here,fun _ ↦ reading⟩
  · intro a z hz u v
    rw [eq]
    exact test.balance a z hz u v
  · intro a z hz u v k fee
    rw [eq]
    exact test.jet a z hz u v k fee

#print axioms FundedPlacementTest.combine
end FundedSingle

section FundedTotal
variable {idx M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype idx] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

/-- Test one derivative order of the total field. -/
def FundedTotalVelocity (site : Site) (P : QuarticMeanField n M) (r m : ℕ) (τ : ℝ)
    (cost : NativeGridSeedCosts) : Prop :=
  ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2,
    (cost.mean 0).value site.amplitude site.δ τ 1 <
      Real.sqrt (site.amplitude^(blockExponent r))^k *
        ‖iteratedFDeriv ℝ (k+1) (P.field ∘ ((site.chart a).symm : X → M)) z‖

def FundedTotalExcess (site : Site) (P : QuarticMeanField n M)
    (K : idx → X → X → X → ℝ) (r m : ℕ) (τ : ℝ) (cost : NativeGridSeedCosts) : Prop :=
  let d := nativeGridFeedbackDepth n r
  let G₀ := quarticFeedbackBase m d 0
  let G₄ := quarticFeedbackBase m d 2
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₀, ∃ u v : X,
    ((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖) <
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖) ∨
  FundedTotalVelocity site P r m τ cost ∨
  (¬ Nonempty (FundedFourthPlacement site r m cost P.field) ∧
    ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₄, blockExponent r * (k:ℝ) < 67/400 ∧
      let c := site.δ^k * ‖iteratedFDeriv ℝ (k+1) (P.field ∘ ((site.chart a).symm : X → M)) z‖
      (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ) < (2:ℝ)^G₄*c*c)

theorem funded_single_excess
    {site : Site} {P : QuarticMeanField n M} {K : idx → X → X → X → ℝ}
    {r m : ℕ} {τ : ℝ} {cost : NativeGridSeedCosts}
    (bad : FundedPlacementViolation site (fun _ : Fin 1 ↦ P) K r m τ cost)
    (paid : ∀ a z, z ∈ site.obs a →
      (Real.sqrt site.amplitude)^2 * ‖P.field ((site.chart a).symm z)‖ ≤
        (cost.meanMovement 0:ℝ)*(site.amplitude^(1-1/40:ℝ)*site.δ^(-3/2:ℝ))) :
    FundedTotalExcess site P K r m τ cost := by
  have eq : (finiteNormalMean Finset.univ (fun _ : Fin 1 ↦ P)).field = P.field := by
    change (∑ _i : Fin 1, P.field) = _
    rw [Fin.sum_univ_one]
  rcases bad with ⟨a,z,hz,high⟩ | kernel | ⟨a,z,hz,k,limit,high⟩ | last
  · rw [eq] at high
    exact ((not_le_of_gt high) (paid a z hz)).elim
  · exact Or.inl kernel
  · refine Or.inr (Or.inl ⟨a,z,hz,k 0,limit 0,?_⟩)
    rw [Fin.sum_univ_one] at high
    exact high
  · rw [eq] at last
    exact Or.inr (Or.inr last)

#print axioms funded_single_excess
end FundedTotal
end CriticalEmbedding.Convergence
end
