import CriticalEmbedding.Feedback.PhysicalPartitionPrices
import CriticalEmbedding.Feedback.PhysicalPartitionSupport

/-! Price all orders of the supplied partition at once. In particular
the order for the normal rows and the order for continuum translation
are both read from the very same square weights. -/

noncomputable section
open Set Function Filter Metric Manifold IsManifold GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

universe uMask uM uIdx
variable {n : ℕ} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {idx : Type uIdx} [Fintype idx] [DecidableEq idx]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

theorem registered_partition_purchase (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (K : ℕ) :
    ∃ fee : ℕ → ℝ, (∀ k, 0 < fee k) ∧
    ∀ site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M,
      site.atlas = atlas → site.window = win.window →
      ∀ {κ : Type uMask} [Fintype κ] (owner : κ → idx) (center : κ → X)
        (u : Pos), (u:ℝ) ≤ 1 →
      (∀ j, ball (center j) (32*(u:ℝ)) ⊆ site.obs (owner j)) →
      (∀ j, closedBall (center j) (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site (owner j)) →
      let e := fun j => site.chart (owner j)
      let bump := fun j => materialPhysicalBump (e j) (center j) u
      (∀ x : M, ∃ j, bump j x = 1) →
      (∀ x : M, (Finset.univ.filter (fun j => x ∈ tsupport (bump j))).card ≤ K) →
      ∀ (P part : SmoothPartitionOfUnity κ IM M (univ : Set M)),
      part = materialSquarePartition P →
      (∀ j x, materialSquareAmplitude P j x =
        bump j x * (Real.sqrt (∑ i, (bump i x)^2))⁻¹) →
      let mask := fun j => (part j : M → ℝ)
      (∀ x : M, ∑ j, mask j x = 1) ∧
      (∀ x : M, (Finset.univ.filter (fun j => x ∈ tsupport (mask j))).card ≤ K) ∧
      (∀ j, ball (center j) (32*(u:ℝ)) ⊆ (e j).target) ∧
      (∀ j x, x ∈ (e j).source → dist (e j x) (center j) ≤ 2*(u:ℝ) →
        bump j x = 1 ∧ (K:ℝ)⁻¹ ≤ mask j x) ∧
      ∀ j,
        let cut := materialChartPart (e j) (mask j)
        ContMDiff IM 𝓘(ℝ,ℝ) ∞ (mask j) ∧
        EqOn cut (mask j ∘ ((e j).symm : X → M)) (e j).target ∧
        ContDiff ℝ ∞ cut ∧ (∀ x, cut x ∈ Icc (0:ℝ) 1) ∧
        tsupport (mask j) ⊆ (e j).source ∩ (e j) ⁻¹' closedBall (center j) (4*(u:ℝ)) ∧
        tsupport cut = closedBall (center j) (4*(u:ℝ)) ∧
        (∀ z, cut z ≠ 0 → z ∈ closedBall (center j) (4*(u:ℝ))) ∧
        ∀ N J : ℕ, WeightedJetBound (N+3) u univ cut (fee (N+3)) ∧
          WeightedJetBound (J+1) u univ cut (fee (J+1)) := by
  let purchase := fun k => registered_partition_price.{uMask,uM,uIdx} atlas win k K
  refine ⟨fun k => (purchase k).choose,fun k => (purchase k).choose_spec.1,?_⟩
  intro site sameAtlas sameWindow κ _ owner center u small seen source e bump cover overlap P part
    square normalized
  subst part
  intro mask
  have full (j : κ) : closedBall (center j) (64*(u:ℝ)) ⊆ (e j).target := by
    intro z hz
    exact (interior_subset (source j hz)).1
  have inside (j : κ) : ball (center j) (32*(u:ℝ)) ⊆ (e j).target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith only [u.property] : 32*(u:ℝ) ≤ 64*(u:ℝ)))).trans (full j)
  have buffer (j : κ) : closedBall (center j) (4*(u:ℝ)) ⊆ (e j).target :=
    (closedBall_subset_ball (by linarith only [u.property] : 4*(u:ℝ) < 32*(u:ℝ))).trans (inside j)
  obtain ⟨body,_,plateau,lower,support⟩ := registered_partition_regions e center u K buffer
    cover overlap P normalized
  have read (k : ℕ) := (purchase k).choose_spec.2 site sameAtlas sameWindow owner center u
    small seen source cover overlap P body normalized
  refine ⟨(read 0).1,(read 0).2.1,inside,
    fun j x hx hd => ⟨plateau j x hx hd,lower j x hx hd⟩,?_⟩
  intro j cut
  obtain ⟨reg,agree,smooth,rangeCut,sub,_,_⟩ := (read 0).2.2 j
  have price (k : ℕ) : WeightedJetBound k u univ cut (purchase k).choose :=
    ((read k).2.2 j).2.2.2.2.2.2
  refine ⟨reg,agree,smooth,rangeCut,sub,(support j).2,?_,fun N J => ⟨price _,price _⟩⟩
  intro z hz
  rw [←(support j).2]
  exact subset_tsupport cut hz

#print axioms registered_partition_purchase
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
