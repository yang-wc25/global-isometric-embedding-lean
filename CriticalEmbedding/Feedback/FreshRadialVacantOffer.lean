import CriticalEmbedding.Feedback.FreshRadialPhysical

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
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open Metric

/-- Off-plate slots retain the genuine centre, angle label and clock.
They are not additional positions and never require a point outside
the chart to be in the chart. -/
theorem freshRadial_vacant (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (i : L) (z : X) (d : Pos) (ξ : StrongDual ℝ X) :
    ∃ B : FixedGaussianMaterial site,
      B.source=i ∧ B.center=z ∧ B.width=d ∧ B.frequency=ξ ∧ B.body=∅ := by
  let χ := fun _ : X => (0:ℝ)
  have no : tsupport χ = ∅ := by simp [χ,tsupport,Function.support]
  have compact : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [no]
    exact isCompact_empty
  have empty : primaryCutoffBody χ z d = ∅ := by
    unfold primaryCutoffBody
    rw [no,Set.image_empty]
  have tar : primaryCutoffBody χ z d ⊆ (site.chart i).target := by
    rw [empty]
    exact empty_subset _
  have safe : (site.chart i).symm '' primaryCutoffBody χ z d ⊆ site.window i := by
    rw [empty,Set.image_empty]
    exact empty_subset _
  exact ⟨⟨i,z,d,ξ,χ,contDiff_const,compact,fun _ => 0,fun _ => 0,
    contDiff_const,contDiff_const,tar,safe⟩,rfl,rfl,rfl,rfl,empty⟩

/-- Choose a single row for *all* labels. The relation records the actual
history placement, not just its covariance; on a live centre the selected
and unmasked records are literally the same. -/
theorem freshRadial_owner_select {Θ : Type*} (i : L) (o : X) (v : ℝ) (hv : 0 < v)
    (mask : X → ℝ) (support : tsupport mask ⊆ closedBall o (4*(33/128*v)))
    (d : Pos) (rad : ℝ) (nr : 0 ≤ rad) (ξ : X → Θ → StrongDual ℝ X)
    (live : X → Θ → FixedGaussianMaterial site → Prop)
    (offers : ∀ z ∈ closedBall o (2*v), ∀ θ, ∃ B : FixedGaussianMaterial site,
      B.source=i ∧ B.center=z ∧ B.width=d ∧ B.frequency=ξ z θ ∧
      B.body ⊆ closedBall z rad ∧ live z θ B) :
    ∃ Z : X → Θ → FixedGaussianMaterial site, ∀ z θ,
      let B := Z z θ
      let α := freshRadialCenter mask z rad
      B.source=i ∧ B.center=z ∧ B.width=d ∧ B.frequency=ξ z θ ∧
      B.body ⊆ closedBall z rad ∧
      (z ∈ closedBall o (2*v) → live z θ B) ∧
      (z ∉ closedBall o (2*v) → B.body=∅) ∧
      (freshRadialPhysical (Z z) α θ).body ⊆ B.body ∩ tsupport mask ∧
      (α = 0 → (freshRadialPhysical (Z z) α θ).body=∅) ∧
      (α ≠ 0 → live z θ B ∧ freshRadialPhysical (Z z) α θ = B) := by
  have pick (z : X) (θ : Θ) : ∃ B : FixedGaussianMaterial site,
      B.source=i ∧ B.center=z ∧ B.width=d ∧ B.frequency=ξ z θ ∧ B.body ⊆ closedBall z rad ∧
      (z ∈ closedBall o (2*v) → live z θ B) ∧ (z ∉ closedBall o (2*v) → B.body=∅) := by
    by_cases hz : z ∈ closedBall o (2*v)
    · obtain ⟨B,owner,center,width,frequency,bounded,read⟩ := offers z hz θ
      exact ⟨B,owner,center,width,frequency,bounded,fun _ => read,fun bad => False.elim (bad hz)⟩
    · obtain ⟨B,owner,center,width,frequency,no⟩ := freshRadial_vacant site i z d (ξ z θ)
      exact ⟨B,owner,center,width,frequency,no.le.trans (empty_subset _),
        fun bad => False.elim (hz bad),fun _ => no⟩
  choose Z prop using pick
  refine ⟨Z,?_⟩
  intro z θ B α
  obtain ⟨owner,center,width,frequency,bounded,plate,dead⟩ := prop z θ
  obtain ⟨_,_,_,_,there,off,chosen⟩ :=
    freshRadialPhysical_safe (Z z) mask z rad (fun τ => (prop z τ).2.2.2.2.1) θ
  refine ⟨owner,center,width,frequency,bounded,plate,dead,there,off,?_⟩
  intro active
  have inner : closedBall z rad ⊆ tsupport mask := by
    by_contra miss
    exact active (if_neg miss)
  have hz : z ∈ closedBall o (2*v) :=
    closedBall_subset_closedBall (by linarith only [hv] : 4*(33/128*v) ≤ 2*v)
      (support (inner (mem_closedBall_self nr)))
  exact ⟨plate hz,chosen active⟩

#print axioms freshRadial_vacant
#print axioms freshRadial_owner_select
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
