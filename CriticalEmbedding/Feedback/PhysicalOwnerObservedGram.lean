import CriticalEmbedding.Feedback.PhysicalOwnerObserver
import CriticalEmbedding.Feedback.PhysicalOwnerVisible
import CriticalEmbedding.Feedback.PhysicalOwnerSeparation

/-! The observer reads all installed positions, including distinct
rooms. Its transition charge and overlap count are the ones of the
original atlas. Both directions and the two sets of signs may differ. -/

noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M idx Room : Type*} [Fintype idx] [DecidableEq idx] [Fintype Room]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_observed_gram (site : MixedPhysicalSite (ℕ⊕ℕ) idx n M)
    (owner : Room → idx) (center : Room → X) (u : Pos) (overlap : ℕ)
    (inside : ∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    (layer : PhysicalBand n M) (room : Fin layer.count → Room)
    (point : Fin layer.count → X) (body : Fin layer.count → Set M)
    {radius : ℝ} (flight : radius ≤ (u:ℝ))
    (records : ∀ p, body p ⊆ site.window (owner (room p)) ∧
      tsupport (layer.primary.realPosition p) ⊆ body p ∧
      tsupport (layer.primary.imagPosition p) ⊆ body p ∧
      point p ∈ closedBall (center (room p)) (4*(u:ℝ)) ∧
      ∀ x ∈ body p, ‖site.chart (owner (room p)) x-point p‖ ≤ radius)
    (o : idx) (z : X) (seen : z ∈ site.obs o)
    (stage : ℕ) (limit : ℝ) (K : Submodule ℝ Y) :
    let ob := site.chart o
    let x := ob.symm z
    let h := site.amplitude
    let T := site.transition 0
    let L := normalRegionCount n (Fintype.card idx) overlap
    let vel := fun (i : idx) (y e : X) (f : M → Y) => fderiv ℝ (f ∘ ((site.chart i).symm : X → M)) y e
    let real := layer.primary.realPosition
    let imag := layer.primary.imagPosition
    (∀ i : Room, x ∈ site.window (owner i) →
      site.chart (owner i) x ∈ ball (center i) (8*(u:ℝ)) →
      ∀ e : X, ‖e‖ ≤ 1 → ∀ a b : {p : Fin layer.count // room p = i} → ℝ,
      (∀ j, |a j| ≤ limit) → (∀ j, |b j| ≤ limit) →
      let read := vel (owner i) (site.chart (owner i) x) e
      let out := ∑ j, (a j • read (real j.val) + b j • read (imag j.val))
      ‖out-K.starProjection out‖ ≤ 2*h^(blockExponent stage/8192)) →
    ∀ (e e' : X), ‖e‖ ≤ 1 → ‖e'‖ ≤ 1 →
    ∀ a b a' b' : Fin layer.count → ℝ,
      (∀ j, |a j| ≤ limit) → (∀ j, |b j| ≤ limit) →
      (∀ j, |a' j| ≤ limit) → (∀ j, |b' j| ≤ limit) →
    let term := fun (e : X) (s t : Fin layer.count → ℝ) j =>
      s j • vel o z e (real j) + t j • vel o z e (imag j)
    let v := term e a b
    let w := term e' a' b'
    let loss := fun i j => inner ℝ (v i) (w j)-inner ℝ (K.starProjection (v i)) (K.starProjection (w j))
    let bill := T^2*(4*(L:ℝ)^2*h^(blockExponent stage/4096))
    |∑ i, ∑ j, loss i j| ≤ bill ∧
    (∑ i, |loss i i|) ≤ bill ∧ |∑ i, ∑ j ∈ Finset.univ.erase i, loss i j| ≤ 2*bill := by
  intro ob x h T L vel real imag localRows e e' he he' a b a' b' ha hb ha' hb' term v w loss bill
  obtain ⟨live,few,seenRows,off⟩ := owner_visible_labels site owner center u overlap inside many
    layer room point body flight records o z seen
  have hp : 0 < h := site.positive
  have one : 1 ≤ T :=
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside 0).1
  have tn : 0 ≤ T := zero_le_one.trans one
  let B := T*(2*h^(blockExponent stage/8192))
  have bn : 0 ≤ B := by unfold B; positivity
  have bound (q : X) (hq : ‖q‖ ≤ 1) (s t : Fin layer.count → ℝ)
      (hs : ∀ j, |s j| ≤ limit) (ht : ∀ j, |t j| ≤ limit) :
      ∀ δ : Fin layer.count → ℝ, (∀ j, |δ j| ≤ 1) →
      let out := ∑ j, δ j • term q s t j
      ‖out-K.starProjection out‖ ≤ (L:ℝ)*B := by
    refine owner_signed_rooms K room (term q s t) live L few ?_ bn ?_
    · intro j absent
      obtain ⟨r₀,i₀⟩ := off j absent
      change s j • fderiv ℝ (layer.primary.realPosition j ∘ (ob.symm : X → M)) z q +
        t j • fderiv ℝ (layer.primary.imagPosition j ∘ (ob.symm : X → M)) z q = 0
      rw [r₀,i₀]
      simp
    · intro i hi
      obtain ⟨inWindow,here⟩ := seenRows i hi
      exact owner_observed_rows site o (owner i) z q seen inWindow hq layer
        (fun j : {p : Fin layer.count // room p = i} => j.val) K limit
        (2*h^(blockExponent stage/8192)) (fun j => s j.val) (fun j => t j.val)
        (fun j => hs j.val) (fun j => ht j.val) (localRows i inWindow here)
  have pair := owner_cross_separation K v w ((L:ℝ)*B) (bound e he a b ha hb)
    (bound e' he' a' b' ha' hb')
  have cost : ((L:ℝ)*B)^2 = bill := by
    unfold B bill
    rw [← owner_rooms_power (stage:=stage) L hp]
    ring
  rw [cost] at pair
  have full : |∑ i, ∑ j, loss i j| ≤ bill := pair.1
  have diag : (∑ i, |loss i i|) ≤ bill := pair.2.1
  refine ⟨full,diag,?_⟩
  have split : (∑ i, ∑ j ∈ Finset.univ.erase i, loss i j) =
      (∑ i, ∑ j, loss i j) - ∑ i, loss i i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ (loss i) (Finset.mem_univ i))
  rw [split,two_mul]
  exact (abs_sub ..).trans (add_le_add full ((Finset.abs_sum_le_sum_abs ..).trans diag))

#print axioms owner_observed_gram
end CriticalEmbedding.Feedback.PhysicalBand
