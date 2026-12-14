import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain

/-! # The tests seen from every common point of physical supports

A reference is read at the first surviving lattice centre. The same
atlas comparison and halo work for every layer, and the comparison
collar is selected before any physical state.
-/

noncomputable section
open Set Function Metric Manifold Bundle
open scoped BigOperators ContDiff Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage levels : ℕ} {M L Room : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_cluster_collar (par : PhysicalFeedbackParameters n stage)
    {δ : ℝ} (dp : 0 < δ) (A : ℝ) (big : 1 ≤ A) :
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
    let e := blockExponent stage
    let u := 33*h^(e/2-e/640)/128
    let reach := 2*h^(e/2-par.β)
    let halo := ((A+1)*2)*h^(e/2-par.β)
    reach ≤ δ ∧ halo ≤ u ∧ halo = A*reach+reach ∧
    ∀ d : Pos, (d:ℝ) ≤ Real.sqrt (h^e) → (d:ℝ)*(2/h^par.β) ≤ reach := by
  let e := blockExponent stage
  have gap : 0 < e/640-par.β := by
    unfold e
    linarith only [par.fine_width,blockExponent_pos stage]
  have gain : 0 < e/2-par.β := by linarith only [gap,show 0 < e from blockExponent_pos stage]
  let cost := 128*((A+1)*2)
  have nn : 0 ≤ cost := by unfold cost; linarith only [big]
  obtain ⟨cp,_,pay⟩ := fixedSourceThreshold_spec (show (0:ℝ) ≤ 2 by norm_num) gain dp
  obtain ⟨ap,_,room⟩ := fixedSourceThreshold_spec nn gap (show (0:ℝ) < 33 by norm_num)
  refine ⟨⟨_,lt_min cp ap⟩,?_⟩
  intro h hp small e₀ u reach halo
  have collar : h^(e/2-par.β)*2 ≤ δ := by
    simpa only [pow_one,mul_one,one_mul] using pay h 1 hp (small.trans (min_le_left _ _))
      one_pos le_rfl 1 le_rfl 2 (by norm_num) le_rfl
  have price : h^(e/640-par.β)*cost ≤ 33 := by
    simpa only [pow_one,mul_one,one_mul] using room h 1 hp (small.trans (min_le_right _ _))
      one_pos le_rfl 1 le_rfl cost nn le_rfl
  refine ⟨by rw [mul_comm] at collar; exact collar,?_,by unfold halo reach; ring,?_⟩
  · have splitPower : h^(e/2-par.β) = h^(e/640-par.β)*h^(e/2-e/640) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    change (A+1)*2*h^(e/2-par.β) ≤ 33*h^(e/2-e/640)/128
    rw [splitPower]
    unfold cost at price
    nlinarith only [mul_le_mul_of_nonneg_right price (Real.rpow_nonneg hp.le (e/2-e/640))]
  · intro d width
    refine (mul_le_mul_of_nonneg_right width
      (div_nonneg (by norm_num) (Real.rpow_nonneg hp.le _))).trans_eq ?_
    unfold reach
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show e₀*(1/2:ℝ) = e₀/2 by ring,
      Real.rpow_sub hp]
    ring

#print axioms history_cluster_collar

/-- Each angular test is requested only for points visible from the
same centre, even when its two letters have different owners. -/
theorem history_visible_pair (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    {δ A reach u : ℝ} (nonneg : 0 ≤ A) (collar : reach ≤ δ)
    (room : A*reach+reach ≤ u) (up : 0 < u)
    (compare : ∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale:ℝ)*dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A*dist (site.chart i y) (site.chart i p))
    {i j : L} {c b z : X} {p : M}
    (target : c ∈ (site.chart i).target) (one : p ∈ site.window i) (two : p ∈ site.window j)
    (first : dist (site.chart i p) c ≤ reach) (second : dist (site.chart j p) b ≤ reach)
    (active : b ∈ closedBall z (4*u)) :
    let ref := (site.chart i).symm c
    ref ∈ (site.chart j).source ∧ site.chart j ref ∈ closedBall z (8*u) ∧
      dist b (site.chart j ref) ≤ A*reach+reach := by
  intro ref
  have placed : site.chart i ref = c := (site.chart i).right_inv target
  have close : dist (site.chart i ref) (site.chart i p) ≤ reach := by
    rw [placed,dist_comm]; exact first
  have paid : (site.scale:ℝ)*dist (site.chart i ref) (site.chart i p) ≤ δ :=
    (mul_le_of_le_one_left dist_nonneg site.smallScale).trans (close.trans collar)
  obtain ⟨inside,jump⟩ := compare i j p ref two one ((site.chart i).map_target target) paid
  have total : dist (site.chart j ref) b ≤ A*reach+reach :=
    (dist_triangle _ (site.chart j p) _).trans
      (add_le_add (jump.trans (mul_le_mul_of_nonneg_left close nonneg)) second)
  refine ⟨inside,mem_closedBall.mpr ((dist_triangle _ b _).trans ?_),by rw [dist_comm]; exact total⟩
  have bound := mem_closedBall.mp active
  linarith only [bound,total,room,up]

#print axioms history_visible_pair

/-- A common bound on the number of occupied room bumps controls
the inner chart multiplicity. There is no factor counting the total
number of material rooms. -/
theorem history_chart_overlap [Fintype Room] (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (owner : Room → L) (center : Room → X) (u : Pos) (bump : Room → M → ℝ) (count : ℕ)
    (inside : ∀ i, closedBall (center i) (4*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (one : ∀ i x, x ∈ (site.chart (owner i)).source →
      dist (site.chart (owner i) x) (center i) ≤ 2*(u:ℝ) → bump i x = 1)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport (bump i))).card ≤ count) :
    ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i =>
      owner i = b ∧ dist x (center i) ≤ (u:ℝ))).card ≤ count := by
  intro b x
  apply le_trans _ (many ((site.chart b).symm x))
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,eq,nearby⟩ := Finset.mem_filter.mp hi
  subst b
  have here := inside i (mem_closedBall.mpr (by linarith only [nearby,u.property] :
    dist x (center i) ≤ 4*(u:ℝ)))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,subset_tsupport _ ?_⟩
  apply (one i _ ((site.chart (owner i)).map_target here) ?_).trans_ne one_ne_zero
  rw [(site.chart (owner i)).right_inv here]
  linarith only [nearby,u.property]

#print axioms history_chart_overlap

end CriticalEmbedding.Feedback.PhysicalBand
