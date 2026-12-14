import CriticalEmbedding.Feedback.OwnerComparison

/-! Guard and weighted support count for the finite refinement. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096


variable [T2Space M] [CompactSpace M]
local notation "Raw" => TensorSection (I:=IM) (M:=M)


open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers
variable [BoundarylessManifold 𝓘(ℝ,E n) M] {stage ℓ : ℕ}


/-- Uniform entry for the whole refinement, preceding the choice of
a current tensor, observation point, and labels. The coefficient at
every layer can depend on its purchased order, but not on the mesh. -/
theorem refinement_gate (stage : ℕ) {depth : ℕ}
    (quote : Fin depth → ℝ) (limit : Fin depth → Pos) :
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      let e := blockExponent stage
      h ≤ 1 ∧ h^(e/4096) ≤ 1/2 ∧
      ∀ i, h ≤ (limit i:ℝ) ∧
        quote i * h^(3*e/8192) ≤ h^(e/4096) := by
  let e := blockExponent stage
  have ep : 0 < e := blockExponent_pos _
  have tend (t : ℝ) (positive : 0 < t) :
      Tendsto (fun h : ℝ => h^t) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,Real.zero_rpow positive.ne'] using
      (Real.continuous_rpow_const positive.le).continuousAt.continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)
  have margin : (0:ℝ) < 3*e/8192-e/4096 := by linarith
  have fit (i : Fin depth) : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
      h ≤ (limit i:ℝ) ∧ quote i * h^(3*e/8192) ≤ h^(e/4096) := by
    have left : Tendsto (fun h : ℝ => quote i*h^(3*e/8192-e/4096)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tend _ margin).const_mul (quote i)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (limit i).property),
      left.eventually (ge_mem_nhds zero_lt_one)] with h hp bound small
    refine ⟨bound,?_⟩
    calc
      _ = quote i * h^(3*e/8192-e/4096)*h^(e/4096) := by
        rw [mul_assoc,← Real.rpow_add hp,sub_add_cancel]
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) small
  have pay := ((tend (e/4096) (by positivity)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and (eventually_all.mpr fit)
  obtain ⟨s,ps,buy⟩ := Metric.mem_nhdsWithin_iff.mp pay
  refine ⟨⟨min 1 (s/2),lt_min one_pos (half_pos ps)⟩,?_⟩
  intro h hp small _
  have hit : h ∈ Metric.ball (0:ℝ) s ∩ Ioi 0 := by
    refine ⟨?_,hp⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (small.trans (min_le_right ..)).trans_lt (half_lt_self ps)
  exact ⟨small.trans (min_le_left ..),buy hit⟩

#print axioms refinement_gate

/-- All geometric constants in this price are independent of the
number of chosen lattice points. The wider double carrier is charged at
most a factor two per derivative on the original tensor. -/
def gridCoefficient (n J : ℕ) (K : ℝ)
    (rooms sheets angles : ℕ) (radius atom C transition : ℝ) : ℝ :=
  let B := ((rooms*sheets*angles:ℕ):ℝ) * (2*radius+3)^n * atom
  2^J*C + B*(forcingTransitionPrice transition J * visitOrderMass J K)

def layerCoefficient (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    (fee solution : Fin (ℓ+1) → ℝ) (initial P freq : ℝ)
    (rooms sheets angles : ℕ) (radius atom C transition : ℝ) : ℝ :=
  let B := ((rooms*sheets*angles:ℕ):ℝ) * (2*radius+3)^n * atom
  let K := unweightedVisitPrice par J fee solution initial P freq
  2^J*C + B*(forcingTransitionPrice transition J * visitOrderMass J K)

theorem grid_defect_of_columns {Room : Type*} [Fintype Room]
    (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000)
    (J : ℕ) (K : ℝ)
    (site : Site) (T : Tensor) (A : PhysicalBand n M)
    (W U : QuarticWeight n M) (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (room : Fin A.count → Room) (sheet angle : Fin A.count → ℕ)
    (index : Fin A.count → Fin n → ℤ)
    (unique : Injective (fun i => (room i,sheet i,angle i,index i)))
    (rooms sheets angles : ℕ)
    (hs : ∀ i, sheet i < sheets) (ha : ∀ i, angle i < angles)
    (owner : Room → idx) (S : Fin A.count → Set M)
    (closed : ∀ i, IsClosed (S i)) (inside : ∀ i, S i ⊆ site.window (owner (room i)))
    (old : ∀ i, tsupport (W.realField (j i)) ⊆ S i ∧ tsupport (W.imagField (j i)) ⊆ S i)
    (live : ∀ i, tsupport (U.realField (l i)) ⊆ S i ∧ tsupport (U.imagField (l i)) ⊆ S i)
    (step d doubled : Pos) (fine : (step:ℝ) ≤ d) (wide : (d:ℝ) ≤ doubled)
    (tight : (doubled:ℝ) ≤ 2*d) (short : (doubled:ℝ) ≤ 1)
    (radius atom C : ℝ) (nr : 0 ≤ radius) (na : 0 ≤ atom)
    (overlap : ∀ x : M, ∃ kept : Finset Room, kept.card ≤ rooms ∧
      ∀ i, x ∈ S i → room i ∈ kept)
    (close : ∀ i, ∀ x ∈ S i, ∀ k,
      |(site.chart (owner (room i)) x - physicalLatticeSite (step:ℝ) (index i)) k| ≤
        (d:ℝ)*(radius/site.amplitude^par.β))
    (massBound : ∀ i, mass i ≤ ((step:ℝ)/d)^n * atom) :
    let h := site.amplitude
    let r := h^(3*blockExponent stage/8192)
    let before := A.measured W j sw mass
    let after := A.measured U l su mass
    let amount := gridCoefficient n J K rooms sheets angles
      radius atom C (site.transition J)
    (∀ i, let e := site.chart (owner (room i))
          ForcingJet J doubled e.target (e '' S i)
            (chartTensorField e (gramChange (W:=W) (U:=U) (j i) (l i)))
            (visitOrderMass J K * h^incomingExponent par)) →
    Priced site (before.defect site T) J d (C*r) →
    Priced site (after.defect site T) J d (amount*r) := by
  intro h r before after amount rows entry
  let B := ((rooms*sheets*angles:ℕ):ℝ) * (2*radius+3)^n * atom
  have count (x : M) : (∑ i : Fin A.count with x ∈ S i, |mass i|) ≤ B*h^(-(n:ℝ)*par.β) := by
    obtain ⟨kept,size,active⟩ := overlap x
    exact layer_mass_occupancy (Finset.univ.filter (fun i => x ∈ S i)) kept
      room sheet angle index unique rooms sheets angles size
      (fun i hi => active i (Finset.mem_filter.mp hi).2) (fun i _ => hs i) (fun i _ => ha i)
      (fun c => site.chart (owner c) x) step d fine nr site.positive site.small par.beta_pos.le na
      (fun i hi => close i x (Finset.mem_filter.mp hi).2) mass
      (fun i _ => by rw [abs_of_nonneg (nn i)];exact massBound i)
  have scaled : Priced site (before.defect site T) J doubled (2^J*C*r) := by
    intro a
    have q := (entry a).change_width (v:=doubled) (le_refl J) Subset.rfl Subset.rfl
    apply q.increase
    rw [mul_assoc (2^J)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (max_le (by norm_num) ((div_le_iff₀ d.property).mpr tight)) _) (entry a).budget.2.1
  have shifted := owner_defect_of_columns par smallAngle J K
    site T A W U j l sw su mass nn (fun i => owner (room i)) S closed inside old live
    doubled short B (2^J*C) (by unfold B;positivity) count rows scaled
  intro b
  have back := (shifted b).change_width (v:=d) (le_refl J) Subset.rfl Subset.rfl
  rw [max_eq_left ((div_le_one doubled.property).mpr wide),one_pow,one_mul] at back
  exact back

#print axioms grid_defect_of_columns

theorem grid_defect {Room : Type*} [Fintype Room]
    (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000)
    (J : ℕ) (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial P freq : ℝ) (start : 0 ≤ initial) (np : 0 ≤ P) (fq : 0 ≤ freq)
    (site : Site) (T : Tensor) (A : PhysicalBand n M)
    (W U : QuarticWeight n M) (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (room : Fin A.count → Room) (sheet angle : Fin A.count → ℕ)
    (index : Fin A.count → Fin n → ℤ)
    (unique : Injective (fun i => (room i,sheet i,angle i,index i)))
    (rooms sheets angles : ℕ)
    (hs : ∀ i, sheet i < sheets) (ha : ∀ i, angle i < angles)
    (owner : Room → idx) (S : Fin A.count → Set M)
    (closed : ∀ i, IsClosed (S i)) (inside : ∀ i, S i ⊆ site.window (owner (room i)))
    (old : ∀ i, tsupport (W.realField (j i)) ⊆ S i ∧ tsupport (W.imagField (j i)) ⊆ S i)
    (live : ∀ i, tsupport (U.realField (l i)) ⊆ S i ∧ tsupport (U.imagField (l i)) ⊆ S i)
    (step d doubled : Pos) (fine : (step:ℝ) ≤ d) (wide : (d:ℝ) ≤ doubled)
    (tight : (doubled:ℝ) ≤ 2*d) (short : (doubled:ℝ) ≤ 1)
    (radius atom C : ℝ) (nr : 0 ≤ radius) (na : 0 ≤ atom)
    (overlap : ∀ x : M, ∃ kept : Finset Room, kept.card ≤ rooms ∧
      ∀ i, x ∈ S i → room i ∈ kept)
    (close : ∀ i, ∀ x ∈ S i, ∀ k,
      |(site.chart (owner (room i)) x - physicalLatticeSite (step:ℝ) (index i)) k| ≤
        (d:ℝ)*(radius/site.amplitude^par.β))
    (massBound : ∀ i, mass i ≤ ((step:ℝ)/d)^n * atom) :
    let h := site.amplitude
    let r := h^(3*blockExponent stage/8192)
    let before := A.measured W j sw mass
    let after := A.measured U l su mass
    let amount := layerCoefficient par J fee solution initial P freq rooms sheets angles
      radius atom C (site.transition J)
    (∀ i, VisitRows (W:=W) (U:=U) par J fee solution initial P freq h doubled
      (site.chart (owner (room i))) (j i) (l i) (S i)) →
    Priced site (before.defect site T) J d (C*r) →
    Priced site (after.defect site T) J d (amount*r) := by
  intro h r before after amount rows entry
  let K := unweightedVisitPrice par J fee solution initial P freq
  refine grid_defect_of_columns par smallAngle J K site T A W U j l sw su mass nn
    room sheet angle index unique rooms sheets angles hs ha owner S closed inside old live
    step d doubled fine wide tight short radius atom C nr na overlap close massBound ?_ entry
  intro i
  have maximal (b : idx) : site.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  exact priced_owner_column par smallAngle J fee solution nf ns initial P freq start np fq
    site.positive site.small doubled short (site.chart (owner (room i))) (maximal _) (j i) (l i)
    (sw i) (su i) (S i) (closed i) ((inside i).trans (site.inside _))
    (old i) (live i) (rows i)

#print axioms grid_defect

end PhysicalBand
end CriticalEmbedding.Feedback
