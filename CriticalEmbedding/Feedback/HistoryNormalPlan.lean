import CriticalEmbedding.Feedback.HistoryNormalJets
import CriticalEmbedding.Feedback.NormalPlan

/-! # The normal correction of a sampled history

The room has a compact buffer larger than the support of the partition
weight. The physical site supplies the target and the normal row, and the
history uses the same table as the Gaussian samples. -/

noncomputable section
open Set Function Filter Metric MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation Endpoint
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n stage : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- A common cap is selected before the state and before any band.
It covers both the observation width and the full spatial offset,
including a nonunit cutoff radius. -/
theorem history_normal_entry (par : PhysicalFeedbackParameters n stage) (R : ℝ) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) →
      let e := blockExponent stage
      let u := 33 * h^(e/2-e/640)/128
      let v := Real.sqrt (h^e)
      v ≤ u ∧ ∀ d : Pos, (d:ℝ) ≤ v → (d:ℝ)*(R/h^par.β) ≤ u := by
  obtain ⟨limit,run⟩ := draw_room_entry par (max 1 R)
  refine ⟨limit,?_⟩
  intro h hp small e u v
  obtain ⟨unit,up,_,_,gs,widths⟩ := run h hp small
  have pay (d : Pos) (hd : (d:ℝ) ≤ v) (a : ℝ)
      (le : a ≤ (d:ℝ)*(max 1 R/h^par.β)) : a ≤ u :=
    (div_le_one up).mp (((widths d hd).2.2 a le).1.trans gs)
  have pos : 0 < v := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have den : h^par.β ≤ 1 := Real.rpow_le_one hp.le unit par.beta_pos.le
  refine ⟨pay ⟨v,pos⟩ le_rfl v ?_,fun d hd => pay d hd _ ?_⟩
  · exact le_mul_of_one_le_right pos.le ((one_le_div (Real.rpow_pos_of_pos hp _)).mpr
      (den.trans (le_max_left ..)))
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hp.le _)) d.property.le

#print axioms history_normal_entry

/-- Use the closed outer ball as support of the allocated equation.
The partition itself may be nonzero up to the boundary of its inner
ball. Its sampled positions still fit the outer ball. -/
def historyRoomBump (center : X) (u : Pos) : ContDiffBump center :=
  ⟨4*(u:ℝ),8*(u:ℝ),by linarith only [u.property],by linarith only [u.property]⟩

theorem history_room_bump (center : X) (u : Pos) :
    let χ := historyRoomBump center u
    ContDiff ℝ ∞ (χ : X → ℝ) ∧ HasCompactSupport (χ : X → ℝ) ∧
    tsupport (χ : X → ℝ) = closedBall center (8*(u:ℝ)) ∧
    tsupport (χ : X → ℝ) ⊆ ball center (32*(u:ℝ)) := by
  intro χ
  have eq : tsupport (χ : X → ℝ) = closedBall center (8*(u:ℝ)) := χ.tsupport_eq
  refine ⟨χ.contDiff,χ.hasCompactSupport,eq,?_⟩
  rw [eq]
  exact closedBall_subset_ball (by linarith only [u.property])

#print axioms history_room_bump

variable {M idx : Type*} [Fintype idx] [DecidableEq idx] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M}
  {i : idx} {k : ℕ} {«D» : NormalMeanChart S k site.G (site.chart i) site.slope}

local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)

/-- Local price of the previous global tensor on this very room. -/
theorem history_room_target {T : Tensor} {grade N : ℕ} {w : Pos} {fee : ℝ}
    (seen : «D».domain ⊆ site.obs i) (high : N ≤ grade) (price : Priced site T grade w fee) :
    ForcingJet N w «D».domain «D».domain (chartTensorField (site.chart i) T.val) fee := by
  have smooth := (price i).smooth.mono «D».inside
  exact ⟨smooth,smooth.of_le (by simp),(price i).budget.2.1,
    fun j hj z hz => (price i).budget.2.2 j (hj.trans high) z (seen hz)⟩

theorem history_room_mask (mask : M → ℝ) (cut : X → ℝ) {u v : Pos} {N : ℕ} {fee : ℝ}
    (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound N u univ cut fee)
    (width : (v:ℝ) ≤ u) :
    ForcingJet N v «D».domain «D».domain
      (mask ∘ ((site.chart i).symm : X → M)) fee := by
  have row : ForcingJet N v «D».domain «D».domain cut fee := by
    refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),jet.1,?_⟩
    intro j hj z _
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le width j)
      (norm_nonneg _)).trans (jet.2 j hj z (mem_univ _))
  exact ForcingJet.congr «D».openDomain Subset.rfl row (agree.symm.mono «D».inside)

#print axioms history_room_target
#print axioms history_room_mask

theorem history_room_support (center : X) (u : Pos) (mask : M → ℝ)
    (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' ball center (4*(u:ℝ)))
    (outer : closedBall center (8*(u:ℝ)) ⊆ «D».support) :
    tsupport mask ⊆ (site.chart i).symm '' «D».support := by
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := subordinate hx
  have held : site.chart i x ∈ ball center (4*(u:ℝ)) := hx₂
  exact ⟨site.chart i x,outer (closedBall_subset_closedBall
    (by linarith only [u.property] : 4*(u:ℝ) ≤ 8*(u:ℝ)) (ball_subset_closedBall held)),
    (site.chart i).left_inv hx₁⟩

#print axioms history_room_support

variable {I P : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] {Kθ : Set P}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

@[reducible] private local instance planChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance planChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

def historyNormalPlan
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (T : Tensor) (C : ℝ) (degree J grade order : ℕ) (u w d v : Pos)
    (read : J+1 ≤ grade) (high : J+1 ≤ order) (width : (v:ℝ) ≤ u)
    (seen : «D».domain ⊆ site.obs i)
    (source : «D».domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (fixed : ∀ z ∈ «D».domain, «D».metric z = metric)
    (rowFee inverseFee cutFee B c targetFee : ℝ)
    (ni : 0 ≤ inverseFee) (hb : 0 ≤ B) (hc : 0 < c)
    (geo : PurchasedNormalRowBounds «D» metric order «D».domain (128*(u:ℝ)) rowFee inverseFee)
    (mask : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (center : X) (subordinate : tsupport mask ⊆ (site.chart i).source ∩
      (site.chart i) ⁻¹' ball center (4*(u:ℝ)))
    (outer : closedBall center (8*(u:ℝ)) ⊆ «D».support)
    (cut : X → ℝ) (agree : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (smooth : ContDiff ℝ ∞ cut) (jet : WeightedJetBound (J+1) u univ cut cutFee)
    (price : Priced site T grade w targetFee)
    (data : ∀ (q : Fin (degree+1)) (a : I), G.Coefficients a
      (constructedMeanGrade A (fun z => «D».readGlobalMeanTensor T z.1) C
        (G.table pol).operator (degree-q.val)).2)
    (raw : ∀ j ≤ degree, G.NativeHistoryBound pol T C j (J+1) w B c) :
    NormalPlan S site T J v d := by
  have readGeo := geo.2 v (by linarith only [width,u.property]) «D».domain Subset.rfl
  exact {
    owner := i
    rank := k
    chart := «D»
    body := by
      rintro _ ⟨z,hz,rfl⟩
      have placed : z ∈ (site.chart i).target ∩ ((site.chart i).symm ⁻¹' site.window i) :=
        interior_subset (source («D».buffered hz))
      exact placed.2
    angle := ↥Kθ
    measurable := inferInstance
    cover := A
    table := G.table pol
    base := C
    degree := degree
    inverseOrder := order+513
    rowFee := rowFee
    frameFee := 2
    inverseFee := inverseFee
    cutFee := cutFee
    fee := fun j => (max 1 ((v:ℝ)/w))^(J+1) * (((d:ℝ)/w)^j *
      (normalMomentPrice n (Fintype.card I) j B c +
        if j = 0 then ‖integerFeedbackStressRead «D».stress‖ * targetFee else 0))
    nn := ni
    rows := ⟨readGeo.1.1,fun b h => readGeo.1.2 b (h.trans high)⟩
    frame := ⟨readGeo.2.2.1,fun b h => readGeo.2.2.2 b (h.trans high)⟩
    inverse := fun z hz => by rw [fixed z hz]; exact geo.1 z hz
    mask := mask
    smooth := reg
    supported := history_room_support center u mask subordinate outer
    cut := history_room_mask («D»:=«D») mask cut agree smooth jet width
    paid := G.history_normal_jets pol T C degree (J+1) w d v data hb hc raw
      (history_room_target («D»:=«D») seen read price) }

#print axioms historyNormalPlan

/-- A nonzero mass fixes the given centre in the support of the
partition. The full cut position, including boundary points, then
lies in the buffered normal region. -/
theorem NormalPlan.contains_sample {T : Tensor} {J : ℕ} {v d : Pos}
    (plan : NormalPlan S site T J v d) (center : X) (u : Pos)
    (outer : closedBall center (8*(u:ℝ)) ⊆ plan.chart.support)
    (cut : X → ℝ) (inner : tsupport cut ⊆ closedBall center (4*(u:ℝ)))
    (z : X) (active : cut z ≠ 0) (D₀ : Set M) (window : D₀ ⊆ site.window plan.owner)
    (distance : ∀ x ∈ D₀, ‖site.chart plan.owner x - z‖ ≤ (u:ℝ)) :
    D₀ ⊆ plan.region := by
  intro x hx
  refine ⟨site.chart plan.owner x,outer ?_,(site.chart plan.owner).left_inv
    (site.inside plan.owner (window hx))⟩
  have bound := mem_closedBall.mp (inner (subset_tsupport cut active))
  apply mem_closedBall.mpr
  apply (dist_triangle _ z _).trans
  rw [dist_eq_norm (site.chart plan.owner x) z]
  linarith only [distance x hx,bound,u.property]

#print axioms NormalPlan.contains_sample

end CriticalEmbedding.Feedback.PhysicalBand
