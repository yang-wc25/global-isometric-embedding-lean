import CriticalEmbedding.Feedback.HistoryPrimaryCount
import CriticalEmbedding.Feedback.HistoryTotalFields

/-! # The physical cover of the measured history

Use the images of the original closed room bodies under their own
charts. The active set is counted on those same bodies, after both
mass weightings and the finite reindexing. The calibrated count is
independent of the number of spatial samples.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Installation CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
variable {n stage levels : ℕ} {M L Room Test : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M]
  [Fintype Room] [Fintype Test]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_primary_cover
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (owner : Room → L) (center : Room → X) (w : Pos) (overlap : ℕ)
    (bound : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
      owner i = b ∧ dist x (center i) ≤ (w:ℝ))).card ≤ overlap)
    (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Room → ℕ) (maxSheet maxSlot : ℕ)
    (hs : ∀ i, sheets i ≤ maxSheet) (ha : ∀ i, slots i ≤ maxSlot)
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (step d : Fin levels → Pos)
    (scheduled : ∀ t, (step t:ℝ) = (d t:ℝ)*site.amplitude^par.β)
    (flight : ∀ t, (d t:ℝ)*(2/site.amplitude^par.β) ≤ (w:ℝ))
    (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ) (sn : ∀ i, 0 ≤ s i)
    (slot : ∀ t, Fin (family t).count ↪ HistoryLayerLabels K compact sheets slots (step t))
    (body : ∀ t, Fin (family t).count → Set M) :
    let ix := historyRetainedIndex family slot
    let room := fun i => (ix i).2.1
    let src := fun i => owner (room i)
    let point := fun i => physicalLatticeSite (step (ix i).1:ℝ) (ix i).2.2.2.1.val
    let source := fun i => body (read family i).1 (read family i).2
    let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
    let count := samplingGridCountRate n ((levels*roomCap)*maxSheet*maxSlot) 2 dv power
    let U := total family s
    (∀ t i, IsClosed (body t i) ∧
      body t i ⊆ site.window (owner (slot t i).1) ∧
      tsupport ((family t).primary.realPosition i) ⊆ body t i ∧
      tsupport ((family t).primary.imagPosition i) ⊆ body t i ∧
      let z := physicalLatticeSite (step t:ℝ) (slot t i).2.2.1.val
      z ∈ closedBall (center (slot t i).1) (4*(w:ℝ)) ∧
      ∀ x ∈ body t i, ‖site.chart (owner (slot t i).1) x-z‖ ≤
        (d t:ℝ)*(2/site.amplitude^par.β)) →
    ∃ cover : MixedPrimaryCover site U, cover.source = src ∧
      (∀ i, cover.primary i = Sum.inl i.val) ∧
      cover.countRate = count.coefficient ∧ (cover.loss:ℝ) = (count.loss:ℝ)*(par.β+par.η) ∧
      ∀ i, (site.chart (cover.source i)).symm '' cover.body i = source i ∧
        point i ∈ closedBall (center (room i)) (4*(w:ℝ)) ∧
        ∀ x ∈ (site.chart (cover.source i)).symm '' cover.body i,
          x ∈ site.window (src i) ∧
          ‖site.chart (src i) x-point i‖ ≤ (d (ix i).1:ℝ)*(2/site.amplitude^par.β) := by
  intro ix room src point source roomCap count U raw
  have closed (i) : IsClosed (source i) := (raw (read family i).1 (read family i).2).1
  have placed (i) : source i ⊆ site.window (src i) :=
    (raw (read family i).1 (read family i).2).2.1
  have fields (i) : tsupport (U.weight.realField i) ⊆ source i ∧
      tsupport (U.weight.imagField i) ⊆ source i := by
    have pay := raw (read family i).1 (read family i).2
    exact (history_total_fields family s sn i (source i) pay.2.2.1 pay.2.2.2.1).2.2.2
  have close (i) : point i ∈ closedBall (center (room i)) (4*(w:ℝ)) ∧
      ∀ x ∈ source i, ‖site.chart (src i) x-point i‖ ≤
        (d (ix i).1:ℝ)*(2/site.amplitude^par.β) :=
    (raw (read family i).1 (read family i).2).2.2.2.2
  let chartBody := fun i => (site.chart (src i)) '' source i
  have same (i) : (site.chart (src i)).symm '' chartBody i = source i := by
    have left (x) (hx : x ∈ source i) :=
      (site.chart (src i)).left_inv (site.inside _ (placed i hx))
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rwa [left x hx]
    · exact fun x hx => ⟨_,⟨x,hx,rfl⟩,left x hx⟩
  let loss : ℝ≥0 := count.loss*⟨par.β+par.η,add_nonneg par.beta_pos.le par.eta_pos.le⟩
  have counted (b : L) (z : X) :
      ((activeIntegerPacketModes site.chart src chartBody b z).card:ℝ) ≤
        (count.coefficient:ℝ)*site.amplitude^(-(loss:ℝ)) := by
    let x := (site.chart b).symm z
    let active := activeIntegerPacketModes site.chart src chartBody b z
    have paid := history_primary_count par dv power owner center w overlap bound K compact
      sheets slots maxSheet maxSlot hs ha step d site.positive site.small
      (show 0 ≤ site.amplitude from site.positive.le) scheduled flight ix
      (fun o => site.chart o x) active (by
        intro i hi
        have live : x ∈ (site.chart (src i)).symm '' chartBody i := (Finset.mem_filter.mp hi).2
        rw [same i] at live
        exact ⟨(close i).1,(close i).2 x live⟩)
    simpa only [count,roomCap,loss,ForcingSeedRate.value,NNReal.coe_mul,Nat.cast_zero,
      mul_zero,zero_div,Real.rpow_zero,mul_one,neg_mul,neg_zero] using! paid.bound
  let cover : MixedPrimaryCover site U := {
    source := src
    body := chartBody
    primary := fun i => Sum.inl i.val
    closed := fun i => by rw [same]; exact closed i
    realBody := fun i => by rw [same]; exact (fields i).1
    imagBody := fun i => by rw [same]; exact (fields i).2
    label := fun _ => Or.inl rfl
    countRate := count.coefficient
    loss := loss
    count := fun b z _ => counted b z }
  refine ⟨cover,rfl,fun _ => rfl,rfl,rfl,?_⟩
  intro i
  refine ⟨same i,(close i).1,?_⟩
  intro x hx
  rw [show (site.chart (cover.source i)).symm '' cover.body i = source i from same i] at hx
  exact ⟨placed i hx,(close i).2 x hx⟩

#print axioms history_primary_cover

end CriticalEmbedding.Feedback.PhysicalBand
