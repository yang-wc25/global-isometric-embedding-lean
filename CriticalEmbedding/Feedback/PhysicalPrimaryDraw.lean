import CriticalEmbedding.Feedback.HistoryPrimaryCover
import CriticalEmbedding.Feedback.PhysicalFiniteAddresses
import CriticalEmbedding.Feedback.PhysicalRegionMultiplicity

/-! Read the paid layer fields in the order used by the installed weight.
Every address belongs to the original finite sample, and the chart
count is purchased from the actual physical bumps. The slot records,
their unscaled fields and the two square root factors remain visible. -/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Installation CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe uRoom
variable {n stage levels : ℕ} {M L Test : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype L] [T2Space M] [CompactSpace M]
  [Fintype Test]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

/-- A single entry works for every subsequent finite partition and
every collection of occupied supports at the actual band widths. -/
theorem primary_draw_cover
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (positive : 0 < levels) (maxSheet maxSlot overlap : ℕ) :
    ∃ entry : Pos,
    ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) L n M), site.amplitude ≤ (entry:ℝ) →
    let h := site.amplitude
    let d := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let step := fun t => (⟨(d t:ℝ)*h^par.β,mul_pos (d t).property
      (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room] (index : Fin cnt ≃ Room) (owner : Room → L) (center : Room → X) (u : Pos),
    (u:ℝ) = 33*h^(blockExponent stage/2-blockExponent stage/640)/128 →
    (∀ i, closedBall (center i) (4*(u:ℝ)) ⊆ (site.chart (owner i)).target) →
    (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
    ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
    (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
    ∀ (family : Fin levels → PhysicalBand n M) (s atom : Fin levels → ℝ), (∀ t, 0 ≤ s t) →
    let label := fun t => HistoryLayerLabels K compact sheets slots (step t)
    let bank := fun t => HistoryLayerLabels (fun i => K (index i)) (fun i => compact (index i))
      (fun i => sheets (index i)) (fun i => slots (index i)) (step t)
    ∀ keep : ∀ t, label t → ℝ → (M → Y) → (M → Y) → Prop,
    (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
        (body : Fin (family t).count → Set M), ∀ p,
      let y := locate p
      let z := physicalLatticeSite (step t:ℝ) y.2.2.1.val
      (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
        tsupport ((family t).primary.realPosition p) ⊆ body p ∧
        tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
        z ∈ closedBall (center y.1) (4*(u:ℝ)) ∧
        ∀ x ∈ body p, ‖site.chart (owner y.1) x-z‖ ≤ (d t:ℝ)*(2/h^par.β)) ∧
      (family t).wavelength p = (d t:ℝ)^2 ∧
      ∃ (m : ℝ) (f g : M → Y),
        m ∈ Ioc (0:ℝ) (((step t:ℝ)/d t)^n * atom t) ∧
        (family t).primary.realPosition p = Real.sqrt m • f ∧
        (family t).primary.imagPosition p = Real.sqrt m • g ∧
        tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧ keep t y m f g) →
    ∃ slot : ∀ t, Fin (family t).count ↪ bank t,
    let ix := historyRetainedIndex family slot
    let room := fun i => index (ix i).2.1
    let src := fun i => owner (room i)
    let point := fun i => physicalLatticeSite (step (ix i).1:ℝ) (ix i).2.2.2.1.val
    let roomCap := normalRegionCount n (Fintype.card L) overlap
    let count := samplingGridCountRate n ((levels*roomCap)*maxSheet*maxSlot) 2 dv power
    let U := total family s
    (∀ t p, (family t).wavelength p = (d t:ℝ)^2) ∧
    ∃ cover : MixedPrimaryCover site U, cover.source = src ∧
      (∀ i, cover.primary i = Sum.inl i.val) ∧
      cover.countRate = count.coefficient ∧ (cover.loss:ℝ) = (count.loss:ℝ)*(par.β+par.η) ∧
      ∀ i,
        let y := ix i
        let body := (site.chart (cover.source i)).symm '' cover.body i
        let siteLabel := (⟨room i,y.2.2⟩ : label y.1)
        point i ∈ closedBall (center (room i)) (4*(u:ℝ)) ∧
        (∀ x ∈ body, x ∈ site.window (src i) ∧
          ‖site.chart (src i) x-point i‖ ≤ (d y.1:ℝ)*(2/h^par.β)) ∧
        U.weight.wavelength i = (d y.1:ℝ)^2 ∧ U.label i = sampledPrimaryLabel i ∧
        ∃ (m : ℝ) (f g : M → Y),
          m ∈ Ioc (0:ℝ) (((step y.1:ℝ)/d y.1)^n * atom y.1) ∧
          U.weight.realField i = Real.sqrt (s y.1) • Real.sqrt m • f ∧
          U.weight.imagField i = Real.sqrt (s y.1) • Real.sqrt m • g ∧
          tsupport f ⊆ body ∧ tsupport g ⊆ body ∧ keep y.1 siteLabel m f g := by
  obtain ⟨entry,ready⟩ := history_cluster_collar par (δ:=1) one_pos 1 le_rfl
  refine ⟨entry,?_⟩
  intro site small h d step cnt Room finite index owner center u width inside many K compact sheets slots
    hs ha family s atom sn label bank keep retained
  obtain ⟨_,halo,_,reach⟩ := ready h site.positive small
  have flight (t : Fin levels) : (d t:ℝ)*(2/h^par.β) ≤ (u:ℝ) := by
    rw [width]
    have high := (band_range par positive site.positive site.small t.succ.val
      (Nat.le_of_lt_succ t.succ.isLt)).2.2.1
    exact (reach (d t) high).trans ((mul_le_mul_of_nonneg_right
      (by norm_num : (2:ℝ) ≤ (1+1)*2) (Real.rpow_nonneg site.positive.le _)).trans halo)
  let bump := fun i => materialPhysicalBump (site.chart (owner i)) (center i) u
  have bound := history_chart_overlap site owner center u bump overlap inside
    (fun _ _ src close => materialPhysicalBump_one _ _ _ src close) many
  have few (b : L) (x : X) :
      (Finset.univ.filter (fun i => owner (index i) = b ∧ dist x (center (index i)) ≤ (u:ℝ))).card ≤ overlap := by
    refine le_trans ?_ (bound b x)
    refine Finset.card_le_card_of_injOn index ?_ index.injective.injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  choose locate body paid using retained
  choose slot restored using fun t =>
    finite_room_addresses index K compact sheets slots (step t) (locate t)
  refine ⟨slot,?_⟩
  intro ix room src point roomCap count U
  have scheduled t p := (paid t p).2.1
  obtain ⟨cover,source,primary,price,loss,placed⟩ := history_primary_cover par dv power
    (fun i => owner (index i)) (fun i => center (index i)) u overlap few
    (fun i => K (index i)) (fun i => compact (index i))
    (fun i => sheets (index i)) (fun i => slots (index i)) maxSheet maxSlot
    (fun i => hs (index i)) (fun i => ha (index i)) site step d (fun _ => rfl)
    flight family s sn slot body (fun t p => by
      have old := (paid t p).1
      rw [restored t p] at old
      exact old)
  refine ⟨scheduled,cover,source,primary,price,loss,?_⟩
  intro i y target siteLabel
  obtain ⟨same,hit,nearby⟩ := placed i
  let pos := read family i
  have rows := paid pos.1 pos.2
  obtain ⟨mark,re,im,_⟩ := history_total_fields family s sn i (body pos.1 pos.2)
    rows.1.2.2.1 rows.1.2.2.2.1
  obtain ⟨m,f,g,budget,a,b,tf,tg,trace⟩ := rows.2.2
  rw [restored pos.1 pos.2] at trace
  refine ⟨hit,nearby,rows.2.1,mark,m,f,g,budget,re.trans ?_,im.trans ?_,?_,?_,trace⟩
  · exact congrArg (fun w : M → Y => Real.sqrt (s pos.1) • w) a
  · exact congrArg (fun w : M → Y => Real.sqrt (s pos.1) • w) b
  · exact tf.trans (le_of_eq same.symm)
  · exact tg.trans (le_of_eq same.symm)

#print axioms primary_draw_cover
end CriticalEmbedding.Feedback.PhysicalBand
