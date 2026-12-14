import CriticalEmbedding.Feedback.HistoryCenterSpan
import CriticalEmbedding.Feedback.HistoryCenterPlacement
import CriticalEmbedding.Feedback.HistoryCenterPair
import CriticalEmbedding.Feedback.HistoryFrequencyDrift
import CriticalEmbedding.Feedback.HistoryObserverReading

/-! # Move one registered word onto its entire observing ball

The full observer placement and the affine discrepancy are charged
before the failure state. The owner lattice point is fixed by the
word test. Nothing is selected again at the observing center.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Correction.IntegerCarriers
variable {n stage : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ⊕ℕ)

theorem history_observed_letters
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ window i)
    (collar : MaterialPhaseCollar atlas window)
    (par : PhysicalFeedbackParameters n stage)
    {A ε fee value : ℝ} (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value) :
    let span := historyCenterSpan n A
    ∃ B : ℝ, 1 ≤ B ∧ ∃ T : ℝ, 1 ≤ T ∧ ∃ limit : Pos,
    ∀ site : MixedPhysicalSite Reg L n M, site.atlas = atlas → site.window = window →
    site.amplitude ≤ (limit:ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale:ℝ)*dist (site.chart i y) (site.chart i p) ≤ ε →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A*dist (site.chart i y) (site.chart i p)) →
    let h := site.amplitude
    let e := blockExponent stage
    let reach := h^(e/2-par.β)
    let u := 33*h^(e/2-e/640)/128
    ∀ (origins : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (o : L) (m : Fin n → ℤ) (y : X),
      y ∈ physicalGridSourceBody site.atlas site.center site.scale origins mesh o m →
    let z := nativeGridCenter (origins o) mesh m
    let Z := closedBall z (materialGridRadius n mesh)
    let ob := site.chart o
    Z ⊆ site.obs o →
    ∀ (word : Reg →₀ ℤ) (owner : Reg → L) (point center : Reg → X)
      (d : Reg → Pos) (letter : Reg → Cov) (offset : Reg → ℝ) (draw : Reg → X → Cov),
    let chart := fun k => site.chart (owner k)
    let phase := fun k => (collar.affine site.center site.scale (owner k) (letter k) (offset k)).phase
      ∘ (ob.symm : X → M)
    (∀ k ∈ word.support,
      (d k:ℝ) ≤ (mesh:ℝ) ∧
      closedBall (center k) (8*u) ⊆ (chart k).target ∩ (chart k).symm ⁻¹' site.window (owner k) ∧
      point k ∈ closedBall (center k) (4*u) ∧ ob.symm y ∈ site.window (owner k) ∧
      dist (chart k (ob.symm y)) (point k) ≤ (d k:ℝ)*(2/h^par.β) ∧
      ∀ ref ∈ closedBall (center k) (8*u), ‖draw k ref‖ ≤ value ∧
        ‖letter k - draw k ref‖ ≤ (fee/u)*dist (point k) ref) →
    0 < u ∧ u ≤ 1 ∧ 2*materialGridRadius n mesh ≤ (collar.radius:ℝ) ∧
    ∀ a ∈ word.support,
    let own := chart a
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    let frozen := fun k =>
      let cross := ((chart k) : M → X) ∘ (own.symm : X → M)
      (draw k (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ x ∈ Z, ob.symm x ∈ own.source ∧ ob.symm x ∈ site.window (owner a) ∧
      back x ∈ closedBall (center a) (8*u) ∧ dist (back x) (point a) ≤ span*reach) ∧
    ∀ k ∈ word.support,
      ‖frozen k‖ ≤ value*B ∧ ‖(frozen k).comp J‖ ≤ value*B*T ∧
      dist (fderiv ℝ (phase k) z) ((frozen k).comp J) ≤
        historyDriftFee A B T span fee value*(reach/u) := by
  intro span
  obtain ⟨B,bp,crossing⟩ := history_center_pair atlas window closed inside
  obtain ⟨T,tp,observer⟩ := history_observer_reading (Key:=Reg) atlas window closed inside
  obtain ⟨sp,limit,flight⟩ := history_center_span par (lt_min ep collar.radius.property) big
  refine ⟨B,bp,T,tp,limit,?_⟩
  intro site same paid small compare h e reach u origins mesh width o m y hit z Z ob seen
    word owner point center d letter offset draw chart phase live
  obtain ⟨up,unit,_,narrow,short,wide,coarse⟩ := flight h site.positive site.small small
  obtain ⟨diameter,cap⟩ := coarse mesh width
  have an := zero_le_one.trans big
  have actual (i) : tsupport (site.atlas.part i) ⊆ site.window i := by
    rw [same,paid]
    exact carried i
  have target (x) (hx : x ∈ Z) : x ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (seen hx)
  have placed (a) (ha : a ∈ word.support) (x) (hx : x ∈ Z) :
      ob.symm x ∈ (chart a).source ∧ ob.symm x ∈ site.window (owner a) ∧
      chart a (ob.symm x) ∈ closedBall (center a) (8*u) ∧
      dist (chart a (ob.symm x)) (point a) ≤ span*reach := by
    obtain ⟨size,src,inner,visit,close,_⟩ := live a ha
    obtain ⟨valid,belongs,room,_,motion⟩ := (history_center_placement site an compare actual
      origins mesh o m short (diameter.trans (min_le_left _ _))
      (cap (d a) size) inner src hit visit close).2.2 x hx (target x hx)
    exact ⟨valid,belongs,room,motion⟩
  refine ⟨up,unit,diameter.trans (min_le_right _ _),?_⟩
  intro a ha own back J frozen
  refine ⟨placed a ha,?_⟩
  have centerMem : z ∈ Z := mem_closedBall_self (materialGridRadius_pos n mesh).le
  obtain ⟨_,first,root,moved⟩ := placed a ha z centerMem
  have Jcap := (observer site same paid o (owner a) z (seen centerMem) first).2.2.1
  intro k hk
  obtain ⟨_,second,_,nearby⟩ := placed k hk z centerMem
  obtain ⟨_,source,inner,_,_,cost⟩ := live k hk
  obtain ⟨ref,travel,bound,drift⟩ := crossing site same paid o (owner a) (owner k)
    A ε (span*reach) u an up (narrow.trans (min_le_left _ _)) wide (compare _ _)
    (center a) (center k) (point a) (point k) z (target z centerMem)
    (live a ha).2.1 source (live a ha).2.2.1 inner first second root moved nearby
  obtain ⟨size,changeFee⟩ := cost _ ref
  exact history_frequency_drift (zero_le_one.trans bp) fnn (zero_le_one.trans sp)
    (show 0 ≤ reach from Real.rpow_nonneg site.positive.le _) up unit atlas window collar
    site same paid o (owner a) (owner k) z (point a) (point k) (seen centerMem) second
    (letter k) _ (offset k) Jcap travel bound (drift _ _) size changeFee

#print axioms history_observed_letters

end CriticalEmbedding.Feedback.PhysicalBand
