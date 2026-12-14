import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Feedback.HistoryHermitePlacement
import CriticalEmbedding.Feedback.PhysicalColumnOrder
import CriticalEmbedding.Feedback.PhysicalMaterialGate

/-! Use the purchased row bound on the original window, the owner chart,
and the correction order of the reached site. The same numerical entry
works for every room, all phases, and each intermediate bandwidth. -/

noncomputable section
open Set Filter Function Metric MeasureTheory Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Feedback
open Endpoint.GaussianPrimary
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open Metric Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08 GlobalEmbedding.Upgrade
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
universe uIdx
variable {n k stage depth N : ℕ} {idx : Type uIdx} {M : Type*} {S : Type} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
namespace MaterialHaarRoom

@[reducible] private local instance orderChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance orderChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))


theorem reached_grid_geometry (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < depth) :
    ∃ limit : Pos,
    ∀ (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
      (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : idx → (ℕ ⊕ ℕ) → X → ℝ) (tune : idx → (ℕ ⊕ ℕ) → ℝ),
    ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p →
    ∀ order : ℕ, order ≤ Q →
    PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale:ℝ)*μ) stage p →
    (blocks stage).ε = blockExponent stage/2048 → p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let t := 33*h^(blockExponent stage/2-blockExponent stage/640)
    h ≤ (material_radius_entry stage).choose.val ∧ h ≤ 1 ∧
    ∀ (l : Fin depth) (i : idx)
      (chart : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S)
      (Z : Set X) (center : X) (radius row inverse : ℝ) (u : Pos),
    (u:ℝ) = t/128 → radius = t/4 → Z = ball center t → Z ⊆ chart.domain →
    ball center radius ⊆ site.obs i →
    PurchasedNormalRowBounds chart met order Z (min t (1/2)) row inverse →
    let O := ball center (8*(u:ℝ))
    let d : Pos := ⟨bandWidth par depth h l.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let G := site.reference ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead chart.stress j‖
    (d:ℝ) ≤ Real.sqrt (h^blockExponent stage) ∧
    ball center (32*(u:ℝ)) ⊆ site.obs i ∧
    PurchasedNormalRowBounds chart met order Z t row inverse ∧
    PhysicalSourceRowGeometry chart.stress site.σ G chart.frame str O O (registeredPrimaryWidth d)
      1 order ((scale:ℝ)^2*α^2) ((scale:ℝ)*max L 1) (fee*row) (1+inverse) 2 1 := by
  obtain ⟨cutoff,produce⟩ := installed_draw_width (M:=M) par
  let entry := (material_radius_entry stage).choose
  refine ⟨⟨min (entry:ℝ) (cutoff:ℝ),lt_min entry.property cutoff.property⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune Q
    source order le std exp small site h t
  have bounds : h ≤ (entry:ℝ) ∧ h ≤ (cutoff:ℝ) := le_min_iff.mp small
  have hp : 0 < h := site.positive
  obtain ⟨one,_,price,_,_,_⟩ := (material_radius_entry stage).choose_spec h hp bounds.1
  refine ⟨bounds.1,one,?_⟩
  intro l i chart met Z center radius row inverse u width size window inside seen paid O d G str fee
  have shown : ball center (32*(u:ℝ)) ⊆ site.obs i := by
    rw [show 32*(u:ℝ) = radius by linarith only [width,size]]
    exact seen
  have onStep : (d:ℝ) ≤ Real.sqrt (h^blockExponent stage) :=
    (band_range par positive hp one l.succ.val (Nat.le_of_lt_succ l.succ.isLt)).2.2.1
  have actual : PurchasedNormalRowBounds chart met order Z t row inverse := by
    rw [← show min t (1/2) = t from price]
    exact paid
  have sub : O ⊆ Z := by
    rw [window]
    exact ball_subset_ball (by linarith only [width,u.property] : 8*(u:ℝ) ≤ t)
  have visible : O ⊆ site.obs i :=
    (ball_subset_ball (by linarith only [u.property] : 8*(u:ℝ) ≤ 32*(u:ℝ))).trans shown
  obtain ⟨fit,within⟩ := produce p _ std.2 exp bounds.2 d onStep
  have geometry := reached_owner_geometry_at (S:=S) (k:=k) atlas win centers scale hs blocks g F₀
    sm μ L α ρ mp unit floor stage p par phase tune Q source order le i chart met Z O
    isOpen_ball sub inside visible t row inverse actual (registeredPrimaryWidth d) fit within
  exact ⟨onStep,shown,actual,reference_hermite_geometry site i chart met Z O isOpen_ball sub inside
    actual (registeredPrimaryWidth d) fit geometry⟩

#print axioms reached_grid_geometry
end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
