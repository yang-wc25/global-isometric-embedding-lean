import CriticalEmbedding.Feedback.ActualPrimaryOwnerPrice
import CriticalEmbedding.Feedback.KernelProjection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators NNReal MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000

/-- The actual small cell and its transported mask are covered at the
original projection radius. The anchor may lie on the half-width sphere. -/
abbrev RegisteredActualProjectionWindow (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (w : Pos) (o : L) (center : X)
    (width : ℝ) (packetWindow : Set X) (V₀ : Set M) (mask : M → ℝ) (anchor : M) : Prop :=
    let a := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (a^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨Real.sqrt (a^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let A := cmp.choose_spec.2.choose
    let r := A*((2*((n:ℝ)+1))*(mesh:ℝ))
    let z := chart anchor
    let U := ball z (2*r)
    dist z center ≤ width/2 ∧
    (d:ℝ) ≤ mesh ∧ (mesh:ℝ) ≤ r ∧ r ≤ 4*(w:ℝ) ∧ 0 < r ∧
    chart '' V₀ ⊆ closedBall z r ∧ tsupport source ⊆ closedBall z r ∧
    closedBall z r ⊆ U ∧ U ⊆ closedBall center width ∧
    U ⊆ packetWindow ∩ chart.target ∧
    U ⊆ CenteredGaussianMenu.sourceInterior site o ∧
    ∀ χ : X → ℝ, tsupport χ ⊆ chart '' V₀ →
      tsupport χ ⊆ closedBall z r ∧ tsupport χ ⊆ U ∧
      ∀ c : X, c ∉ U → a^(-par.β) ≤ r/(d:ℝ) ∧
      ∀ θ : X → ℝ, tsupport θ ⊆ tsupport χ →
        ∀ y : X, c+(d:ℝ) • y ∈ tsupport θ → r/(d:ℝ) ≤ ‖y‖

/-- A selected cell with an anchor near its owner admits the original
projection window. The owner price transports the same mask and plateau.
Only the small mesh comparison is used to price the projection radius. -/
theorem registered_actual_projection_window
    {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=Host (owner y)) site (owner y)
      tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms) (i : ↥part.labels)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (w : Pos) (scale : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : 16*(w:ℝ) ≤ part.width i.val)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → X) (gridChart : L) (idx : Fin n → ℤ)
    (N : ℕ) (θ : M → ℝ) (anchor : M) :
    let a := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (a^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let mask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
    let B := ball (nativeGridCenter (origins gridChart) mesh idx) (materialGridRadius n mesh)
    let V₀ := (site.chart gridChart).symm '' B
    let o := owner i.val
    anchor ∈ tsupport mask →
    dist (site.chart o anchor) (rooms i.val).center ≤ part.width i.val/2 →
    V₀ ⊆ site.window o →
    RegisteredActualOwnerPrice site N mesh V₀ mask θ o →
    RegisteredActualProjectionWindow site par w o (rooms i.val).center (part.width i.val)
      (rooms i.val).packet.window V₀ mask anchor := by
  classical
  intro a mesh mask B V₀ o atCell nearAnchor win price
  unfold RegisteredActualProjectionWindow
  intro a₀ mesh₀ d chart source cmp A r z U
  have nearZ : dist z (rooms i.val).center ≤ part.width i.val/2 := nearAnchor
  have gridHeld : tsupport mask ⊆ V₀ := by
    unfold mask
    rw [← physicalGridSourceBody_inverse_image site origins mesh gridChart idx]
    exact image_mono (physicalGridSourceBody_ball site origins mesh gridChart idx)
  have maskCell : tsupport source ⊆ chart '' tsupport mask := price.2.2.2.2.1
  let rad₀ := (2*((n:ℝ)+1))*(mesh:ℝ)
  have one : 1 ≤ A := cmp.choose_spec.2.choose_spec.1
  have rp : 0 < r := by
    have lo : 0 < A := zero_lt_one.trans_le one
    have hi := mesh₀.2
    unfold r
    positivity
  have limited {s : ℝ} (hs : s ≤ rad₀) : (site.scale:ℝ)*s ≤ cmp.choose :=
    (mul_le_mul_of_nonneg_left hs site.scale.2.le).trans
      ((mul_le_of_le_one_left (show 0 ≤ rad₀ by have hm := mesh.2; unfold rad₀; positivity)
        site.smallScale).trans funded.2.1)
  have oldGrid : chart '' V₀ ⊆ closedBall z r := by
    rintro _ ⟨y,hy,rfl⟩
    have leg : RegisteredMeshLeg site rad₀ anchor y :=
      registered_harmonic_grid_leg site carry origins mesh gridChart idx funded.2.2.2.1
        ⟨anchor,atCell⟩ anchor
        ((image_mono (ball_subset_closedBall.trans subset_union_right)) (gridHeld atCell)) y
        ((image_mono (ball_subset_closedBall.trans subset_union_right)) hy)
    apply mem_closedBall.mpr
    change dist (chart y) (chart anchor) ≤ r
    rcases leg with eq | ⟨q,x,hx,ys,ps,dx,dy⟩
    · rw [eq,dist_self]; exact rp.le
    have shift := (cmp.choose_spec.2.choose_spec.2 site.center site.scale q o anchor x y
      (win (gridHeld atCell)) hx ys ps (limited dx) (limited dy)).2
    exact shift.trans (mul_le_mul_of_nonneg_left dy (zero_le_one.trans one))
  have allHeld : chart '' tsupport mask ⊆ closedBall z r := (image_mono gridHeld).trans oldGrid
  have held : tsupport source ⊆ closedBall z r := maskCell.trans allHeld
  have narrow : (d:ℝ) ≤ mesh := funded.2.2.2.2.1 _ (Or.inr rfl)
  have reach : (mesh:ℝ) ≤ r := by
    have lower : 1 ≤ 2*((n:ℝ)+1) := by linarith only [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact (le_mul_of_one_le_left mesh.property.le lower).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans lower) mesh.property.le) one)
  have cap : r ≤ 4*(w:ℝ) := by
    rw [scale]
    exact funded.2.2.1
  have openRoom : closedBall z r ⊆ U := closedBall_subset_ball (by linarith only [rp])
  have fits : U ⊆ closedBall (rooms i.val).center (part.width i.val) := by
    intro y hy
    have small : dist y z < 2*r := mem_ball.mp hy
    have ample : 16*(w:ℝ) ≤ part.width i.val := wide
    exact mem_closedBall.mpr ((dist_triangle _ z _).trans
      (by linarith only [small,nearZ,ample,cap]))
  refine ⟨nearZ,narrow,reach,cap,rp,oldGrid,held,openRoom,fits,
    fun _ hy => ⟨(rooms i.val).subset ((part.buffer i.val).2 (fits hy)).1,
      ((part.buffer i.val).2 (fits hy)).2⟩,
    fun _ hy => (rooms i.val).source (subset_closure ((part.buffer i.val).2 (fits hy)).1),?_⟩
  intro χ gateOpen
  have core : tsupport χ ⊆ closedBall z r := gateOpen.trans oldGrid
  refine ⟨core,core.trans openRoom,?_⟩
  intro c outside
  have ratio : (d:ℝ) = (mesh:ℝ)*a^par.β := by
    change Real.sqrt (a^(blockExponent stage+2*par.β)) =
      Real.sqrt (a^(blockExponent stage))*a^par.β
    have hp : 0 < a := site.positive
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]
    congr 1
    ring
  have away := registered_old_cell_far_offsets core outside site.positive reach ratio.le
  exact ⟨away.1,fun θ sub y hy => away.2 y (sub hy)⟩

#print axioms registered_actual_projection_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
