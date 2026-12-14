import CriticalEmbedding.Feedback.SpatialTerminalRooms
import CriticalEmbedding.Feedback.ActualPrimaryMoment
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! Choose a point common to the literal grid mask and the charged
primary body. Its owner coordinates control the whole closed receiving
ball and the distance from the selected primary center simultaneously. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

variable {idx M Cut : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

/-- Purchased once on the original atlas, before the center and the
physical dilation are specified. -/
def ownerSampleEntry (atlas : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry atlas)
    (r : ℕ) : Pos :=
  let cmp := original_charged_chart_displacement_near atlas geometry
  let factor := 2*((n:ℝ)+1)
  ⟨fixedSourceThreshold factor (blockExponent r*(1/2)) cmp.choose,
    (fixedSourceThreshold_spec (show 0 ≤ factor by unfold factor; positivity)
      (mul_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1/2)) cmp.choose_spec.1).1⟩

private theorem double_cutoff_radius
    (χ : CriticalEmbedding.E n → ℝ) (d : Pos) (t : ℝ) (tp : 0 < t)
    (center : CriticalEmbedding.E n)
    (support : ∀ y ∈ tsupport χ, ∀ j, |y j| ≤ 2) :
    primaryCutoffBody (fun y ↦ χ (t • y)) center d ⊆
      closedBall center (Real.sqrt (n:ℝ)*((d:ℝ)*(2/t))) := by
  intro z hz
  let cap := (d:ℝ)*(2/t)
  have nn : 0 ≤ cap := mul_nonneg d.property.le (div_nonneg (by norm_num) tp.le)
  have slots := primaryCutoffBody_coordinate_bound _ center d
    (scaled_primary_cutoff_radius χ tp support) z hz
  have squared : ‖z-center‖^2 ≤ (n:ℝ)*cap^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _k : Fin n, cap^2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using slots j) 2
      _ = _ := by simp
  apply Metric.mem_closedBall.mpr
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg (z-center)),
    Real.sqrt_mul (Nat.cast_nonneg n : (0:ℝ) ≤ n),Real.sqrt_sq nn] using Real.sqrt_le_sqrt squared

private theorem grid_room_distance (mesh : Pos)
    (center : CriticalEmbedding.E n) {u v : CriticalEmbedding.E n}
    (hu : u ∈ closedBall center (materialGridRadius n mesh))
    (hv : v ∈ closedBall center (materialGridRadius n mesh)) :
    dist u v ≤ (2*((n:ℝ)+1))*(mesh:ℝ) := by
  have lower : Real.sqrt (n:ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg n,?_⟩
    rcases Nat.eq_zero_or_pos n with zero|positive
    · simp [zero]
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast positive
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sub_nonneg.mpr one)]
  have bound : materialGridRadius n mesh ≤ ((n:ℝ)+1)*(mesh:ℝ) :=
    mul_le_mul_of_nonneg_right (add_le_add lower le_rfl) mesh.property.le
  have back : dist center v ≤ materialGridRadius n mesh := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hv
  exact (dist_triangle u center v).trans
    ((add_le_add ((Metric.mem_closedBall.mp hu).trans bound) (back.trans bound)).trans
      (le_of_eq (by ring)))

namespace RegisteredGridSpectrum

variable [Fintype Cut] [DecidableEq Cut]
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)

/-- The same contact point pays the original moment estimate and the
sample hypothesis of the measured owner mode. The chart comparison
does not require a right inverse outside its original open domain. -/
theorem charged_owner_sample
    {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (radial : (mesh:ℝ) = Real.sqrt (site.amplitude^blockExponent r))
    (fit : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (visible : ∀ b, site.atlas.observationBody b ⊆ site.window b)
    (tiny : site.amplitude ≤ (ownerSampleEntry site.atlas ⟨site.window,site.closed,site.inside⟩ r:ℝ))
    (a : Fin G.count) (s : Fin U.weight.count)
    (primary : ∀ t, cover.primary t = Sum.inl t.val)
    (x : ℝ) (band : x = blockExponent r ∨ x = blockExponent r+2*P.β)
    (d : Pos) (width : (d:ℝ) = Real.sqrt (site.amplitude^x))
    (χ : CriticalEmbedding.E n → ℝ) (center : CriticalEmbedding.E n)
    (support : ∀ y ∈ tsupport χ, ∀ j, |y j| ≤ 2)
    (placed : cover.body s ⊆ primaryCutoffBody (fun y ↦ χ (site.amplitude^P.β • y)) center d) :
    let L := site.withMaterialPhases phase wave
    let c := mixedGridCell G.labels a
    let grid := G.origin c
    let observer := site.chart grid
    let origin := nativeGridCenter (o grid) mesh (index c)
    let W := closedBall origin (materialGridRadius n mesh)
    let owner := cover.source s
    let e := site.chart owner
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let A₀ := cmp.choose_spec.2.choose
    let R := 2*(A₀*((2*((n:ℝ)+1))*(mesh:ℝ)))
    G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh grid (index c) →
    (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh grid (index c) →
    (Sum.inl s.val : Letter) ∈ (mixedGridLabel G.labels a).support →
    cover.body s ⊆ e.target → e.symm '' cover.body s ⊆ site.window owner →
    ∃ p ∈ tsupport (G.partition c),
      p ∈ site.window owner ∧ e p ∈ cover.body s ∧
      (∀ y ∈ observer.symm '' W, y ∈ e.source ∧ e y ∈ ball (e p) R) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ b : Pos,
        (b:ℝ) = 4*((n:ℝ)+1)*(1+A*(A*2+2))*(mesh:ℝ) →
        RegisteredActualSlotMomentBound site P A x center (e p) := by
  intro L c grid observer origin W owner e cmp A₀ R same mask member inside carried
  obtain ⟨present,inChart,_,caught⟩ := G.selected_receiver o mesh index fit a same mask
  have view : observer.symm '' G.body c = tsupport (G.partition c) := by
    rw [same,mask]
    exact physicalGridSourceBody_inverse_image site o mesh grid (index c)
  have dom : G.body c ⊆ observer.target := by
    rw [same]
    exact ((physicalGridSourceBody_ball site o mesh grid (index c)).trans ball_subset_closedBall).trans inChart
  have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c) 2
      (G.body c) (L.forcing U U U 0 grid) := (mixedGridIndex G.labels a).2.property
  obtain ⟨v,hv,letters⟩ := selected_word_common_primary_point L U U U 0 cover grid (G.palette c)
    (G.body c) dom (by simp) (by simp) _ selected
  obtain ⟨t,eq,hit⟩ := letters _ member
  have equal : t = s := Fin.ext (Sum.inl.inj ((primary t).symm.trans eq))
  subst t
  let p := observer.symm v
  have live : p ∈ tsupport (G.partition c) := by
    rw [← view]
    exact ⟨v,hv,rfl⟩
  have win : p ∈ site.window owner := carried hit
  have here : e p ∈ cover.body s := by
    obtain ⟨z,hz,back⟩ := hit
    change e.symm z = p at back
    rw [← back,e.right_inv (inside hz)]
    exact hz
  refine ⟨p,live,win,here,?_,?_⟩
  · have flight : 2*((n:ℝ)+1)*(mesh:ℝ) ≤ cmp.choose := by
      let factor := 2*((n:ℝ)+1)
      have fee : 0 ≤ factor := by unfold factor; positivity
      have safety := fixedSourceThreshold_spec fee
        (mul_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1/2)) cmp.choose_spec.1
      have paid := safety.2.2 site.amplitude 1 site.positive tiny one_pos le_rfl 1 le_rfl factor fee le_rfl
      rw [one_mul,pow_one,Real.rpow_mul site.positive.le,← Real.sqrt_eq_rpow,mul_comm] at paid
      rw [radial]
      exact paid
    have obs : p ∈ site.window grid := by
      have active : (physicalGridSourceBody site.atlas site.center site.scale o mesh grid (index c)).Nonempty :=
        ⟨v,same ▸ hv⟩
      have read : v ∈ W := by
        exact ball_subset_closedBall (physicalGridSourceBody_ball site o mesh grid (index c) (same ▸ hv))
      have atV := physicalGrid_closedBall_observed site o mesh grid (index c) active fit read
      change v ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff grid) (site.center grid) site.scale) at atV
      rw [nativeOuterCutoff_tsupport] at atV
      exact visible grid ⟨site.center grid+(site.scale:ℝ) • v,atV,rfl⟩
    have location (z : M) (hz : z ∈ observer.symm '' W) : observer z ∈ W := by
      obtain ⟨t,ht,rfl⟩ := hz
      rw [observer.right_inv (inChart ht)]
      exact ht
    rintro _ ⟨y,hy,rfl⟩
    have diameter := grid_room_distance mesh origin (location _ ⟨y,hy,rfl⟩) (location p (caught live))
    have travel := (mul_le_of_le_one_left dist_nonneg site.smallScale).trans (diameter.trans flight)
    have short : (site.scale:ℝ)*dist (observer p) (observer p) ≤ cmp.choose := by
      rw [dist_self,mul_zero]
      exact cmp.choose_spec.1.le
    obtain ⟨good,bound⟩ := cmp.choose_spec.2.choose_spec.2 site.center site.scale grid owner p p
      (observer.symm y) win obs (observer.map_target (inChart hy)) (observer.map_target (dom hv)) short travel
    have one : 1 ≤ A₀ := cmp.choose_spec.2.choose_spec.1
    have positive : 0 < A₀ := zero_lt_one.trans_le one
    have step := bound.trans (mul_le_mul_of_nonneg_left diameter positive.le)
    have grow : 0 < A₀*((2*((n:ℝ)+1))*(mesh:ℝ)) := by
      have mp := mesh.property
      positivity
    refine ⟨good,Metric.mem_ball.mpr (step.trans_lt ?_)⟩
    unfold R
    rw [two_mul (A₀*((2*((n:ℝ)+1))*(mesh:ℝ)))]
    exact lt_add_of_pos_right _ grow
  · intro A big b size
    refine registered_actual_slot_moment_bound site P band A big b (by rwa [radial] at size)
      center (e p) ?_
    have dist := Metric.mem_closedBall.mp
      (double_cutoff_radius χ d _ (Real.rpow_pos_of_pos site.positive P.β) center support (placed here))
    rw [width] at dist
    have hb := b.property
    have ha : 0 ≤ A := zero_le_one.trans big
    exact dist.trans (le_add_of_nonneg_left (by positivity))

#print axioms charged_owner_sample
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
