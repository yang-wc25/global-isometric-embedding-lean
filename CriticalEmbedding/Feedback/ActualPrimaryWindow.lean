import CriticalEmbedding.Feedback.ReturnedFields
import CriticalEmbedding.Feedback.PhysicalGridGeometry

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Convergence Convergence.Smoothing Metric
open Endpoint Endpoint.GaussianPrimary Installation Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators

variable {n : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M
local notation "Weight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

/-- Three actual cell pullbacks stay in the original enlarged palette.
The already purchased observation ball returns each intermediate point to
the same chart window, so every comparison costs one small grid leg. -/
theorem registered_actual_three_window {Cut : Type*}
    (site : Site)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → Model) (b : Pos) (origin : Cut → L) (idx : Cut → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (δ A : ℝ) (one : 1 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (chart : L → M)
    (charted : ∀ o, (site.atlas.chart o).toPartialEquiv = extChartAt IM (chart o))
    (covering : ∀ o, originalCutoffBody site.atlas chart o ⊆ interior (site.window o))
    (w : Pos) (wideFit : 2*materialGridRadius n w ≤ site.atlas.radius) (c : Cut) :
    let center := fun d => nativeGridCenter (origins (origin d)) b (idx d)
    let room := fun d => tsupport (physicalGridMask site.atlas site.center site.scale origins b (origin d) (idx d))
    let window := fun d => (site.chart (origin d)).symm ''
      (nativeGridPaletteWindow site origins b (origin d) (idx d) ∪
        closedBall (center d) (materialGridRadius n b))
    let r := ((n:ℝ)+1)*(b:ℝ)
    let big := fun _ : L => center c
    let zero := fun _ : Fin n => (0:ℤ)
    let O := nativeGridPaletteWindow site big w (origin c) zero
    (physicalGridSourceBody site.atlas site.center site.scale big w (origin c) zero).Nonempty →
    (site.scale:ℝ)*(A*(2*r)+2*r) ≤ δ →
    4*(r+A*(A*(2*r)+2*r)) ≤ (w:ℝ) →
    ∀ y ∈ returnSourceRegion room window
      (returnSourceRegion room window (returnSourceRegion room window (room c))),
      y ∈ (site.chart (origin c)).source ∧ site.chart (origin c) y ∈ O := by
  intro center room window r big zero O active collar wide
  let e := site.chart (origin c)
  let d := A*(2*r)
  have rp : 0 ≤ r := mul_nonneg (by positivity) b.property.le
  have ann : 0 ≤ A := zero_le_one.trans one
  have dn : 0 ≤ d := mul_nonneg ann (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) rp)
  have short : (site.scale:ℝ)*(2*r) ≤ δ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dn) site.scale.property.le).trans collar
  have eqCenter : nativeGridCenter (big (origin c)) w zero = center c := by
    ext j
    simp [nativeGridCenter,big,zero]
  have src (j : Cut) {p : M} (hp : p ∈ room j) :
      p ∈ (site.chart (origin j)).symm ''
        physicalGridSourceBody site.atlas site.center site.scale origins b (origin j) (idx j) := by
    rw [physicalGridSourceBody_inverse_image site origins b (origin j) (idx j)]
    exact hp
  have sub (j : Cut) : room j ⊆ window j := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := src j hp
    exact ⟨z,Or.inl ((nativeGridPaletteWindow_spec site origins b (origin j) (idx j)).2.2 hz),rfl⟩
  have observed {y : M} (ys : y ∈ e.source) (nearby : dist (e y) (center c) ≤ (w:ℝ)/2) :
      y ∈ site.window (origin c) := by
    have ball : e y ∈ closedBall (nativeGridCenter (big (origin c)) w zero) (materialGridRadius n w) := by
      rw [eqCenter]
      apply mem_closedBall.mpr
      refine nearby.trans ?_
      change (w:ℝ)/2 ≤ (Real.sqrt (n:ℝ)+1)*(w:ℝ)
      linarith only [w.property,mul_nonneg (Real.sqrt_nonneg (n:ℝ)) w.property.le]
    have raw : e y ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff (origin c))
        (site.center (origin c)) site.scale) :=
      physicalGrid_closedBall_observed site big w (origin c) zero active wideFit ball
    rw [nativeOuterCutoff_tsupport] at raw
    apply (covering (origin c)).trans interior_subset
    refine ⟨_,raw,?_⟩
    rw [←charted (origin c)]
    exact e.left_inv ys
  let nearby (S : Set M) (q : ℝ) :=
    ∀ y ∈ S, y ∈ site.window (origin c) ∧ dist (e y) (center c) ≤ q
  have base : nearby (room c) r := by
    intro y hy
    have point := registered_physical_source_point site carry origins b (origin c) (idx c) (src c hy)
    exact ⟨point.1,original_charged_palette_center_radius site origins b (origin c) (idx c) point.2⟩
  have pull (S : Set M) (q : ℝ) (prev : nearby S q) (fit : q+d ≤ (w:ℝ)/2) :
      nearby (returnSourceRegion room window S) (q+d) := by
    intro y hy
    rcases hy with hy | ⟨j,hy,p,hp,hit⟩
    · exact ⟨(prev y hy).1,(prev y hy).2.trans (le_add_of_nonneg_right dn)⟩
    have leg : RegisteredMeshLeg site (2*r) p y := by
      simpa only [r,mul_assoc] using
        registered_harmonic_grid_leg site carry origins b (origin j) (idx j)
          fits ⟨y,hy⟩ p hit y (sub j hy)
    rcases leg with same | ⟨o,x,hx,ys,ps,dx,dy⟩
    · subst y
      exact ⟨(prev p hp).1,(prev p hp).2.trans (le_add_of_nonneg_right dn)⟩
    have moved := compare site.center site.scale o (origin c) p x y (prev p hp).1 hx ys ps
      ((mul_le_mul_of_nonneg_left dx site.scale.property.le).trans short)
      ((mul_le_mul_of_nonneg_left dy site.scale.property.le).trans short)
    have close : dist (e y) (center c) ≤ q+d := by
      refine (dist_triangle _ (e p) _).trans ?_
      rw [add_comm q]
      exact add_le_add (moved.2.trans (mul_le_mul_of_nonneg_left dy ann)) (prev p hp).2
    exact ⟨observed moved.1 (close.trans fit),close⟩
  let spread := A*(A*(2*r)+2*r)
  have twice : 2*d ≤ spread := by
    have grow : 2*r ≤ A*(2*r) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right one
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) rp)
    have growA := mul_le_mul_of_nonneg_left grow ann
    dsimp only [d,spread]
    nlinarith only [growA]
  have width : 4*(r+spread) ≤ (w:ℝ) := wide
  have fit₃ : r+d+d+d ≤ (w:ℝ)/2 := by linarith only [width,twice,rp,dn]
  have fit₂ : r+d+d ≤ (w:ℝ)/2 := by linarith only [fit₃,dn]
  have fit₁ : r+d ≤ (w:ℝ)/2 := by linarith only [fit₂,dn]
  have first := pull (room c) r base fit₁
  have second := pull (returnSourceRegion room window (room c)) (r+d) first fit₂
  have third := pull (returnSourceRegion room window (returnSourceRegion room window (room c)))
    (r+d+d) second fit₃
  intro y hy
  have ys : y ∈ e.source := site.inside (origin c) (third y hy).1
  have close : dist (e y) (center c) < (w:ℝ) :=
    ((third y hy).2.trans fit₃).trans_lt (by linarith only [w.property])
  refine ⟨ys,e.map_source ys,?_⟩
  change e.symm (e y) ∈ nativeGridWindow e e.source (big (origin c)) w zero
  rw [e.left_inv ys]
  refine ⟨ys,fun j => ?_⟩
  have single : |(e y-center c) j| < (w:ℝ) := by
    rw [dist_eq_norm] at close
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (e y-center c) j).trans_lt close
  change |(((w:ℝ)⁻¹ • (e y-nativeGridCenter (big (origin c)) w zero)) : Model) j| < 1
  rw [eqCenter,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr w.property),
    inv_mul_lt_iff₀ w.property,mul_one]
  exact single

#print axioms registered_actual_three_window

/-- The renewed primary uses the original large-window word ticket.
Only its actual labels are pulled back; no inclusion of selected forcing
sets, or of the renewed supports in the old amplitude supports, is used. -/
theorem registered_actual_selected_word_window {Cut : Type*}
    (site : Site) (U R V Z : Weight)
    (cover : MixedPrimaryCover site U) (renewed : MixedPrimaryCover site R)
    (named : ∀ a, R.label a = Finsupp.single (Sum.inl a.val) 1)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → Model) (b : Pos) (origin : Cut → L) (idx : Cut → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (δ A : ℝ) (one : 1 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (chart : L → M)
    (charted : ∀ o, (site.atlas.chart o).toPartialEquiv = extChartAt IM (chart o))
    (covering : ∀ o, originalCutoffBody site.atlas chart o ⊆ interior (site.window o))
    (w : Pos) (wideFit : 2*materialGridRadius n w ≤ site.atlas.radius)
    (i : Fin 3) (c : Cut) :
    let center := fun d => nativeGridCenter (origins (origin d)) b (idx d)
    let room := fun d => tsupport (physicalGridMask site.atlas site.center site.scale origins b (origin d) (idx d))
    let window := fun d => (site.chart (origin d)).symm ''
      (nativeGridPaletteWindow site origins b (origin d) (idx d) ∪
        closedBall (center d) (materialGridRadius n b))
    let r := ((n:ℝ)+1)*(b:ℝ)
    let big := fun _ : L => center c
    let zero := fun _ : Fin n => (0:ℤ)
    let O := nativeGridPaletteWindow site big w (origin c) zero
    (site.scale:ℝ)*(A*(2*r)+2*r) ≤ δ →
    4*(r+A*(A*(2*r)+2*r)) ≤ (w:ℝ) →
    (∀ S : Set M, R.occupiedLetters S ⊆ U.occupiedLetters (returnSourceRegion room window S)) →
    (1 ≤ i.val → V.carriedByRooms window (fun d => R.occupiedLetters (room d))) →
    (2 ≤ i.val → Z.carriedByRooms window (fun d => R.occupiedLetters (room d) ∪ V.occupiedLetters (room d))) →
    ∀ m ∈ selectedReturnWordSet (occupiedFeedbackPalette R V Z i (room c)) (i.val+2)
        (physicalGridSourceBody site.atlas site.center site.scale origins b (origin c) (idx c))
        (site.forcing R V Z i (origin c)),
      nativeGridCenter (big (origin c)) w zero = center c ∧
      (physicalGridSourceBody site.atlas site.center site.scale big w (origin c) zero).Nonempty ∧
      m ∈ integerPrimaryWords (fourierCellPrimaryPalette site U cover (origin c) O) (i.val+2) := by
  intro center room window r big zero O collar wide bridge second third m selected
  obtain ⟨eqCenter,active,_,_⟩ := registered_selected_word_window site R V Z renewed named carry
    origins b origin idx fits δ A one compare w i c collar wide second third m selected
  let first := returnSourceRegion room window (room c)
  let twice := returnSourceRegion room window first
  let thrice := returnSourceRegion room window twice
  have placed : ∀ y ∈ thrice, y ∈ (site.chart (origin c)).source ∧ site.chart (origin c) y ∈ O :=
    registered_actual_three_window site carry origins b origin idx fits δ A one compare
      chart charted covering w wideFit c active collar wide
  have used : occupiedFeedbackPalette R V Z i (room c) ⊆ R.occupiedLetters twice := by
    by_cases hi : 2 ≤ i.val
    · exact occupiedFeedbackPalette_pullback R V Z room window window
        (second (by omega)) (third hi) (room c) i
    unfold occupiedFeedbackPalette
    rw [if_neg hi,Finset.union_empty]
    have inc : room c ⊆ first := Set.subset_union_left
    by_cases hj : 1 ≤ i.val
    · rw [if_pos hj]
      exact (Finset.union_subset_union (R.occupiedLetters_mono inc) (V.occupiedLetters_mono inc)).trans
        (occupiedThirdPalette_pullback R V room window (second hj) first)
    · rw [if_neg hj,Finset.union_empty]
      exact R.occupiedLetters_mono (inc.trans Set.subset_union_left)
  have word : m ∈ integerPrimaryWords (occupiedFeedbackPalette R V Z i (room c)) (i.val+2) :=
    (Finset.mem_filter.mp (orientIntegerRows_subset _ selected)).1
  refine ⟨eqCenter,active,integerPrimaryWords_of_label_support word ?_⟩
  intro l hl
  obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp
    (bridge twice (used ((integerPrimaryWords_support_mass word).1 hl)))
  obtain ⟨_,y,hy,live⟩ := Finset.mem_filter.mp ha
  have key : cover.primary a = l := by
    by_contra ne
    have nz := Finsupp.mem_support_iff.mp letter
    rcases cover.label a with same | same <;>
      simp [same,Finsupp.single_apply,ne,Ne.symm ne] at nz
  change l ∈ ((Finset.univ : Finset (Fin U.weight.count)).filter (fun a =>
    ∃ z ∈ O, (site.chart (origin c)).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a)).image cover.primary
  refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    site.chart (origin c) y,(placed y hy).2,?_⟩,key⟩
  rw [(site.chart (origin c)).left_inv (placed y hy).1]
  exact live.elim (cover.realBody a) (cover.imagBody a)

#print axioms registered_actual_selected_word_window

/-- A letter in the old large-window ticket names its exact original slot.
This also covers a selected word with only one distinct letter. -/
theorem registered_actual_primary_letter_hit
    {site : Site} {U : Weight} (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (o : L) (O : Set Model) (degree : ℕ) (word : (ℕ⊕ℕ) →₀ ℤ)
    (admitted : word ∈ integerPrimaryWords (fourierCellPrimaryPalette site U cover o O) degree)
    (a : Fin U.weight.count) (letter : Sum.inl a.val ∈ word.support) :
    ∃ z ∈ O, (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a := by
  have inPalette := (integerPrimaryWords_support_mass admitted).1 letter
  change Sum.inl a.val ∈ ((Finset.univ : Finset (Fin U.weight.count)).filter (fun s =>
    ∃ z ∈ O, (site.chart o).symm z ∈ (site.chart (cover.source s)).symm '' cover.body s)).image cover.primary at inPalette
  obtain ⟨s,hs,key⟩ := Finset.mem_image.mp inPalette
  have sameKey : cover.primary s = Sum.inl s.val := by
    by_contra ne
    have read : U.label s (Sum.inl s.val) = 1 := by rw [named,Finsupp.single_eq_same]
    rcases cover.label s with pos | neg
    · rw [pos,Finsupp.single_eq_of_ne (Ne.symm ne)] at read
      norm_num at read
    · rw [neg,Finsupp.single_eq_of_ne (Ne.symm ne)] at read
      norm_num at read
  have same : s = a := Fin.ext (Sum.inl.inj (sameKey.symm.trans key))
  subst s
  exact (Finset.mem_filter.mp hs).2

#print axioms registered_actual_primary_letter_hit

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
