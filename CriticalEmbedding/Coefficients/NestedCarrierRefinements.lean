import CriticalEmbedding.Coefficients.SingularSmallChains
import CriticalEmbedding.Coefficients.NestedNormalFlagFiltration

/-!
# Simultaneous lower rectangles for subdivided singular simplices

The compact set used for an old label is the projected image of its
own original simplex. Near a point, all compact sets missing the point
can be avoided at once. A rectangle based at that point can be shrunk
inside every old rectangle whose compact set contains the point.
Consequently, after one common subdivision, equal projected simplex
images receive the same lower rectangle even across different old
labels and opposite lifts.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution

open Set Filter Function CategoryTheory
open SingularSubdivision SingularSubdivision.AffineChains SingularSubdivision.Realization
open SingularSubdivision.SmallChains NestedNormalFlags ResidualHomologyPatch SignedSingular
open scoped Classical Topology Simplicial

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {X : TopCat.{0}} («π» : X ⟶ TopCat.of E) (good : Set E) {k : ℕ}

/-- The same projection is used for every label and both lifts. -/
def trace (σ : Simplex X k) : Set E :=
  range (fun u => «π» (TopCat.toSSetObjEquiv X _ σ u))

theorem trace_compact (σ : Simplex X k) : IsCompact (trace «π» σ) :=
  isCompact_range («π».hom.continuous.comp (TopCat.toSSetObjEquiv X _ σ).continuous)

theorem trace_nonempty (σ : Simplex X k) : (trace «π» σ).Nonempty :=
  ⟨_,⟨.single 0,rfl⟩⟩

theorem trace_flip (τ : X ⟶ X) (same : ∀ x,«π» (τ x)=«π» x) (σ : Simplex X k) :
    trace «π» (post τ σ)=trace «π» σ := by
  unfold trace
  apply congrArg range
  funext u
  rw [post_map]
  exact same _

theorem trace_reparam {m : ℕ} (σ : Simplex X k) (v : Tuple (Domain k) (m+1)) :
    trace «π» (reparam X σ v)⊆trace «π» σ := by
  rintro _ ⟨u,rfl⟩
  refine ⟨affineMap v u,?_⟩
  rw [reparam_map] <;> rfl

theorem trace_sub {U : Set E} (σ : Simplex X k) :
    trace «π» σ⊆U ↔ range (TopCat.toSSetObjEquiv X _ σ)⊆«π» ⁻¹' U := by
  constructor
  · rintro h _ ⟨u,rfl⟩
    exact h ⟨u,rfl⟩
  · rintro h _ ⟨u,rfl⟩
    exact h ⟨u,rfl⟩

local notation "Rect" => OriginalRectangle E Z good

/-- The normal ball in an original rectangle is closed. Every point
of its discriminant lies in its interior in the ambient space. -/
theorem room_interior_of_loss (R : Rect) {x : E} (hx : x∈room good R) (bad : x∉good) :
    x∈interior (room good R) := by
  let V := R.coordinates.chart.source ∩ R.coordinates.chart ⁻¹'
    (Base (F := R.residual) (a := R.atPoint) R.s ×ˢ Metric.ball (0:Z) R.r)
  have openV : IsOpen V := R.coordinates.chart.continuousOn.isOpen_inter_preimage
    R.coordinates.chart.open_source (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have small : V⊆room good R := fun _ h => ⟨h.1,h.2.1,Metric.ball_subset_closedBall h.2.2⟩
  have zero : (R.coordinates.chart x).2=0 := by
    by_contra nonzero
    exact bad ((R.sign_domain x hx.1).mpr nonzero)
  have hit : x∈V := ⟨hx.1,hx.2.1,by rw [zero]; exact Metric.mem_ball_self R.hr⟩
  exact interior_maximal small openV hit

theorem shrink_at (R : Rect) {U : Set E} (hU : U∈𝓝 R.atPoint) :
    ∃ S : Rect,S.atPoint=R.atPoint ∧ R.atPoint∈interior (room good S) ∧ room good S⊆U := by
  obtain ⟨s,r,hs,hr,box,small⟩ := cofinal R.coordinates hU
  let S : Rect := {R with s := s, r := r, hs := hs, hr := hr, box := box}
  refine ⟨S,rfl,?_,small⟩
  exact mem_interior_iff_mem_nhds.mpr (patch_nhds R.coordinates hs hr)

variable {L : Type} [Fintype L] (d : L → ℕ) (σ : (i : L) → Simplex X (d i))
  (old : L → OriginalRectangle E Z good)

/-- Each member of the cover excludes the original compact traces that
do not pass through its center. This is stronger than a Lebesgue cover
of the old rectangles. -/
structure LowerRooms where
  window : X → Set E
  open_window : ∀ x,IsOpen (window x)
  center : ∀ x,«π» x∈window x
  lower : X → Rect
  inside : ∀ x,window x⊆room good (lower x)
  below : ∀ x i,(window x∩trace «π» (σ i)).Nonempty → lower x≤old i

variable (bad : ∀ x,«π» x∉good) (charts : ∀ x,∃ R : OriginalRectangle E Z good,R.atPoint=«π» x)
  (fits : ∀ i,trace «π» (σ i)⊆room good (old i))

include bad charts fits in
private theorem point_lower (x : X) :
    ∃ (U : Set E) (R : Rect),IsOpen U ∧ «π» x∈U ∧ U⊆room good R ∧
      ∀ i,(U∩trace «π» (σ i)).Nonempty → R≤old i := by
  let F : L → Set E := fun i => trace «π» (σ i)
  let W : L → Set E := fun i =>
    if «π» x∈F i then interior (room good (old i)) else (F i)ᶜ
  have hW (i : L) : IsOpen (W i) := by
    by_cases h : «π» x∈F i
    · simpa only [W,if_pos h] using (isOpen_interior : IsOpen (interior (room good (old i))))
    · simpa only [W,if_neg h] using (trace_compact «π» (σ i)).isClosed.isOpen_compl
  have center (i : L) : «π» x∈W i := by
    by_cases h : «π» x∈F i
    · simpa only [W,if_pos h] using room_interior_of_loss good (old i) (fits i h) (bad x)
    · simpa only [W,if_neg h,mem_compl_iff] using h
  obtain ⟨B,atB⟩ := charts x
  have nbhd : (⋂ i,W i)∈𝓝 B.atPoint := atB.symm ▸
    (isOpen_iInter_of_finite hW).mem_nhds (mem_iInter.mpr center)
  obtain ⟨R,_,hc,sub⟩ := shrink_at good B nbhd
  refine ⟨interior (room good R),R,isOpen_interior,atB ▸ hc,interior_subset,?_⟩
  intro i hit
  have subW : room good R⊆W i := sub.trans (iInter_subset _ i)
  by_cases h : «π» x∈F i
  · exact subW.trans (by simpa only [W,if_pos h] using
      (interior_subset : interior (room good (old i))⊆room good (old i)))
  · obtain ⟨y,hy,hF⟩ := hit
    have avoids : y∉F i := by simpa only [W,if_neg h,mem_compl_iff] using subW (interior_subset hy)
    exact False.elim (avoids hF)

include bad charts fits in
def lowerRooms : LowerRooms «π» good d σ old := by
  choose U R op center inside below using point_lower «π» good d σ old bad charts fits
  exact ⟨U,op,center,R,inside,below⟩

variable (A : LowerRooms «π» good d σ old)

/-- A choice on the *projected image*, shared by both sheets and all
old labels. It is defined even when the original indexing type is empty. -/
def lowerFor (S : Set E) : Option Rect :=
  if h : ∃ x,S⊆A.window x then some (A.lower h.choose) else none

theorem lowerFor_spec {S : Set E} (hit : ∃ x,S⊆A.window x) :
    ∃ R : Rect,lowerFor «π» good d σ old A S=some R ∧ S⊆room good R ∧
      ∀ i,(S∩trace «π» (σ i)).Nonempty → R≤old i := by
  refine ⟨A.lower hit.choose,by simp only [lowerFor,dif_pos hit],hit.choose_spec.trans (A.inside _),?_⟩
  rintro i ⟨y,hy,hs⟩
  exact A.below _ i ⟨y,hit.choose_spec hy,hs⟩

/-- One subdivision depth works for every old labelled simplex,
including different dimensions. The price of any coincident refined
image is paid simultaneously by all old labels it meets. -/
theorem common_lower_subdivision :
    ∃ N : ℕ,∀ r≥N,∀ i : L,∀ v∈boxed (d i) (shrink (d i)^r),
      let S := trace «π» (reparam X (σ i) v)
      ∃ R : Rect,lowerFor «π» good d σ old A S=some R ∧ S⊆room good R ∧ R≤old i ∧
        ∀ j,(S∩trace «π» (σ j)).Nonempty → R≤old j := by
  let U : X → Set X := fun x => «π» ⁻¹' A.window x
  have op (x : X) : IsOpen (U x) := (A.open_window x).preimage «π».hom.continuous
  have cover (x : X) : ∃ j,x∈U j := ⟨x,A.center x⟩
  choose depth hd using fun i : L => eventually_small_boxes X U op cover (σ i)
  refine ⟨Finset.univ.sup depth,?_⟩
  intro r hr i v hv
  obtain ⟨j,hj⟩ := hd i r ((Finset.le_sup (f := depth) (Finset.mem_univ i)).trans hr) v hv
  let γ := reparam X (σ i) v
  obtain ⟨R,hR,inside,all⟩ := lowerFor_spec «π» good d σ old A
    (S := trace «π» γ) ⟨j,(trace_sub «π» γ).mpr hj⟩
  obtain ⟨y,hy⟩ := trace_nonempty «π» γ
  exact ⟨R,hR,inside,all i ⟨y,hy,trace_reparam «π» (σ i) v hy⟩,all⟩

include bad charts fits in
theorem common_lower_of_original_rectangles :
    ∃ (pick : Set E → Option Rect) (N : ℕ),∀ r≥N,∀ i : L,∀ v∈boxed (d i) (shrink (d i)^r),
      let S := trace «π» (reparam X (σ i) v)
      ∃ R : Rect,pick S=some R ∧ S⊆room good R ∧ R≤old i ∧
        ∀ j,(S∩trace «π» (σ j)).Nonempty → R≤old j := by
  let A := lowerRooms «π» good d σ old bad charts fits
  exact ⟨lowerFor «π» good d σ old A,common_lower_subdivision «π» good d σ old A⟩

#print axioms trace_compact
#print axioms trace_nonempty
#print axioms trace_flip
#print axioms trace_reparam
#print axioms trace_sub
#print axioms room_interior_of_loss
#print axioms shrink_at
#print axioms lowerFor_spec
#print axioms common_lower_subdivision
#print axioms common_lower_of_original_rectangles

end CriticalEmbedding.Coefficients.NestedCarrierResolution
