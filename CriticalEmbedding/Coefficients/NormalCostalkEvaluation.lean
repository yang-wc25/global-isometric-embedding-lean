import CriticalEmbedding.Coefficients.DiscriminantCostalkTransport

/-!
# Reading the local trivialization on original neighborhoods

At any point in a residual chart, evaluating a compatible class on any
sufficiently small neighborhood and applying the original residual gives
its coordinate in the chart trivialization. This formula follows by
restricting the actual horizontal translation germ and using preservation
of the residual. Residual charts may be recentered at any nearby point of
their zero locus using the same defining function.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalCostalkEvaluation

open CategoryTheory CategoryTheory.Limits Filter Function Set
open LocalRelativeHomology SingularChainComparison NormalHomologyCostalk
open FlagStarRows.ClosedIncidence ResidualHomologyPatch DiscriminantCostalkTransport
open scoped Classical Topology ContDiff

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O) (G : Set P)
  (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)

theorem residual_smooth : ContDiffOn ℝ ∞ F H.chart.source := by
  have sm : ContDiffOn ℝ ∞ (fun p => (H.chart p).2) H.chart.source :=
    contDiff_snd.comp_contDiffOn H.to_smooth
  exact sm.congr fun p _ => (H.normal_coordinate p).symm

include good in
def readNeighborhood {N : Set P} (inside : N⊆H.chart.source) : neighborhoodPair G N ⟶ normalPair Y := by
  let v : C(N,Y) := ⟨fun p => F p.val,(residual_smooth H).continuousOn.comp_continuous
    continuous_subtype_val (fun p : N => inside p.property)⟩
  have off (p : {q : N // q.val ∈ G}) : v p.val ≠ 0 := by
    change F p.val.val ≠ 0
    rw [← H.normal_coordinate]
    exact (good _ (inside p.val.property)).mp p.property
  exact TopPair.ofHom (TopCat.ofHom v) (TopCat.ofHom
    ⟨fun p => ⟨v p.val,off p⟩,
      (v.continuous.comp continuous_subtype_val).subtype_mk off⟩) rfl

theorem read_on_box (i : RadiusPair H) :
    readNeighborhood H G good (inter_subset_left : (neighborhood H i).val⊆H.chart.source)=read H G good i.s i.r := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro p
    exact Subtype.ext (H.normal_coordinate p.val.val).symm
  · apply TopCat.ext
    intro p
    exact (H.normal_coordinate p.val).symm

theorem read_restrict {N A : Set P} (inside : N⊆H.chart.source) (h : A⊆N) :
    includePair G h ≫ readNeighborhood H G good inside=readNeighborhood H G good (h.trans inside) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl

/-- Evaluate on an arbitrary neighborhood of the point contained in the
chart. Only the original inclusion and residual maps occur on the right. -/
theorem evaluate (p : Locus H) (N : Neighborhood p.val) (inside : N.val⊆H.chart.source)
    (k : ℕ) (x : costalk G p.val k) :
    trivialization H G good p k x=(integral k).map (readNeighborhood H G good inside) (x.val N) := by
  let i := (fit H (⟨univ,univ_mem⟩ : Neighborhood a)).val
  let T := neighborhood H i
  let f := shiftGerm H G good p (center H)
  let D := f.pre T
  let A : Neighborhood p.val := ⟨D.val∩N.val,inter_mem D.property N.property⟩
  let subD : A.val⊆f.domain := fun _ h => h.1.1
  let hits : MapsTo f.f A.val T.val := fun _ h => h.1.2
  let inc : A.val⊆N.val := inter_subset_right
  let ref : T.val⊆H.chart.source := inter_subset_left
  have core : f.pairMap subD hits ≫ readNeighborhood H G good ref=
      includePair G inc ≫ readNeighborhood H G good inside := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      intro v
      exact Subtype.ext (shift_normal H p (center H) (subD v.val.property))
    · apply TopCat.ext
      intro v
      exact shift_normal H p (center H) (subD v.property)
  have maps := ((integral k).map_comp (f.pairMap subD hits) (readNeighborhood H G good ref)).symm.trans
    (((integral k).congr_map core).trans
      ((integral k).map_comp (includePair G inc) (readNeighborhood H G good inside)))
  have point := congrArg (fun g : localGroup G A.val k ⟶ (integral k).obj (normalPair Y) => g (x.val A)) maps
  change (integral k).map (readNeighborhood H G good ref) ((integral k).map (f.pairMap subD hits) (x.val A))=
    (integral k).map (readNeighborhood H G good inside) (inclusionMap G inc k (x.val A)) at point
  rw [x.property A N inc] at point
  change (model H G good i k).hom (f.inTarget k x T)=_
  rw [f.inTarget_on k x T A subD hits]
  change (fullIso H G good i.s i.r i.hs i.hr i.box k).hom
    ((integral k).map (f.pairMap subD hits) (x.val A))=_
  rw [fullIso_hom,← read_on_box H G good i]
  exact point

theorem derivative_onto (p : P) (hp : p∈H.chart.source) : Surjective (fderiv ℝ F p) := by
  let q := H.chart p
  have hq : q∈H.chart.target := H.chart.map_source hp
  have inv : H.chart.symm q=p := H.chart.left_inv hp
  have smF := (residual_smooth H).contDiffAt (H.chart.open_source.mem_nhds hp)
  have smInv := H.from_smooth.contDiffAt (H.chart.open_target.mem_nhds hq)
  have dF : HasFDerivAt F (fderiv ℝ F p) (H.chart.symm q) := by
    rw [inv]
    exact (smF.differentiableAt (by simp)).hasFDerivAt
  have inverseLaw : F ∘ H.chart.symm =ᶠ[𝓝 q] Prod.snd := by
    filter_upwards [H.chart.open_target.mem_nhds hq] with v hv
    change F (H.chart.symm v)=v.2
    rw [← H.normal_coordinate,H.chart.right_inv hv]
  let R := ContinuousLinearMap.snd ℝ (Tangent F a) Y
  let d := fderiv ℝ H.chart.symm q
  have total := dF.comp q ((smInv.differentiableAt (by simp)).hasFDerivAt)
  have eq : (fderiv ℝ F p).comp d=R := total.unique (R.hasFDerivAt.congr_of_eventuallyEq inverseLaw)
  intro y
  exact ⟨d (0,y),DFunLike.congr_fun eq (0,y)⟩

/-- An actual chart centered at the nearby point uses precisely the same
residual. The restricted open environment is chosen by the caller. -/
theorem recenter (p : Locus H) (W : Set P) (wOpen : IsOpen W) (small : W⊆H.chart.source) (pw : p.val∈W) :
    Nonempty (ResidualCoordinates F p.val W) := by
  have zero : F p.val=0 := (H.normal_coordinate p.val).symm.trans p.property.2
  exact residualCoordinates F p.val W wOpen pw ((residual_smooth H).mono small) zero (derivative_onto H _ p.property.1)

#print axioms evaluate
#print axioms derivative_onto
#print axioms recenter

end CriticalEmbedding.Coefficients.NormalCostalkEvaluation
