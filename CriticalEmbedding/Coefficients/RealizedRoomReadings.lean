import CriticalEmbedding.Coefficients.NormalSlicePatches
import CriticalEmbedding.Coefficients.NormalCostalkEvaluation
import CriticalEmbedding.Coefficients.ResidualSliceCostalk

/-! The costalk evaluated on a realized closed normal disk agrees with
the residual reading at each zero of the disk. The inverse parameter
germ is the actual coordinate map throughout the rectangle. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.RealizedRoomReadings

open CategoryTheory CategoryTheory.Limits Set Filter Function
open FlagStarRows.ClosedIncidence LocalRelativeHomology SingularChainComparison
open NormalSlicePatches ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport
open CostalkMapGerms ResidualSliceCostalk
open scoped Classical Topology

variable {P Y B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
  {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O) (U : Set P)
  (good : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0) (e : OpenPartialHomeomorph P B)
  (W : Set B) (G : Set W) (i : RadiusPair H)

local notation "A" => Subtype.val (neighborhood H i)
local notation "V" => realized e W A

variable (src : (neighborhood H i).val⊆e.source) (kept : MapsTo e (neighborhood H i).val W)
  («matches» : ∀ p∈(neighborhood H i).val,∀ h : e p∈W,((⟨e p,h⟩ : W)∈G ↔ p∈U))

include src kept «matches» in
def rectangleIso : originalPair H U i.s i.r ≅ neighborhoodPair G V :=
  subsetEquiv (realizeChart e W A src kept) _ _ (fun p => («matches» p.val p.property (kept p.property)).symm)

local notation "isoR" => rectangleIso H U e W G i src kept «matches»

variable (q : W) (hq : q∈realized e W (neighborhood H i).val) (bad : q∉G)

local notation "p_at" => e.symm q.val

include kept «matches» in
private theorem good_at_inverse (w : W) (hw : w∈V) :
    w∈G ↔ e.symm w.val∈U := by
  have eq := e.right_inv hw.1
  have keep := kept hw.2
  have same : (⟨e (e.symm w.val),keep⟩ : W)=w := Subtype.ext eq
  have h := «matches» (e.symm w.val) hw.2 keep
  rwa [same] at h

local notation "back" => good_at_inverse H U e W G i kept «matches»

include good kept «matches» hq bad in
def zeroPoint : Locus H := ⟨p_at,hq.2.1,not_ne_iff.mp (fun ne =>
  bad ((back q hq).mpr ((good _ hq.2.1).mpr ne)))⟩

local notation "p₀" => zeroPoint H U good e W G i kept «matches» q hq bad

include good kept «matches» hq bad in
theorem near_coordinates : A∈𝓝 p_at := by
  apply mem_of_superset ((openPatch_open H i).mem_nhds ?_) (openPatch_subset H i)
  refine ⟨hq.2.1,hq.2.2.1,?_⟩
  change (H.chart p_at).2∈Metric.ball (0:Y) i.r
  have zero : (H.chart p_at).2=0 := (p₀).property.2
  rw [zero]
  exact Metric.mem_ball_self i.hr

include good kept «matches» hq bad in
theorem near_rectangle : V∈𝓝 q := by
  let S := realized e W (openPatch H i)
  have op : IsOpen S := realized_open _ _ _ (openPatch_open _ _)
  have zero : (H.chart p_at).2=0 := (p₀).property.2
  have here : q∈S := by
    refine ⟨hq.1,hq.2.1,hq.2.2.1,?_⟩
    change (H.chart p_at).2∈Metric.ball (0:Y) i.r
    rw [zero]
    exact Metric.mem_ball_self i.hr
  exact mem_of_superset (op.mem_nhds here) (fun _ h => ⟨h.1,openPatch_subset H i h.2⟩)

local notation "nearV" => near_rectangle H U good e W G i kept «matches» q hq bad
local notation "nearA" => near_coordinates H U good e W G i kept «matches» q hq bad

include good kept «matches» hq bad in
def inward : Germ G U q p_at where
  f := fun w => e.symm w.val
  domain := V
  near := nearV
  continuousOn := e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h.1)
  center := rfl
  preserves := fun _ hw => (back _ hw).mp

local notation "g" => inward H U good e W G i kept «matches» q hq bad

theorem inward_evaluation (k : ℕ) (v : costalk G q k) :
    trivialization H U good p₀ k ((g).push k v)=
      (integral k).map ((isoR).inv ≫ read H U good i.s i.r) (v.val ⟨V,nearV⟩) := by
  let DA : Neighborhood p_at := ⟨A,nearA⟩
  let DV : Neighborhood q := ⟨V,nearV⟩
  have sub : DV.val⊆(g).domain := Subset.rfl
  have lands : MapsTo (g).f DV.val DA.val := fun _ h => h.2
  have mapEq : (g).pairMap sub lands=(isoR).inv := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl
  have ev := NormalCostalkEvaluation.evaluate H U good p₀ DA
    (inter_subset_left : A⊆H.chart.source) k ((g).push k v)
  rw [NormalCostalkEvaluation.read_on_box H U good i] at ev
  change _=(integral k).map (read H U good i.s i.r) ((g).inTarget k v DA) at ev
  rw [(g).inTarget_on k v DA DV sub lands,mapEq] at ev
  rw [(integral k).map_comp]
  exact ev

include src in
/-- The evaluation homomorphism is an isomorphism at each zero of the
same rectangle whenever its parameter germ is invertible on costalks. -/
def evaluationIso (k : ℕ) (bij : Bijective ((g).push k)) :
    costalk G q k ≃+ localGroup G V k :=
  (AddEquiv.ofBijective ((g).push k) bij).trans ((trivialization H U good p₀ k).trans
    (NormalOrientationClass.underlyingGroup ((integral k).mapIso (isoR).symm ≪≫
      fullIso H U good i.s i.r i.hs i.hr i.box k)).symm)

theorem evaluationIso_apply (k : ℕ) (bij : Bijective ((g).push k)) (v : costalk G q k) :
    evaluationIso H U good e W G i src kept «matches» q hq bad k bij v=v.val ⟨V,nearV⟩ := by
  let E := (integral k).mapIso (isoR).symm ≪≫ fullIso H U good i.s i.r i.hs i.hr i.box k
  let L := NormalOrientationClass.underlyingGroup E
  change L.symm (trivialization H U good p₀ k ((g).push k v))=_
  apply L.injective
  rw [L.apply_symm_apply]
  change trivialization H U good p₀ k ((g).push k v)=
    ((integral k).map (isoR).inv ≫ (fullIso H U good i.s i.r i.hs i.hr i.box k).hom) _
  rw [fullIso_hom,← (integral k).map_comp]
  exact inward_evaluation H U good e W G i src kept «matches» q hq bad k v

variable (ambient : Set B) (physical : Germ U ambient (e.symm q.val) q.val) (acts : physical.f=e)
  (agrees : ∀ p∈(neighborhood H i).val,∀ h : e p∈W,(e p∈ambient ↔ p∈U)) (loss : q.val∉ambient)

local notation "g₀" => inward H U good e W (Subtype.val ⁻¹' ambient) i kept agrees q hq loss

include acts in
theorem to_ambient (k : ℕ) (v : costalk (Subtype.val ⁻¹' ambient) q k) :
    physical.push k ((g₀).push k v)=(retainedInclusion W ambient q).push k v := by
  have same : ((g₀).trans physical).f =ᶠ[𝓝 q] (retainedInclusion W ambient q).f := by
    filter_upwards [(g₀).near] with w hw
    change physical.f (e.symm w.val)=w.val
    rw [acts,e.right_inv hw.1]
  exact ((g₀).push_trans physical k v).symm.trans
    (((g₀).trans physical).equal_on (retainedInclusion W ambient q) same k v)

include acts in
theorem inward_bijective (openW : IsOpen W) (k : ℕ) (bij : Bijective (physical.push k)) :
    Bijective ((g₀).push k) := by
  have same (v : costalk (Subtype.val ⁻¹' ambient) q k) :
      physical.push k ((g₀).push k v)=(retainedInclusion W ambient q).push k v :=
    to_ambient H U good e W i kept q hq ambient physical acts agrees loss k v
  have retained := retained_bijective W ambient q (openW.mem_nhds q.property) k
  constructor
  · intro v w eq
    exact retained.1 ((same v).symm.trans ((congrArg (physical.push k) eq).trans (same w)))
  · intro y
    obtain ⟨v,hv⟩ := retained.2 (physical.push k y)
    exact ⟨v,bij.1 ((same v).trans hv)⟩

#print axioms rectangleIso
#print axioms zeroPoint
#print axioms near_coordinates
#print axioms near_rectangle
#print axioms inward
#print axioms inward_evaluation
#print axioms evaluationIso
#print axioms evaluationIso_apply
#print axioms to_ambient
#print axioms inward_bijective
end CriticalEmbedding.Coefficients.RealizedRoomReadings

namespace CriticalEmbedding.Coefficients.RealizedRoomReadings

open CategoryTheory CategoryTheory.Limits Set Filter Function
open FlagStarRows.ClosedIncidence LocalRelativeHomology SingularChainComparison
open NormalSlicePatches ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport
open CostalkMapGerms ResidualSliceCostalk
open scoped Classical Topology

variable {P Y B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
  {F : P → Y} {a : P} {O : Set P}
  (H : ResidualCoordinates F a O) (U : Set P)
  (good : ∀ p ∈ H.chart.source, p ∈ U ↔ (H.chart p).2 ≠ 0)
  (e : OpenPartialHomeomorph P B) (W : Set B) (i : RadiusPair H)

/-- A homology class with a prescribed residual reading has the same
value under the additive equivalence of the full normal patch. -/
theorem fullIso_of_read (k : ℕ)
    (x : (integral k).obj (originalPair H U i.s i.r))
    {y : (integral k).obj (normalPair Y)}
    (h : (integral k).map (ResidualHomologyPatch.read H U good i.s i.r) x = y) :
    NormalOrientationClass.underlyingGroup
      (fullIso H U good i.s i.r i.hs i.hr i.box k) x = y := by
  exact (congrArg (fun f : (integral k).obj (originalPair H U i.s i.r) ⟶
      (integral k).obj (normalPair Y) => f x)
    (ResidualHomologyPatch.fullIso_hom H U good i.s i.r i.hs i.hr i.box k)).trans h

#print axioms fullIso_of_read

/-- The value of a costalk on a realized rectangle can be read by pulling
its ambient germ back to the normal chart. Both readings use the same
normal-disk isomorphism, including its sign. -/
theorem rectangle_numeric
    (src : (NormalHomologyCostalk.neighborhood H i).val ⊆ e.source)
    (kept : MapsTo e (NormalHomologyCostalk.neighborhood H i).val W)
    (q : W) (hq : q ∈ realized e W (NormalHomologyCostalk.neighborhood H i).val)
    (ambient : Set B) (physical : Germ U ambient (e.symm q.val) q.val)
    (acts : physical.f = e)
    (agrees : ∀ p ∈ (NormalHomologyCostalk.neighborhood H i).val,
      ∀ _ : e p ∈ W, e p ∈ ambient ↔ p ∈ U)
    (loss : q.val ∉ ambient) (op : IsOpen W) (k : ℕ) (bij : Bijective (physical.push k))
    (number : (integral k).obj (normalPair Y) ≃+ ℤ)
    (v : costalk (Subtype.val ⁻¹' ambient) q k) :
    let G : Set W := Subtype.val ⁻¹' ambient
    let box := rectangleIso H U e W G i src kept agrees
    let disk := fullIso H U good i.s i.r i.hs i.hr i.box k
    let L := NormalOrientationClass.underlyingGroup ((integral k).mapIso box.symm ≪≫ disk)
    let near := near_rectangle H U good e W G i kept agrees q hq loss
    let atZero := zeroPoint H U good e W G i kept agrees q hq loss
    let E := AddEquiv.ofBijective (physical.push k) bij
    (L.trans number) (v.val ⟨_,near⟩) =
      ((trivialization H U good atZero k).trans number)
        (E.symm ((retainedInclusion W ambient q).push k v)) := by
  intro G box disk L near atZero E
  let back := inward H U good e W G i kept agrees q hq loss
  let T := trivialization H U good atZero k
  have invertible := inward_bijective H U good e W i kept q hq ambient physical acts
    agrees loss op k bij
  have eval₀ : L.symm (T (back.push k v)) = v.val ⟨_,near⟩ :=
    evaluationIso_apply H U good e W G i src kept agrees q hq loss k invertible v
  have maps : E (back.push k v) = (retainedInclusion W ambient q).push k v :=
    to_ambient H U good e W i kept q hq ambient physical acts agrees loss k v
  have recover := (congrArg L eval₀.symm).trans (L.apply_symm_apply _)
  have inverse := (E.symm_apply_apply (back.push k v)).symm.trans (congrArg E.symm maps)
  exact congrArg number (recover.trans (congrArg T inverse))

#print axioms rectangle_numeric
end CriticalEmbedding.Coefficients.RealizedRoomReadings
