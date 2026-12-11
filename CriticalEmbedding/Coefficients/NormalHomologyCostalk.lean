import CriticalEmbedding.Coefficients.ResidualPatchOrientation

/-!
# Compatible local classes on all original parameter neighborhoods

A local class at a regular discriminant point assigns a relative class to
each neighborhood, compatible with the inclusion maps. Normal product
patches are cofinal. The original residual identifies their groups with
one fixed normal group, with identity maps under shrinking. These facts
provide mutually inverse maps between compatible families on all
neighborhoods and the singular homology of the normal pair.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalHomologyCostalk

open CategoryTheory CategoryTheory.Limits Set Function Filter
open LocalRelativeHomology SingularChainComparison FlagStarRows.ClosedIncidence
open ResidualHomologyPatch
open scoped Classical Topology

variable {P : Type} [TopologicalSpace P]

abbrev Neighborhood (a : P) := {N : Set P // N∈𝓝 a}

def neighborhoodPair (G N : Set P) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of N) {p | p.val∈G}

def includePair (G : Set P) {N M : Set P} (h : N⊆M) : neighborhoodPair G N ⟶ neighborhoodPair G M := by
  let f : C(N,M) := ⟨Set.inclusion h,continuous_subtype_val.subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom
    ⟨fun x => ⟨f x.val,x.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

@[simp] theorem include_id (G N : Set P) : includePair G (Subset.rfl : N⊆N)=𝟙 (neighborhoodPair G N) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

theorem include_comp (G : Set P) {N M D : Set P} (h : N⊆M) (j : M⊆D) :
    includePair G h ≫ includePair G j=includePair G (h.trans j) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

abbrev localGroup (G N : Set P) (k : ℕ) := (integral k).obj (neighborhoodPair G N)

def inclusionMap (G : Set P) {N M : Set P} (h : N⊆M) (k : ℕ) : localGroup G N k →ₗ[ℤ] localGroup G M k :=
  ((integral k).map (includePair G h)).hom

theorem inclusionMap_comp (G : Set P) {N M D : Set P} (h : N⊆M) (j : M⊆D) (k : ℕ) (x : localGroup G N k) :
    inclusionMap G j k (inclusionMap G h k x)=inclusionMap G (h.trans j) k x := by
  have eq : (integral k).map (includePair G h) ≫ (integral k).map (includePair G j)=(integral k).map (includePair G (h.trans j)) := by
    rw [← (integral k).map_comp,include_comp]
  exact congrArg (fun f : localGroup G N k ⟶ localGroup G D k => f x) eq

theorem inclusionMap_id (G : Set P) (N : Set P) (k : ℕ) (x : localGroup G N k) :
    inclusionMap G (Subset.rfl : N⊆N) k x=x := by
  change (integral k).map (includePair G (Subset.rfl : N⊆N)) x=x
  rw [include_id,(integral k).map_id] <;> rfl

/-- Inverse limit of the relative groups with their original covariant
inclusion maps, expressed as a subgroup of their product. -/
def costalk (G : Set P) (a : P) (k : ℕ) : AddSubgroup ((N : Neighborhood a) → localGroup G N.val k) where
  carrier := {v | ∀ (N M : Neighborhood a) (h : N.val⊆M.val),inclusionMap G h k (v N)=v M}
  zero_mem' := by intro N M h; exact map_zero _
  add_mem' := by
    intro x y hx hy N M h
    change inclusionMap G h k (x N+y N)=x M+y M
    rw [map_add,hx N M h,hy N M h]
  neg_mem' := by
    intro x hx N M h
    change inclusionMap G h k (-x N)= -x M
    rw [map_neg,hx N M h]

end CriticalEmbedding.Coefficients.NormalHomologyCostalk

namespace CriticalEmbedding.Coefficients.NormalHomologyCostalk

open CategoryTheory CategoryTheory.Limits Set Function Filter
open LocalRelativeHomology SingularChainComparison FlagStarRows.ClosedIncidence
open ResidualHomologyPatch
open scoped Classical Topology

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O)
  (G : Set P) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)

structure RadiusPair where
  s : ℝ
  r : ℝ
  hs : 0<s
  hr : 0<r
  box : ResidualPatchOrientation.Box H s r

def neighborhood (i : RadiusPair H) : Neighborhood a := ⟨patch H i.s i.r,patch_nhds H i.hs i.hr⟩

def fit (N : Neighborhood a) : {i : RadiusPair H // (neighborhood H i).val⊆N.val} := by
  have h : Nonempty {i : RadiusPair H // (neighborhood H i).val⊆N.val} := by
    obtain ⟨s,r,hs,hr,box,sub⟩ := cofinal H N.property
    exact ⟨⟨⟨s,r,hs,hr,box⟩,sub⟩⟩
  exact h.some

def smaller (i j : RadiusPair H) :
    {l : RadiusPair H // (neighborhood H l).val⊆(neighborhood H i).val ∩ (neighborhood H j).val} :=
  fit H ⟨_,inter_mem (neighborhood H i).property (neighborhood H j).property⟩

def model (i : RadiusPair H) (k : ℕ) : localGroup G (neighborhood H i).val k ≅ (integral k).obj (normalPair Y) :=
  fullIso H G good i.s i.r i.hs i.hr i.box k

theorem model_square (i j : RadiusPair H) (h : (neighborhood H i).val⊆(neighborhood H j).val) (k : ℕ)
    (x : localGroup G (neighborhood H i).val k) :
    (model H G good j k).hom (inclusionMap G h k x)=(model H G good i k).hom x := by
  have comp := restriction H G good i.hs i.hr j.hs j.hr i.box j.box h k
  exact congrArg (fun f : localGroup G (neighborhood H i).val k ⟶ (integral k).obj (normalPair Y) => f x) comp

theorem model_inv_square (i j : RadiusPair H) (h : (neighborhood H i).val⊆(neighborhood H j).val) (k : ℕ)
    (x : (integral k).obj (normalPair Y)) :
    inclusionMap G h k ((model H G good i k).inv x)=(model H G good j k).inv x := by
  let I := model H G good i k
  let J := model H G good j k
  apply (ModuleCat.mono_iff_injective J.hom).mp inferInstance
  rw [model_square]
  have hi : I.hom (I.inv x)=x := congrArg (fun m : (integral k).obj (normalPair Y) ⟶ (integral k).obj (normalPair Y) => m x) I.inv_hom_id
  have hj : J.hom (J.inv x)=x := congrArg (fun m : (integral k).obj (normalPair Y) ⟶ (integral k).obj (normalPair Y) => m x) J.inv_hom_id
  exact hi.trans hj.symm

def readAt (i : RadiusPair H) (k : ℕ) (v : costalk G a k) : (integral k).obj (normalPair Y) :=
  (model H G good i k).hom (v.val (neighborhood H i))

theorem readAt_eq (i j : RadiusPair H) (k : ℕ) (v : costalk G a k) :
    readAt H G good i k v=readAt H G good j k v := by
  obtain ⟨l,sub⟩ := smaller H i j
  let h : (neighborhood H l).val⊆(neighborhood H i).val := fun _ x => (sub x).1
  let g : (neighborhood H l).val⊆(neighborhood H j).val := fun _ x => (sub x).2
  change (model H G good i k).hom (v.val (neighborhood H i))=(model H G good j k).hom (v.val (neighborhood H j))
  rw [← v.property (neighborhood H l) (neighborhood H i) h,← v.property (neighborhood H l) (neighborhood H j) g,
    model_square,model_square]

def send (i : RadiusPair H) {N : Neighborhood a} (h : (neighborhood H i).val⊆N.val) (k : ℕ)
    (x : (integral k).obj (normalPair Y)) : localGroup G N.val k :=
  inclusionMap G h k ((model H G good i k).inv x)

theorem send_eq {N : Neighborhood a} (i j : RadiusPair H) (h : (neighborhood H i).val⊆N.val)
    (g : (neighborhood H j).val⊆N.val) (k : ℕ) (x : (integral k).obj (normalPair Y)) :
    send H G good i h k x=send H G good j g k x := by
  obtain ⟨l,sub⟩ := smaller H i j
  let p : (neighborhood H l).val⊆(neighborhood H i).val := fun _ y => (sub y).1
  let q : (neighborhood H l).val⊆(neighborhood H j).val := fun _ y => (sub y).2
  change inclusionMap G h k ((model H G good i k).inv x)=inclusionMap G g k ((model H G good j k).inv x)
  rw [← model_inv_square H G good l i p,← model_inv_square H G good l j q,
    inclusionMap_comp,inclusionMap_comp]

def extendClass (k : ℕ) (x : (integral k).obj (normalPair Y)) : costalk G a k := by
  let v (N : Neighborhood a) := send H G good (fit H N).val (fit H N).property k x
  refine ⟨v,?_⟩
  intro N M h
  let i := (fit H N).val
  let hN := (fit H N).property
  change inclusionMap G h k (inclusionMap G hN k ((model H G good i k).inv x))=_
  rw [inclusionMap_comp]
  exact send_eq H G good i (fit H M).val (hN.trans h) (fit H M).property k x

theorem extend_at (i : RadiusPair H) (k : ℕ) (x : (integral k).obj (normalPair Y)) :
    (extendClass H G good k x).val (neighborhood H i)=(model H G good i k).inv x := by
  let N := neighborhood H i
  calc
    _=send H G good i (Subset.rfl : N.val⊆N.val) k x :=
      send_eq H G good (fit H N).val i (fit H N).property Subset.rfl k x
    _=_ := inclusionMap_id G N.val k _

/-- The complete neighborhood costalk of the original good-parameter pair,
in every degree. This includes arbitrary neighborhoods outside the chosen
residual chart. -/
def costalkIso (k : ℕ) : costalk G a k ≃+ (integral k).obj (normalPair Y) := by
  let i := (fit H (⟨univ,univ_mem⟩ : Neighborhood a)).val
  exact {
    toFun := readAt H G good i k
    invFun := extendClass H G good k
    left_inv := by
      intro x
      apply Subtype.ext
      funext N
      let j := (fit H N).val
      let h := (fit H N).property
      let E := model H G good j k
      change inclusionMap G h k (E.inv (readAt H G good i k x))=x.val N
      rw [readAt_eq H G good i j]
      have eq : E.inv (E.hom (x.val (neighborhood H j)))=x.val (neighborhood H j) :=
        congrArg (fun m : localGroup G (neighborhood H j).val k ⟶ localGroup G (neighborhood H j).val k =>
          m (x.val (neighborhood H j))) E.hom_inv_id
      exact (congrArg (inclusionMap G h k) eq).trans (x.property _ _ h)
    right_inv := by
      intro x
      change (model H G good i k).hom ((extendClass H G good k x).val (neighborhood H i))=x
      rw [extend_at]
      exact congrArg (fun m : (integral k).obj (normalPair Y) ⟶ (integral k).obj (normalPair Y) => m x)
        (model H G good i k).inv_hom_id
    map_add' := fun x y => (model H G good i k).hom.hom.map_add _ _ }

theorem costalkIso_read (i : RadiusPair H) (k : ℕ) (x : costalk G a k) :
    costalkIso H G good k x=readAt H G good i k x := readAt_eq H G good _ i k x

section Charts

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {K : P → Z} {V : Set P} (J : ResidualCoordinates K a V) (other : ∀ p∈J.chart.source,p∈G ↔ (J.chart p).2≠0)

theorem change_chart (k : ℕ) (x : costalk G a k) :
    costalkIso J G other k x=(integral k).map
      (normalLinear (ResidualChartTransition.normalEquiv H J (ResidualChartTransition.same_actual H J G good other)))
      (costalkIso H G good k x) := by
  let N : Neighborhood a := ⟨univ,univ_mem⟩
  let j := (fit J N).val
  obtain ⟨s,r,hs,hr,box,h,_,all⟩ :=
    ResidualPatchOrientation.cofinal_overlap H J G good other j.hs j.hr j.box N.val N.property
  let i : RadiusPair H := ⟨s,r,hs,hr,box⟩
  let p := neighborhood H i
  let q := neighborhood J j
  rw [costalkIso_read J G other j,costalkIso_read H G good i]
  have equal := congrArg (fun f : localGroup G p.val k ⟶ (integral k).obj (normalPair Z) =>
    f (x.val p)) (all k)
  change (model J G other j k).hom (inclusionMap G h k (x.val p))=
    (integral k).map (normalLinear _) ((model H G good i k).hom (x.val p)) at equal
  have sub : p.val ⊆ q.val := h
  have carried := congrArg (fun v : localGroup G q.val k => (model J G other j k).hom v)
    (x.property p q sub)
  exact carried.symm.trans equal

def orientationIso (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) :
    costalk G a c ≃+ IncidenceOrientation.OrientationLattice (Fin c) Y :=
  (costalkIso H G good c).trans
    (NormalOrientationClass.positiveClassIso pos ((Module.finBasis ℝ Y).reindex (finCongr dim)))

/-- In every actual chart the coordinate model of the same compatible
family is transformed by the orientation action of the original normal
derivative. The sign is permitted to reverse. -/
theorem orientation_natural (c : ℕ) (pos : 0<c) (dY : Module.finrank ℝ Y=c) (dZ : Module.finrank ℝ Z=c)
    (x : costalk G a c) :
    orientationIso J G other c pos dZ x=IncidenceOrientation.transport
      (ResidualChartTransition.normalEquiv H J (ResidualChartTransition.same_actual H J G good other)).toLinearEquiv
      (orientationIso H G good c pos dY x) := by
  let A := ResidualChartTransition.normalEquiv H J (ResidualChartTransition.same_actual H J G good other)
  let bY := (Module.finBasis ℝ Y).reindex (finCongr dY)
  let bZ := (Module.finBasis ℝ Z).reindex (finCongr dZ)
  change NormalOrientationClass.positiveClassIso pos bZ (costalkIso J G other c x)=
    IncidenceOrientation.transport A.toLinearEquiv (NormalOrientationClass.positiveClassIso pos bY (costalkIso H G good c x))
  rw [change_chart H G good J other]
  exact NormalOrientationClass.positive_natural pos bY bZ A _

include H good in
theorem off_degree (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) (k : ℕ) (hk : k≠c) :
    Subsingleton (costalk G a k) := by
  let W := (integral k).obj (normalPair Y)
  have h : 𝟙 W=0 :=
    (NormalHomologyDegrees.original_off Y c pos dim k hk).eq_of_src (𝟙 W) 0
  have trivial (z : W) : z=0 := congrArg (fun f : W ⟶ W => f z) h
  let e := costalkIso H G good k
  exact ⟨fun x y => e.injective ((trivial _).trans (trivial _).symm)⟩

end Charts

#print axioms change_chart
#print axioms orientation_natural
#print axioms off_degree
#print axioms model_inv_square
#print axioms costalkIso
#print axioms costalkIso_read

end CriticalEmbedding.Coefficients.NormalHomologyCostalk
