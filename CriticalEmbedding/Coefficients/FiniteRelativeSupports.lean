import CriticalEmbedding.Coefficients.RelativeSmallChains

/-!
# Finite support for relative classes and their actual fillings

Every relative cycle over an arbitrary open cover comes from a finite
union of members. Every actual ambient filling becomes a filling in a
larger finite union. The empty finite union is retained, so no inhabited
index set or nonempty ambient space is imposed. These statements concern
the same integral relative classes and the same inclusion maps.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FiniteRelativeSupports

open CategoryTheory Set Function
open SingularSubdivision.Realization SingularSubdivision.SmallChains TwoOpenExcision
open scoped Classical

variable {X Y : TopCat.{0}} {J : Type*} {k : ℕ}

def finiteUnion (U : J → Set X) (F : Finset J) : Set X := fun x => ∃ j∈F,x∈U j

theorem finiteUnion_mono (U : J → Set X) {F G : Finset J} (h : F⊆G) : finiteUnion U F⊆finiteUnion U G := by
  rintro x ⟨j,hj,hx⟩
  exact ⟨j,h hj,hx⟩

theorem finiteUnion_open (U : J → Set X) (hU : ∀ j,IsOpen (U j)) (F : Finset J) :
    IsOpen (finiteUnion U F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨j,hj,hx⟩
  exact Filter.mem_of_superset ((hU j).mem_nhds hx) (fun y hy => ⟨j,hj,hy⟩)

theorem finiteUnion_empty (U : J → Set X) : finiteUnion U ∅=∅ := by
  ext x
  change (∃ j,j∈(∅ : Finset J) ∧ x∈U j) ↔ False
  simp

theorem finiteUnion_union (U : J → Set X) (F G : Finset J) :
    finiteUnion U (F∪G)=finiteUnion U F∪finiteUnion U G := by
  ext x
  change (∃ j,j∈F∪G ∧ x∈U j) ↔ (∃ j,j∈F ∧ x∈U j) ∨ (∃ j,j∈G ∧ x∈U j)
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨j,(hj|hj),hx⟩
    · exact Or.inl ⟨j,hj,hx⟩
    · exact Or.inr ⟨j,hj,hx⟩
  · rintro (⟨j,hj,hx⟩|⟨j,hj,hx⟩)
    · exact ⟨j,Or.inl hj,hx⟩
    · exact ⟨j,Or.inr hj,hx⟩

theorem finiteUnion_mapsTo (f : X ⟶ Y) (U : J → Set X) (V : J → Set Y)
    (h : ∀ j,MapsTo f (U j) (V j)) (F : Finset J) : MapsTo f (finiteUnion U F) (finiteUnion V F) := by
  rintro x ⟨j,hj,hx⟩
  exact ⟨j,hj,h j hx⟩

/-- Only the finite support of the original integral chain is used. -/
theorem small_finite_support (U : J → Set X) (c : SingularChain X k) (hc : c∈small X U k) :
    ∃ F : Finset J,c∈inside X (finiteUnion U F) k := by
  let chooseMember : {σ : Simplex X k // σ∈c.support} → J := fun σ => (hc σ.property).choose
  let F := c.support.attach.image chooseMember
  refine ⟨F,?_⟩
  intro σ hσ x hx
  refine ⟨chooseMember ⟨σ,hσ⟩,Finset.mem_image.mpr ⟨⟨σ,hσ⟩,Finset.mem_attach _ _,rfl⟩,?_⟩
  exact (hc hσ).choose_spec hx

theorem relative_representative (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j)
    (c : SingularChain X k) (dc : outgoing X k c∈inside X A (k-1)) :
    ∃ F : Finset J,∃ s∈inside X (finiteUnion U F) k,
      outgoing X k s∈inside X (finiteUnion U F∩A) (k-1) ∧
      ∃ b : SingularChain X (k+1),∃ a∈inside X A k,c-s=differential X k b+a := by
  obtain ⟨s,hs,ds,b,hb⟩ := RelativeSmallChains.relative_representative U A hU cover c dc
  obtain ⟨F,hF⟩ := small_finite_support U s hs
  refine ⟨F,s,hF,?_,b,c-s-differential X k b,hb,by abel⟩
  rw [in_inter]
  exact ⟨outgoing_inside hF,ds⟩

theorem refined_filling_error (N : ℕ) (c : SingularChain X k) (b : SingularChain X (k+1)) :
    differential X k (refineChain X N (k+1) b+deformation X N k c)-c=
      refineChain X N k (differential X k b-c)-correction X N k c := by
  rw [map_add,refineChain_boundary,map_sub]
  calc
    refineChain X N k (differential X k b)+differential X k (deformation X N k c)-c=
        refineChain X N k (differential X k b)+differential X k (deformation X N k c)-
          (refineChain X N k c+differential X k (deformation X N k c)+correction X N k c) :=
      congrArg (fun q => refineChain X N k (differential X k b)+differential X k (deformation X N k c)-q)
        (decomposition X N k c)
    _ = _ := by abel

/-- The original finite support is preserved by enlarging the finite
union, and the error lies in its actual intersection with A. -/
theorem relative_filling (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (F : Finset J)
    (c : SingularChain X k) (hc : c∈inside X (finiteUnion U F) k)
    (dc : outgoing X k c∈inside X A (k-1)) (b : SingularChain X (k+1))
    (hb : differential X k b-c∈inside X A k) :
    ∃ G : Finset J,F⊆G ∧ ∃ a∈inside X (finiteUnion U G) (k+1),
      differential X k a-c∈inside X (finiteUnion U G∩A) k := by
  obtain ⟨N,hN⟩ := small_at_common_depth X U hU cover b
  obtain ⟨F',hF'⟩ := small_finite_support U (refineChain X N (k+1) b) (hN N le_rfl)
  let G := F∪F'
  have fg : F⊆G := Finset.subset_union_left
  have f'g : F'⊆G := Finset.subset_union_right
  let a := refineChain X N (k+1) b+deformation X N k c
  have ha : a∈inside X (finiteUnion U G) (k+1) :=
    (inside X (finiteUnion U G) (k+1)).add_mem
      (in_mono (finiteUnion_mono U f'g) hF')
      (in_mono (finiteUnion_mono U fg) (deformation_inside N hc))
  refine ⟨G,fg,a,ha,?_⟩
  rw [in_inter]
  refine ⟨(inside X (finiteUnion U G) k).sub_mem (differential_inside ha)
    (in_mono (finiteUnion_mono U fg) hc),?_⟩
  change differential X k (refineChain X N (k+1) b+deformation X N k c)-c∈inside X A k
  rw [refined_filling_error]
  exact (inside X A k).sub_mem (refine_inside N hb) (correction_inside N dc)

def includeClasses (U : J → Set X) (A : Set X) (F : Finset J) (k : ℕ) :
    Group X (finiteUnion U F) (finiteUnion U F∩A) k →ₗ[ℤ] Group X univ A k :=
  RelativeExcision.classMove (subset_univ _) inter_subset_right k

def transitionClasses (U : J → Set X) (A : Set X) {F G : Finset J} (h : F⊆G) (k : ℕ) :
    Group X (finiteUnion U F) (finiteUnion U F∩A) k →ₗ[ℤ]
      Group X (finiteUnion U G) (finiteUnion U G∩A) k :=
  RelativeExcision.classMove (finiteUnion_mono U h)
    (show finiteUnion U F∩A⊆finiteUnion U G∩A from
      fun _ hx => ⟨finiteUnion_mono U h hx.1,hx.2⟩) k

theorem include_transition (U : J → Set X) (A : Set X) {F G : Finset J} (h : F⊆G) (k : ℕ) :
    (includeClasses U A G k).comp (transitionClasses U A h k)=includeClasses U A F k := by
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (cycleBoundaries X (finiteUnion U F) (finiteUnion U F∩A) k).mkQ_surjective q
  rfl

/-- Every original relative class comes from one finite union, through
the actual chain inclusion on that union. -/
theorem classes_finite_support (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (k : ℕ) (q : Group X univ A k) :
    ∃ F : Finset J,∃ r : Group X (finiteUnion U F) (finiteUnion U F∩A) k,includeClasses U A F k r=q := by
  obtain ⟨c,rfl⟩ := (cycleBoundaries X univ A k).mkQ_surjective q
  obtain ⟨F,s,hs,ds,b,a,ha,eq⟩ := relative_representative U A hU cover c.val c.property.2
  let s' : cycles X (finiteUnion U F) (finiteUnion U F∩A) k := ⟨s,hs,ds⟩
  refine ⟨F,(cycleBoundaries X (finiteUnion U F) (finiteUnion U F∩A) k).mkQ s',?_⟩
  change (cycleBoundaries X univ A k).mkQ
      (RelativeExcision.cycleMove (subset_univ _) inter_subset_right k s')=(cycleBoundaries X univ A k).mkQ c
  apply (Submodule.Quotient.eq _).mpr
  change s-c.val∈boundaries X univ A k
  have hb : c.val-s∈boundaries X univ A k :=
    (mem_boundaries univ A _).mpr ⟨b,in_univ X _ _,a,ha,eq.symm⟩
  have hn := (boundaries X univ A k).neg_mem hb
  simpa only [neg_sub] using hn

/-- A class killed in the ambient pair is killed after one finite
enlargement. This is the injectivity half needed for infinite covers. -/
theorem zero_after_finite_enlargement (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (k : ℕ) (F : Finset J)
    (q : Group X (finiteUnion U F) (finiteUnion U F∩A) k) (hq : includeClasses U A F k q=0) :
    ∃ G : Finset J,∃ h : F⊆G,transitionClasses U A h k q=0 := by
  obtain ⟨c,rfl⟩ := (cycleBoundaries X (finiteUnion U F) (finiteUnion U F∩A) k).mkQ_surjective q
  change (cycleBoundaries X univ A k).mkQ
    (RelativeExcision.cycleMove (subset_univ _) inter_subset_right k c)=0 at hq
  have hv' := (Submodule.Quotient.mk_eq_zero (cycleBoundaries X univ A k)).mp hq
  have hv : c.val∈boundaries X univ A k := hv'
  obtain ⟨b,_,v,hv,eq⟩ := (mem_boundaries univ A _).mp hv
  have err : differential X k b-c.val∈inside X A k := by
    have h := (inside X A k).neg_mem hv
    have e : differential X k b-c.val= -v := by rw [← eq]; abel
    rw [e]
    exact h
  obtain ⟨G,h,a,ha,ea⟩ := relative_filling U A hU cover F c.val c.property.1
    (in_mono inter_subset_right c.property.2) b err
  refine ⟨G,h,?_⟩
  change (cycleBoundaries X (finiteUnion U G) (finiteUnion U G∩A) k).mkQ
    (RelativeExcision.cycleMove (finiteUnion_mono U h)
      (show finiteUnion U F∩A⊆finiteUnion U G∩A from
        fun _ hx => ⟨finiteUnion_mono U h hx.1,hx.2⟩) k c)=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change c.val∈boundaries X (finiteUnion U G) (finiteUnion U G∩A) k
  refine (mem_boundaries _ _ _).mpr ⟨a,ha,c.val-differential X k a,?_,by abel⟩
  have h := (inside X (finiteUnion U G∩A) k).neg_mem ea
  simpa only [neg_sub] using h

#print axioms small_finite_support
#print axioms relative_representative
#print axioms relative_filling
#print axioms classes_finite_support
#print axioms zero_after_finite_enlargement

end CriticalEmbedding.Coefficients.FiniteRelativeSupports
