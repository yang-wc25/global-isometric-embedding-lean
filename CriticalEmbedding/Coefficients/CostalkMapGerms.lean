import CriticalEmbedding.Coefficients.NormalHomologyCostalk

/-!
# Maps of the normal homology costalk induced by genuine germs

For a continuous germ of the ambient map, restrict a source neighborhood
to the preimage of a given target neighborhood. Compatibility of the
relative classes makes the map independent of that restriction and of
the chosen representative of the germ. Consequently local homeomorphisms
preserving the good subspaces act on the complete original costalks.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.CostalkMapGerms

open CategoryTheory Set Function Filter
open NormalHomologyCostalk LocalRelativeHomology
open scoped Classical Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z} {G : Set X} {H : Set Y} {K : Set Z}

/-- One representative of a continuous germ of pairs. Continuity and
preservation of good points are required only on its domain. -/
structure Germ (G : Set X) (H : Set Y) (x : X) (y : Y) where
  f : X → Y
  domain : Set X
  near : domain∈𝓝 x
  continuousOn : ContinuousOn f domain
  center : f x=y
  preserves : ∀ p∈domain,p∈G → f p∈H

namespace Germ

variable (f : Germ G H x y)

theorem tendsto : Tendsto f.f (𝓝 x) (𝓝 y) := by
  simpa only [f.center] using (f.continuousOn.continuousAt f.near).tendsto

def pre (N : Neighborhood y) : Neighborhood x :=
  ⟨f.domain ∩ f.f ⁻¹' N.val,inter_mem f.near (f.tendsto N.property)⟩

def subsetMap {A : Set X} {B : Set Y} (inside : A⊆f.domain) (hit : MapsTo f.f A B) : C(A,B) :=
  ⟨fun p => ⟨f.f p.val,hit p.property⟩,(f.continuousOn.comp_continuous continuous_subtype_val
    (fun p : A => inside p.property)).subtype_mk (fun p : A => hit p.property)⟩

def pairMap {A : Set X} {B : Set Y} (inside : A⊆f.domain) (hit : MapsTo f.f A B) :
    neighborhoodPair G A ⟶ neighborhoodPair H B := by
  let F := f.subsetMap inside hit
  exact TopPair.ofHom (TopCat.ofHom F) (TopCat.ofHom
    ⟨fun p => ⟨F p.val,f.preserves _ (inside p.val.property) p.property⟩,
      (F.continuous.comp continuous_subtype_val).subtype_mk
        (fun p : {q : A // q.val ∈ G} => f.preserves _ (inside p.val.property) p.property)⟩) rfl

theorem natural {A V : Set X} {B W : Set Y} (a : A⊆V) (b : B⊆W)
    (v : V⊆f.domain) (hitV : MapsTo f.f V W) (hitA : MapsTo f.f A B) :
    includePair G a ≫ f.pairMap v hitV=f.pairMap (a.trans v) hitA ≫ includePair H b := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl

def prePair (N : Neighborhood y) : neighborhoodPair G (f.pre N).val ⟶ neighborhoodPair H N.val :=
  f.pairMap inter_subset_left (fun _ h => h.2)

def inTarget (k : ℕ) (v : costalk G x k) (N : Neighborhood y) : localGroup H N.val k :=
  (integral k).map (f.prePair N) (v.val (f.pre N))

/-- Any smaller original source neighborhood mapping into the requested
target neighborhood yields exactly the same pushed class. -/
theorem inTarget_on (k : ℕ) (v : costalk G x k) (N : Neighborhood y) (A : Neighborhood x)
    (inside : A.val⊆f.domain) (hit : MapsTo f.f A.val N.val) :
    f.inTarget k v N=(integral k).map (f.pairMap inside hit) (v.val A) := by
  let a : A.val⊆(f.pre N).val := fun _ h => ⟨inside h,hit h⟩
  have eq : includePair G a ≫ f.prePair N=f.pairMap inside hit := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl
  have h := congrArg (fun m : localGroup G A.val k ⟶ localGroup H N.val k => m (v.val A))
    ((integral k).congr_map eq)
  rw [(integral k).map_comp] at h
  change (integral k).map (f.prePair N) (inclusionMap G a k (v.val A))=_ at h
  have carried := congrArg (fun w : localGroup G (f.pre N).val k =>
    (integral k).map (f.prePair N) w) (v.property A (f.pre N) a)
  exact carried.symm.trans h

def push (k : ℕ) : costalk G x k →+ costalk H y k where
  toFun v := ⟨f.inTarget k v,by
    intro N M b
    let A := f.pre N
    have inside : A.val⊆f.domain := inter_subset_left
    have hitN : MapsTo f.f A.val N.val := fun _ h => h.2
    have hitM : MapsTo f.f A.val M.val := fun _ h => b h.2
    rw [f.inTarget_on k v M A inside hitM]
    have eq : f.prePair N ≫ includePair H b=f.pairMap inside hitM := by
      apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl
    have comm := (integral k).congr_map eq
    rw [(integral k).map_comp] at comm
    exact congrArg (fun m : localGroup G A.val k ⟶ localGroup H M.val k => m (v.val A)) comm⟩
  map_zero' := by apply Subtype.ext; funext N; exact map_zero ((integral k).map (f.prePair N)).hom
  map_add' v w := by apply Subtype.ext; funext N; exact map_add ((integral k).map (f.prePair N)).hom _ _

def ident (G : Set X) (a : X) : Germ G G a a where
  f := id
  domain := univ
  near := univ_mem
  continuousOn := continuous_id.continuousOn
  center := rfl
  preserves := fun _ _ h => h

theorem push_id (G : Set X) (a : X) (k : ℕ) (v : costalk G a k) : (ident G a).push k v=v := by
  apply Subtype.ext
  funext N
  let f := ident G a
  have hit : MapsTo f.f N.val N.val := fun _ h => h
  change f.inTarget k v N=v.val N
  rw [f.inTarget_on k v N N (subset_univ _) hit]
  have eq : f.pairMap (subset_univ N.val) hit=𝟙 (neighborhoodPair G N.val) := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl
  rw [eq,(integral k).map_id] <;> rfl

theorem equal_on (g : Germ G H x y) (same : f.f =ᶠ[𝓝 x] g.f) (k : ℕ) (v : costalk G x k) : f.push k v=g.push k v := by
  apply Subtype.ext
  funext N
  let A : Neighborhood x := ⟨(f.pre N).val∩(g.pre N).val∩{p | f.f p=g.f p},inter_mem (inter_mem (f.pre N).property (g.pre N).property) same⟩
  have hf : A.val⊆f.domain := fun _ h => h.1.1.1
  have hg : A.val⊆g.domain := fun _ h => h.1.2.1
  have fN : MapsTo f.f A.val N.val := fun _ h => h.1.1.2
  have gN : MapsTo g.f A.val N.val := fun _ h => h.1.2.2
  have eq : f.pairMap hf fN=g.pairMap hg gN := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      intro p
      exact Subtype.ext (Subtype.ext p.val.property.2)
    · apply TopCat.ext
      intro p
      exact Subtype.ext p.property.2
  change f.inTarget k v N=g.inTarget k v N
  rw [f.inTarget_on k v N A hf fN,g.inTarget_on k v N A hg gN,eq]

def trans (g : Germ H K y z) : Germ G K x z where
  f := g.f ∘ f.f
  domain := f.domain∩f.f ⁻¹' g.domain
  near := inter_mem f.near (f.tendsto g.near)
  continuousOn := g.continuousOn.comp (f.continuousOn.mono inter_subset_left) (fun _ h => h.2)
  center := by change g.f (f.f x)=z; rw [f.center,g.center]
  preserves := fun p hp h => g.preserves _ hp.2 (f.preserves _ hp.1 h)

theorem push_trans (g : Germ H K y z) (k : ℕ) (v : costalk G x k) :
    (f.trans g).push k v=g.push k (f.push k v) := by
  apply Subtype.ext
  funext N
  let D := g.pre N
  let A := f.pre D
  have inside : A.val⊆(f.trans g).domain := fun _ h => ⟨h.1,h.2.1⟩
  have hit : MapsTo (f.trans g).f A.val N.val := fun _ h => h.2.2
  have eq : f.prePair D ≫ g.prePair N=(f.trans g).pairMap inside hit := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl
  change (f.trans g).inTarget k v N=(integral k).map (g.prePair N) ((integral k).map (f.prePair D) (v.val A))
  rw [(f.trans g).inTarget_on k v N A inside hit]
  have law := (integral k).congr_map eq
  rw [(integral k).map_comp] at law
  exact (congrArg (fun m : localGroup G A.val k ⟶ localGroup K N.val k => m (v.val A)) law).symm

end Germ

/-- Homeomorphic germs of original pairs induce mutually inverse maps
of all compatible relative homology classes. -/
def germIso (f : Germ G H x y) (g : Germ H G y x)
    (left : g.f ∘ f.f =ᶠ[𝓝 x] id) (right : f.f ∘ g.f =ᶠ[𝓝 y] id) (k : ℕ) :
    costalk G x k ≃+ costalk H y k where
  toFun := f.push k
  invFun := g.push k
  left_inv v := by
    change g.push k (f.push k v)=v
    rw [← f.push_trans g k,(f.trans g).equal_on (Germ.ident G x) left k,Germ.push_id]
  right_inv v := by
    change f.push k (g.push k v)=v
    rw [← g.push_trans f k,(g.trans f).equal_on (Germ.ident H y) right k,Germ.push_id]
  map_add' := (f.push k).map_add

#print axioms Germ.push
#print axioms Germ.equal_on
#print axioms Germ.push_trans
#print axioms germIso

end CriticalEmbedding.Coefficients.CostalkMapGerms
