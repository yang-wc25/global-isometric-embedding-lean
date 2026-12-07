import CriticalEmbedding.Foundations.Target
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Small topological presentations of the original material spaces

Compactness supplies a finite cover by coordinate-chart sources. The
index of a chart containing a point together with its chart coordinate
determines that point. This applies to the empty manifold as well.
A homeomorphic small model therefore follows for the manifolds in the
prescribed-metric theorem in every universe. Continuous maps, actual
subspaces and homotopies transport by conjugation.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SmallMaterialTopology

open Function Set CategoryTheory TopologicalSpace
open scoped Classical Topology

universe u v w

theorem finiteDimensional_small (V : Type v) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Small.{0} V :=
  small_of_injective (Module.finBasis ℝ V).equivFun.injective

/-- Only finitely many chart labels, and coordinates in the model
space, are needed to distinguish all original material points. -/
theorem compact_charted_small (H : Type v) [TopologicalSpace H] [Small.{0} H]
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] : Small.{0} M := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun a : M => (chartAt H a).source)
    (fun a => (chartAt H a).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source H x⟩)
  have cover (x : M) : ∃ a : s,x∈(chartAt H a.val).source := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨has,hx⟩ := mem_iUnion.mp ha
    exact ⟨⟨a,has⟩,hx⟩
  choose label inside using cover
  let n := Fintype.card s
  let number : s ≃ Fin n := Fintype.equivFin s
  let code (x : M) : Fin n × H := (number (label x),(chartAt H (label x).val) x)
  apply small_of_injective (f := code)
  intro x y e
  have he : label x=label y := number.injective (congrArg Prod.fst e)
  have hxy := congrArg Prod.snd e
  change (chartAt H (label x).val) x=(chartAt H (label y).val) y at hxy
  have hy := inside y
  rw [← he] at hxy hy
  exact (chartAt H (label x).val).injOn (inside x) hy hxy

/-- The universe bound follows from precisely the chart and compactness
assumptions already present in the material theorem. -/
theorem material_small (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M] [CompactSpace M] :
    Small.{0} M := compact_charted_small (E n) M

theorem finite_model_charted_small (H : Type v) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] :
    Small.{0} M := by
  letI : Small.{0} H := finiteDimensional_small H
  exact compact_charted_small H M

structure Presentation (X : Type u) [TopologicalSpace X] where
  space : TopCat.{0}
  homeo : X ≃ₜ space

def ofSmall (X : Type u) [TopologicalSpace X] (h : Small.{0} X) : Presentation X := by
  letI : Small.{0} X := h
  let e := equivShrink.{0} X
  letI : TopologicalSpace (Shrink.{0} X) := TopologicalSpace.induced e.symm inferInstance
  refine ⟨TopCat.of (Shrink.{0} X),⟨e,?_,continuous_induced_dom⟩⟩
  apply continuous_induced_rng.mpr
  simpa only [Function.comp_def,e.symm_apply_apply] using (continuous_id : Continuous (fun x : X => x))

def material (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M] [CompactSpace M] :
    Presentation M := ofSmall M (material_small n M)

def finiteReal (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    Presentation V := ofSmall V (finiteDimensional_small V)

def self (X : Type) [TopologicalSpace X] : Presentation X := ⟨TopCat.of X,Homeomorph.refl X⟩

namespace Presentation

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def pointSet (P : Presentation X) (A : Set X) : Set P.space := P.homeo '' A

theorem mem_pointSet (P : Presentation X) (A : Set X) (x : X) : P.homeo x∈P.pointSet A ↔ x∈A :=
  P.homeo.injective.mem_set_image

def subset (P : Presentation X) (A : Set X) : Presentation A :=
  ⟨TopCat.of (P.pointSet A),P.homeo.image A⟩

def product (P : Presentation X) (Q : Presentation Y) : Presentation (X × Y) :=
  ⟨TopCat.of (P.space × Q.space),P.homeo.prodCongr Q.homeo⟩

def map (P : Presentation X) (Q : Presentation Y) (f : C(X,Y)) : C(P.space,Q.space) :=
  Q.homeo.toContinuousMap.comp (f.comp P.homeo.symm.toContinuousMap)

@[simp] theorem map_at (P : Presentation X) (Q : Presentation Y) (f : C(X,Y)) (x : X) :
    P.map Q f (P.homeo x)=Q.homeo (f x) := by simp [map]

theorem map_comp (P : Presentation X) (Q : Presentation Y) (R : Presentation Z)
    (g : C(Y,Z)) (f : C(X,Y)) : P.map R (g.comp f)=(Q.map R g).comp (P.map Q f) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨y,rfl⟩ := P.homeo.surjective x
  simp only [map_at,ContinuousMap.comp_apply]

@[simp] theorem map_id (P : Presentation X) : P.map P (ContinuousMap.id X)=ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨y,rfl⟩ := P.homeo.surjective x
  simp

def homotopy (P : Presentation X) (Q : Presentation Y) {f g : C(X,Y)} (H : f.Homotopy g) :
    (P.map Q f).Homotopy (P.map Q g) where
  toFun z := Q.homeo (H (z.1,P.homeo.symm z.2))
  continuous_toFun := Q.homeo.continuous.comp (H.continuous.comp
    (continuous_fst.prodMk (P.homeo.symm.continuous.comp continuous_snd)))
  map_zero_left x := by simp [map]
  map_one_left x := by simp [map]

theorem homotopy_at (P : Presentation X) (Q : Presentation Y) {f g : C(X,Y)}
    (H : f.Homotopy g) (t : unitInterval) (x : X) :
    P.homotopy Q H (t,P.homeo x)=Q.homeo (H (t,x)) := by
  change Q.homeo (H (t,P.homeo.symm (P.homeo x)))=_
  rw [P.homeo.symm_apply_apply]

def pair (P : Presentation X) (A : Set X) : TopPair.{0} := TopPair.ofSubset (P.pointSet A)

def subsetMap (P : Presentation X) (Q : Presentation Y) (A : Set X) (B : Set Y)
    (f : C(X,Y)) (h : MapsTo f A B) : C(P.pointSet A,Q.pointSet B) :=
  (P.subset A).map (Q.subset B) ⟨fun x => ⟨f x.1,h x.2⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def pairMap (P : Presentation X) (Q : Presentation Y) (A : Set X) (B : Set Y)
    (f : C(X,Y)) (h : MapsTo f A B) : P.pair A ⟶ Q.pair B :=
  TopPair.ofHom (TopCat.ofHom (P.map Q f)) (TopCat.ofHom (P.subsetMap Q A B f h)) (by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y,rfl⟩ := (P.subset A).homeo.surjective x
    change ((P.subsetMap Q A B f h ((P.subset A).homeo y)) : Q.space)=P.map Q f (P.homeo y.val)
    simp only [subsetMap,map_at]
    rfl)

theorem pairMap_id (P : Presentation X) (A : Set X) :
    P.pairMap P A A (ContinuousMap.id X) (fun _ hx => hx)=𝟙 (P.pair A) := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y,rfl⟩ := (P.subset A).homeo.surjective x
    apply Subtype.ext
    change ((P.subsetMap P A A _ _ ((P.subset A).homeo y)) : P.space)=_
    simp only [subsetMap,map_at]
    rfl
  · apply ConcreteCategory.hom_ext
    intro x
    change P.map P (ContinuousMap.id X) x=x
    rw [map_id]
    rfl

theorem pairMap_comp (P : Presentation X) (Q : Presentation Y) (R : Presentation Z)
    (A : Set X) (B : Set Y) (D : Set Z) (f : C(X,Y)) (g : C(Y,Z))
    (hf : MapsTo f A B) (hg : MapsTo g B D) :
    P.pairMap R A D (g.comp f) (hg.comp hf)=P.pairMap Q A B f hf ≫ Q.pairMap R B D g hg := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y,rfl⟩ := (P.subset A).homeo.surjective x
    apply Subtype.ext
    change ((P.subsetMap R A D _ _ ((P.subset A).homeo y)) : R.space)=
      (Q.subsetMap R B D g hg (P.subsetMap Q A B f hf ((P.subset A).homeo y)) : R.space)
    simp only [subsetMap,map_at]
    rfl
  · apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun (map_comp P Q R g f) x

/-- Conjugation preserves a prescribed deck involution and every square
over it, so signed chains use precisely the same original action. -/
theorem map_involution (P : Presentation X) (τ : C(X,X)) (hτ : Involutive τ) :
    Involutive (P.map P τ) := by
  intro x
  obtain ⟨y,rfl⟩ := P.homeo.surjective x
  rw [map_at,map_at,hτ]

theorem map_equivariant (P : Presentation X) (Q : Presentation Y) (τ : C(X,X)) (σ : C(Y,Y))
    (f : C(X,Y)) (h : ∀ x,f (τ x)=σ (f x)) (x : P.space) :
    P.map Q f (P.map P τ x)=Q.map Q σ (P.map Q f x) := by
  obtain ⟨y,rfl⟩ := P.homeo.surjective x
  rw [map_at,map_at,map_at,map_at,h]

end Presentation

#print axioms material_small
#print axioms material
#print axioms Presentation.pairMap_comp
#print axioms Presentation.map_equivariant

end CriticalEmbedding.Coefficients.SmallMaterialTopology
