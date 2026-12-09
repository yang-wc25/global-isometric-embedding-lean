import CriticalEmbedding.Coefficients.MarkedOrientationTransport
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# The original equatorial inclusion after every marking pullback

The equatorial deformation fixes the actual mark. It therefore lifts,
without selecting a local orientation or a sheet, to every space over
the marking space. The lifted small inclusion is the forward map of a
homotopy equivalence. Its maps on the actual singular homology functors
are isomorphisms, naturally in the marking pullback. This includes the
underlying spaces of orientation covers; no untwisting of the global
orientation system is asserted here.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.MarkedHomology

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Classical

universe u v w

section Homology

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]

/-- The isomorphism is induced by the displayed forward map, with the
displayed homotopy inverse on the actual singular chain functor. -/
def homologyIso (e : ContinuousMap.HomotopyEquiv X Y) (R : C) (j : ℕ) :
    (((singularHomologyFunctor C j).obj R).obj (TopCat.of X)) ≅
      (((singularHomologyFunctor C j).obj R).obj (TopCat.of Y)) where
  hom := ((singularHomologyFunctor C j).obj R).map (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor C j).obj R).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    let H := (singularHomologyFunctor C j).obj R
    rw [← H.map_comp]
    obtain ⟨h⟩ := e.left_inv
    have ht : TopCat.Homotopy ((TopCat.ofHom e.toFun) ≫ (TopCat.ofHom e.invFun))
        (𝟙 (TopCat.of X)) := h
    have same : H.map ((TopCat.ofHom e.toFun) ≫ (TopCat.ofHom e.invFun))=H.map (𝟙 (TopCat.of X)) :=
      ht.congr_homologyMap_singularChainComplexFunctor R j
    exact same.trans (H.map_id _)
  inv_hom_id := by
    let H := (singularHomologyFunctor C j).obj R
    rw [← H.map_comp]
    obtain ⟨h⟩ := e.right_inv
    have ht : TopCat.Homotopy ((TopCat.ofHom e.invFun) ≫ (TopCat.ofHom e.toFun))
        (𝟙 (TopCat.of Y)) := h
    have same : H.map ((TopCat.ofHom e.invFun) ≫ (TopCat.ofHom e.toFun))=H.map (𝟙 (TopCat.of Y)) :=
      ht.congr_homologyMap_singularChainComplexFunctor R j
    exact same.trans (H.map_id _)

@[simp] theorem homologyIso_hom (e : ContinuousMap.HomotopyEquiv X Y) (R : C) (j : ℕ) :
    (homologyIso e R j).hom=((singularHomologyFunctor C j).obj R).map (TopCat.ofHom e.toFun) := rfl

@[simp] theorem homologyIso_inv (e : ContinuousMap.HomotopyEquiv X Y) (R : C) (j : ℕ) :
    (homologyIso e R j).inv=((singularHomologyFunctor C j).obj R).map (TopCat.ofHom e.invFun) := rfl

end Homology

end CriticalEmbedding.Coefficients.MarkedHomology

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology Stress
  AngularPolynomial Incidence.OldRows Incidence.FundedGraph MarkedHomology
open scoped Classical Topology InnerProductSpace

universe u v w

variable {n : ℕ} {E V J : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J]
variable (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
  (kernel : Torus (n/20) → Submodule ℝ V)
  (row : Torus (n/20) → OldLine n → V →L[ℝ] ℝ)
  (c : J → Frequency (n/20) →₀ ℂ) (radius : OldLine n → ℝ)

local notation "Mk" => ProjectiveMark (E := E) A
local notation "Inc" => NonpolarIncidence (E := E) A kernel row c radius

variable {O O' O'' : Type w} [TopologicalSpace O] [TopologicalSpace O'] [TopologicalSpace O'']

/-- An arbitrary marking pullback, in particular an orientation cover,
with its literal fiber-product topology. -/
abbrev MarkedPullback (π : C(O,Mk)) :=
  {t : Inc×O // t.1.val.1=π t.2}

local notation "Lift" π => MarkedPullback A kernel row c radius π

def PullbackSmall (π : C(O,Mk)) (t : Lift π) : Prop :=
  Small A kernel row c radius t.val.1

local notation "SmallLift" π => {t : Lift π // PullbackSmall A kernel row c radius π t}

/-- The lifted orbit retains the very same cover point and mark. -/
def pullbackHomotopy (π : C(O,Mk)) (τ : unitInterval) (t : Lift π) : Lift π :=
  ⟨(homotopy A kernel row c radius τ t.val.1,t.val.2),t.property⟩

theorem pullbackHomotopy_cover (π : C(O,Mk)) (τ : unitInterval) (t : Lift π) :
    (pullbackHomotopy A kernel row c radius π τ t).val.2=t.val.2 := rfl

theorem pullbackHomotopy_mark (π : C(O,Mk)) (τ : unitInterval) (t : Lift π) :
    (pullbackHomotopy A kernel row c radius π τ t).val.1.val.1=t.val.1.val.1 := rfl

theorem pullbackHomotopy_continuous (π : C(O,Mk)) :
    Continuous (fun t : unitInterval×Lift π => pullbackHomotopy A kernel row c radius π t.1 t.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_homotopy A kernel row c radius).comp
    (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

theorem pullbackHomotopy_one (π : C(O,Mk)) (t : Lift π) :
    pullbackHomotopy A kernel row c radius π 1 t=t := by
  apply Subtype.ext
  exact Prod.ext (homotopy_one A kernel row c radius t.val.1) rfl

theorem pullbackHomotopy_zero (π : C(O,Mk)) (t : Lift π) :
    PullbackSmall A kernel row c radius π (pullbackHomotopy A kernel row c radius π 0 t) :=
  (homotopy_zero A kernel row c radius t.val.1).2

theorem pullbackHomotopy_small (π : C(O,Mk)) (τ : unitInterval) (t : Lift π)
    (ht : PullbackSmall A kernel row c radius π t) :
    PullbackSmall A kernel row c radius π (pullbackHomotopy A kernel row c radius π τ t) :=
  homotopy_small A kernel row c radius τ t.val.1 ht

/-- The forward map remains the original polynomial-zero inclusion,
after the same arbitrary pullback of the marking space. -/
def pullbackSmallEquiv (π : C(O,Mk)) :
    ContinuousMap.HomotopyEquiv (SmallLift π) (Lift π) where
  toFun := ⟨Subtype.val,continuous_subtype_val⟩
  invFun := ⟨fun t => ⟨pullbackHomotopy A kernel row c radius π 0 t,
      pullbackHomotopy_zero A kernel row c radius π t⟩,
    ((pullbackHomotopy_continuous A kernel row c radius π).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun s => ⟨pullbackHomotopy A kernel row c radius π s.1 s.2.val,
      pullbackHomotopy_small A kernel row c radius π s.1 s.2.val s.2.property⟩
    continuous_toFun := ((pullbackHomotopy_continuous A kernel row c radius π).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun t => Subtype.ext (pullbackHomotopy_one A kernel row c radius π t.val) }⟩
  right_inv := ⟨{
    toFun := fun t => pullbackHomotopy A kernel row c radius π t.1 t.2
    continuous_toFun := pullbackHomotopy_continuous A kernel row c radius π
    map_zero_left := fun _ => rfl
    map_one_left := pullbackHomotopy_one A kernel row c radius π }⟩

@[simp] theorem pullbackSmallEquiv_forward (π : C(O,Mk)) (t : SmallLift π) :
    pullbackSmallEquiv A kernel row c radius π t=t.val := rfl

/-- A morphism over the actual marking space, without any selection of
cover representatives. -/
def pullbackMap (π : C(O,Mk)) (π' : C(O',Mk)) (φ : C(O,O'))
    (overBase : ∀ o,π' (φ o)=π o) : C(Lift π,Lift π') where
  toFun t := ⟨(t.val.1,φ t.val.2),t.property.trans (overBase t.val.2).symm⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (φ.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

def pullbackSmallMap (π : C(O,Mk)) (π' : C(O',Mk)) (φ : C(O,O'))
    (overBase : ∀ o,π' (φ o)=π o) : C(SmallLift π,SmallLift π') where
  toFun t := ⟨pullbackMap A kernel row c radius π π' φ overBase t.val,t.property⟩
  continuous_toFun := ((pullbackMap A kernel row c radius π π' φ overBase).continuous.comp continuous_subtype_val).subtype_mk _

/-- Naturality is pointwise equality throughout the homotopy, including
for each deck transformation of a pulled-back orientation cover. -/
theorem pullbackHomotopy_natural (π : C(O,Mk)) (π' : C(O',Mk)) (φ : C(O,O'))
    (overBase : ∀ o,π' (φ o)=π o) (τ : unitInterval) (t : Lift π) :
    pullbackMap A kernel row c radius π π' φ overBase (pullbackHomotopy A kernel row c radius π τ t)=
      pullbackHomotopy A kernel row c radius π' τ (pullbackMap A kernel row c radius π π' φ overBase t) := rfl

theorem pullbackSmall_forward_natural (π : C(O,Mk)) (π' : C(O',Mk)) (φ : C(O,O'))
    (overBase : ∀ o,π' (φ o)=π o) :
    (pullbackSmallEquiv A kernel row c radius π').toFun.comp
        (pullbackSmallMap A kernel row c radius π π' φ overBase)=
      (pullbackMap A kernel row c radius π π' φ overBase).comp
        (pullbackSmallEquiv A kernel row c radius π).toFun := by
  apply ContinuousMap.ext
  intro t
  rfl

theorem pullbackSmall_inverse_natural (π : C(O,Mk)) (π' : C(O',Mk)) (φ : C(O,O'))
    (overBase : ∀ o,π' (φ o)=π o) :
    (pullbackSmallMap A kernel row c radius π π' φ overBase).comp
        (pullbackSmallEquiv A kernel row c radius π).invFun=
      (pullbackSmallEquiv A kernel row c radius π').invFun.comp
        (pullbackMap A kernel row c radius π π' φ overBase) := by
  apply ContinuousMap.ext
  intro t
  rfl

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]

/-- Actual singular homology of the two pulled-back incidences,
with the forward morphism induced by the original small inclusion. -/
def pullbackHomologyIso (π : C(O,Mk)) (R : C) (j : ℕ) :
    (((singularHomologyFunctor C j).obj R).obj (TopCat.of (SmallLift π))) ≅
      (((singularHomologyFunctor C j).obj R).obj (TopCat.of (Lift π))) :=
  MarkedHomology.homologyIso (pullbackSmallEquiv A kernel row c radius π) R j

theorem pullbackHomology_natural (π : C(O,Mk)) (π' : C(O',Mk)) (φ : C(O,O'))
    (overBase : ∀ o,π' (φ o)=π o) (R : C) (j : ℕ) :
    ((singularHomologyFunctor C j).obj R).map
        (TopCat.ofHom (pullbackSmallMap A kernel row c radius π π' φ overBase)) ≫
        (pullbackHomologyIso A kernel row c radius π' R j).hom =
      (pullbackHomologyIso A kernel row c radius π R j).hom ≫
        ((singularHomologyFunctor C j).obj R).map
          (TopCat.ofHom (pullbackMap A kernel row c radius π π' φ overBase)) := by
  let H := (singularHomologyFunctor C j).obj R
  change H.map _ ≫ H.map _=H.map _ ≫ H.map _
  rw [← H.map_comp,← H.map_comp]
  apply congrArg H.map
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro t
  rfl

/-- The unsheeted original inclusion is also an isomorphism on every
degree of singular homology, prior to exceptional-set deletion. -/
def originalHomologyIso (R : C) (j : ℕ) :
    (((singularHomologyFunctor C j).obj R).obj
      (TopCat.of {x : Inc // Small A kernel row c radius x})) ≅
      (((singularHomologyFunctor C j).obj R).obj (TopCat.of Inc)) :=
  MarkedHomology.homologyIso (small_inclusion_equiv A kernel row c radius) R j

end Homology

#print axioms pullbackSmallEquiv
#print axioms pullbackHomotopy_natural
#print axioms pullbackHomologyIso
#print axioms pullbackHomology_natural
#print axioms originalHomologyIso

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

