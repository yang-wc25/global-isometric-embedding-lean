import CriticalEmbedding.Coefficients.NormalSimplexChains
import CriticalEmbedding.Coefficients.SignedNormalChainComparison
import CriticalEmbedding.Coefficients.IntegralOrientationCover
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Original signed product chains in a normal coordinate patch

In a cover chart the lift of a simplex has a single integer orientation
sign. Forget the lift with this coefficient, then take the already chosen
normal product chain. The output belongs to the actual relative complex.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.LocalSignedNormalProduct

open CategoryTheory CategoryTheory.Limits Function Set
open SingularSubdivision SingularSubdivision.Realization SignedSingular SingularChainComparison
open NormalChains IntegralOrientationCover SignedNormalChainComparison
open LocalRelativeHomology NormalProductPatches NormalDisk
open scoped Classical Topology BigOperators Simplicial

variable {X B : TopCat.{0}} (τ : X ⟶ X) (p : X ⟶ B) (χ : C(X,Sheet))
  (overBase : ∀ x,p (τ x)=p x) (opposite : ∀ x,χ (τ x)=flip (χ x))

def weight {k : ℕ} (σ : Simplex X k) : ℤ :=
  (χ (TopCat.toSSetObjEquiv X _ σ (.single (0 : Fin (k+1))))).val

theorem weight_at {k : ℕ} (σ : Simplex X k) (v : Domain k) :
    weight χ σ=(χ (TopCat.toSSetObjEquiv X _ σ v)).val := by
  let slide := standardContraction k
  let z : unitInterval → ℤ := fun t => (χ (TopCat.toSSetObjEquiv X _ σ (slide (t,v)))).val
  have co : Continuous z := continuous_subtype_val.comp (χ.continuous.comp
    ((TopCat.toSSetObjEquiv X _ σ).continuous.comp (slide.continuous.comp (continuous_id.prodMk continuous_const))))
  have h := ((IsLocallyConstant.iff_continuous z).mpr co).apply_eq_of_preconnectedSpace 0 1
  change (χ (TopCat.toSSetObjEquiv X _ σ (slide (0,v)))).val=(χ (TopCat.toSSetObjEquiv X _ σ (slide (1,v)))).val at h
  let readAt (u : Domain k) := (χ (TopCat.toSSetObjEquiv X _ σ u)).val
  have atZero : slide (0,v) = (Convexity.StdSimplex.single (0 : Fin (k+1)) : Domain k) :=
    slide.map_zero_left v
  have atOne : slide (1,v) = v := slide.map_one_left v
  exact (congrArg readAt atZero).symm.trans (h.trans (congrArg readAt atOne))

theorem weight_face {k : ℕ} (σ : Simplex X (k+1)) (i : Fin (k+2)) :
    weight χ ((TopCat.toSSet.obj X).δ i σ)=weight χ σ := by
  let u : Domain k := .single (0 : Fin (k+1))
  change (χ (TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).δ i σ) u)).val=_
  rw [singular_coface]
  exact (weight_at χ σ _).symm

def weighted (k : ℕ) : SingularChain X k →ₗ[ℤ] SingularChain B k :=
  Finsupp.linearCombination ℤ (fun σ => weight χ σ • atom (post p σ))

theorem weighted_atom {k : ℕ} (σ : Simplex X k) :
    weighted p χ k (atom σ)=weight χ σ • atom (post p σ) := by simp [weighted,atom]

include overBase opposite in
theorem weighted_odd {k : ℕ} (x : SingularChain X k) :
    weighted p χ k (push τ k x)= -weighted p χ k x := by
  refine on_atoms ((weighted p χ k).comp (push τ k)) (-(weighted p χ k)) ?_ x
  intro σ
  change weighted p χ k (push τ k (atom σ))= -(weighted p χ k (atom σ))
  rw [push_atom,weighted_atom,weighted_atom,post_comp,show τ ≫ p=p from TopCat.ext overBase]
  have neg : weight χ (post τ σ)= -(weight χ σ) := by
    unfold weight
    rw [post_map]
    change (χ (τ _)).val=_
    rw [opposite]
    rfl
  rw [neg,neg_smul]

def forget (k : ℕ) : ChainGroup τ k →ₗ[ℤ] SingularChain B k :=
  (SignedCoinvariant.relation (push τ k)).liftQ (weighted p χ k) (by
    rintro _ ⟨x,rfl⟩
    change weighted p χ k (push τ k x+x)=0
    rw [map_add,weighted_odd τ p χ overBase opposite,neg_add_cancel])

theorem forget_projection (k : ℕ) (v : SingularChain X k) :
    forget τ p χ overBase opposite k (SignedSingular.projection τ k v)=weighted p χ k v := rfl

theorem weighted_boundary (k : ℕ) (x : SingularChain X (k+1)) :
    differential B k (weighted p χ (k+1) x)=weighted p χ k (differential X k x) := by
  refine on_atoms ((differential B k).comp (weighted p χ (k+1)))
    ((weighted p χ k).comp (differential X k)) ?_ x
  intro σ
  change differential B k (weighted p χ (k+1) (atom σ))=weighted p χ k (differential X k (atom σ))
  rw [weighted_atom,map_zsmul,differential_atom,differential_atom,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,weighted_atom,weight_face,post_face]
  exact smul_comm _ _ _

theorem forget_boundary (k : ℕ) (v : ChainGroup τ (k+1)) :
    differential B k (forget τ p χ overBase opposite (k+1) v)=
      forget τ p χ overBase opposite k (SignedSingular.boundary τ k v) := by
  obtain ⟨x,rfl⟩ := projection_surjective τ (k+1) v
  rw [boundary_project,forget_projection,forget_projection,weighted_boundary]

variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
  (h : Group (normalPair Y) c)

def product : Operator τ c (NormalTube Y B) where
  value k := (lift Y c k (fundamental Y c pos dim h k) B).comp (forget τ p χ overBase opposite k)
  zero_cycle v := first_closed Y c h B _
  boundary k v := by
    change (SingularChainComparison.relative (NormalTube Y B)).d (c+k+1) (c+k)
      (lift Y c (k+1) (fundamental Y c pos dim h (k+1)) B _)=
        lift Y c k (fundamental Y c pos dim h k) B _
    rw [product_chain_boundary,forget_boundary]

/-- The actual projection of a zero simplex reads its given integral
normal class with its own sheet sign. -/
theorem product_vertex_read (σ : Simplex X 0) :
    (integral c).map (NormalProductPatches.projection B (deletedNormal Y))
      (classOf (NormalTube Y B) c (atVertex (product τ p χ overBase opposite Y c pos dim h) σ))=
        weight χ σ • h := by
  let z := atVertex (product τ p χ overBase opposite Y c pos dim h) σ
  let m := NormalProductPatches.projection B (deletedNormal Y)
  have rep : send m c z=weight χ σ • representative h := by
    apply Subtype.ext
    change (relativeMap m).f c (lift Y c 0 (firstCycle Y c h).val B (weighted p χ 0 (atom σ)))=_
    rw [weighted_atom,map_zsmul,map_zsmul,project_first]
    first
    | rfl
    | exact (int_smul_eq_zsmul ((SingularChainComparison.relative (normalPair Y)).X c).isModule
        (weight χ σ) (representative h).val).symm
  rw [← classOf_send]
  change classOf (normalPair Y) c (send m c z)=_
  rw [rep,signed_read]

#print axioms forget_boundary
#print axioms product_vertex_read

end CriticalEmbedding.Coefficients.LocalSignedNormalProduct
