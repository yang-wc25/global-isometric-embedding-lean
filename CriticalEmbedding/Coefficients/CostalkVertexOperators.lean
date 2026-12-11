import CriticalEmbedding.Coefficients.CostalkFlagProducts
import CriticalEmbedding.Coefficients.LocalSignedNormalProduct

/-! A normal rectangle has one integral homology group in the normal
degree. Evaluate each actual sheet in that group and lift its integer
coordinate using one actual relative cycle. The endpoint formula for
a one-simplex holds because the integer read is locally constant on
the whole sheet domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.CostalkVertexOperators

open CategoryTheory CategoryTheory.Limits Function Filter Set
open NormalChains LocalRelativeHomology SingularChainComparison SignedSingular
  SingularSubdivision.Realization SignedNormalChainComparison CostalkFlagProducts
  NormalHomologyCostalk SingularSubdivision
open scoped Classical BigOperators Topology Simplicial

variable {X : TopCat.{0}} (τ : X ⟶ X) (χ : C(X,ℤ)) (anti : ∀ x,χ (τ x)= -χ x)

def integerAt {k : ℕ} (σ : Simplex X k) : ℤ :=
  χ (TopCat.toSSetObjEquiv X _ σ (.single (0 : Fin (k+1))))

theorem integer_at {k : ℕ} (σ : Simplex X k) (u : SingularSubdivision.Domain k) :
    integerAt χ σ=χ (TopCat.toSSetObjEquiv X _ σ u) := by
  let h := standardContraction k
  let z : unitInterval → ℤ := fun t => χ (TopCat.toSSetObjEquiv X _ σ (h (t,u)))
  have cont : Continuous z := χ.continuous.comp ((TopCat.toSSetObjEquiv X _ σ).continuous.comp
    (h.continuous.comp (continuous_id.prodMk continuous_const)))
  have eq := ((IsLocallyConstant.iff_continuous z).mpr cont).apply_eq_of_preconnectedSpace 0 1
  change χ (TopCat.toSSetObjEquiv X _ σ (h (0,u)))=χ (TopCat.toSSetObjEquiv X _ σ (h (1,u))) at eq
  let evalAt (w : SingularSubdivision.Domain k) := χ (TopCat.toSSetObjEquiv X _ σ w)
  have h0 : h (0,u) = (Convexity.StdSimplex.single (0 : Fin (k+1)) : SingularSubdivision.Domain k) :=
    h.map_zero_left u
  have h1 : h (1,u) = u := h.map_one_left u
  exact (congrArg evalAt h0).symm.trans (eq.trans (congrArg evalAt h1))

theorem integer_face {k : ℕ} (σ : Simplex X (k+1)) (i : Fin (k+2)) :
    integerAt χ ((TopCat.toSSet.obj X).δ i σ)=integerAt χ σ := by
  let v : SingularSubdivision.Domain k := .single (0 : Fin (k+1))
  change χ (TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).δ i σ) v)=_
  rw [singular_coface]
  exact (integer_at χ σ _).symm

def ordinary : SingularChain X 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (integerAt χ)

theorem ordinary_atom (σ : Simplex X 0) : ordinary χ (atom σ)=integerAt χ σ := by simp [ordinary,atom]

include anti in
theorem ordinary_neg (a : SingularChain X 0) : ordinary χ (push τ 0 a)= -ordinary χ a := by
  refine on_atoms ((ordinary χ).comp (push τ 0)) (-(ordinary χ)) ?_ a
  intro σ
  change ordinary χ (push τ 0 (atom σ))= -ordinary χ (atom σ)
  rw [push_atom,ordinary_atom,ordinary_atom]
  unfold integerAt
  rw [post_map]
  exact anti (TopCat.toSSetObjEquiv X _ σ (.single (0 : Fin 1)))

def signed : ChainGroup τ 0 →ₗ[ℤ] ℤ :=
  (SignedCoinvariant.relation (push τ 0)).liftQ (ordinary χ) (by
    rintro y ⟨a,rfl⟩
    change ordinary χ (push τ 0 a+a)=0
    rw [map_add,ordinary_neg τ χ anti,neg_add_cancel])

theorem signed_vertex (σ : Simplex X 0) : signed τ χ anti (projection τ 0 (atom σ))=χ (vertexPoint σ) :=
  ordinary_atom χ σ

theorem signed_boundary (y : ChainGroup τ 1) : signed τ χ anti (boundary τ 0 y)=0 := by
  have vanish : (ordinary χ).comp (differential X 0)=0 := by
    apply LinearMap.ext
    intro a
    refine on_atoms ((ordinary χ).comp (differential X 0)) 0 ?_ a
    intro σ
    change ordinary χ (differential X 0 (atom σ))=0
    simp only [differential_atom,map_sum,map_zsmul,ordinary_atom,integer_face,Fin.sum_univ_two,
      Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,add_neg_cancel]
  obtain ⟨a,rfl⟩ := projection_surjective τ 1 y
  rw [boundary_project]
  exact DFunLike.congr_fun vanish a

variable {P : TopPair.{0}} {c : ℕ} (z : Group P c)

private def atZero : ChainGroup τ 0 →ₗ[ℤ] (relative P).X c where
  toFun a := signed τ χ anti a • (representative z).val
  map_add' a b := by rw [map_add,add_smul]
  map_smul' a b := by
    change signed τ χ anti (a • b) • (representative z).val =
      a • (signed τ χ anti b • (representative z).val)
    rw [map_smul, smul_assoc]

def operator : Operator τ c P where
  value
    | 0 => atZero τ χ anti z
    | _+1 => 0
  zero_cycle a := by
    change (relative P).d c (c-1) (signed τ χ anti a • (representative z).val)=0
    have hz : (relative P).d c (c-1) (representative z).val = 0 := (representative z).property
    rw [map_zsmul,hz,smul_zero]
  boundary k y := by
    cases k with
    | zero =>
      change (relative P).d (c+1) c 0=signed τ χ anti (boundary τ 0 y) • (representative z).val
      rw [map_zero,signed_boundary,zero_smul]
    | succ j => exact map_zero _

theorem reads (σ : Simplex X 0) :
    classOf P c (atVertex (operator τ χ anti z) σ)=χ (vertexPoint σ) • z := by
  have eq : atVertex (operator τ χ anti z) σ=χ (vertexPoint σ) • representative z := by
    apply Subtype.ext
    change signed τ χ anti (projection τ 0 (atom σ)) • (representative z).val=_
    rw [signed_vertex] <;> rfl
  rw [eq,signed_read]

/-- Converting the locally constant actual class to integers and
lifting the unit cycle gives exactly the prescribed original class.
Only the choice of chain representatives uses the numerical coordinate. -/
def fromValues (e : Group P c ≃+ ℤ) (v : X → Group P c) (co : Continuous fun x => e (v x))
    (odd : ∀ x,v (τ x)= -v x) : Operator τ c P :=
  operator τ ⟨fun x => e (v x),co⟩ (fun x => by change e (v (τ x))= -e (v x); rw [odd,map_neg]) (e.symm 1)

theorem fromValues_read (e : Group P c ≃+ ℤ) (v : X → Group P c) (co : Continuous fun x => e (v x))
    (odd : ∀ x,v (τ x)= -v x) (σ : Simplex X 0) :
    classOf P c (atVertex (fromValues τ e v co odd) σ)=v (vertexPoint σ) := by
  unfold fromValues
  rw [reads]
  apply e.injective
  change e (e (v (vertexPoint σ)) • e.symm 1)=e (v (vertexPoint σ))
  rw [map_zsmul,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one]

/-- Reading a locally constant family of true classes in any fixed
integer coordinate is continuous. -/
theorem continuous_number (v : X → Group P c) («near» : ∀ x,∀ᶠ y in 𝓝 x,v y=v x)
    (e : Group P c ≃+ ℤ) : Continuous fun x => e (v x) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact continuousAt_const.congr_of_eventuallyEq ((«near» x).mono fun y eq => congrArg e eq)

#print axioms fromValues_read
end CriticalEmbedding.Coefficients.CostalkVertexOperators
