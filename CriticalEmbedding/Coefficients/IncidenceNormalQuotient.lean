import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

/-!
# The actual normal quotient of a marked zero incidence

The tangent to a zero incidence is the kernel of its joint parameter and
mark derivative. Projection to parameters gives a subspace whose quotient
is canonically the equation space modulo the image of the mark derivative.
The construction also identifies the normal map of a transverse parameter
slice with the identity on that equation quotient. It keeps all sign
changes in target trivializations, without choosing an orientation.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.IncidenceNormal

open Set Function
open scoped Classical

variable {P Z D : Type*} [AddCommGroup P] [Module ℝ P]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup D] [Module ℝ D]

/-- Joint derivative of the original equations in parameter and mark. -/
def joint (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) : P×Z →ₗ[ℝ] D :=
  A.coprod B

@[simp] theorem joint_apply (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (v : P×Z) :
    joint A B v = A v.1+B v.2 := rfl

/-- The actual parameter projection of the tangent to the incidence. -/
def projectedTangent (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) : Submodule ℝ P :=
  (joint A B).ker.map (LinearMap.fst ℝ P Z)

theorem mem_projectedTangent (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (a : P) :
    a∈projectedTangent A B ↔ ∃ z,A a+B z=0 := by
  constructor
  · rintro ⟨⟨v,z⟩,hz,hv⟩
    change v=a at hv
    subst v
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨(a,z),hz,rfl⟩

/-- The differential on parameter directions modulo all genuine mark
directions. Its target is the intrinsic normal space of the discriminant. -/
def normalRead (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) : P →ₗ[ℝ] D ⧸ B.range :=
  B.range.mkQ.comp A

theorem normalRead_ker (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) :
    (normalRead A B).ker=projectedTangent A B := by
  ext a
  change B.range.mkQ (A a)=0 ↔ a∈projectedTangent A B
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_projectedTangent]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨-z,?_⟩
    rw [map_neg,hz,add_neg_cancel]
  · rintro ⟨z,hz⟩
    refine ⟨-z,?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hz).symm

theorem normalRead_surjective (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (onto : Surjective A) :
    Surjective (normalRead A B) := by
  intro q
  obtain ⟨d,rfl⟩ := B.range.mkQ_surjective q
  obtain ⟨a,rfl⟩ := onto d
  exact ⟨a,rfl⟩

/-- The canonical normal map on the quotient of parameter tangents. -/
def quotientRead (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) :
    (P ⧸ projectedTangent A B) →ₗ[ℝ] (D ⧸ B.range) :=
  (projectedTangent A B).liftQ (normalRead A B) (normalRead_ker A B).symm.le

@[simp] theorem quotientRead_mk (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (a : P) :
    quotientRead A B ((projectedTangent A B).mkQ a)=B.range.mkQ (A a) := rfl

theorem quotientRead_injective (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) :
    Injective (quotientRead A B) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot' _ _ (normalRead_ker A B).symm

theorem quotientRead_surjective (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (onto : Surjective A) :
    Surjective (quotientRead A B) := by
  intro q
  obtain ⟨a,ha⟩ := normalRead_surjective A B onto q
  exact ⟨(projectedTangent A B).mkQ a,ha⟩

/-- The normal quotient isomorphism for the original zero incidence. -/
def normalEquiv (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (onto : Surjective A) :
    (P ⧸ projectedTangent A B) ≃ₗ[ℝ] (D ⧸ B.range) :=
  LinearEquiv.ofBijective (quotientRead A B)
    ⟨quotientRead_injective A B,quotientRead_surjective A B onto⟩

@[simp] theorem normalEquiv_mk (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (onto : Surjective A) (a : P) :
    normalEquiv A B onto ((projectedTangent A B).mkQ a)=B.range.mkQ (A a) := rfl

/-- The projected tangent has the equation-space codimension, even
when the ambient parameter space contains arbitrarily many extra columns. -/
theorem normal_finrank [FiniteDimensional ℝ D] (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D)
    (onto : Surjective A) :
    Module.finrank ℝ (P ⧸ projectedTangent A B)+Module.finrank ℝ B.range=Module.finrank ℝ D := by
  rw [(normalEquiv A B onto).finrank_eq]
  exact B.range.finrank_quotient_add_finrank

/-- A simple mark gives an injective incidence projection on its
tangent. This is the differential test needed by the proper embedding. -/
theorem tangent_projection_injective (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (mark : Injective B) :
    Injective ((LinearMap.fst ℝ P Z).comp (joint A B).ker.subtype) := by
  intro u v h
  apply Subtype.ext
  apply Prod.ext h
  have hu : A u.val.1+B u.val.2=0 := u.property
  have hv : A v.val.1+B v.val.2=0 := v.property
  change u.val.1=v.val.1 at h
  apply mark
  rw [h] at hu
  exact add_left_cancel (hu.trans hv.symm)

section Slice

variable {P' : Type*} [AddCommGroup P'] [Module ℝ P']

/-- Restricting coefficient directions changes neither the original
mark derivative nor its image in the equation space. -/
theorem slice_tangent (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : P' →ₗ[ℝ] P) :
    projectedTangent (A.comp i) B ≤ (projectedTangent A B).comap i := by
  intro a ha
  obtain ⟨z,hz⟩ := (mem_projectedTangent _ _ a).mp ha
  exact (mem_projectedTangent A B (i a)).mpr ⟨z,hz⟩

def sliceNormal (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : P' →ₗ[ℝ] P) :
    (P' ⧸ projectedTangent (A.comp i) B) →ₗ[ℝ] (P ⧸ projectedTangent A B) :=
  (projectedTangent (A.comp i) B).mapQ (projectedTangent A B) i (slice_tangent A B i)

@[simp] theorem sliceNormal_mk (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : P' →ₗ[ℝ] P) (a : P') :
    sliceNormal A B i ((projectedTangent (A.comp i) B).mkQ a)=(projectedTangent A B).mkQ (i a) := rfl

/-- The transverse slice induces the identity on the displayed
equation quotient. No orientation sign has been silently discarded. -/
theorem slice_normal_commutes (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : P' →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i)) :
    (normalEquiv A B onto).toLinearMap.comp (sliceNormal A B i)=
      (normalEquiv (A.comp i) B small).toLinearMap := by
  apply Submodule.linearMap_qext
  ext a
  rfl

theorem sliceNormal_bijective (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (i : P' →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i)) :
    Bijective (sliceNormal A B i) := by
  have equal (a) : normalEquiv A B onto (sliceNormal A B i a)=normalEquiv (A.comp i) B small a :=
    DFunLike.congr_fun (slice_normal_commutes A B i onto small) a
  constructor
  · intro a b h
    apply (normalEquiv (A.comp i) B small).injective
    rw [← equal,← equal,h]
  · intro a
    obtain ⟨b,hb⟩ := (normalEquiv (A.comp i) B small).surjective (normalEquiv A B onto a)
    exact ⟨b,(normalEquiv A B onto).injective ((equal b).trans hb)⟩

end Slice

section CoordinateChange

variable {D' : Type*} [AddCommGroup D'] [Module ℝ D']

theorem range_target_change (B : Z →ₗ[ℝ] D) (e : D ≃ₗ[ℝ] D') :
    B.range.map e.toLinearMap=(e.toLinearMap.comp B).range := by
  ext d
  constructor
  · rintro ⟨v,⟨z,hz⟩,rfl⟩
    exact ⟨z,congrArg e hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨B z,⟨z,rfl⟩,rfl⟩

/-- The normal equation quotient transforms by the actual target
coordinate change, including the change of a projective left lift. -/
def targetNormalEquiv (B : Z →ₗ[ℝ] D) (e : D ≃ₗ[ℝ] D') :
    (D ⧸ B.range) ≃ₗ[ℝ] (D' ⧸ (e.toLinearMap.comp B).range) :=
  Submodule.Quotient.equiv _ _ e (range_target_change B e)

@[simp] theorem targetNormalEquiv_mk (B : Z →ₗ[ℝ] D) (e : D ≃ₗ[ℝ] D') (d : D) :
    targetNormalEquiv B e (B.range.mkQ d)=(e.toLinearMap.comp B).range.mkQ (e d) := rfl

theorem target_normal_commutes (A : P →ₗ[ℝ] D) (B : Z →ₗ[ℝ] D) (e : D ≃ₗ[ℝ] D') (a : P) :
    targetNormalEquiv B e (normalRead A B a)=normalRead (e.toLinearMap.comp A) (e.toLinearMap.comp B) a := rfl

end CoordinateChange

section ProjectiveMark

variable {L T : Type*} [AddCommGroup L] [Module ℝ L] [AddCommGroup T] [Module ℝ T]

/-- The intrinsic simple-root criterion says exactly that the
unnormalized mark derivative has its one radial kernel. -/
theorem mark_ker_eq_radial (B : T×L →ₗ[ℝ] D) (l : L)
    (radial : B (0,l)=0)
    (simple : ∀ v, B v=0 → v.1=0 ∧ v.2∈Submodule.span ℝ {l}) :
    B.ker=Submodule.span ℝ {(0,l)} := by
  ext v
  constructor
  · intro hv
    obtain ⟨ht,hl⟩ := simple v hv
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hl
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,?_⟩
    exact Prod.ext (by simpa using ht.symm) hc
  · intro hv
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
    change B v=0
    rw [← hc,map_smul,radial,smul_zero]

/-- Counting the full left representative and subtracting its actual
radial kernel gives precisely the projective marking dimension. -/
theorem normal_finrank_radial [FiniteDimensional ℝ T] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ D] (A : P →ₗ[ℝ] D) (B : T×L →ₗ[ℝ] D)
    (onto : Surjective A) (l : L) (hl : l≠0)
    (radial : B (0,l)=0)
    (simple : ∀ v, B v=0 → v.1=0 ∧ v.2∈Submodule.span ℝ {l}) :
    Module.finrank ℝ (P ⧸ projectedTangent A B)+
      (Module.finrank ℝ T+Module.finrank ℝ L) = Module.finrank ℝ D+1 := by
  have nonzero : (0,l)≠(0 : T×L) := fun h => hl (congrArg Prod.snd h)
  have hker : Module.finrank ℝ B.ker=1 := by
    rw [mark_ker_eq_radial B l radial simple,finrank_span_singleton nonzero]
  have hr := B.finrank_range_add_finrank_ker
  rw [hker,Module.finrank_prod] at hr
  have hn := normal_finrank A B onto
  omega

/-- The original ranks w=2n-1 and h=n-1 produce c=n+1-floor(n/20),
with no extra constant from the unreduced left vector. -/
theorem original_normal_codimension [FiniteDimensional ℝ T] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ D] (A : P →ₗ[ℝ] D) (B : T×L →ₗ[ℝ] D)
    (onto : Surjective A) (l : L) (hl : l≠0)
    (radial : B (0,l)=0)
    (simple : ∀ v, B v=0 → v.1=0 ∧ v.2∈Submodule.span ℝ {l})
    (n : ℕ) (hn : 1≤n) (ht : Module.finrank ℝ T=n/20)
    (he : Module.finrank ℝ L=n-1) (hd : Module.finrank ℝ D=2*n-1) :
    Module.finrank ℝ (P ⧸ projectedTangent A B)=n+1-n/20 := by
  have h := normal_finrank_radial A B onto l hl radial simple
  rw [ht,he,hd] at h
  omega

end ProjectiveMark

#print axioms normalEquiv
#print axioms slice_normal_commutes
#print axioms sliceNormal_bijective
#print axioms target_normal_commutes
#print axioms original_normal_codimension

end CriticalEmbedding.Coefficients.IncidenceNormal

