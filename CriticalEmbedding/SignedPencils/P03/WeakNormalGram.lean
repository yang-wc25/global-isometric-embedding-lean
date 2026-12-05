import CriticalEmbedding.SignedPencils.Checks.WeakReadingLinear
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The true normal Gram from the actual weak readings

Fixed manuscript 1923–1924.  The weak functional is the one already
descended from the actual held map.  Independence modulo earlier readings
implies independence of the full physical normal vectors by restricting
their readings to that same held space.  The Gram matrix is then the
ordinary Euclidean Gram of those full vectors, not a separately chosen
positive matrix.
-/

namespace CriticalEmbedding.SignedPencils.P03

open scoped InnerProductSpace

variable {X E : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The real Riesz equivalence applied to an algebraic functional on the
finite dimensional normal measuring space. -/
noncomputable def readingRiesz : Module.Dual ℝ E ≃ₗ[ℝ] E :=
  LinearMap.toContinuousLinearMap.trans (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv

theorem readingRiesz_inner (ell : Module.Dual ℝ E) (y : E) :
    ⟪readingRiesz ell, y⟫_ℝ = ell y := by
  exact InnerProductSpace.toDual_symm_apply

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

/-- The actual weak part of the normal lift, linear in the actual right
kernel vector. -/
noncomputable def weakNormal (hC : Function.Surjective C) (u : X) :
    SignedPencilScratch.rightAt W C u →ₗ[ℝ] E :=
  readingRiesz.toLinearMap.comp (SignedPencilScratch.weakReading W C hC u)

theorem weakNormal_inner (hC : Function.Surjective C) (u : X)
    (b : SignedPencilScratch.rightAt W C u) (q : W) :
    ⟪weakNormal W C hC u b, C q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) u b := by
  rw [weakNormal, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, readingRiesz_inner]
  exact SignedPencilScratch.weakReading_apply W C hC u b q

variable {ι : Type*} [Finite ι]

/-- Earlier readings are quotiented before testing independence; they are
not discarded from the hypothesis. -/
theorem weakNormal_gram_posDef (hC : Function.Surjective C) (u : X)
    (b : ι → SignedPencilScratch.rightAt W C u)
    (S₀ : Submodule ℝ (Module.Dual ℝ E))
    (hb : LinearIndependent ℝ
      (fun i => S₀.mkQ (SignedPencilScratch.weakReading W C hC u (b i)))) :
    (Matrix.gram ℝ (fun i => weakNormal W C hC u (b i))).PosDef := by
  have hread : LinearIndependent ℝ
      (fun i => SignedPencilScratch.weakReading W C hC u (b i)) :=
    LinearIndependent.of_comp S₀.mkQ hb
  apply Matrix.posDef_gram_of_linearIndependent
  exact hread.map' readingRiesz.toLinearMap
    (LinearMap.ker_eq_bot.mpr readingRiesz.injective)

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- Independence of the weak components proves independence of the same
full physical lifts, using their actual readings on the held space. -/
theorem physicalNormals_linearIndependent {N : Type*} [NormedAddCommGroup N]
    [InnerProductSpace ℝ N] (hC : Function.Surjective C) (u : X)
    (b : ι → SignedPencilScratch.rightAt W C u)
    (S₀ : Submodule ℝ (Module.Dual ℝ E))
    (hb : LinearIndependent ℝ
      (fun i => S₀.mkQ (SignedPencilScratch.weakReading W C hC u (b i))))
    (B : W →ₗ[ℝ] N) (e : ι → N)
    (he : ∀ i q, ⟪e i, B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) u (b i)) :
    LinearIndependent ℝ e := by
  have hread : LinearIndependent ℝ
      (fun i => SignedPencilScratch.weakReading W C hC u (b i)) :=
    LinearIndependent.of_comp S₀.mkQ hb
  have hheld := hread.map' C.dualMap
    (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective hC))
  let f : N →ₗ[ℝ] Module.Dual ℝ W := B.dualMap.comp (innerₗ N)
  apply LinearIndependent.of_comp f
  convert hheld using 1
  ext i q
  change ⟪e i, B q⟫_ℝ = SignedPencilScratch.weakReading W C hC u (b i) (C q)
  rw [he, SignedPencilScratch.weakReading_apply]

omit [FiniteDimensional ℝ E] in
/-- Positivity is proved for the full true Euclidean Gram, even if the
full physical lifts also have nonzero held components. -/
theorem physicalNormals_gram_posDef {N : Type*} [NormedAddCommGroup N]
    [InnerProductSpace ℝ N] (hC : Function.Surjective C) (u : X)
    (b : ι → SignedPencilScratch.rightAt W C u)
    (S₀ : Submodule ℝ (Module.Dual ℝ E))
    (hb : LinearIndependent ℝ
      (fun i => S₀.mkQ (SignedPencilScratch.weakReading W C hC u (b i))))
    (B : W →ₗ[ℝ] N) (e : ι → N)
    (he : ∀ i q, ⟪e i, B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) u (b i)) :
    (Matrix.gram ℝ e).PosDef :=
  Matrix.posDef_gram_of_linearIndependent
    (physicalNormals_linearIndependent W C hC u b S₀ hb B e he)

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.readingRiesz_inner
#print axioms CriticalEmbedding.SignedPencils.P03.weakNormal_inner
#print axioms CriticalEmbedding.SignedPencils.P03.weakNormal_gram_posDef
#print axioms CriticalEmbedding.SignedPencils.P03.physicalNormals_linearIndependent
#print axioms CriticalEmbedding.SignedPencils.P03.physicalNormals_gram_posDef
