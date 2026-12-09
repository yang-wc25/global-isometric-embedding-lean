import CriticalEmbedding.SignedPencils.P03.OriginalMeasuredSignedGroups
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes

/-!
# Both signs of the original measured stress

The inertia is obtained from the already elected scalar fields and
their actual surviving square rows. Cotangent coordinates may be chosen
separately at each manifold point. The same common-parameter group
election then supplies the positive and negative groups of every
nonzero residual stress, with no new inertia election.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Manifold Matrix CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open SignedPencilScratch
open scoped ContDiff BigOperators

section Signature

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- A genuine coordinate change carries each definite plane to a plane
of the same dimension for the original quadratic form. -/
theorem signedInertiaIndex_comp_linearEquiv_le (Q : QuadraticForm ℝ X)
    (e : Y ≃ₗ[ℝ] X) (s : ℝ) :
    signedInertiaIndex (Q.comp e.toLinearMap) s≤signedInertiaIndex Q s := by
  obtain ⟨D,hD,hpos⟩ := exists_definite_testPlane_of_index (Q.comp e.toLinearMap) s le_rfl
  have hm := definite_testPlane_finrank_le_index Q s (D.map e.toLinearMap) (by
    rintro x ⟨y,hy,rfl⟩ hne
    exact hpos y hy (fun hz => hne (by rw [hz,map_zero])))
  rw [e.finrank_map_eq D,hD] at hm
  exact hm

/-- The signed count is unchanged by any linear cotangent coordinate
equivalence. No inner product or preferred orientation is involved. -/
theorem signedInertiaIndex_comp_linearEquiv (Q : QuadraticForm ℝ X)
    (e : Y ≃ₗ[ℝ] X) (s : ℝ) :
    signedInertiaIndex (Q.comp e.toLinearMap) s=signedInertiaIndex Q s := by
  apply le_antisymm (signedInertiaIndex_comp_linearEquiv_le Q e s)
  have h := signedInertiaIndex_comp_linearEquiv_le (Q.comp e.toLinearMap) e.symm s
  have he : (Q.comp e.toLinearMap).comp e.symm.toLinearMap=Q := by
    ext x
    change Q (e (e.symm x))=Q x
    rw [e.apply_symm_apply]
  rwa [he] at h

end Signature

section Material

variable {E H M N Deletion Site I X R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold IM ∞ M]
    [Fintype N] [Countable Deletion] [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R] {n J : ℕ}
    {g : N → M → ℝ} {joint : Fin (2*(n/2)) ↪ N} {basic : Fin (n/20) ↪ N}
    {color : Fin (2*(n/2)) → Bool} {count : Deletion → ℕ}
    {live : ∀ d, Fin (count d) ↪ N} {active : Deletion → Finset Site}
    {name : Site → Finset (Fin (2*(n/2)))}

local instance (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The original ordinary, singleton and same-color pair rows supply
both signed inertia bounds on every nonzero member of the residual
kernel. Every row assertion is about the whole measured table. -/
theorem measured_material_stress_inertia
    (hmaterial : MaterialRankInertia IM g joint basic color count live active name)
    (x : M) (d : Deletion) (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] X)
    (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : measuredHeldForms basis B →ₗ[ℝ] R)
    (hord : ∀ i, IsMeasuredSquare basis B (σ (mvfderiv IM (g (live d i)) x)))
    (hsingle : ∀ i, ({i} : Finset _)∉(active d).image name →
      IsMeasuredSquare basis B (σ (mvfderiv IM (g (joint i)) x)))
    (hpair : ∀ i j, i≠j → color i=color j → ({i,j} : Finset _)∉(active d).image name →
      IsMeasuredSquare basis B (σ (mvfderiv IM (g (joint i)) x)+σ (mvfderiv IM (g (joint j)) x)))
    (τ : C.ker) (hτ : τ≠0) :
    n/8≤signedInertiaIndex (materialStressQuadratic (measuredHeldForms basis B) C τ) 1 ∧
      n/8≤signedInertiaIndex (materialStressQuadratic (measuredHeldForms basis B) C τ) (-1) := by
  let W := measuredHeldForms basis B
  let e := measuredHeldEquiv basis B
  let q : B.ker := e.symm (τ : W)
  have he : e q=(τ : W) := e.apply_symm_apply (τ : W)
  have hq : (q : PencilStressCoordinates n)≠0 := by
    intro hz
    have hq0 : q=0 := Subtype.ext hz
    have ht0 : (τ : W)=0 := by rw [← he,hq0,map_zero]
    exact hτ (Subtype.ext ht0)
  let Q := (pencilStressReading basis (q : PencilStressCoordinates n)).toQuadraticMap
  have hQne : Q≠0 := pencilStressQuadratic_ne_zero basis hq
  have hQ : materialStressQuadratic W C τ=Q := by
    ext u
    have hu := congrArg (fun z : W => (z : LinearMap.BilinForm ℝ X) u u) he
    exact hu.symm
  let Q' := Q.comp σ.toLinearMap
  have hQ' : Q'≠0 := by
    intro hz
    apply hQne
    ext u
    obtain ⟨v,rfl⟩ := σ.surjective u
    exact congrArg (fun T : QuadraticForm ℝ (StrongDual ℝ (TangentSpace IM x)) => T v) hz
  have hs := hmaterial.indices x d Q' hQ'
    (fun i => (hord i).vanishes q)
    (fun i hi => (hsingle i hi).vanishes q)
    (fun i j hij hc he => by
      change Q (σ (mvfderiv IM (g (joint i)) x+mvfderiv IM (g (joint j)) x))=0
      rw [map_add]
      exact (hpair i j hij hc he).vanishes q)
  rw [hQ]
  constructor
  · rw [← signedInertiaIndex_comp_linearEquiv Q σ 1,signedInertiaIndex_one_eq_sigPos]
    exact hs.1
  · rw [← signedInertiaIndex_comp_linearEquiv Q σ (-1),signedInertiaIndex_neg_one_eq_sigNeg]
    exact hs.2

/-- A single elected measured patch supplies both signs for every true
nonzero stress. The terminal inputs and the two signatures come from
the same physical scalar fields and their unchanged measured rows. -/
theorem measured_signed_patches_both_signs
    (hmaterial : MaterialRankInertia IM g joint basic color count live active name)
    (x : M) (d : Deletion) (hg : ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] X) (A : Matrix I (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ I, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det≠0)
    (hcard : Fintype.card I=4*n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E₀ : V ≃ₗ[ℝ] PencilStressCoordinates n) (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : measuredHeldForms basis B →ₗ[ℝ] R) (mask : I → ℝ)
    (loss cost : ℕ) (hn : 6400*(cost+1)≤n)
    (hcost : loss^2≤cost*n) (hmask : (Finset.univ.filter fun i => mask i=0).card≤loss)
    (κ : ℝ) (hκ : 0<κ)
    (hfloor : let jet := fun i => (g (basic i) x,basis.equivFun (σ (mvfderiv IM (g (basic i)) x)))
      ∀ L : Finset I, L.card=(31*n+9)/10 → ∀ q : V, B (E₀ q)=0 →
      κ*‖q‖^2≤∑ i∈L, (mask i*dotProduct (optionalCharacterRows A id jet i) (E₀ q))^2)
    (hone : ∀ u : X, u≠0 → finrank ℝ ((measuredHeldForms basis B).subtype.flip u).ker≤n-1+J)
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v)≤J)
    (hrank : ∀ v : C.ker, v≠0 →
      97*n/100≤finrank ℝ (kernelForm (measuredHeldForms basis B) C v).range)
    (hord : ∀ i, IsMeasuredSquare basis B (σ (mvfderiv IM (g (live d i)) x)))
    (hsingle : ∀ i, ({i} : Finset _)∉(active d).image name →
      IsMeasuredSquare basis B (σ (mvfderiv IM (g (joint i)) x)))
    (hpair : ∀ i j, i≠j → color i=color j → ({i,j} : Finset _)∉(active d).image name →
      IsMeasuredSquare basis B (σ (mvfderiv IM (g (joint i)) x)+σ (mvfderiv IM (g (joint j)) x))) :
    let β := fun i => σ (mvfderiv IM
      (fun y => dotProduct (fun k => (A i k : ℝ)) (fun k => g (basic k) y)) x)
    measuredSignedPatchConclusion (measuredHeldForms basis B) C β mask n J
      (n/20) ((31*n+9)/10) (n/20) →
    ∃ hC : Function.Surjective C, ∀ τ : C.ker, τ≠0 →
      let P := span ℝ (range β)
      let bad := materialAngularFailureCone (measuredHeldForms basis B) C ⊤ ∪
        materialAngularFailureCone (measuredHeldForms basis B) C P
      Nonempty (MaterialSignedGroupPatch (measuredHeldForms basis B) C hC τ 1 bad β mask
        96 (n/(17*96)) (n/9)) ∧
      Nonempty (MaterialSignedGroupPatch (measuredHeldForms basis B) C hC τ (-1) bad β mask
        96 (n/(17*96)) (n/9)) := by
  intro β hpatch
  obtain ⟨hC,hgroups⟩ := measured_signed_patch_from_actual_register hmaterial x hg σ A hdet hcard
    E₀ basis B C mask loss cost hn hcost hmask κ hκ hfloor hone htwo hrank hpatch
  refine ⟨hC,?_⟩
  intro τ hτ
  obtain ⟨hp,hn⟩ := measured_material_stress_inertia hmaterial x d σ basis B C hord hsingle hpair τ hτ
  have hsize : n/9≤n/8 := by omega
  exact ⟨hgroups τ 1 (hsize.trans hp),hgroups τ (-1) (hsize.trans hn)⟩

/-- Evaluation at a second direction in the actual symmetric held table
bounds the radical at each nonzero first direction. -/
theorem measured_single_stress_kernel_bound_of_double
    (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (hn : 2 ≤ n)
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v) ≤ J) :
    ∀ u : X, u ≠ 0 → finrank ℝ ((measuredHeldForms basis B).subtype.flip u).ker ≤ n-1+J := by
  have hdim : finrank ℝ X = n := by simpa using Module.finrank_eq_card_basis basis
  have hX : 1 < finrank ℝ X := by omega
  have hsym (q : measuredHeldForms basis B) (u v : X) :
      (q : LinearMap.BilinForm ℝ X) u v = (q : LinearMap.BilinForm ℝ X) v u := by
    obtain ⟨w,rfl⟩ := (measuredHeldEquiv basis B).surjective q
    exact materialStress_symm (w : PencilStressCoordinates n) _ _
  intro u hu
  simpa only [hdim] using
    single_stress_kernel_bound_of_double (measuredHeldForms basis B) hX hsym htwo u hu

/-- For the symmetric forms of the actual measured table, the two-direction
kernel bound also bounds each one-direction kernel. Both signs therefore
use the same registered group election with only the measured two-direction
and residual rank estimates as rank inputs. -/
theorem measured_signed_patches_both_signs_of_double
    (hmaterial : MaterialRankInertia IM g joint basic color count live active name)
    (x : M) (d : Deletion) (hg : ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] X) (A : Matrix I (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ I, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det≠0)
    (hcard : Fintype.card I=4*n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E₀ : V ≃ₗ[ℝ] PencilStressCoordinates n) (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : measuredHeldForms basis B →ₗ[ℝ] R) (mask : I → ℝ)
    (loss cost : ℕ) (hn : 6400*(cost+1)≤n)
    (hcost : loss^2≤cost*n) (hmask : (Finset.univ.filter fun i => mask i=0).card≤loss)
    (κ : ℝ) (hκ : 0<κ)
    (hfloor : let jet := fun i => (g (basic i) x,basis.equivFun (σ (mvfderiv IM (g (basic i)) x)))
      ∀ L : Finset I, L.card=(31*n+9)/10 → ∀ q : V, B (E₀ q)=0 →
      κ*‖q‖^2≤∑ i∈L, (mask i*dotProduct (optionalCharacterRows A id jet i) (E₀ q))^2)
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v)≤J)
    (hrank : ∀ v : C.ker, v≠0 →
      97*n/100≤finrank ℝ (kernelForm (measuredHeldForms basis B) C v).range)
    (hord : ∀ i, IsMeasuredSquare basis B (σ (mvfderiv IM (g (live d i)) x)))
    (hsingle : ∀ i, ({i} : Finset _)∉(active d).image name →
      IsMeasuredSquare basis B (σ (mvfderiv IM (g (joint i)) x)))
    (hpair : ∀ i j, i≠j → color i=color j → ({i,j} : Finset _)∉(active d).image name →
      IsMeasuredSquare basis B (σ (mvfderiv IM (g (joint i)) x)+σ (mvfderiv IM (g (joint j)) x))) :
    let β := fun i => σ (mvfderiv IM
      (fun y => dotProduct (fun k => (A i k : ℝ)) (fun k => g (basic k) y)) x)
    measuredSignedPatchConclusion (measuredHeldForms basis B) C β mask n J
      (n/20) ((31*n+9)/10) (n/20) →
    ∃ hC : Function.Surjective C, ∀ τ : C.ker, τ≠0 →
      let P := span ℝ (range β)
      let bad := materialAngularFailureCone (measuredHeldForms basis B) C ⊤ ∪
        materialAngularFailureCone (measuredHeldForms basis B) C P
      Nonempty (MaterialSignedGroupPatch (measuredHeldForms basis B) C hC τ 1 bad β mask
        96 (n/(17*96)) (n/9)) ∧
      Nonempty (MaterialSignedGroupPatch (measuredHeldForms basis B) C hC τ (-1) bad β mask
        96 (n/(17*96)) (n/9)) := by
  have hone := measured_single_stress_kernel_bound_of_double basis B (by omega) htwo
  exact measured_signed_patches_both_signs hmaterial x d hg σ A hdet hcard E₀ basis B C mask
    loss cost hn hcost hmask κ hκ hfloor hone htwo hrank hord hsingle hpair

end Material

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.measured_material_stress_inertia
#print axioms CriticalEmbedding.SignedPencils.P03.measured_signed_patches_both_signs

