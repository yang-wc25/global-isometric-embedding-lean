import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The actual physical derivative and its normal lift

Fixed manuscript 1927–1936 first represents the fixed null reading by a
unique normal vector, then differentiates the actual kernel equation in the
same material chart.  The vector used for every direction below is the same
Riesz lift.  A moving normal row basis contributes zero on the kernel.
-/

namespace CriticalEmbedding.SignedPencils.P04

open Filter Topology
open scoped InnerProductSpace

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The physical normal coefficient is produced from the onto shape map
and a reading that annihilates its actual kernel. -/
theorem existsUnique_normalLift (B : S →L[ℝ] E) (hB : Function.Surjective B)
    (read : S →L[ℝ] ℝ) (hread : ∀ q, B q = 0 → read q = 0) :
    ∃! e : E, ∀ q : S, ⟪e, B q⟫_ℝ = read q := by
  have hann : read.toLinearMap ∈ B.toLinearMap.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    exact hread
  have hfactor : read.toLinearMap ∈ B.toLinearMap.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective B.toLinearMap hB]
    exact hann
  obtain ⟨ell, hell⟩ := hfactor
  let ellC : E →L[ℝ] ℝ := ell.toContinuousLinearMap
  let e := (InnerProductSpace.toDual ℝ E).symm ellC
  have he (q : S) : ⟪e, B q⟫_ℝ = read q := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact DFunLike.congr_fun hell q
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply (InnerProductSpace.toDual ℝ E).injective
  ext y
  obtain ⟨q, rfl⟩ := hB y
  exact (he' q).trans (he q).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] in
/-- The derivative formula follows from the actual local kernel equation,
not from an independently selected stress derivative. -/
theorem physicalDerivative_of_kernel
    {B : P → S →L[ℝ] E} {Q : P → S} {x : P}
    {dB : P →L[ℝ] S →L[ℝ] E} {dQ : P →L[ℝ] S}
    (hB : HasFDerivAt B dB x) (hQ : HasFDerivAt Q dQ x)
    (hkernel : ∀ᶠ y in 𝓝 x, B y (Q y) = 0)
    (read : S →L[ℝ] ℝ) (e : E) (hlift : ∀ q, ⟪e, B x q⟫_ℝ = read q)
    (k : P) : -read (dQ k) = ⟪e, dB k (Q x)⟫_ℝ := by
  have hprod := hB.clm_apply hQ
  have hz : HasFDerivAt (fun y => B y (Q y)) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x).congr_of_eventuallyEq hkernel
  have he := congrArg (fun f : P →L[ℝ] E => f k) (hprod.unique hz)
  change B x (dQ k) + dB k (Q x) = 0 at he
  have hneg : B x (dQ k) = -(dB k (Q x)) := eq_neg_of_add_eq_zero_left he
  rw [← hlift, hneg, inner_neg_right, neg_neg]

/-- One unique normal lift supplies the formula in every material direction. -/
theorem existsUnique_physicalNormalLift
    {B : P → S →L[ℝ] E} {Q : P → S} {x : P}
    {dB : P →L[ℝ] S →L[ℝ] E} {dQ : P →L[ℝ] S}
    (hB : HasFDerivAt B dB x) (hQ : HasFDerivAt Q dQ x)
    (hkernel : ∀ᶠ y in 𝓝 x, B y (Q y) = 0)
    (honto : Function.Surjective (B x)) (read : S →L[ℝ] ℝ)
    (hread : ∀ q, B x q = 0 → read q = 0) :
    ∃! e : E, (∀ q, ⟪e, B x q⟫_ℝ = read q) ∧
      ∀ k, -read (dQ k) = ⟪e, dB k (Q x)⟫_ℝ := by
  obtain ⟨e, he, hunique⟩ := existsUnique_normalLift (B x) honto read hread
  refine ⟨e, ⟨he, physicalDerivative_of_kernel hB hQ hkernel read e he⟩, ?_⟩
  intro e' he'
  exact hunique e' he'.1

omit [FiniteDimensional ℝ E] in
/-- Changes in the moving normal row frame multiply the zero kernel row;
only the transported actual shape derivative survives. -/
theorem kernel_row_change_derivative {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H : P → E →L[ℝ] F} {B : P → S →L[ℝ] E}
    {dH : P →L[ℝ] E →L[ℝ] F} {dB : P →L[ℝ] S →L[ℝ] E} {x : P}
    (hH : HasFDerivAt H dH x) (hB : HasFDerivAt B dB x)
    (q : S) (hq : B x q = 0) (k : P) :
    fderiv ℝ (fun y => H y (B y q)) x k = H x (dB k q) := by
  have hd := hH.clm_apply (hB.clm_apply (hasFDerivAt_const (𝕜 := ℝ) q x))
  rw [hd.fderiv]
  simp [hq]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.existsUnique_normalLift
#print axioms CriticalEmbedding.SignedPencils.P04.physicalDerivative_of_kernel
#print axioms CriticalEmbedding.SignedPencils.P04.existsUnique_physicalNormalLift
#print axioms CriticalEmbedding.SignedPencils.P04.kernel_row_change_derivative
