import CriticalEmbedding.Feedback.PhysicalOwnerAngles

/-! A comparison bilinear form in the normal space at one physical
point. The projections act on the two actual velocity operators.
The label, phase and the sign of the imaginary operator stay fixed. -/
noncomputable section
open Set Function IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Register" => ((ℕ⊕ℕ) →₀ ℤ)
local notation "Form" => ChartForm X

private abbrev ownerBinaryDual (m : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := CriticalEmbedding.E m) (F := ℝ)
attribute [local instance 2300] ownerBinaryDual

private abbrev ownerBinaryTensor (m : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E m →L[ℝ] CriticalEmbedding.E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := CriticalEmbedding.E m)
    (F := CriticalEmbedding.E m →L[ℝ] ℝ)
attribute [local instance 2300] ownerBinaryTensor


variable {W : QuarticWeight n M} {T : WeightCarrierTable W}

def ownerNormalBinary (C : LiftedWeightCarriers T Register) (ob : OpenPartialHomeomorph M X)
    (z : X) (K : Submodule ℝ Y) (m : Register) : Form × Form :=
  let L := fun i => fullIntegerVelocityOperators T ob z (some i)
  let pair := fun a b : X →L[ℝ] Y =>
    (innerSL ℝ (E := Y)).bilinearComp (K.starProjection.comp a) (K.starProjection.comp b)
  ∑ i, ∑ j,
    let ac := pair (L i).1 (L j).1
    let bd := pair (L i).2 (L j).2
    let bc := pair (L i).2 (L j).1
    let ad := pair (L i).1 (L j).2
    ((if C.label i-C.label j = m then (1/2:ℝ) • (ac+bd) else 0) +
      (if C.label i+C.label j = m then (1/2:ℝ) • (ac-bd) else 0),
     (if C.label i-C.label j = m then (1/2:ℝ) • (bc-ad) else 0) +
      (if C.label i+C.label j = m then (1/2:ℝ) • (bc+ad) else 0))

#print axioms ownerNormalBinary

theorem owner_normal_binary_apply (C : LiftedWeightCarriers T Register)
    (ob : OpenPartialHomeomorph M X) (z u v : X) (K : Submodule ℝ Y) (m : Register) :
    let row := fun e j => realVelocityCoefficients T ob z e (some j)
    let project := fun q : Fin W.count → Y => fun j => K.starProjection (q j)
    let image := trigGramCoefficients Finset.univ C.label
      (project fun j => (row u j).1) (project fun j => (row u j).2)
      (project fun j => (row v j).1) (project fun j => (row v j).2)
    let H := ownerNormalBinary C ob z K m
    H.1 u v = image.1 m ∧ H.2 u v = image.2 m := by
  intro row project image H
  constructor <;>
    simp only [H,image,row,project,ownerNormalBinary,trigGramCoefficients,Prod.fst_sum,Prod.snd_sum,
      Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.single_apply,ContinuousLinearMap.sum_apply] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    rw [← fullIntegerVelocityOperators_apply T ob z u (some i),
      ← fullIntegerVelocityOperators_apply T ob z v (some j)] <;>
    by_cases hd : C.label i-C.label j = m <;> by_cases hs : C.label i+C.label j = m <;>
    simp only [hd,hs,if_true,if_false,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
      smul_eq_mul] <;> ring

#print axioms owner_normal_binary_apply
end CriticalEmbedding.Feedback.PhysicalBand
