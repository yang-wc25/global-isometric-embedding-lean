module

public import CriticalEmbedding.NewBatch04.HilbertKoszul
public import CriticalEmbedding.NewBatch04.Commutator
public import CriticalEmbedding.NewBatch04.SphereRelation
public import Mathlib.Tactic.Abel

/-! The exact square of the same bounded Hardy–Koszul Dirac operator. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct

open CriticalEmbedding.CompactParametrix

attribute [local instance] hardyKoszulSpace_complete

private theorem exteriorHilbert_contract_create {m : ℕ} (i j : Fin m)
    (ω : ExteriorHilbert m) :
    exteriorHilbertOperator (exteriorContract i)
        (exteriorHilbertOperator (exteriorCreate j) ω) +
      exteriorHilbertOperator (exteriorCreate j)
        (exteriorHilbertOperator (exteriorContract i) ω) =
      if i = j then ω else 0 := by
  obtain ⟨η, rfl⟩ := (exteriorHilbertEquiv m).surjective ω
  simp only [exteriorHilbertOperator_apply_equiv]
  rw [← map_add, exteriorContract_create]
  split_ifs <;> simp only [map_zero]

private theorem hilbertKoszulAdjoint_tmul {m : ℕ} (x : HardySpace m)
    (ω : ExteriorHilbert m) :
    (hilbertKoszulDelta m).adjoint (x ⊗ₜ[ℂ] ω) =
      ∑ j : Fin m, (hardyShift j).adjoint x ⊗ₜ[ℂ]
        exteriorHilbertOperator (exteriorCreate j) ω := by
  rw [hilbertKoszulDelta_adjoint]
  simp only [sum_apply, TensorProduct.mapL_tmul]

private theorem hilbertKoszulAdjoint_square (m : ℕ) :
    (hilbertKoszulDelta m).adjoint.comp (hilbertKoszulDelta m).adjoint = 0 := by
  let adj : (HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m) →+
      (HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardyKoszulSpace m)
      (F := HardyKoszulSpace m)).toLinearEquiv.toLinearMap.toAddMonoidHom
  rw [← ContinuousLinearMap.adjoint_comp, hilbertKoszulDelta_square]
  change adj 0 = 0
  exact map_zero adj

private theorem hilbertKoszulDirac_square_mixed (m : ℕ) :
    (hilbertKoszulDirac m).comp (hilbertKoszulDirac m) =
      (hilbertKoszulDelta m).comp (hilbertKoszulDelta m).adjoint +
        (hilbertKoszulDelta m).adjoint.comp (hilbertKoszulDelta m) := by
  simp only [hilbertKoszulDirac, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, hilbertKoszulDelta_square,
    hilbertKoszulAdjoint_square, zero_add, add_zero]
  exact add_comm _ _

private theorem hilbertKoszul_square_pair {m : ℕ} (i j : Fin m)
    (x : HardySpace m) (ω : ExteriorHilbert m) :
    hardyShift i ((hardyShift j).adjoint x) ⊗ₜ[ℂ]
        exteriorHilbertOperator (exteriorContract i)
          (exteriorHilbertOperator (exteriorCreate j) ω) +
      (hardyShift j).adjoint (hardyShift i x) ⊗ₜ[ℂ]
        exteriorHilbertOperator (exteriorCreate j)
          (exteriorHilbertOperator (exteriorContract i) ω) =
      (if i = j then (hardyShift j).adjoint (hardyShift j x) ⊗ₜ[ℂ] ω else 0) -
        hardyCommutator j i x ⊗ₜ[ℂ]
          exteriorHilbertOperator (exteriorContract i)
            (exteriorHilbertOperator (exteriorCreate j) ω) := by
  have hcar :
      (hardyShift j).adjoint (hardyShift i x) ⊗ₜ[ℂ]
          exteriorHilbertOperator (exteriorContract i)
            (exteriorHilbertOperator (exteriorCreate j) ω) +
        (hardyShift j).adjoint (hardyShift i x) ⊗ₜ[ℂ]
          exteriorHilbertOperator (exteriorCreate j)
            (exteriorHilbertOperator (exteriorContract i) ω) =
        if i = j then (hardyShift j).adjoint (hardyShift j x) ⊗ₜ[ℂ] ω else 0 := by
    rw [← TensorProduct.tmul_add, exteriorHilbert_contract_create]
    split_ifs with hij
    · subst i
      rfl
    · simp only [TensorProduct.tmul_zero]
  rw [← hcar]
  simp only [hardyCommutator, sub_apply, ContinuousLinearMap.comp_apply,
    TensorProduct.sub_tmul]
  abel

/-- The exact square formula, with the actual commutator and contraction-after-creation error. -/
theorem hilbertKoszulDirac_square (m : ℕ) :
    (hilbertKoszulDirac m).comp (hilbertKoszulDirac m) =
      TensorProduct.mapL (∑ j : Fin m, (hardyShift j).adjoint.comp (hardyShift j))
        (ContinuousLinearMap.id ℂ (ExteriorHilbert m)) -
      ∑ i : Fin m, ∑ j : Fin m, TensorProduct.mapL (hardyCommutator j i)
        ((exteriorHilbertOperator (exteriorContract i)).comp
          (exteriorHilbertOperator (exteriorCreate j))) := by
  rw [hilbertKoszulDirac_square_mixed]
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x ω
  simp only [ContinuousLinearMap.coe_coe, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, hilbertKoszulDelta_tmul, hilbertKoszulAdjoint_tmul,
    map_sum, sum_apply, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply]
  let a (i j : Fin m) :=
    hardyShift i ((hardyShift j).adjoint x) ⊗ₜ[ℂ]
      exteriorHilbertOperator (exteriorContract i)
        (exteriorHilbertOperator (exteriorCreate j) ω)
  let b (i j : Fin m) :=
    (hardyShift j).adjoint (hardyShift i x) ⊗ₜ[ℂ]
      exteriorHilbertOperator (exteriorCreate j)
        (exteriorHilbertOperator (exteriorContract i) ω)
  let e (i j : Fin m) := hardyCommutator j i x ⊗ₜ[ℂ]
    exteriorHilbertOperator (exteriorContract i)
      (exteriorHilbertOperator (exteriorCreate j) ω)
  change (∑ j, ∑ i, a i j) + (∑ i, ∑ j, b i j) =
    (∑ j, (hardyShift j).adjoint (hardyShift j x)) ⊗ₜ[ℂ] ω - ∑ i, ∑ j, e i j
  calc
    _ = (∑ i, ∑ j, a i j) + (∑ i, ∑ j, b i j) := by rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, (a i j + b i j) := by simp only [Finset.sum_add_distrib]
    _ = (∑ j, (hardyShift j).adjoint (hardyShift j x) ⊗ₜ[ℂ] ω) -
        ∑ i, ∑ j, e i j := by
      have hpair (i j : Fin m) : a i j + b i j =
          (if i = j then (hardyShift j).adjoint (hardyShift j x) ⊗ₜ[ℂ] ω else 0) -
            e i j := hilbertKoszul_square_pair i j x ω
      simp_rw [hpair]
      simp only [Finset.sum_sub_distrib]
      congr 1
      simp
    _ = _ := by rw [TensorProduct.sum_tmul]

/-- In positive dimension, subtracting the identity gives the same negative finite error sum. -/
theorem hilbertKoszulDirac_square_sub_id {m : ℕ} (hm : 0 < m) :
    (hilbertKoszulDirac m).comp (hilbertKoszulDirac m) -
        ContinuousLinearMap.id ℂ (HardyKoszulSpace m) =
      -(∑ i : Fin m, ∑ j : Fin m, TensorProduct.mapL (hardyCommutator j i)
        ((exteriorHilbertOperator (exteriorContract i)).comp
          (exteriorHilbertOperator (exteriorCreate j)))) := by
  rw [hilbertKoszulDirac_square, hardyShift_sum_adjoint_comp hm, TensorProduct.mapL_id_id]
  abel

end CriticalEmbedding.NewBatch04
