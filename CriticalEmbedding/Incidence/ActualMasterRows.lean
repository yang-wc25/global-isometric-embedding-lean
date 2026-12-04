import CriticalEmbedding.Incidence.Interfaces
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The actual master-row relation and the same weighted detector

These finite identities retain the actual diagonal `D`, including the pulse
coefficient, the same target amplitudes, the same code and the same positive
master scale. They connect the two real outputs in M1 to the detector of the
baseline relation (TeX 579–593, 725–782). The geometric exclusion of nonzero
outputs and the existence of a detecting code are separate inputs, not
assumed construction theorems.
-/

set_option autoImplicit false

open Matrix

namespace CriticalEmbedding.Incidence

/-- The actual two aggregate outputs of a proposed row relation. -/
def actualMasterOutput {q m : ℕ} (receiver : Fin q → Fin 2)
    (z : Fin q → ℝ) (V : Fin q → Fin m → ℝ) (δ : ℝ) (t : Fin q → ℝ)
    (a : Fin 2) : Fin m → ℝ :=
  ∑ i, if receiver i = a then (δ * t i * z i) • V i else 0

private theorem sum_linear_by_receiver {q m : ℕ} {T : Type*}
    [AddCommMonoid T] [Module ℝ T]
    (receiver : Fin q → Fin 2) (L : Fin 2 → (Fin m → ℝ) →ₗ[ℝ] T)
    (v : Fin q → Fin m → ℝ) :
    (∑ a, L a (∑ i, if receiver i = a then v i else 0)) =
      ∑ i, L (receiver i) (v i) := by
  classical
  simp only [map_sum]
  have hmap (a : Fin 2) (i : Fin q) :
      L a (if receiver i = a then v i else 0) =
        if receiver i = a then L a (v i) else 0 := by
    by_cases h : receiver i = a <;> simp [h]
  simp_rw [hmap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

/-- Expand a relation in the actual installed zero-coupling rows using
exactly its two aggregate outputs. No formal inputs are made independent
in this identity. -/
theorem combination_masterRows_eq {n q k m : ℕ}
    (baseline : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ) (t : Fin q → ℝ) :
    combination (masterRows baseline receiver D z δ C V H) t =
      combination baseline (fun i => D i * t i) +
      ∑ a, combination (H a) (C.mulVec (actualMasterOutput receiver z V δ t a)) := by
  let L : Fin 2 → (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    fun a => (combinationLinearMap (H a)).comp C.mulVecLin
  have each (i : Fin q) :
      t i • masterRows baseline receiver D z δ C V H i =
        (D i * t i) • baseline i + L (receiver i) ((δ * t i * z i) • V i) := by
    change t i • (D i • baseline i + (δ * z i) • L (receiver i) (V i)) = _
    rw [smul_add, smul_smul, smul_smul, map_smul]
    congr 1
    · rw [mul_comm]
    · congr 1
      ring
  calc
    combination (masterRows baseline receiver D z δ C V H) t =
        ∑ i, ((D i * t i) • baseline i + L (receiver i) ((δ * t i * z i) • V i)) :=
      Finset.sum_congr rfl (fun i _ => each i)
    _ = combination baseline (fun i => D i * t i) +
        ∑ a, L a (actualMasterOutput receiver z V δ t a) := by
      rw [Finset.sum_add_distrib, ← sum_linear_by_receiver receiver L]
      rfl
    _ = _ := rfl

/-- Dividing by the same actual diagonal in the detector exactly cancels
the baseline reweighting `w_i = D_i t_i`; the pulse is never set to one. -/
theorem actualMasterOutput_eq_weighted_aggregate {q m : ℕ}
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (V : Fin q → Fin m → ℝ)
    (δ : ℝ) (t : Fin q → ℝ) (hD : ∀ i, D i ≠ 0) (a : Fin 2) :
    actualMasterOutput receiver z V δ t a =
      δ • aggregate receiver D z V (fun i => D i * t i) a := by
  classical
  unfold actualMasterOutput aggregate
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : receiver i = a
  · simp only [ite_eq_left h, smul_smul]
    congr 1
    field_simp [hD i]
  · simp [h]

/-- The exact algebraic conclusion of the full-rank argument: if the same
code detects every nonzero baseline relation and the formal rank argument
has forced both actual outputs of each master null to vanish, the actual
master rows are independent. The output-exclusion producer is explicit. -/
theorem masterRows_independent_of_zero_outputs {n q k m : ℕ}
    (baseline : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hδ : δ ≠ 0) (hdetect : DetectsRelations baseline receiver D z V)
    (houtputs : ∀ t, combination (masterRows baseline receiver D z δ C V H) t = 0 →
      ∀ a, actualMasterOutput receiver z V δ t a = 0) :
    Function.Injective (combinationLinearMap (masterRows baseline receiver D z δ C V H)) := by
  let rows := masterRows baseline receiver D z δ C V H
  have hD : ∀ i, D i ≠ 0 := fun i => (hdetect.1 i).ne'
  have hkernel (t : Fin q → ℝ) (ht : combination rows t = 0) : t = 0 := by
    by_contra htn
    have hw : (fun i => D i * t i) ≠ 0 := by
      intro hz
      apply htn
      funext i
      have hi : D i * t i = 0 := congrFun hz i
      exact (mul_eq_zero.mp hi).resolve_left (hD i)
    have hout := houtputs t ht
    have hbase : combination baseline (fun i => D i * t i) = 0 := by
      have h := combination_masterRows_eq baseline receiver D z δ C V H t
      rw [ht] at h
      simpa only [hout, Matrix.mulVec_zero, combination, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        add_zero] using h.symm
    obtain ⟨a, ha⟩ := hdetect.2 _ hw hbase
    have hh := hout a
    rw [actualMasterOutput_eq_weighted_aggregate receiver D z V δ t hD a] at hh
    exact ha ((smul_eq_zero.mp hh).resolve_left hδ)
  intro u v huv
  have hz : combination rows (u - v) = 0 := by
    change (combinationLinearMap rows) (u - v) = 0
    rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp (hkernel (u - v) hz)

end CriticalEmbedding.Incidence
