import CriticalEmbedding.SignedPencils.P04.ConjugatePlane
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Find

/-! Positive Lagrangian completion and interpolation of marked phase rows
in real cotangent coordinates (manuscript line 1956). -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix

variable {ι : Type*} [Fintype ι]
local notation "V" => ((ι → ℂ) × (ι → ℂ))

abbrev PhasePositive (P : Submodule ℂ V) := ∀ z ∈ P, z ≠ 0 → 0 < phaseHermitianValue z
abbrev PhaseIsotropic (P : Submodule ℂ V) := ∀ x ∈ P, ∀ y ∈ P, phaseForm x y = 0

private theorem positive_rank_le (P : Submodule ℂ V) (hp : PhasePositive P) :
    Module.finrank ℂ P ≤ Fintype.card ι := by
  simpa using LinearMap.finrank_le_finrank_of_injective (positive_position_injective P hp)

/-- A positive isotropic subspace of dimension below half the ambient dimension
admits a strictly larger positive isotropic subspace. -/
theorem exists_larger_positive_isotropic (P : Submodule ℂ V) (hp : PhasePositive P) (hi : PhaseIsotropic P)
    (hd : Module.finrank ℂ P < Fintype.card ι) :
    ∃ Q : Submodule ℂ V, P < Q ∧ PhasePositive Q ∧ PhaseIsotropic Q := by
  let S := P ⊔ conjugatePhaseSpace P
  let W := phaseForm.orthogonal S
  have hWstar (z : V) (hz : z ∈ W) : star z ∈ W := by
    intro w hw
    have ha := hz (star w) (conjugate_closed_double P hw)
    have hb := phaseForm_conjugate (star w) z
    simpa only [star_star, ha, star_zero] using hb
  have hdis : Disjoint S W := Submodule.disjoint_def.mpr fun z hz hw =>
    doubled_phase_separating P hp hi hz hw
  have href := (phaseForm_isAlt (ι := ι)).isRefl
  have hc : IsCompl S W := (phaseForm.isCompl_orthogonal_iff_disjoint href).mpr hdis
  have hwnd : (phaseForm.restrict W).Nondegenerate := by
    apply (phaseForm.restrict_nondegenerate_iff_isCompl_orthogonal href).mpr
    change IsCompl W (phaseForm.orthogonal (phaseForm.orthogonal S))
    rw [phaseForm.orthogonal_orthogonal phaseForm_nondegenerate href]
    exact hc.symm
  have hwnz : W ≠ ⊥ := by
    intro h
    have hS : S = ⊤ := by simpa [h] using hc.sup_eq_top
    have hs := Submodule.finrank_sup_add_finrank_inf_eq P (conjugatePhaseSpace P)
    rw [← show S = P ⊔ conjugatePhaseSpace P from rfl, hS, finrank_conjugatePhaseSpace] at hs
    simp only [finrank_top, Module.finrank_prod, Module.finrank_pi] at hs
    omega
  obtain ⟨z, hz, hzpos⟩ := exists_positive_in_phase_complement W hwnz hWstar hwnd
  have hz' (p : V) (h : p ∈ P) : phaseForm p z = 0 :=
    hz p ((le_sup_left : P ≤ S) h)
  have hsz (p : V) (h : p ∈ P) : phaseForm (star p) z = 0 :=
    hz (star p) ((le_sup_right : conjugatePhaseSpace P ≤ S) (by simpa using h))
  have hzs (p : V) (h : p ∈ P) : phaseForm (star z) p = 0 := by
    rw [phaseForm_skew (star z) p]
    have he := phaseForm_conjugate (star p) z
    simp only [star_star, hsz p h, star_zero] at he
    rw [he, neg_zero]
  have hznot : z ∉ P := fun h => hzpos.ne' (phaseValue_zero_of_star_pair_zero (hsz z h))
  let Q := P ⊔ Submodule.span ℂ {z}
  have zQ : z ∈ Q := (le_sup_right : Submodule.span ℂ {z} ≤ Q) (Submodule.subset_span (by simp))
  have decomp (x : V) (hx : x ∈ Q) : ∃ p ∈ P, ∃ c : ℂ, x = p + c • z := by
    obtain ⟨p,hp',v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨p,hp',c,rfl⟩
  refine ⟨Q, lt_of_le_of_ne (le_sup_left : P ≤ Q) (fun h => hznot (h.ge zQ)), ?_, ?_⟩
  · intro x hx hnx
    obtain ⟨p, h, c, rfl⟩ := decomp x hx
    have hxz : phaseForm (star p) (c • z) = 0 := by simp only [map_smul, hsz p h, smul_zero]
    have hzx : phaseForm (star (c • z)) p = 0 := by
      rw [star_smul, map_smul, LinearMap.smul_apply, hzs p h, smul_zero]
    rw [phaseValue_add_of_orthogonal _ _ hxz hzx, phaseValue_smul]
    by_cases hP : p = 0
    · subst p
      have hc : c ≠ 0 := fun e => hnx (by simp [e])
      simpa [phaseHermitianValue] using mul_pos (Complex.normSq_pos.mpr hc) hzpos
    · exact add_pos_of_pos_of_nonneg (hp p h hP) (mul_nonneg (Complex.normSq_nonneg _) hzpos.le)
  · intro x hx y hy
    obtain ⟨p,hp',c,rfl⟩ := decomp x hx
    obtain ⟨q,hq',b,rfl⟩ := decomp y hy
    have hzr : phaseForm z q = 0 := by rw [phaseForm_skew, hz' q hq', neg_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hi p hp' q hq',
      hz' p hp', hzr, phaseForm_isAlt z, smul_zero, zero_add]

/-- Every positive isotropic subspace extends to half dimension. -/
theorem exists_positive_lagrangian_extension (S : Submodule ℂ V) (hs : PhasePositive S) (hi : PhaseIsotropic S) :
    ∃ P : Submodule ℂ V, S ≤ P ∧ Module.finrank ℂ P = Fintype.card ι ∧ PhasePositive P ∧ PhaseIsotropic P := by
  classical
  let k := Fintype.card ι
  let ok (r : ℕ) := ∃ P : Submodule ℂ V, S ≤ P ∧ PhasePositive P ∧ PhaseIsotropic P ∧ Module.finrank ℂ P = r
  have hseed : ok (Module.finrank ℂ S) := ⟨S, le_rfl, hs, hi, rfl⟩
  obtain ⟨P, hSP, hp, hiP, hr⟩ := Nat.findGreatest_spec (P := ok) (n := k) (positive_rank_le S hs) hseed
  refine ⟨P,hSP,?_,hp,hiP⟩
  by_contra hn
  have hlt := lt_of_le_of_ne (positive_rank_le P hp) hn
  obtain ⟨Q,hPQ,hQ,iQ⟩ := exists_larger_positive_isotropic P hp hiP hlt
  have hmax := Nat.le_findGreatest (P := ok) (n := k) (positive_rank_le Q hQ)
    (show ok (Module.finrank ℂ Q) from ⟨Q,hSP.trans hPQ.le,hQ,iQ,rfl⟩)
  have hstrict := Submodule.finrank_lt_finrank_of_lt hPQ
  omega

/-- The positive symmetric Gaussian graph interpolates all input phase pairs.
The extension is constructed from the original positive isotropic subspace. -/
theorem exists_positive_interpolating_hessian [DecidableEq ι] (S : Submodule ℂ V)
    (hs : ∀ z ∈ S, z ≠ 0 → 0 < phaseHermitianValue z)
    (hi : ∀ x ∈ S, ∀ y ∈ S, phaseSymplectic x y = 0) :
    ∃ H : Matrix ι ι ℂ, H.transpose = H ∧
      (∀ z ∈ S, H *ᵥ z.1 = z.2) ∧
      ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((fun i j => (H i j).im : Matrix ι ι ℝ) *ᵥ x) := by
  obtain ⟨P,hSP,hd,hp,hiP⟩ := exists_positive_lagrangian_extension S hs hi
  obtain ⟨H,⟨hgraph,hsym,hpos⟩,_⟩ := exists_unique_positive_graph P hd hp hiP
  exact ⟨H, hsym, fun z hz => (hgraph z.1 z.2).mp (hSP hz), hpos⟩

#print axioms exists_larger_positive_isotropic
#print axioms exists_positive_lagrangian_extension
#print axioms exists_positive_interpolating_hessian

end CriticalEmbedding.SignedPencils.P04
