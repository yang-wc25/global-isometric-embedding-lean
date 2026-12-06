import CriticalEmbedding.NewBatch10.EqualDimRegularZeros

open MeasureTheory Set
open scoped Topology ContDiff

set_option pp.deepTerms true

example :
    ∀ᵐ a : (Fin 1 → ℝ) ∂MeasureTheory.volume,
      ∀ x : ℝ, x ^ 2 - a 0 = 0 → x ≠ 0 := by
  let P := Fin 1 → ℝ
  let A : P →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let C : (P × ℝ) →L[ℝ] ℝ := A.comp (ContinuousLinearMap.fst ℝ P ℝ)
  let T := ContinuousLinearMap.snd ℝ P ℝ
  let I := ContinuousLinearMap.id ℝ ℝ
  let f (z : P × ℝ) : ℝ := z.2 ^ 2 - z.1 0
  have hf : ContDiffOn ℝ ∞ f univ := by
    have h₀ : ContDiff ℝ ∞ (fun z : P × ℝ ↦ z.1 0) := C.contDiff
    exact ((contDiff_snd.pow 2).sub h₀).contDiffOn
  have htotal (z : P × ℝ) :
      HasFDerivAt f (z.2 • T + z.2 • T - C) z := by
    have hT : HasFDerivAt (Prod.snd : P × ℝ → ℝ) T z := hasFDerivAt_snd
    have hC : HasFDerivAt (fun w : P × ℝ ↦ w.1 0) C z := C.hasFDerivAt
    have h : HasFDerivAt (fun w : P × ℝ ↦ w.2 * w.2 - w.1 0)
        (z.2 • T + z.2 • T - C) z := (hT.mul hT).sub hC
    simpa only [f, pow_two] using h
  have honto (z : P × ℝ) : Function.Surjective (fderiv ℝ f z) := by
    intro v
    refine ⟨((fun _ : Fin 1 ↦ -v), 0), ?_⟩
    rw [(htotal z).fderiv]
    change z.2 * 0 + z.2 * 0 - -v = v
    simp
  have hmat (a : P) (x u : ℝ) :
      fderiv ℝ (fun y : ℝ ↦ f (a, y)) x u = (2 * x) * u := by
    have hi : HasFDerivAt (id : ℝ → ℝ) I x := hasFDerivAt_id x
    have hm : HasFDerivAt (fun y : ℝ ↦ y * y - a 0) (x • I + x • I) x :=
      (hi.mul hi).sub_const (a 0)
    have heq : fderiv ℝ (fun y : ℝ ↦ f (a, y)) x = x • I + x • I := by
      simpa only [f, pow_two] using hm.fderiv
    rw [heq]
    change x * u + x * u = (2 * x) * u
    ring
  have hg := CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
    (p := 1) (X := ℝ) (F := ℝ) rfl univ isOpen_univ f hf (fun z _ _ _ ↦ honto z)
  filter_upwards [hg] with a ha
  intro x hx hzero
  obtain ⟨u, hu⟩ := ha x (mem_univ _) hx (1 : ℝ)
  have hbad : (2 * x) * u = 1 := (hmat a x u).symm.trans hu
  rw [hzero, mul_zero, zero_mul] at hbad
  exact zero_ne_one hbad

example :
    ∀ᵐ _a : (Fin 0 → ℝ) ∂MeasureTheory.volume,
      ∀ x : (Fin 0 → ℝ),
        Function.Surjective (fderiv ℝ (fun _ : Fin 0 → ℝ ↦ (0 : Fin 0 → ℝ)) x) := by
  let V := Fin 0 → ℝ
  let f : V × V → V := fun _ ↦ 0
  have hf : ContDiffOn ℝ ∞ f univ := contDiffOn_const
  have hg := CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
    (p := 0) (X := V) (F := V) rfl univ isOpen_univ f hf (fun _ _ _ hn ↦
      (hn (fun y ↦ ⟨0, Subsingleton.elim _ y⟩)).elim)
  filter_upwards [hg] with a ha
  intro x
  exact ha x (mem_univ _) rfl

#print CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
#print axioms CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
