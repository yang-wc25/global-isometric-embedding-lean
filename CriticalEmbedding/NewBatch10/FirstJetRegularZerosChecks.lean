import CriticalEmbedding.NewBatch10.FirstJetRegularZeros

open MeasureTheory Set
open scoped Topology ContDiff

set_option pp.deepTerms true

example (S : Set ((Fin 2 → ℝ) × ℝ)) (hS : IsOpen S) :
    ∀ᵐ a : (Fin 2 → ℝ) ∂MeasureTheory.volume,
      ∀ x : ℝ, (a, x) ∈ S → a 0 + a 1 * x = 0 → a 1 ≠ 0 := by
  let P := Fin 2 → ℝ
  let I := ContinuousLinearMap.id ℝ ℝ
  let π₀ : P →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : P →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let f (a : P) (x : ℝ) := a 0 + a 1 * x
  have hmat (a : P) (x : ℝ) : fderiv ℝ (f a) x = a 1 • I := by
    have hm : HasFDerivAt (f a) (a 1 • I) x :=
      ((hasFDerivAt_id x).const_smul (a 1)).const_add (a 0)
    exact hm.fderiv
  have hj : ContDiffOn ℝ ∞ (fun z : P × ℝ ↦ (f z.1 z.2, fderiv ℝ (f z.1) z.2)) S := by
    have h₀ : ContDiff ℝ ∞ (fun z : P × ℝ ↦ z.1 0) := π₀.contDiff.comp contDiff_fst
    have h₁ : ContDiff ℝ ∞ (fun z : P × ℝ ↦ z.1 1) := π₁.contDiff.comp contDiff_fst
    have heq : (fun z : P × ℝ ↦ (f z.1 z.2, fderiv ℝ (f z.1) z.2)) =
        (fun z : P × ℝ ↦ (z.1 0 + z.1 1 * z.2, z.1 1 • I)) := by
      funext z
      rw [hmat]
    rw [heq]
    exact ((h₀.add (h₁.mul contDiff_snd)).prodMk (h₁.smul_const I)).contDiffOn
  have hparam (a : P) (x : ℝ) :
      Function.Surjective (fderiv ℝ (fun q : P ↦ (f q x, fderiv ℝ (f q) x)) a) := by
    let Q : P →L[ℝ] (ℝ × (ℝ →L[ℝ] ℝ)) := (π₀ + x • π₁).prod (π₁.smulRight I)
    have heq : (fun q : P ↦ (f q x, fderiv ℝ (f q) x)) = ⇑Q := by
      funext q
      rw [hmat]
      apply Prod.ext
      · change q 0 + q 1 * x = q 0 + x * q 1
        rw [mul_comm (q 1) x]
      · rfl
    rw [heq, Q.fderiv]
    rintro ⟨v, D⟩
    let h : P := fun i ↦ if i = 0 then v - x * D 1 else D 1
    have h₀ : h 0 = v - x * D 1 := ite_eq_left rfl
    have h₁ : h 1 = D 1 := ite_eq_right (by decide : (1 : Fin 2) ≠ 0)
    refine ⟨h, ?_⟩
    apply Prod.ext
    · change h 0 + x * h 1 = v
      rw [h₀, h₁, sub_add_cancel]
    · apply ContinuousLinearMap.ext
      intro u
      change h 1 * u = D u
      calc
        h 1 * u = u * D 1 := (congrArg (fun r : ℝ ↦ r * u) h₁).trans (mul_comm _ _)
        _ = D (u • (1 : ℝ)) := (map_smul D u (1 : ℝ)).symm
        _ = D u := congrArg D (mul_one u)
  have hg := CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_firstJet_submersion
    S hS f hj (fun a x _ _ _ ↦ hparam a x)
  filter_upwards [hg] with a ha
  intro x hx hzero hslope
  obtain ⟨v, hv⟩ := ha x hx hzero (1 : ℝ)
  rw [hmat] at hv
  change a 1 * v = 1 at hv
  rw [hslope, zero_mul] at hv
  exact zero_ne_one hv

example :
    ∀ᵐ _a : (Fin 0 → ℝ) ∂MeasureTheory.volume,
      ∀ x : (Fin 0 → ℝ),
        Function.Surjective (fderiv ℝ (fun _ : Fin 0 → ℝ ↦ (0 : Fin 0 → ℝ)) x) := by
  let V := Fin 0 → ℝ
  let f : V → V → V := fun _ _ ↦ 0
  have hmat (a x : V) : fderiv ℝ (f a) x = 0 :=
    fderiv_const_apply (𝕜 := ℝ) (x := x) (0 : V)
  have hj : ContDiffOn ℝ ∞ (fun z : V × V ↦ (f z.1 z.2, fderiv ℝ (f z.1) z.2)) univ := by
    have heq : (fun z : V × V ↦ (f z.1 z.2, fderiv ℝ (f z.1) z.2)) =
        (fun _ : V × V ↦ ((0 : V), (0 : V →L[ℝ] V))) := by
      funext z
      rw [hmat z.1 z.2]
    rw [heq]
    exact contDiffOn_const
  have hg := CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_firstJet_submersion
    (p := 0) (X := V) (F := V) univ isOpen_univ f hj (fun _ _ _ _ hn ↦
      (hn (fun y ↦ ⟨0, Subsingleton.elim _ y⟩)).elim)
  filter_upwards [hg] with a ha
  intro x
  exact ha x (Set.mem_univ _) rfl

#print CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_firstJet_submersion
#print axioms CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_firstJet_submersion
