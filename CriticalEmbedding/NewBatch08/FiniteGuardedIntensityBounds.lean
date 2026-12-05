import CriticalEmbedding.NewBatch08.FiniteGuardedSqrt

/-!
# Values of the finite corrected intensity at sampling sites

The scalar from TeX 3049–3075 is sampled at a fixed center at TeX
2982–2985. Its closed interval here is obtained from values of the actual
guard, coefficient, leading correction and higher finite terms.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace CriticalEmbedding.NewBatch08

/-- The same finite corrected intensity recovered as a square has an
explicit upper bound on the entire sampling set, including the zero
guard outside its closed support. -/
theorem finite_guarded_intensity_mem_Icc {X ι : Type*} [TopologicalSpace X]
    (I : Finset ι) (degree : ι → ℕ) (ζ Q e0 : X → ℝ) (r : ι → X → ℝ)
    (C : ι → ℝ) {S : Set X} {d ell m Z Aq B0 : ℝ}
    (hell : 0 < ell) (hd : 0 ≤ d) (hsmall : d / ell ≤ 1)
    (hm : 0 < m) (hZ : 0 ≤ Z) (hAq : 0 ≤ Aq) (hB0 : 0 ≤ B0)
    (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hplateau0 : ∀ x ∈ S, e0 x ≠ 0 → ζ x = 1)
    (hplateauR : ∀ a ∈ I, ∀ x ∈ S, r a x ≠ 0 → ζ x = 1)
    (hbase : ∀ x ∈ S ∩ tsupport ζ, m ≤ Q x + e0 x)
    (hprice : ∀ a ∈ I, ∀ x ∈ S ∩ tsupport ζ, ell^degree a * |r a x| ≤ C a)
    (hbudget : (d/ell) * ∑ a ∈ I, C a ≤ m/2)
    (hζ : ∀ x ∈ S ∩ tsupport ζ, |ζ x| ≤ Z)
    (hQ : ∀ x ∈ S ∩ tsupport ζ, |Q x| ≤ Aq)
    (h0 : ∀ x ∈ S ∩ tsupport ζ, |e0 x| ≤ B0) :
    ∀ x ∈ S, guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) x ∈
      Set.Icc 0 (Z^2*Aq + B0 + m/2) := by
  intro x hx
  have hroot := finite_guarded_sqrt_recoverOn I degree ζ Q e0 r C hell hd hsmall hm
    hdegree hplateau0 hplateauR hbase hprice hbudget x hx
  refine ⟨?_, ?_⟩
  · exact (sq_nonneg _).trans_eq hroot.2.1
  by_cases hz : x ∈ tsupport ζ
  · have hxζ : x ∈ S ∩ tsupport ζ := ⟨hx, hz⟩
    have hsq : ζ x ^ 2 ≤ Z ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (ζ x)) hZ).mpr (hζ x hxζ)
    have hguarded : ζ x ^ 2 * Q x ≤ Z ^ 2 * Aq :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hQ x hxζ)) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hsq hAq)
    have htail := (finite_positive_degree_tail_abs_le I degree (fun a ↦ r a x) C
      hell hd hsmall hdegree (fun a ha ↦ hprice a ha x hxζ)).trans hbudget
    calc
      _ ≤ Z^2*Aq + (B0 + m/2) :=
        add_le_add hguarded (add_le_add ((le_abs_self _).trans (h0 x hxζ))
          ((le_abs_self _).trans htail))
      _ = _ := by ring
  · have hplateau := finiteInnerCorrection_plateau I degree d hplateau0 hplateauR
    have hfactor := guardedIntensity_eqOn_plateau (Q := Q) hplateau
    calc
      _ = ζ x ^ 2 * (Q x + finiteInnerCorrection I degree d e0 r x) := hfactor hx
      _ = 0 := by rw [image_eq_zero_of_notMem_tsupport hz, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul]
      _ ≤ _ := by positivity

#print axioms finite_guarded_intensity_mem_Icc

end CriticalEmbedding.NewBatch08
