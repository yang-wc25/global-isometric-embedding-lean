import CriticalEmbedding.NewBatch08.FiniteGuardedSqrt

/-! # Finite corrected amplitudes with data on a broad patch

The constant is inherited from the existing finite quantitative assembly.
The same actual intensity has zero germ off the closed guard support, so no
regularity of the baseline representative outside the broad patch is needed.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.NewBatch08

/-- Uniform derivatives of the same finite corrected amplitude from inputs
that are smooth and priced only on the active broad patch. The constant is
chosen before all finite menus, domains, scales and input functions. -/
theorem finite_guarded_sqrt_scaled_jets_of_localQ (j : ℕ) (m Z A B : ℝ)
    (hm : 0 < m) (hZ : 0 ≤ Z) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ {D ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
        (I : Finset ι) (degree : ι → ℕ) (C : ι → ℝ)
        (_hdegree : ∀ a ∈ I, 1 ≤ degree a)
        (O U S : Set D) (_hO : IsOpen O) (_hU : IsOpen U) (_hSO : S ⊆ O)
        (ζ Q e0 : D → ℝ) (r : ι → D → ℝ)
        (_hcover : O ∩ tsupport ζ ⊆ U)
        (_hζ : ContDiffOn ℝ ∞ ζ O) (_hQ : ContDiffOn ℝ ∞ Q (O ∩ U))
        (_h0 : ContDiffOn ℝ ∞ e0 (O ∩ U))
        (_hr : ∀ a ∈ I, ContDiffOn ℝ ∞ (r a) (O ∩ U))
        (_hζpos : ∀ x ∈ O, 0 ≤ ζ x)
        (_hplateau0 : ∀ x ∈ O, e0 x ≠ 0 → ζ x = 1)
        (_hplateauR : ∀ a ∈ I, ∀ x ∈ O, r a x ≠ 0 → ζ x = 1)
        (ell d : ℝ) (_hell : 0 < ell) (_hd : 0 ≤ d) (_hsmall : d / ell ≤ 1)
        (_hbudget : (d / ell) * ∑ a ∈ I, C a ≤ m / 2)
        (_hbase : ∀ x ∈ S ∩ tsupport ζ, m ≤ Q x + e0 x)
        (_hζb : ∀ i ≤ j, ∀ x ∈ S ∩ tsupport ζ,
          ell ^ i * ‖iteratedFDeriv ℝ i ζ x‖ ≤ Z)
        (_hQb : ∀ i ≤ j, ∀ x ∈ S ∩ tsupport ζ,
          ell ^ i * ‖iteratedFDeriv ℝ i Q x‖ ≤ A)
        (_h0b : ∀ i ≤ j, ∀ x ∈ S ∩ tsupport ζ,
          ell ^ i * ‖iteratedFDeriv ℝ i e0 x‖ ≤ B)
        (_hrb : ∀ a ∈ I, ∀ i ≤ j, ∀ x ∈ S ∩ tsupport ζ,
          ell ^ degree a * (ell ^ i * ‖iteratedFDeriv ℝ i (r a) x‖) ≤ C a),
        ∀ k ≤ j, ∀ x ∈ S,
          ell ^ k * ‖iteratedFDeriv ℝ k
            (fun y ↦ Real.sqrt (guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) y)) x‖ ≤ R := by
  obtain ⟨R, hR, hbound⟩ := finite_guarded_sqrt_scaled_jets j m Z A B hm hZ
  refine ⟨R, hR, ?_⟩
  intro D ι _ _ I degree C hdegree O U S hO hU hSO ζ Q e0 r hcover hζ hQ h0 hr
    hζpos hplateau0 hplateauR ell d hell hd hsmall hbudget hbase hζb hQb h0b hrb
  have hsub : S ∩ tsupport ζ ⊆ O ∩ U := by
    intro x hx
    exact ⟨hSO hx.1, hcover ⟨hSO hx.1, hx.2⟩⟩
  have hlocal := hbound I degree C hdegree (O ∩ U) (S ∩ tsupport ζ)
    (hO.inter hU) hsub ζ Q e0 r (hζ.mono inter_subset_left) hQ h0 hr
    (fun x hx ↦ hζpos x hx.1) (fun x hx ↦ hplateau0 x hx.1)
    (fun a ha x hx ↦ hplateauR a ha x hx.1)
    ell d hell hd hsmall hbudget (fun x hx ↦ hbase x hx.1) hζb hQb h0b hrb
  intro k hk x hx
  by_cases hxζ : x ∈ tsupport ζ
  · exact hlocal k hk x ⟨hx, hxζ⟩
  · have hz : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxζ
    have hplateau := finiteInnerCorrection_plateau I degree d hplateau0 hplateauR
    have hfactor := guardedSqrt_eqOn_plateau (Q := Q) hζpos hplateau
    have hzero : (fun y ↦ Real.sqrt
        (guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) y)) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hO.mem_nhds (hSO hx), hz] with y hy hyz
      calc
        Real.sqrt (guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) y) =
            ζ y * Real.sqrt (Q y + finiteInnerCorrection I degree d e0 r y) := hfactor hy
        _ = 0 := by rw [show ζ y = 0 from hyz, zero_mul]
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa using hR

#print axioms finite_guarded_sqrt_scaled_jets_of_localQ

end CriticalEmbedding.NewBatch08
