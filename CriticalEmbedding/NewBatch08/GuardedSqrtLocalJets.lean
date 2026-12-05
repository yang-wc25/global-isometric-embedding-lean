import CriticalEmbedding.NewBatch08.GuardedSqrtJets

/-! # Square-root estimates with data defined on a broad patch

The coefficient and signed correction are smooth only where their jets are
used. The canonical root is identically zero on the open complement of the
closed guard support in the observation domain.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch08

/-- A single budget precedes the choice of both open domains, all functions,
and the width. The inputs may have arbitrary regularity off the broad patch. -/
theorem guardedSqrt_scaled_jets_of_localQ (j : ℕ) (c Z A B : ℝ) (hc : 0 < c) (hZ : 0 ≤ Z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
        (O U S : Set D) (_hO : IsOpen O) (_hU : IsOpen U) (_hSO : S ⊆ O) (ζ Q e : D → ℝ)
        (_hcover : O ∩ tsupport ζ ⊆ U) (_hζ : ContDiffOn ℝ ∞ ζ O)
        (_hQ : ContDiffOn ℝ ∞ Q (O ∩ U)) (_he : ContDiffOn ℝ ∞ e (O ∩ U))
        (_hnonneg : ∀ y ∈ O, 0 ≤ ζ y) (_hplateau : ∀ y ∈ O, e y ≠ 0 → ζ y = 1)
        (ell : ℝ) (_hell : 0 < ell) (_hfloor : ∀ y ∈ S ∩ tsupport ζ, c ≤ Q y + e y)
        (_hζb : ∀ i ≤ j, ∀ y ∈ S ∩ tsupport ζ, ell^i * ‖iteratedFDeriv ℝ i ζ y‖ ≤ Z)
        (_hQb : ∀ i ≤ j, ∀ y ∈ S ∩ tsupport ζ, ell^i * ‖iteratedFDeriv ℝ i Q y‖ ≤ A)
        (_heb : ∀ i ≤ j, ∀ y ∈ S ∩ tsupport ζ, ell^i * ‖iteratedFDeriv ℝ i e y‖ ≤ B),
        ∀ k ≤ j, ∀ x ∈ S, ell^k * ‖iteratedFDeriv ℝ k
          (fun y ↦ Real.sqrt (guardedIntensity ζ Q e y)) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := guardedSqrt_scaled_jets j c Z A B hc hZ
  refine ⟨C, hC, ?_⟩
  intro D _ _ O U S hO hU hSO ζ Q e hcover hζ hQ he hnonneg hplateau ell hell hfloor hζb hQb heb
  have hsub : S ∩ tsupport ζ ⊆ O ∩ U := by
    intro x hx
    exact ⟨hSO hx.1, hcover ⟨hSO hx.1, hx.2⟩⟩
  have hlocal := hbound (O ∩ U) (S ∩ tsupport ζ) (hO.inter hU) hsub ζ Q e
    (hζ.mono inter_subset_left) hQ he (fun y hy ↦ hnonneg y hy.1)
    (fun y hy ↦ hplateau y hy.1) ell hell (fun y hy ↦ hfloor y hy.1) hζb hQb heb
  intro k hk x hx
  by_cases hxζ : x ∈ tsupport ζ
  · exact hlocal k hk x ⟨hx, hxζ⟩
  · have hz : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxζ
    have hfactor := guardedSqrt_eqOn_plateau (Q := Q) hnonneg hplateau
    have hzero : (fun y ↦ Real.sqrt (guardedIntensity ζ Q e y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hO.mem_nhds (hSO hx), hz] with y hy hyz
      calc
        Real.sqrt (guardedIntensity ζ Q e y) = ζ y * Real.sqrt (Q y + e y) := hfactor hy
        _ = 0 := by rw [show ζ y = 0 from hyz, zero_mul]
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa using hC

#print axioms guardedSqrt_scaled_jets_of_localQ

end CriticalEmbedding.NewBatch08
