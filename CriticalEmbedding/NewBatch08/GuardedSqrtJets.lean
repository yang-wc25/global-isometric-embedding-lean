import CriticalEmbedding.NewBatch08.GuardedSqrt
import CriticalEmbedding.Correction.Phase1.NativeDerivativeBounds
import GlobalEmbedding.Paper.IncrementsPositiveReserveAmplitude

/-! # Uniform finite derivatives of the actual guarded square root

The guard may vanish. On its closed support the corrected coefficient has a
positive reserve, and off that support the amplitude vanishes on a neighborhood.
The scalar square-root bound is the positive-reserve theorem of the pinned
export. The three derivative tables below concern the original input fields.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

/-- A single budget controls every scaled derivative of the canonical
nonnegative root, through the chosen grade. Its choice precedes all chart
domains, scales and input functions. A positive lower bound for the corrected
coefficient is needed only at priced points in the closed guard support. -/
theorem guardedSqrt_scaled_jets (j : ℕ) (c Z A B : ℝ) (hc : 0 < c) (hZ : 0 ≤ Z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
        (O S : Set D) (_hO : IsOpen O) (_hSO : S ⊆ O) (ζ Q e : D → ℝ)
        (_hζ : ContDiffOn ℝ ∞ ζ O) (_hQ : ContDiffOn ℝ ∞ Q O) (_he : ContDiffOn ℝ ∞ e O)
        (_hnonneg : ∀ y ∈ O, 0 ≤ ζ y) (_hplateau : ∀ y ∈ O, e y ≠ 0 → ζ y = 1)
        (ell : ℝ) (_hell : 0 < ell) (_hfloor : ∀ y ∈ S ∩ tsupport ζ, c ≤ Q y + e y)
        (_hζb : ∀ i ≤ j, ∀ y ∈ S, ell^i * ‖iteratedFDeriv ℝ i ζ y‖ ≤ Z)
        (_hQb : ∀ i ≤ j, ∀ y ∈ S, ell^i * ‖iteratedFDeriv ℝ i Q y‖ ≤ A)
        (_heb : ∀ i ≤ j, ∀ y ∈ S, ell^i * ‖iteratedFDeriv ℝ i e y‖ ≤ B),
        ∀ k ≤ j, ∀ x ∈ S, ell^k * ‖iteratedFDeriv ℝ k
          (fun y ↦ Real.sqrt (guardedIntensity ζ Q e y)) x‖ ≤ C := by
  obtain ⟨R, hR, hroot⟩ := GlobalEmbedding.Paper.increments_sqrt_reserve_scaled_jets j c (A+B) hc
  have hZR := mul_nonneg hZ hR
  refine ⟨(2:ℝ)^j * (Z*R), mul_nonneg (by positivity) hZR, ?_⟩
  intro D _ _ O S hO hSO ζ Q e hζ hQ he hnonneg hplateau ell hell hfloor hζb hQb heb
  let T := S ∩ tsupport ζ
  have hsum : ContDiffOn ℝ ∞ (fun y ↦ Q y + e y) O := hQ.add he
  have hab (i : ℕ) (hi : i ≤ j) (y : D) (hy : y ∈ T) :
      ell ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ Q y + e y) y‖ ≤ A + B := by
    have hyO : y ∈ O := hSO hy.1
    have hQy : ContDiffAt ℝ i Q y := (hQ.contDiffAt (hO.mem_nhds hyO)).of_le (by simp)
    have hey : ContDiffAt ℝ i e y := (he.contDiffAt (hO.mem_nhds hyO)).of_le (by simp)
    change ell ^ i * ‖iteratedFDeriv ℝ i (Q + e) y‖ ≤ A + B
    rw [iteratedFDeriv_add_apply hQy hey]
    calc
      _ ≤ ell^i * (‖iteratedFDeriv ℝ i Q y‖ + ‖iteratedFDeriv ℝ i e y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hell.le i)
      _ ≤ A + B := by
        rw [mul_add]
        exact add_le_add (hQb i hi y hy.1) (heb i hi y hy.1)
  have hsqrt := hroot O T hO (fun _ hy ↦ hSO hy.1) (fun y ↦ Q y + e y) hsum ell hell hfloor hab
  intro k hk x hx
  have hxO := hSO hx
  have hfactor := guardedSqrt_eqOn_plateau (Q := Q) hnonneg hplateau
  have hgerm : (fun y ↦ Real.sqrt (guardedIntensity ζ Q e y)) =ᶠ[𝓝 x]
      (fun y ↦ ζ y * Real.sqrt (Q y + e y)) := by
    filter_upwards [hO.mem_nhds hxO] with y hy
    exact hfactor hy
  rw [(hgerm.iteratedFDeriv ℝ k).eq_of_nhds]
  by_cases hxζ : x ∈ tsupport ζ
  · have hxT : x ∈ T := ⟨hx, hxζ⟩
    let P := O ∩ (fun y ↦ Q y + e y) ⁻¹' Ioi (0 : ℝ)
    have hP : IsOpen P := hsum.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
    have hxP : x ∈ P := ⟨hxO, hc.trans_le (hfloor x hxT)⟩
    have hζP : ContDiffOn ℝ k ζ P := (hζ.mono inter_subset_left).of_le (by simp)
    have hrootP : ContDiffOn ℝ k (fun y ↦ Real.sqrt (Q y + e y)) P :=
      ((hsum.mono inter_subset_left).sqrt (fun _ hy ↦ hy.2.ne')).of_le (by simp)
    have hprod := CriticalEmbedding.Correction.Phase1.weighted_inner_jet_le hζP hrootP
      hP.uniqueDiffOn hxP hell.le
      (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen i hP hxP]; exact hζb i (hi.trans hk) x hx)
      (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen i hP hxP]; exact hsqrt i (hi.trans hk) x hxT)
    have hb : ell^k * ‖iteratedFDeriv ℝ k (fun y ↦ ζ y * Real.sqrt (Q y + e y)) x‖ ≤
        (2:ℝ)^k * (Z*R) := by
      simpa only [Real.inner_apply, iteratedFDerivWithin_of_isOpen k hP hxP] using hprod
    exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hZR)
  · have hz : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxζ
    have hzero : (fun y ↦ ζ y * Real.sqrt (Q y + e y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hz] with y hy
      rw [show ζ y = 0 from hy, zero_mul]
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa using (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j) hZR)

#print axioms guardedSqrt_scaled_jets

end CriticalEmbedding.NewBatch08
