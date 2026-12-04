module

public import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units

/-! Small measuring coupling on chart buffers, manuscript lines 783–798 and 1465–1476. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def couplingOperator (L : X → E →L[ℝ] E) (z : ℝ × X) : E →L[ℝ] E :=
  1 - z.1 • L z.2

noncomputable def couplingInverse (L : X → E →L[ℝ] E) (z : ℝ × X) : E →L[ℝ] E :=
  Ring.inverse (couplingOperator L z)

variable [FiniteDimensional ℝ E]

/-- On a single open neighborhood of a full compact coupling interval times the
material buffer, the actual inverse is two-sided and jointly as smooth as the coefficients. -/
theorem smallCouplingInverseOn {r : ℕ∞ω} (L : X → E →L[ℝ] E) (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hL : ContDiffOn ℝ r L U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Ω : Set (ℝ × X), IsOpen Ω ∧
      Icc (-δ) δ ×ˢ K ⊆ Ω ∧ Ω ⊆ Prod.snd ⁻¹' U ∧
      (∀ z ∈ Ω, IsUnit (couplingOperator L z) ∧
        couplingOperator L z * couplingInverse L z = 1 ∧
        couplingInverse L z * couplingOperator L z = 1) ∧
      ContDiffOn ℝ r (couplingInverse L) Ω := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := couplingOperator L
  let W : Set (ℝ × X) := Prod.snd ⁻¹' U
  have hW : IsOpen W := hU.preimage continuous_snd
  have hA : ContDiffOn ℝ r A W :=
    contDiffOn_const.sub (contDiff_fst.contDiffOn.smul
      (hL.comp contDiff_snd.contDiffOn (fun _ hz => hz)))
  let Ω := W ∩ A ⁻¹' {T : E →L[ℝ] E | IsUnit T}
  have hΩ : IsOpen Ω := hA.continuousOn.isOpen_inter_preimage hW Units.isOpen
  have hLK : ContinuousOn (fun x => ‖L x‖) K := (hL.continuousOn.mono hKU).norm
  obtain ⟨b, hb⟩ := hK.bddAbove_image hLK
  let B : ℝ := max 0 b + 1
  have hB : 0 < B := by
    dsimp [B]
    linarith [le_max_left (0 : ℝ) b]
  have hlt (x : X) (hx : x ∈ K) : ‖L x‖ < B := by
    have hb' : ‖L x‖ ≤ b := hb ⟨x, hx, rfl⟩
    dsimp [B]
    linarith [le_max_right (0 : ℝ) b]
  refine ⟨B⁻¹, inv_pos.mpr hB, Ω, hΩ, ?_, (fun _ hz => hz.1), ?_, ?_⟩
  · intro z hz
    have ha : |z.1| ≤ B⁻¹ := abs_le.mpr hz.1
    have hnorm : ‖z.1 • L z.2‖ < 1 := by
      calc
        ‖z.1 • L z.2‖ = |z.1| * ‖L z.2‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ B⁻¹ * ‖L z.2‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ < B⁻¹ * B := mul_lt_mul_of_pos_left (hlt z.2 hz.2) (inv_pos.mpr hB)
        _ = 1 := inv_mul_cancel₀ hB.ne'
    refine ⟨hKU hz.2, ?_⟩
    change IsUnit (1 - z.1 • L z.2)
    simpa only [Units.val_oneSub] using (Units.oneSub (z.1 • L z.2) hnorm).isUnit
  · intro z hz
    have hu : IsUnit (couplingOperator L z) := hz.2
    refine ⟨hu, ?_⟩
    obtain ⟨u, hu⟩ := hu
    change couplingOperator L z * Ring.inverse (couplingOperator L z) = 1 ∧
      Ring.inverse (couplingOperator L z) * couplingOperator L z = 1
    rw [← hu, Ring.inverse_unit]
    exact ⟨u.mul_inv, u.inv_mul⟩
  · intro z hz
    obtain ⟨u, hu⟩ := (show IsUnit (A z) from hz.2)
    have hInv : ContDiffAt ℝ r Ring.inverse (A z) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hInv.comp_contDiffWithinAt z ((hA.mono (fun _ hz => hz.1)) z hz)

/-- The actual inverse solves the measuring equation on the same interval; applying it
to the prescribed right-hand side preserves joint smoothness on the same open chart. -/
theorem smallCouplingMeasuredSolution {r : ℕ∞ω}
    (L : X → E →L[ℝ] E) (b : X → E) (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hL : ContDiffOn ℝ r L U) (hb : ContDiffOn ℝ r b U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Ω : Set (ℝ × X), IsOpen Ω ∧ Icc (-δ) δ ×ˢ K ⊆ Ω ∧
      ContDiffOn ℝ r (fun z => couplingInverse L z (b z.2)) Ω ∧
      ∀ z ∈ Ω, couplingOperator L z (couplingInverse L z (b z.2)) = b z.2 := by
  obtain ⟨δ, hδ, Ω, hΩ, hsub, hdom, hu, hinv⟩ :=
    smallCouplingInverseOn L U K hU hK hKU hL
  refine ⟨δ, hδ, Ω, hΩ, hsub, hinv.clm_apply (hb.comp contDiff_snd.contDiffOn hdom), ?_⟩
  intro z hz
  exact congrArg (fun T : E →L[ℝ] E => T (b z.2)) (hu z hz).2.1

/-- The very same nonzero coupling radius controls invertibility and all spatial
derivatives of the inverse through any prescribed finite order on the buffer. -/
theorem smallCouplingInverseFiniteOrders (r : ℕ) (L : X → E →L[ℝ] E) (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hL : ContDiffOn ℝ r L U) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      (∀ ε ∈ Icc (-δ) δ, ∀ x ∈ K, IsUnit (couplingOperator L (ε, x))) ∧
      ∀ j ≤ r, ∀ ε ∈ Icc (-δ) δ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => couplingInverse L (ε, y)) x‖ ≤ C := by
  obtain ⟨δ, hδ, Ω, hΩ, hsub, _, hu, hinv⟩ := smallCouplingInverseOn L U K hU hK hKU hL
  obtain ⟨C, hC, hjet⟩ :=
    compactSmoothParameterFiniteOrdersOn (I := Unit) r (fun _ => couplingInverse L)
      (fun _ => Ω) (fun _ => hΩ) (fun _ => hinv) (Icc (-δ) δ) K
      isCompact_Icc hK (fun _ => hsub)
  exact ⟨δ, C, hδ, hC, fun ε hε x hx => (hu (ε, x) (hsub ⟨hε, hx⟩)).1, hjet ()⟩

#print axioms smallCouplingInverseOn
#print axioms smallCouplingMeasuredSolution
#print axioms smallCouplingInverseFiniteOrders

end CriticalEmbedding.Coefficients.Continuation
