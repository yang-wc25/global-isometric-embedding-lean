import CriticalEmbedding.NewBatch08.HermitianKernelCutoff
import Mathlib.Tactic.NormNum

/-! The grade-zero bound for the two real carrier slots after the doubled term is removed. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace SchwartzMap

namespace CriticalEmbedding.NewBatch08

-- At grade zero the scalar input table is just a value bound. The
-- unit carrier is allowed to be discontinuous at p. Every term in the
-- finite doubled-carrier contraction appears in the real observable.
example {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    {d ell R A : ℝ} (hd : 0 < d) (hdell : d ≤ ell) (hR : 0 < R)
    (hA₀ : 0 ≤ A) (p : E) (χ : E → ℝ) (f g : 𝓢(E, EuclideanSpace ℂ ι))
    (K N : ℕ) (hχ : ContDiffOn ℝ 0 χ O)
    (hone : Set.EqOn χ (fun _ ↦ 1) (O ∩ Metric.ball p R))
    (hA : x ∉ Metric.ball p R → |χ x - 1| ≤ A) :
    let u : ℂ := if x = p then Complex.I else 1
    let a := centeredProfile d p f x
    let b := centeredProfile d p g x
    packetWeight d x p^K *
      |(χ x - 1) * (⟪realCarrierSlots u a, realCarrierSlots u b⟫ -
        (u^2 * ∑ i, a i * b i).re / 2)| ≤
      (d/R)^N * (A * ((schwartzPacketPrice (K+N) 0 f * schwartzPacketPrice 0 0 g)/2)) := by
  intro u a b
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    split <;> simp
  have he := carrierPairWithoutDouble_eq_half u hu a b
  change ⟪realCarrierSlots u a, realCarrierSlots u b⟫ - (u^2 * ∑ i, a i * b i).re / 2 =
    (1/2 : ℝ) * hermitianReal a b at he
  rw [he]
  have h := halfHermitianKernel_cutoff_defect_jet_le hO hx hd hdell hR hA₀ p χ f g K N 0
    hχ hone (by
      intro hout i hi
      have hi₀ : i = 0 := by omega
      subst i
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hA hout)
    0 le_rfl
  simpa only [a, b, pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h

-- Two slots of sizes 1 and 2 contribute 1+4 to the Hermitian trace.
-- Carrier i makes their real pairing zero. Removing the entire
-- doubled term, whose value is -5/2, restores precisely the half trace.
example :
    let a : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 2)
    ⟪realCarrierSlots Complex.I a, realCarrierSlots Complex.I a⟫ = 0 ∧
      (Complex.I^2 * ∑ i, a i * a i).re / 2 = -(5/2 : ℝ) ∧
      carrierPairWithoutDouble Complex.I a a = 5/2 := by
  intro a
  have hu : ‖Complex.I‖ = 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [realCarrier_inner_split Complex.I hu a a]
    norm_num [a, PiLp.toLp_apply, Fin.sum_univ_two]
  · norm_num [a, PiLp.toLp_apply, Fin.sum_univ_two]
  · rw [carrierPairWithoutDouble_eq_half Complex.I hu a a]
    norm_num [hermitianReal, a, PiLp.toLp_apply, Fin.sum_univ_two]

#check @halfHermitianKernel_cutoff_defect_jet_le
#print axioms halfHermitianKernel_cutoff_defect_jet_le

end CriticalEmbedding.NewBatch08
