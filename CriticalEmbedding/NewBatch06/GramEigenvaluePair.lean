import CriticalEmbedding.NewBatch06.GramSpectrum
import CriticalEmbedding.NewBatch06.SpectralRatio

/-! The two signed roots of the physical Gram operator, TeX 1957. -/

open scoped ComplexOrder Topology
open Filter

namespace CriticalEmbedding.NewBatch06

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All nonzero complex spectral values are the two explicit real roots. -/
theorem mem_spectrum_iff_signed_gram_roots (U : Matrix ι (Fin 2) ℂ)
    (hU : (twoColumnGram U).PosDef) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (twoColumnOperator U) ↔
      z = (spectralPlus (gramCross U) (gramDet U) : ℂ) ∨
      z = (spectralMinus (gramCross U) (gramDet U) : ℂ) := by
  let a := gramCross U
  let d := gramDet U
  let p := spectralPlus a d
  let m := spectralMinus a d
  have hd : 0 < d := gramDet_pos_of_posDef U hU
  have hsum : (p : ℂ) + (m : ℂ) = 4 * (a : ℂ) := by
    exact_mod_cast spectral_sum a d
  have hprod : (p : ℂ) * (m : ℂ) = -4 * (d : ℂ) := by
    exact_mod_cast spectral_product (a := a) hd.le
  have hf : z ^ 2 - 4 * (a : ℂ) * z - 4 * (d : ℂ) = (z - p) * (z - m) := by
    linear_combination z * hsum - hprod
  rw [mem_spectrum_twoColumnOperator_iff U hz]
  change z ^ 2 - 4 * (a : ℂ) * z - 4 * (d : ℂ) = 0 ↔ _
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The witnesses come from the same pair of columns, with their signs,
spectral memberships, and Vieta identities. -/
theorem signed_gram_eigenvalues (U : Matrix ι (Fin 2) ℂ)
    (hU : (twoColumnGram U).PosDef) :
    let p := spectralPlus (gramCross U) (gramDet U)
    let m := spectralMinus (gramCross U) (gramDet U)
    0 < p ∧ m < 0 ∧
      (p : ℂ) ∈ spectrum ℂ (twoColumnOperator U) ∧
      (m : ℂ) ∈ spectrum ℂ (twoColumnOperator U) ∧
      p + m = 4 * gramCross U ∧ p * m = -4 * gramDet U := by
  dsimp only
  have hd := gramDet_pos_of_posDef U hU
  have hp := spectralPlus_pos (a := gramCross U) hd
  have hm := spectralMinus_neg (a := gramCross U) hd
  refine ⟨hp, hm, ?_, ?_, spectral_sum _ _, spectral_product hd.le⟩
  · exact (mem_spectrum_iff_signed_gram_roots U hU (Complex.ofReal_ne_zero.mpr hp.ne')).2
      (Or.inl rfl)
  · exact (mem_spectrum_iff_signed_gram_roots U hU (Complex.ofReal_ne_zero.mpr hm.ne)).2
      (Or.inr rfl)

/-- The spectral signs uniquely determine the two real values. -/
theorem signed_gram_roots_eq (U : Matrix ι (Fin 2) ℂ)
    (hU : (twoColumnGram U).PosDef) {p m : ℝ} (hp : 0 < p) (hm : m < 0)
    (hpK : (p : ℂ) ∈ spectrum ℂ (twoColumnOperator U))
    (hmK : (m : ℂ) ∈ spectrum ℂ (twoColumnOperator U)) :
    p = spectralPlus (gramCross U) (gramDet U) ∧
    m = spectralMinus (gramCross U) (gramDet U) := by
  have hd := gramDet_pos_of_posDef U hU
  have hpos := spectralPlus_pos (a := gramCross U) hd
  have hneg := spectralMinus_neg (a := gramCross U) hd
  obtain h | h := (mem_spectrum_iff_signed_gram_roots U hU
    (Complex.ofReal_ne_zero.mpr hp.ne')).1 hpK
  · have hp' := Complex.ofReal_injective h
    obtain k | k := (mem_spectrum_iff_signed_gram_roots U hU
      (Complex.ofReal_ne_zero.mpr hm.ne)).1 hmK
    · have hm' := Complex.ofReal_injective k
      rw [hm'] at hm
      exact (hm.not_ge hpos.le).elim
    · exact ⟨hp', Complex.ofReal_injective k⟩
  · have hp' := Complex.ofReal_injective h
    rw [hp'] at hp
    exact (hp.not_ge hneg.le).elim

/-- The ratio formula holds for any actual positive and negative spectral
values, without supplying either their ratio or a root equation. -/
theorem signed_gram_ratio_identity (U : Matrix ι (Fin 2) ℂ)
    (hU : (twoColumnGram U).PosDef) {p m : ℝ} (hp : 0 < p) (hm : m < 0)
    (hpK : (p : ℂ) ∈ spectrum ℂ (twoColumnOperator U))
    (hmK : (m : ℂ) ∈ spectrum ℂ (twoColumnOperator U)) :
    Real.sqrt (p / |m|) - 1 / Real.sqrt (p / |m|) =
      2 * gramCross U / Real.sqrt (gramDet U) := by
  obtain ⟨rfl, rfl⟩ := signed_gram_roots_eq U hU hp hm hpK hmK
  exact spectralRatio_identity (gramDet_pos_of_posDef U hU)

/-- A pair of local spectral branches needs no independent differentiability
assumption. Their quotient agrees near the crossing with the Gram expression. -/
theorem hasDerivAt_signed_gram_ratio {U : ℝ → Matrix ι (Fin 2) ℂ} {p m : ℝ → ℝ}
    {t a' d' : ℝ} (ha : HasDerivAt (fun s => gramCross (U s)) a' t)
    (hd : HasDerivAt (fun s => gramDet (U s)) d' t) (hzero : gramCross (U t) = 0)
    (hpos : (twoColumnGram (U t)).PosDef)
    (hbranches : ∀ᶠ s in 𝓝 t, (twoColumnGram (U s)).PosDef ∧
      0 < p s ∧ m s < 0 ∧ (p s : ℂ) ∈ spectrum ℂ (twoColumnOperator (U s)) ∧
      (m s : ℂ) ∈ spectrum ℂ (twoColumnOperator (U s))) :
    HasDerivAt (fun s => p s / |m s|) (2 * a' / Real.sqrt (gramDet (U t))) t := by
  apply (hasDerivAt_spectralRatio_at_zero_cross ha hd hzero
    (gramDet_pos_of_posDef (U t) hpos)).congr_of_eventuallyEq
  filter_upwards [hbranches] with s hs
  obtain ⟨hU, hp, hm, hpK, hmK⟩ := hs
  obtain ⟨h₁, h₂⟩ := signed_gram_roots_eq (U s) hU hp hm hpK hmK
  rw [h₁, h₂]
  rfl

end CriticalEmbedding.NewBatch06
