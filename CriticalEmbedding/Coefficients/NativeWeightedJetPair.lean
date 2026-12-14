import CriticalEmbedding.Coefficients.NativeWeightedMaterialJets

/-!
# Product and affine coordinate estimates for weighted jets

A radial extension pairs one affine coordinate with the original
Gaussian tuple. Both entries use the same physical sampling width.
-/

noncomputable section

open Set CriticalEmbedding.Installation
open scoped ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- The product norm keeps the larger of the two actual spatial prices. -/
theorem weighted_jet_pair {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (left : X₀→Y₀) (right : X₀→Z₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smoothLeft : ContDiffOn ℝ ∞ left Ω)
    (smoothRight : ContDiffOn ℝ ∞ right Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J : ℕ) {R S : ℝ}
    (leftPrice : WeightedJetBound J v B left R)
    (rightPrice : WeightedJetBound J v B right S) :
    WeightedJetBound J v B (fun z => (left z,right z)) (max R S) := by
  refine ⟨leftPrice.1.trans (le_max_left _ _),?_⟩
  intro k hk x hx
  have hl := smoothLeft.contDiffAt (opened.mem_nhds (inside hx))
  have hr := smoothRight.contDiffAt (opened.mem_nhds (inside hx))
  rw [iteratedFDeriv_prodMk hl hr (by simp : (k:ℕ∞ω)≤∞),
    ContinuousMultilinearMap.opNorm_prod,
    mul_max_of_nonneg _ _ (pow_nonneg v.property.le _)]
  exact max_le_max (leftPrice.2 k hk x hx) (rightPrice.2 k hk x hx)

/-- The real radial coordinate is affine on the full material source.
Its first derivative is bounded independently of the number of marks;
every higher derivative is zero. -/
theorem radial_affine_price {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l:X→L[ℝ]ℝ) {a b:ℝ} (Z:Set X) (v:{w:ℝ//0<w}) (hv:(v:ℝ)≤1) (J:ℕ)
    (slope:‖l‖≤b) (value:∀x∈Z,‖a+l x‖≤b) (positive:0≤b) :
    WeightedJetBound J v Z (fun x=>a+l x) b := by
  refine ⟨positive,?_⟩
  intro k hk x hx
  rcases k with _|k
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using value x hx
  have df:fderiv ℝ (fun z=>a+l z)=fun _=>l := funext fun z=>(l.hasFDerivAt.const_add a).fderiv
  rcases k with _|k
  · rw [pow_one,norm_iteratedFDeriv_one,df]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans slope
  · rw [←norm_iteratedFDeriv_fderiv,df,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,mul_zero]
    exact positive

#print axioms weighted_jet_pair
#print axioms radial_affine_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
