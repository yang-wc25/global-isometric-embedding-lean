import CriticalEmbedding.Coefficients.NativeRadialGaussianOperators
import CriticalEmbedding.Coefficients.NativeRadialGaussianParameters
import CriticalEmbedding.Coefficients.NativeWeightedMaterialHost

/-!
# Derivative cost of a radial dilation on the full product of sheet variables

The bound uses the original Gaussian tuple evaluated after a linear
contraction and one affine radial scale. The value allowance for the
tuple stays separate from its weighted derivative allowance, so the
outer derivative bound can be fixed before the sheet is selected.
-/

noncomputable section

open Set CriticalEmbedding.Installation
open scoped ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- The real radial coordinate is affine on the full material source.
Its first derivative is bounded independently of the number of marks. All higher
derivatives vanish. -/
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

#print axioms radial_affine_price

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped NativeRadialOperators

/-- Precomposition with the contraction costs at most one at every order.
The tuple and scale share the same width in the final composition. -/
theorem weighted_radial_gaussian_dilation
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    {Ω B : Set Y} {K : Set X} (v : {t : ℝ // 0 < t}) (small : (v:ℝ) ≤ 1) (J : ℕ)
    (projection : X →L[ℝ] Y) (contract : ‖projection‖ ≤ 1)
    (row : Y → RadialGaussianTuple n)
    (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ row Ω)
    (inside : B ⊆ Ω) (maps : MapsTo projection K B)
    (linear : X →L[ℝ] ℝ) (offset radius zeroCost cost outer : ℝ)
    (slope : ‖linear‖ ≤ 1 + radius)
    (range : ∀ x ∈ K, offset + linear x ∈ Icc 1 (1 + radius))
    (zero : ∀ x ∈ K, ‖row (projection x)‖ ≤ zeroCost)
    (paid : WeightedJetBound J v B row cost)
    (positive : 0 < outer)
    (price : ∀ α ∈ Icc 1 (1 + radius), ∀ q : RadialGaussianTuple n, ‖q‖ ≤ zeroCost → ∀ m ≤ J,
      ‖iteratedFDeriv ℝ m (fun t : ℝ × RadialGaussianTuple n ↦ radialGaussianParameters n t.1 t.2)
        (α,q)‖ ≤ outer) :
    WeightedJetBound J v K
      (fun x ↦ radialGaussianParameters n (offset + linear x) (row (projection x)))
      ((J.factorial:ℝ)*outer*(1+((J:ℝ)+1)*max (1+radius) cost)^J) := by
  let scale := fun x ↦ offset + linear x
  have nonnegative := (norm_nonneg linear).trans slope
  have value (x : X) (hx : x ∈ K) : ‖offset + linear x‖ ≤ 1+radius := by
    rw [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le (range x hx).1)]
    exact (range x hx).2
  have affine := radial_affine_price linear (a:=offset) K v small J slope value nonnegative
  have old := weighted_jet_precompose_contraction projection contract row opened smooth
    inside maps v J paid
  have first : ContDiff ℝ ∞ scale := contDiff_const.add linear.contDiff
  have second : ContDiffOn ℝ ∞ (row ∘ projection) (projection ⁻¹' Ω) :=
    smooth.comp projection.contDiff.contDiffOn (fun _ h ↦ h)
  have domain := opened.preimage projection.continuous
  have fits : K ⊆ projection ⁻¹' Ω := fun _ h ↦ inside (maps h)
  have pair := weighted_jet_pair scale (row ∘ projection) domain first.contDiffOn second
    fits v J affine old
  let f := fun x ↦ (scale x,row (projection x))
  have joint : ContDiffOn ℝ ∞ f (projection ⁻¹' Ω) := first.contDiffOn.prodMk second
  let out := fun t : ℝ × RadialGaussianTuple n ↦ radialGaussianParameters n t.1 t.2
  refine ⟨?_,?_⟩
  · have priceNonneg : 0 ≤ max (1+radius) cost := nonnegative.trans (le_max_left _ _)
    positivity
  intro k hk x hx
  exact weighted_spatial_operator_comp_price f out domain (isOpen_Ioi.prod isOpen_univ)
    joint (radialGaussianParameters_smooth n) x (fits hx) hx
    ⟨zero_lt_one.trans_le (range x hx).1, mem_univ _⟩ v J _ outer pair
    (price _ (range x hx) _ (zero x hx)) k hk

#print axioms weighted_radial_gaussian_dilation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
