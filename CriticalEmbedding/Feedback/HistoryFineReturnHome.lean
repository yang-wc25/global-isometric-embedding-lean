import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Harmonic widths at a fine receiver

A harmonic of any retained letter has native scale squared at least
half the letter wavelength. The receiver therefore pays an absolute
factor two at each derivative and the actual cubic scale in the fee.
There is no subtraction of a second width loss from the chosen grade.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

local notation "Pos" => {s : ℝ // 0 < s}

def historyFineSingleRate (source : ForcingSeedRate) (J : ℕ) (fixed growth : ℝ≥0) :
    ForcingSeedRate := source.times ⟨8*2^(J+2)*fixed,growth⟩

theorem history_fine_return_home
    {n J N i : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {domain sample : Set (E n)} {re im : E n → V} {u : {s : ℝ // 0 < s}}
    {h δ τ f : ℝ} (hp : 0 < h) (dp : 0 < δ) (width : δ ≤ 2*(u:ℝ)^2)
    (source : ForcingSeedRate) (fixed growth : ℝ≥0) (less : N ≤ J+2)
    (a : ForcingJet (J+2) u domain sample re f) (b : ForcingJet (J+2) u domain sample im f)
    (bound : (u:ℝ)^3*f ≤ source.value h δ τ i * h^(-(growth:ℝ)*τ) * (fixed:ℝ)) :
    let v : Pos := ⟨Real.sqrt δ,Real.sqrt_pos.mpr dp⟩
    ∃ fee : ℝ, ForcingJet N v domain sample re fee ∧ ForcingJet N v domain sample im fee ∧
      (historyFineSingleRate source J fixed growth).Pays h δ τ (i+1) fee := by
  intro v
  have nn : 0 ≤ f := a.budget.2.1
  have half : (v:ℝ) ≤ 2*(u:ℝ) := by
    change Real.sqrt δ ≤ _
    nlinarith [Real.sq_sqrt dp.le,u.property]
  have ratio : max 1 ((v:ℝ)/(u:ℝ)) ≤ 2 :=
    max_le (by norm_num) ((div_le_iff₀ u.property).mpr half)
  have ratio0 : 0 ≤ max 1 ((v:ℝ)/(u:ℝ)) := zero_le_one.trans (le_max_left _ _)
  have cube : (Real.sqrt δ)^3 ≤ 8*(u:ℝ)^3 :=
    (pow_le_pow_left₀ v.property.le half 3).trans_eq (by ring)
  let seed := source.value h δ τ i
  have charge : f ≤ 8*(seed * h^(-(growth:ℝ)*τ) * (fixed:ℝ)) * ((Real.sqrt δ)^3)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr dp) 3)]
    exact (mul_le_mul_of_nonneg_left cube nn).trans
      (by unfold seed; nlinarith only [bound])
  have paid : source.Pays h δ τ i seed :=
    ⟨source.value_nonneg hp.le dp.le _ _,le_rfl⟩
  refine ⟨_,a.change_width (v:=v) less Subset.rfl Subset.rfl,
    b.change_width (v:=v) less Subset.rfl Subset.rfl,?_⟩
  unfold historyFineSingleRate
  apply paid.mul_slot hp dp (mul_nonneg (pow_nonneg ratio0 _) nn)
  have scale := (pow_le_pow_left₀ ratio0 ratio N).trans
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) less)
  apply (mul_le_mul scale charge nn (by positivity)).trans_eq
  simp only [ForcingSeedRate.value,NNReal.coe_mul,NNReal.coe_ofNat,
    NNReal.coe_pow,Nat.cast_one,mul_one]
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast dp.le,←Real.rpow_neg dp.le]
  norm_num <;> ring

#print axioms historyFineSingleRate
#print axioms history_fine_return_home

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
