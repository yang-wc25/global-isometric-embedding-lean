import CriticalEmbedding.Feedback.SpatialSamplingTariff

/-! Charge both quadratic channels at their original packet speed
and residual. The fourth slot of the executed order inventory pays
four copies of the spatial loss, of which a pair uses only two. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal BigOperators
namespace CriticalEmbedding.Convergence

/-- Transfer the actual speed once, at the original wavelength.
The residual sees every order through the same transition price. -/
def rawPairTransfer (T : ℝ) (m : ℕ) : ℝ≥0 :=
  ⟨|packetTransitionPrice T (m+2)| + ∑ k ∈ Finset.range (m+1), |packetTransportPrice T k|,
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩

theorem rawPairTransfer_paid {h δ d₀ speed total : ℝ} (T : ℝ) (m : ℕ) (K : ℝ≥0)
    (positive : 0 < δ) (wave : δ ≤ d₀) (move : 0 ≤ speed) (err : 0 ≤ total)
    (speedPrice : speed ≤ (K:ℝ)*h^(-(1/64:ℝ))) (errorPrice : total ≤ (K:ℝ)*h^(73/64:ℝ)) :
    let C := rawPairTransfer T m*K
    packetTransitionPrice T (m+2)*((max 1 (δ/d₀))^(m+2)*
      ((max 1 (d₀/d₀))^(m+3)*speed/d₀)) ≤ (C:ℝ)*h^(-(1/64:ℝ))/δ ∧
    ∀ k ≤ m, packetTransportPrice T k*(max 1 ((δ/d₀)^k)*total) ≤ (C:ℝ)*h^(73/64:ℝ) := by
  intro C
  have wp := positive.trans_le wave
  have le : δ/d₀ ≤ 1 := (div_le_one wp).mpr wave
  have coeff : (C:ℝ) = (rawPairTransfer T m:ℝ)*(K:ℝ) := rfl
  constructor
  · have cap : packetTransitionPrice T (m+2) ≤ (rawPairTransfer T m:ℝ) :=
      (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have price : speed/d₀ ≤ (K:ℝ)*h^(-(1/64:ℝ))/δ :=
      (div_le_div_of_nonneg_left move positive wave).trans (div_le_div_of_nonneg_right speedPrice positive.le)
    rw [max_eq_left le,div_self wp.ne',max_self,one_pow,one_pow,one_mul,one_mul,coeff]
    exact (mul_le_mul cap price (div_nonneg move wp.le) (rawPairTransfer T m).2).trans_eq (by ring)
  · intro k hk
    have cap : packetTransportPrice T k ≤ (rawPairTransfer T m:ℝ) :=
      (le_abs_self _).trans ((Finset.single_le_sum (f:=fun l ↦ |packetTransportPrice T l|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
          (le_add_of_nonneg_left (abs_nonneg _)))
    rw [max_eq_left (pow_le_one₀ (div_nonneg positive.le wp.le) le : (δ/d₀)^k ≤ 1),one_mul,coeff]
    exact (mul_le_mul cap errorPrice err (rawPairTransfer T m).2).trans_eq (mul_assoc _ _ _).symm

def rawPairLimit (cells : ℕ) (register unitCost : ℝ≥0) : {v : ℝ // 0 < v} :=
  let K := (cells:ℝ)*4*(register:ℝ)^2*(unitCost:ℝ)
  ⟨fixedSourceThreshold K (1/160) 1,(fixedSourceThreshold_spec
    (show 0 ≤ K by dsimp only [K]; positivity) (by norm_num : (0:ℝ) < 1/160) zero_lt_one).1⟩

/-- The two active indices contribute at most 1/320 loss. The
remaining margins for position and strain are 1/160 and 1/80. -/
theorem rawPairLimit_paid {h loss : ℝ} (hp : 0 < h)
    (cells : ℕ) (register unitCost : ℝ≥0)
    (tiny : h ≤ (rawPairLimit cells register unitCost:ℝ)) (reserve : loss ≤ 1/640)
    {active count : ℕ} (many : (active:ℝ) ≤ (register:ℝ)*h^(-loss))
    (size : count ≤ cells*(4*active^2)) :
    (count:ℝ)*(unitCost:ℝ)*h^(3/320:ℝ) ≤ 1 := by
  let K : ℝ := (cells:ℝ)*4*(register:ℝ)^2*(unitCost:ℝ)
  have kp : 0 ≤ K := by dsimp only [K]; positivity
  have pre := fixedSourceThreshold_spec kp (by norm_num : (0:ℝ) < 1/160) zero_lt_one
  have one : h ≤ 1 := tiny.trans pre.2.1.le
  have final := pre.2.2 h 1 hp tiny zero_lt_one le_rfl 1 le_rfl K kp le_rfl
  rw [one_mul,pow_one,mul_comm] at final
  have cardinal : (count:ℝ) ≤ (cells:ℝ)*(4*(active:ℝ)^2) := by exact_mod_cast size
  have bound : (count:ℝ) ≤ (cells:ℝ)*(4*((register:ℝ)*h^(-loss))^2) :=
    cardinal.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) many 2) (by norm_num)) (Nat.cast_nonneg _))
  calc
    _ ≤ (cells:ℝ)*(4*((register:ℝ)*h^(-loss))^2)*(unitCost:ℝ)*h^(3/320:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound unitCost.2) (Real.rpow_nonneg hp.le _)
    _ = K * ((h^(-loss))^2*h^(3/320:ℝ)) := by dsimp only [K]; ring
    _ ≤ K * h^(1/160:ℝ) := by
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp one ?_) kp
      push_cast
      linarith
    _ ≤ 1 := final

theorem rawPairLimit_fields {h δ loss : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (hd : 0 < δ) (one : δ ≤ 1) (cells : ℕ) (register unitCost : ℝ≥0)
    (tiny : h ≤ (rawPairLimit cells register unitCost:ℝ)) (reserve : loss ≤ 1/640)
    {active count : ℕ} (many : (active:ℝ) ≤ (register:ℝ)*h^(-loss))
    (size : count ≤ cells*(4*active^2)) :
    (count:ℝ)*((Real.sqrt h)^2*((unitCost:ℝ)*h^(-(1/64:ℝ))/δ)) ≤
        h^(1-1/40:ℝ)*δ^(-3/2:ℝ) ∧
    (count:ℝ)*((Real.sqrt h)^2*((unitCost:ℝ)*h^(73/64:ℝ))) ≤ h^(2+1/8:ℝ) := by
  have paid := rawPairLimit_paid hp cells register unitCost tiny reserve many size
  have shift : h^((1:ℝ)-(1/64)) = h^(3/320:ℝ)*h^(1-1/40:ℝ) := by
    rw [← Real.rpow_add hp]
    norm_num
  have slow : δ⁻¹ ≤ δ^(-3/2:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hd one (by norm_num)
  have tail : h^((1:ℝ)+73/64) ≤ h^(3/320:ℝ)*h^(2+1/8:ℝ) := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by norm_num)
  rw [Real.sq_sqrt hp.le]
  constructor
  · calc
      _ = (count:ℝ)*unitCost*h^((1:ℝ)-(1/64))*δ⁻¹ := by
        rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one]; ring
      _ = ((count:ℝ)*unitCost*h^(3/320:ℝ))*(h^(1-1/40:ℝ)*δ⁻¹) := by rw [shift]; ring
      _ ≤ h^(1-1/40:ℝ)*δ⁻¹ := mul_le_of_le_one_left (by positivity) paid
      _ ≤ _ := mul_le_mul_of_nonneg_left slow (Real.rpow_nonneg hp.le _)
  · calc
      _ = (count:ℝ)*unitCost*h^((1:ℝ)+73/64) := by rw [Real.rpow_add hp,Real.rpow_one]; ring
      _ ≤ (count:ℝ)*unitCost*(h^(3/320:ℝ)*h^(2+1/8:ℝ)) :=
        mul_le_mul_of_nonneg_left tail (by positivity)
      _ = ((count:ℝ)*unitCost*h^(3/320:ℝ))*h^(2+1/8:ℝ) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_left (by positivity) paid

#print axioms rawPairTransfer_paid
#print axioms rawPairLimit_paid
#print axioms rawPairLimit_fields

end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {Test M idx S F J : Type*} {n q : ℕ} [Fintype Test]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

/-- The fourth output rate in the same three-stage inventory pays
four copies of the primary loss. This estimate applies after every
metric and mean reserve without changing either sampling exponent. -/
theorem sampled_primary_fourfold (plan : SpatialGridPriceBook) (r : ℕ) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    ((plan.seed r).primaryCount.loss:ℝ)*(P.β+P.η) ≤ 1/640 := by
  intro P
  let m := samplingGrade r
  let R := fun l ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r l)).buffered
  let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
  let inventory := nativeGridParameterLoss (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
    j dual basis r m R cost (nativeGridCountRate idx n)
  let book := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
    j dual basis m (nativeGridFeedbackDepth n r) R cost (nativeGridCountRate idx n)
  have paid := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ (2:Fin 3))
  change (4*((plan.seed r).primaryCount.loss:ℝ)+((book.1 2).loss:ℝ))*(P.β+P.η) ≤ 1/160 at paid
  have extra := mul_nonneg (book.1 2).loss.property (add_nonneg P.beta_pos.le P.eta_pos.le)
  rw [add_mul,mul_assoc] at paid
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 4)).mp
  exact ((le_add_of_nonneg_right extra).trans paid).trans (by norm_num)

#print axioms sampled_primary_fourfold

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
