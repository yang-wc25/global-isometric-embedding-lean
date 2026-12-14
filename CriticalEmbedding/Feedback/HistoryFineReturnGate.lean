import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Buy all three physical weight budgets in advance

An increase in the second or third mean can enter a later source
coefficient. Apply the entry gate to all three exact price tables.
This construction takes no displacement, support box or measured site.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (raw t).buffered)
local notation "cutsₛ" => (nativeGridCountRate «ι» n)
local notation:max "pricesₛ" K:arg => (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m)
local notation:max "bookₛ" K:arg => (prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg => (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis atlas win r m raw K)

local notation "Pos" => {s : ℝ // 0 < s}

def historyFineWeightQuote : ℝ :=
  let table := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m depthₛ ratesₛ (pricesₛ cost) cutsₛ (parₛ cost)
  let weight := earlyMixedWeightPrices (κ:=ℕ⊕ℕ) (q:=q)
    j β basis atlas win m depthₛ ratesₛ table cost.primaryCount.coefficient
  ∑ a, ((weight a).1^2 + (weight a).2^2)

private theorem fine_quote_gate (B : ℝ) (large : 1 ≤ B) (u upper : {s : ℝ // 0 < s}) :
    ∃ limit : Pos, (limit:ℝ) ≤ upper ∧ (limit:ℝ) ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ limit →
        ∀ coeff gain : ℝ, coeff ≤ B → 1/40 ≤ gain → coeff*h^gain ≤ u := by
  have bp := zero_lt_one.trans_le large
  have pp : 0 < (u:ℝ)/B := div_pos u.property bp
  let exponent : ℝ := 1/40
  have ep : 0 < exponent := by norm_num [exponent]
  let cap := ((u:ℝ)/B)^exponent⁻¹
  have cp : 0 < cap := Real.rpow_pos_of_pos pp _
  refine ⟨⟨min (min (upper:ℝ) 1) cap,lt_min (lt_min upper.property zero_lt_one) cp⟩,
    (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),?_⟩
  intro h hp room coeff gain fee lower
  have small : h ≤ 1 := room.trans ((min_le_left _ _).trans (min_le_right _ _))
  have high : h ≤ cap := room.trans (min_le_right _ _)
  have power : h^exponent ≤ (u:ℝ)/B := by
    have bound := Real.rpow_le_rpow hp.le high ep.le
    unfold cap at bound
    rwa [Real.rpow_inv_rpow pp.le ep.ne'] at bound
  calc
    _ ≤ B*h^gain := mul_le_mul_of_nonneg_right fee (Real.rpow_nonneg hp.le _)
    _ ≤ B*((u:ℝ)/B) := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_ge hp small lower).trans power) bp.le
    _ = (u:ℝ) := by field_simp [bp.ne']

theorem history_fine_return_gate (middle last : NativeGridSeedCosts) (fraction u : Pos) :
    let amount := historyFineWeightQuote (q:=q) j β basis atlas win r m raw
    let entry := fun K => pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q)
      j β basis atlas win r m raw K fraction
    let cap := max 1 (max (amount cost) (max (amount middle) (amount last)))
    ∃ limit : Pos,
      (limit:ℝ) ≤ entry cost ∧ (limit:ℝ) ≤ entry middle ∧ (limit:ℝ) ≤ entry last ∧
      amount cost ≤ cap ∧ amount middle ≤ cap ∧ amount last ≤ cap ∧
      ∀ h : ℝ, 0 < h → h ≤ limit →
        ∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*h^gain ≤ u := by
  intro amount entry cap
  have pos (K : NativeGridSeedCosts) : 0 < entry K :=
    (pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=q) j β basis atlas win r m raw K fraction).1
  let top : Pos := ⟨min (entry cost) (min (entry middle) (entry last)),
    lt_min (pos cost) (lt_min (pos middle) (pos last))⟩
  obtain ⟨limit,bound,_,paid⟩ := fine_quote_gate cap (le_max_left _ _) u top
  have tailBound : (limit:ℝ) ≤ min (entry middle) (entry last) := bound.trans (min_le_right _ _)
  have full : max (amount cost) (max (amount middle) (amount last)) ≤ cap := le_max_right _ _
  have tailFee := (le_max_right _ _).trans full
  exact ⟨limit,bound.trans (min_le_left _ _),tailBound.trans (min_le_left _ _),
    tailBound.trans (min_le_right _ _),(le_max_left _ _).trans full,
    (le_max_left _ _).trans tailFee,(le_max_right _ _).trans tailFee,paid⟩

#print axioms historyFineWeightQuote
#print axioms history_fine_return_gate

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
