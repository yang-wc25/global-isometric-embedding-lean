import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice

/-! Composition with the spatial scale computed from actual pointwise derivatives. -/

noncomputable section
open Set Filter Function
open scoped Classical ContDiff Topology BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option maxHeartbeats 1800000

/-- A scale computed from the actual spatial derivatives of a row at the
point. Its powers dominate every positive order through the chosen order. -/
def spatialRowJetScale {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (row : X→A) (x : X) (order : ℕ) : ℝ :=
  max 1 (∑ i∈Finset.range (order+1),‖iteratedFDeriv ℝ i row x‖)

private theorem spatialRowJetScale_power {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (row : X→A) (x : X) (order i : ℕ)
    (pos : 1 ≤ i) (hi : i≤order) :
    ‖iteratedFDeriv ℝ i row x‖≤(spatialRowJetScale row x order)^i := by
  let d := spatialRowJetScale row x order
  have one : 1≤d := le_max_left _ _
  have term : ‖iteratedFDeriv ℝ i row x‖≤d :=
    (Finset.single_le_sum (f:=fun l => ‖iteratedFDeriv ℝ l row x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right _ _)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  apply term.trans
  rw [pow_succ]
  have step : (1:ℝ)≤d^a := one_le_pow₀ one
  simpa only [one_mul] using mul_le_mul_of_nonneg_right step (zero_le_one.trans one)

theorem isOpen_spatial_operator_domain {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (row : X→A) {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (rowContinuous : ContinuousOn row Ω) : IsOpen (Ω∩row ⁻¹' U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact Filter.inter_mem (oΩ.mem_nhds hy.1)
    (((rowContinuous y hy.1).continuousAt (oΩ.mem_nhds hy.1)).eventually (oU.mem_nhds hy.2))

/-- Localize composition to the open smooth locus of the outer function.
Only the value of the row at the center has to belong to that locus. -/
theorem spatial_operator_comp_price {X A B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (row : X→A) (op : A→B)
    {Ω : Set X} {U : Set A} (openΩ : IsOpen Ω) (openU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ op U)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i op (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (op ∘ row) x‖≤(k.factorial:ℝ)*price*(spatialRowJetScale row x order)^k := by
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row openΩ openU sr.continuousOn
  have hv : x∈V := ⟨hx,hr⟩
  have outer (i : ℕ) (hi : i≤k) : ‖iteratedFDerivWithin ℝ i op U (row x)‖≤price := by
    rw [iteratedFDerivWithin_of_isOpen i openU hr]
    exact fees i hi
  have inner (i : ℕ) (pos : 1 ≤ i) (hi : i≤k) :
      ‖iteratedFDerivWithin ℝ i row V x‖≤(spatialRowJetScale row x order)^i := by
    rw [iteratedFDerivWithin_of_isOpen i ov hv]
    exact spatialRowJetScale_power row x order i pos (hi.trans hk)
  have bound := norm_iteratedFDerivWithin_comp_le so (sr.mono (show V⊆Ω from fun _ h => h.1))
    (by simp : (k:ℕ∞ω)≤∞) openU.uniqueDiffOn ov.uniqueDiffOn (show MapsTo row V U from fun _ h => h.2)
    hv outer inner
  rwa [iteratedFDerivWithin_of_isOpen k ov hv] at bound

#print axioms spatial_operator_comp_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
