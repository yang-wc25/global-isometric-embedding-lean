import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder

/-! # Pay the first movement before entering the split

The normal construction uses the full purchased source coefficient.
Its actual first value contains a spare power of the same amplitude.
This gate pays that coefficient before the state is chosen, while both
the original construction and the compact split retain their own gates.
The complete feedback parameter is unchanged.
-/

noncomputable section
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {s : ℝ // 0 < s}

/-- Only the allowance for the actual first movement changes. The
source, error, determinant and every later movement remain the same. -/
def compactPhysicalBook (cost : NativeGridSeedCosts) : NativeGridSeedCosts :=
  {cost with meanMovement := fun i => if i = 0 then ⟨3,by norm_num⟩ else cost.meanMovement i}

theorem compact_physical_book (cost : NativeGridSeedCosts) :
    ((compactPhysicalBook cost).meanMovement 0 : ℝ) = 3 ∧
    (compactPhysicalBook cost).meanMovement 1 = cost.meanMovement 1 ∧
    (compactPhysicalBook cost).mean = cost.mean ∧
    (compactPhysicalBook cost).meanError = cost.meanError ∧
    (compactPhysicalBook cost).det = cost.det := by
  refine ⟨?_,by simp [compactPhysicalBook],rfl,rfl,rfl⟩
  simp only [compactPhysicalBook,ite_true] <;> rfl

/-- The price is fixed before the amplitude and independent of a later
field, observation point, failed state or chosen normal solution. -/
def physicalCompactCap (cost : NativeGridSeedCosts) (upper : Pos) : ℝ :=
  min (min (upper : ℝ) (1/2))
    ((3 / max 1 (cost.meanMovement 0 : ℝ)) ^ ((1/40 : ℝ)⁻¹))

theorem physical_compact_gate (cost : NativeGridSeedCosts) (upper : Pos) :
    ∃ cap : Pos, (cap : ℝ) = physicalCompactCap cost upper ∧
      (cap : ℝ) ≤ (upper : ℝ) ∧ (cap : ℝ) < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
        (cost.meanMovement 0 : ℝ) * h^(1/40 : ℝ) ≤ 3 := by
  let C : ℝ := max 1 (cost.meanMovement 0 : ℝ)
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have rp : 0 < 3/C := div_pos (by norm_num) cp
  have ep : 0 < (1/40 : ℝ) := by norm_num
  have pos : 0 < physicalCompactCap cost upper :=
    lt_min (lt_min upper.property (by norm_num)) (Real.rpow_pos_of_pos rp _)
  refine ⟨⟨_,pos⟩,rfl,(min_le_left _ _).trans (min_le_left _ _),
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num),?_⟩
  intro h hp small
  have power : h^(1/40 : ℝ) ≤ 3/C := by
    have bound := Real.rpow_le_rpow hp.le (small.trans (min_le_right _ _)) ep.le
    rwa [Real.rpow_inv_rpow rp.le ep.ne'] at bound
  calc
    _ ≤ C * h^(1/40 : ℝ) := mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg hp.le _)
    _ ≤ C * (3/C) := mul_le_mul_of_nonneg_left power cp.le
    _ = 3 := by field_simp [ne_of_gt cp]

variable {n : ℕ} {M Idx : Type*} [Fintype Idx] [DecidableEq Idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  {κ J S F : Type*} {q : ℕ} [DecidableEq κ] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)

/-- The compact movement changes no loss and therefore preserves the
entire selected parameter, including beta and eta, exactly. -/
theorem physical_compact_parameters
    (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    pricedGridParameters (κ:=κ) (q:=q) tensor dual basis atlas win stage m rates
      (compactPhysicalBook cost) =
    pricedGridParameters (κ:=κ) (q:=q) tensor dual basis atlas win stage m rates cost := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=κ) (Atlas₁:=Idx) (codim₁:=q) (Manifold₁:=M) tensor dual basis stage m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- The one amplitude enters both actual books. In particular replacing
the movement field does not silently reuse either book's old gate. -/
theorem physical_compact_installation_gate
    (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : Pos) :
    pricedGridParameters (κ:=κ) (q:=q) tensor dual basis atlas win stage m rates
      (compactPhysicalBook cost) =
      pricedGridParameters (κ:=κ) (q:=q) tensor dual basis atlas win stage m rates cost ∧
    ∃ cap : Pos,
      (cap : ℝ) ≤ pricedGridAmplitudeCap (κ:=κ) (q:=q) tensor dual basis
        atlas win stage m rates cost fraction ∧
      (cap : ℝ) ≤ pricedGridAmplitudeCap (κ:=κ) (q:=q) tensor dual basis
        atlas win stage m rates (compactPhysicalBook cost) fraction ∧
      (cap : ℝ) < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
        (cost.meanMovement 0 : ℝ) * h^(1/40 : ℝ) ≤ 3 := by
  let first := pricedGridAmplitudeCap (κ:=κ) (q:=q) tensor dual basis
    atlas win stage m rates cost fraction
  let second := pricedGridAmplitudeCap (κ:=κ) (q:=q) tensor dual basis
    atlas win stage m rates (compactPhysicalBook cost) fraction
  have firstPos : 0 < first := (pricedGridAmplitudeCap_spec (κ:=κ) (q:=q)
    tensor dual basis atlas win stage m rates cost fraction).1
  have secondPos : 0 < second := (pricedGridAmplitudeCap_spec (κ:=κ) (q:=q)
    tensor dual basis atlas win stage m rates (compactPhysicalBook cost) fraction).1
  let upper : Pos := ⟨min first second,lt_min firstPos secondPos⟩
  obtain ⟨cap,_,before,unit,paid⟩ := physical_compact_gate cost upper
  exact ⟨physical_compact_parameters (κ:=κ) (q:=q) tensor dual basis
    atlas win stage m rates cost,cap,before.trans (min_le_left _ _),
    before.trans (min_le_right _ _),unit,paid⟩

#print axioms compact_physical_book
#print axioms physical_compact_gate
#print axioms physical_compact_parameters
#print axioms physical_compact_installation_gate

end CriticalEmbedding.Feedback.PhysicalBand
