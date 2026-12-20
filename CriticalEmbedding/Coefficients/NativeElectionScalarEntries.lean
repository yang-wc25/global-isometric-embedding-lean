import CriticalEmbedding.Coefficients.NativePolarOperatorPrice
import CriticalEmbedding.Coefficients.NativeReachedSheetNormalization
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice

/-!
# Scalar Entry Thresholds & Mixed Price Geometry Helpers

Extracted cleanly from `NativeSmoothedShapeElection.lean`, with zero dependence on
`NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, `NativeOriginalMaterialSpectralRoom`,
or `OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.NewBatch09
open IsManifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}

/-- The closed carrier windows are fixed using only the original cutoff atlas.
In particular their transition prices can be read before any native origins,
terminal radius, reached comparison state or source placement. -/
theorem exists_original_mixed_price_geometry (chart : «ι» → M)
    (preferred : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i)) :
    ∃ G : MixedPriceGeometry atlas, ∀ i, originalCutoffBody atlas chart i ⊆ interior (G.window i) := by
  classical
  have valid (i : «ι») : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
    simpa only [← preferred i] using atlas.supportCutoff i
  have each (i : «ι») : ∃ K : Set M, IsCompact K ∧ originalCutoffBody atlas chart i ⊆ interior K ∧
      K ⊆ (atlas.chart i).source := by
    apply exists_compact_between (originalCutoffBody_compact atlas chart i (valid i)) (atlas.chart i).open_source
    simpa only [preferred i] using originalCutoffBody_source atlas chart i (valid i)
  choose K compact interiorK covered using each
  exact ⟨⟨K, fun i => (compact i).isClosed, covered⟩, interiorK⟩

/-- Only the positive-order density entries through the paid order occur in
the physical tail. Bounds on other entries of either table are unnecessary. -/
theorem physicalSharedTailPrice_of_majorant (J : ℕ) (late early : ℕ → ℝ × ℝ)
    (majorant : ∀ k : ℕ, 0 < k → k ≤ J → |(late k).2| ≤ |(early k).2|) :
    physicalSharedTailPrice J late ≤ physicalSharedTailPrice J early := by
  unfold physicalSharedTailPrice
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro s _
  exact majorant (s.val + 1) (Nat.succ_pos _) ((Nat.succ_le_of_lt s.isLt).trans (Nat.le_of_lt_succ p.isLt))

/-- For the actual formula used in the two physical bands, a larger positive
tail costs a smaller first amplitude. This compares the explicit thresholds
themselves, so the earlier purchase can be passed unchanged to the later
positive-stage return. -/
theorem physicalSharedDensityEntry_of_majorant {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (flight radius : ℝ) (late early : ℕ → ℝ × ℝ) (J : ℕ)
    (majorant : ∀ k : ℕ, 0 < k → k ≤ J → |(late k).2| ≤ |(early k).2|) :
    physicalSharedDensityEntry P flight radius early J ≤ physicalSharedDensityEntry P flight radius late J := by
  have base : 1 ≤ physicalSharedTailPrice J late := by
    simpa using physicalSharedTailPrice_prefix J late (p := 0) (Nat.zero_le _)
  have cost : 128 * physicalSharedTailPrice J late ≤ 128 * physicalSharedTailPrice J early :=
    mul_le_mul_of_nonneg_left (physicalSharedTailPrice_of_majorant J late early majorant) (by norm_num)
  let target : ℝ := min 1 ((1 : ℝ) / 2)
  have targetNN : 0 ≤ target := by norm_num [target]
  have low : 0 < 128 * physicalSharedTailPrice J late + 1 := by linarith only [base]
  have high : 0 < 128 * physicalSharedTailPrice J early + 1 := low.trans_le (add_le_add cost le_rfl)
  have ratio : target / (128 * physicalSharedTailPrice J early + 1) ≤
      target / (128 * physicalSharedTailPrice J late + 1) :=
    div_le_div_of_nonneg_left targetNN low (add_le_add cost le_rfl)
  unfold physicalSharedDensityEntry fixedSourceThreshold
  apply min_le_min le_rfl
  apply min_le_min le_rfl
  exact Real.rpow_le_rpow (div_nonneg targetNN high.le) ratio
    (inv_nonneg.mpr (add_pos P.beta_pos P.eta_pos).le)

/-- Spend the same first amplitude on the actual attained table and every
finite density polynomial, even when a later choice of estimates changes the
positive-order fee within the early majorant. -/
theorem physicalSharedDensityEntry_prefix_of_majorant {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (flight radius : ℝ) (late early : ℕ → ℝ × ℝ) (J : ℕ) (hf : 0 ≤ flight) (hr : 0 < radius)
    (majorant : ∀ k : ℕ, 0 < k → k ≤ J → |(late k).2| ≤ |(early k).2|)
    (h : ℝ) (pos : 0 < h) (small : h ≤ physicalSharedDensityEntry P flight radius early J) :
    h ≤ physicalSharedDensityEntry P flight radius late J ∧ h ≤ physicalObserverEntry stage flight radius ∧
      ∀ p ≤ J, 128 * (1 + ∑ s : Fin p, |(late (s.val + 1)).2|) * h ^ (P.β + P.η) ≤ 1 / 2 := by
  have entry := small.trans (physicalSharedDensityEntry_of_majorant P flight radius late early J majorant)
  obtain ⟨observer, full⟩ := (physicalSharedDensityEntry_spec P flight radius late J hf hr).2 h pos entry
  refine ⟨entry, observer, ?_⟩
  intro p degree
  have bounded := mul_le_mul_of_nonneg_left (physicalSharedTailPrice_prefix J late degree) (by norm_num : 0 ≤ (128 : ℝ))
  exact (mul_le_mul_of_nonneg_right bounded (Real.rpow_nonneg pos.le _)).trans full

/-- Choose the spatial lattice order before either price. On each physical
band its mesh error has the same majorant as the material Taylor tail. -/
theorem exists_fixed_flight_mesh_order {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (p : ℕ) :
    ∃ Ngrid : ℕ, 0 < Ngrid ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x : ℝ,
      (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
      let d := Real.sqrt (h ^ x)
      let w := (1 + 32 : ℝ) * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
      let step := d * h ^ par.β
      0 < step ∧ step ≤ d ∧ (step / d) ^ Ngrid ≤ (d / w) ^ (p + 1) := by
  let gain := blockExponent stage / 640
  let exponent := (gain + par.β) * ((p + 1 : ℕ) : ℝ)
  have gainPos : 0 < gain := div_pos (blockExponent_pos stage) (by norm_num)
  have expoPos : 0 < exponent := mul_pos (add_pos gainPos par.beta_pos) (by positivity)
  obtain ⟨Ngrid, greater⟩ := exists_nat_gt (exponent / par.β)
  have covers : exponent < par.β * (Ngrid : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ par.beta_pos).mp greater
  have gridPos : 0 < Ngrid := by
    by_contra! zero
    rw [show Ngrid = 0 by omega] at covers
    simp only [Nat.cast_zero, mul_zero] at covers
    linarith only [expoPos, covers]
  refine ⟨Ngrid, gridPos, ?_⟩
  intro h hp hOne x band d w step
  have dd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp x)
  have factor : 0 < h ^ par.β := Real.rpow_pos_of_pos hp _
  have sr : step / d = h ^ par.β := by
    change d * h ^ par.β / d = h ^ par.β
    field_simp [dd.ne']
  have root : d = h ^ (x / 2) := by
    dsimp only [d]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    congr 1
    ring
  have gUpper : x / 2 - (blockExponent stage / 2 - gain) ≤ gain + par.β := by
    rcases band with eq | eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have rescale : d / w = (128 / 33 : ℝ) * h ^ (x / 2 - (blockExponent stage / 2 - gain)) := by
    rw [root, Real.rpow_sub hp]
    dsimp only [w, gain]
    field_simp [(Real.rpow_pos_of_pos hp (blockExponent stage / 2 - blockExponent stage / 640)).ne']
    ring
  have oneBand : h ^ (gain + par.β) ≤ d / w := by
    rw [rescale]
    exact (Real.rpow_le_rpow_of_exponent_ge hp hOne gUpper).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) (by norm_num))
  refine ⟨mul_pos dd factor, mul_le_of_le_one_right dd.le (Real.rpow_le_one hp.le hOne par.beta_pos.le), ?_⟩
  calc
    _ = h ^ (par.β * (Ngrid : ℝ)) := by rw [sr, Real.rpow_mul_natCast hp.le]
    _ ≤ h ^ exponent := Real.rpow_le_rpow_of_exponent_ge hp hOne covers.le
    _ = (h ^ (gain + par.β)) ^ (p + 1) := by dsimp only [exponent]; rw [Real.rpow_mul_natCast hp.le]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) oneBand _

/-- The same mesh order applies to the finite Gaussian sum and both
physical widths. Its definition does not use the packet or its price. -/
noncomputable def fixedPrimaryMeshOrder {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (p : ℕ) : ℕ :=
  (exists_fixed_flight_mesh_order par p).choose

/-- The two spatial errors use one early scalar ceiling. The continuous
error retains the placed strain, and the lattice term retains its separate
Taylor and Gaussian mesh contributions. -/
theorem fixed_primary_spatial_budget {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (p : ℕ) (continuousFee gridFee tolerance : ℝ) (gridNonnegative : 0 ≤ gridFee)
    {h x : ℝ} (hp : 0 < h) (hOne : h ≤ 1)
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) :
    let d := Real.sqrt (h ^ x)
    let w := (1 + 32 : ℝ) * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
    let step := d * h ^ par.β
    let material := (d / w) ^ (p + 1)
    let mesh := (step / d) ^ (fixedPrimaryMeshOrder par p)
    (continuousFee + 2 * gridFee) * material ≤ tolerance * h ^ (9 / 8 : ℝ) →
      0 < step ∧ step ≤ d ∧ mesh ≤ material ∧
        material * continuousFee + (material + mesh) * gridFee ≤ tolerance * h ^ (9 / 8 : ℝ) := by
  intro d w step material mesh bought
  obtain ⟨positive, small, estimate⟩ := (exists_fixed_flight_mesh_order par p).choose_spec.2 h hp hOne x band
  refine ⟨positive, small, estimate, ?_⟩
  calc
    _ ≤ material * continuousFee + (material + material) * gridFee :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl estimate) gridNonnegative)
    _ = (continuousFee + 2 * gridFee) * material := by ring
    _ ≤ _ := bought

/-- The original scalar feedback threshold pays the angular remainder on the
entire interval of actual amplitudes, including its prescribed upper endpoint. -/
theorem angular_moment_entry {β radius cost tolerance : ℝ} (degree : ℕ)
    (radiusNN : 0 ≤ radius) (costNN : 0 ≤ cost) (pos : 0 < tolerance)
    (gap : (9 / 8 : ℝ) < ((degree + 1 : ℕ) : ℝ) * β) :
    ∃ cap > 0, cap ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ cap →
      cost * (radius * h ^ β) ^ (degree + 1) ≤ tolerance * h ^ (9 / 8 : ℝ) := by
  let e := ((degree + 1 : ℕ) : ℝ) * β
  let bill := cost * radius ^ (degree + 1)
  have eb : 0 < e - (9 / 8 : ℝ) := sub_pos.mpr gap
  have nn : 0 ≤ bill := mul_nonneg costNN (pow_nonneg radiusNN _)
  have bought := fixedSourceThreshold_spec nn eb pos
  refine ⟨min 1 (fixedSourceThreshold bill (e - (9 / 8 : ℝ)) tolerance),
    lt_min zero_lt_one bought.1, min_le_left _ _, ?_⟩
  intro h hp used
  have paid := bought.2.2 h 1 hp (used.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl bill nn le_rfl
  have coeff : h ^ (e - (9 / 8 : ℝ)) * bill ≤ tolerance := by simpa only [one_mul, mul_one, pow_one] using paid
  have split : (h ^ β) ^ (degree + 1) = h ^ (e - (9 / 8 : ℝ)) * h ^ (9 / 8 : ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    dsimp only [e]
    ring
  calc
    cost * (radius * h ^ β) ^ (degree + 1) = (h ^ (e - (9 / 8 : ℝ)) * bill) * h ^ (9 / 8 : ℝ) := by
      rw [mul_pow, split]; dsimp only [bill]; ring
    _ ≤ tolerance * h ^ (9 / 8 : ℝ) := mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg hp.le _)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
