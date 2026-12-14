import CriticalEmbedding.Convergence.PhysicalLowNeighbourhood
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorApproximation
import CriticalEmbedding.Convergence.Smoothing.UnifiedEstimates

/-!
# Weighted tensor jets from values and one high order

Test the same tensor before and after a second convolution at width b.
The new convolution uses only a value bound on the input windows.
Its discrepancy costs the top derivative times the Nth power of b.
The same finite constant works for all native centers, scales and
observation points, including the boundary of each cutoff support.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Smoothing Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) recoveryFormSeminorm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

private theorem recovery_width_bound {N k : ℕ} (hk : k ≤ N)
    {b u R B P Q C : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hP : P ≤ C) (hQ : Q ≤ C)
    {V : Type*} [NormedAddCommGroup V] (f g : V)
    (averaged : ‖g‖ ≤ P * (R * (b⁻¹)^k))
    (gap : ‖g-f‖ ≤ Q * ((B/u^N) * b^(N-k))) :
    b^k * ‖f‖ ≤ C * (R + B * (b/u)^N) := by
  have first : b^k * ‖g‖ ≤ C * R := by
    calc
      _ ≤ b^k * (P * (R * (b⁻¹)^k)) :=
        mul_le_mul_of_nonneg_left averaged (pow_nonneg hb.le k)
      _ = P * R * (b^k * (b^k)⁻¹) := by rw [inv_pow]; ring
      _ = P * R := by rw [mul_inv_cancel₀ (pow_ne_zero _ hb.ne'),mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hP hR
  have second : b^k * ‖g-f‖ ≤ C * (B * (b/u)^N) := by
    calc
      _ ≤ b^k * (Q * ((B/u^N) * b^(N-k))) :=
        mul_le_mul_of_nonneg_left gap (pow_nonneg hb.le k)
      _ = Q * (B * ((b^k * b^(N-k)) / u^N)) := by ring
      _ = Q * (B * (b/u)^N) := by rw [← pow_add,Nat.add_sub_of_le hk,div_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ
        (mul_nonneg hB (pow_nonneg (div_nonneg hb.le hu.le) _))
  have both : ‖f‖ ≤ ‖g‖ + ‖g-f‖ := by
    rw [add_comm,norm_sub_rev]
    exact norm_le_norm_sub_add f g
  exact (mul_le_mul_of_nonneg_left both (pow_nonneg hb.le k)).trans
    (by rw [mul_add,mul_add]; exact add_le_add first second)

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Form" => ChartForm (CriticalEmbedding.E n)

private theorem recovery_kernel_nonneg (n N k : ℕ) :
    0 ≤ kernelJetBudget volume (smoothingKernel n N) k :=
  Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))

/-- Estimate the convolution by differentiating its kernel on the
inner window. Only points on the outer plateau enter the integral. -/
private theorem recovery_kernel_price (A : TransferAtlas n M idx) (N k : ℕ)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (buffer : 2*b ≤ A.radius)
    (T : (x : M) → TangentForm (CriticalEmbedding.E n) x)
    (smooth : ContMDiff IM ((IM).prod 𝓘(ℝ,Form)) ∞ (fun x ↦ TotalSpace.mk' Form x (T x)))
    {R : ℝ} (hR : 0 ≤ R)
    (values : ∀ i, ∀ w ∈ atlasTaylorWindow A.part A.chart i A.radius,
      ‖maximalTensorCoordinates (A.chart i) T w‖ ≤ R)
    (a : idx) (z : CriticalEmbedding.E n) (i : idx)
    (hi : i ∈ A.part.fintsupport ((A.chart a).symm z)) (j : ℕ) (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j (nativeConvolution volume (smoothingKernel n N) b
      (maximalTensorInput (A.chart i) (A.cutoff i) T)) (A.chart i ((A.chart a).symm z))‖ ≤
        (R * (b⁻¹)^k) * kernelJetBudget volume (smoothingKernel n N) k := by
  let K := smoothingKernel n N
  obtain ⟨inner,outer,_,_,plateau,center,_,segment⟩ :=
    atlasTaylorWindow_spec A.part A.chart A.cutoff A.radius_pos (fun i ↦ (A.regular i).2.2) A.plateau
  have fits (w : CriticalEmbedding.E n) (hw : w ∈ atlasTaylorWindow A.part A.chart i (A.radius/2))
      (y : CriticalEmbedding.E n) (hy : y ∈ tsupport K) :
      w - b • y ∈ atlasTaylorWindow A.part A.chart i A.radius := by
    simpa only [one_smul] using segment K (smoothingKernel_spec n N).2.2.1 b hb buffer
      i w hw y hy 1 ⟨zero_le_one,le_rfl⟩
  have value (w : CriticalEmbedding.E n) (hw : w ∈ atlasTaylorWindow A.part A.chart i A.radius) :
      ‖iteratedFDeriv ℝ 0 (maximalTensorInput (A.chart i) (A.cutoff i) T) w‖ ≤ R := by
    have same : A.cutoff i w = 1 := plateau i hw
    rw [norm_iteratedFDeriv_zero,maximalTensorInput,same,one_smul]
    exact values i w hw
  have localBound := smoothingKernel_high_jet_bound n N 0 j hb (inner i) (outer i)
    (maximalTensorInput_contDiff (A.maximal i) (A.regular i).1 (A.regular i).2.2
      («D»:=T) smooth).contDiffOn fits hR value
    (center i ((A.chart a).symm z) ((A.part.mem_fintsupport_iff _ i).mp hi))
  have kernel : (∫ y, ‖iteratedFDeriv ℝ j K y‖) ≤ kernelJetBudget volume K k :=
    Finset.single_le_sum (f:=fun l ↦ ∫ y, ‖iteratedFDeriv ℝ l K y‖)
      (fun _ _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  calc
    _ ≤ R * (b⁻¹)^j * (∫ y, ‖iteratedFDeriv ℝ j K y‖) := by
      simpa only [Nat.add_zero] using localBound
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hb).2 hb1) hj) hR) kernel
      (integral_nonneg (fun _ ↦ norm_nonneg _)) (mul_nonneg hR (pow_nonneg (inv_nonneg.mpr hb.le) _))

private theorem recover_at_observation (A : TransferAtlas n M idx) (N k : ℕ) (hk : k ≤ N)
    {b u : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (buffer : 2*b ≤ A.radius) (hu : 0 < u)
    (T : (x : M) → TangentForm (CriticalEmbedding.E n) x)
    (smooth : ContMDiff IM ((IM).prod 𝓘(ℝ,Form)) ∞ (fun x ↦ TotalSpace.mk' Form x (T x)))
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (values : ∀ i, ∀ w ∈ atlasTaylorWindow A.part A.chart i A.radius,
      ‖maximalTensorCoordinates (A.chart i) T w‖ ≤ R)
    (top : ∀ i, ∀ w ∈ atlasTaylorWindow A.part A.chart i A.radius,
      u^N * ‖iteratedFDeriv ℝ N (maximalTensorCoordinates (A.chart i) T) w‖ ≤ B)
    (a : idx) (z : CriticalEmbedding.E n) (hz : z ∈ (A.chart a).target)
    {P J C : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (weights : ∀ i ∈ A.part.fintsupport ((A.chart a).symm z), ∀ l ≤ k,
      ‖iteratedFDeriv ℝ l ((A.part i) ∘ (A.chart a).symm) z‖ ≤ P)
    (charts : ∀ i ∈ A.part.fintsupport ((A.chart a).symm z), ∀ l, 1 ≤ l → l ≤ k+1 →
      ‖iteratedFDeriv ℝ l ((A.chart i) ∘ (A.chart a).symm) z‖ ≤ J^l)
    (high : tensorAtlasGainCost k (Fintype.card idx) P J
      (kernelJetBudget volume (smoothingKernel n N) k) ≤ C)
    (error : tensorAtlasGainCost k (Fintype.card idx) P J 3 ≤ C) :
    b^k * ‖iteratedFDeriv ℝ k (maximalTensorCoordinates (A.chart a) T) z‖ ≤
      C * (R+B*(b/u)^N) := by
  let K := smoothingKernel n N
  let S := maximalChartTensorSmoothing volume (scaledMomentKernel b K)
    A.part A.chart A.cutoff T
  let e := A.chart a
  have kernel := smoothingKernel_spec n N
  have averaged := maximalChartTensorSmoothing_jet_le_of_model A.part A.chart A.maximal
    A.subordinate A.cutoff (fun i ↦ (A.regular i).1) (fun i ↦ (A.regular i).2.2)
    e (A.maximal a) hz k (Fintype.card idx) hP hJ (Finset.card_le_univ _) weights charts
    volume kernel.1 kernel.2.1 hb T smooth
    (R:=R * (b⁻¹)^k) (L:=kernelJetBudget volume K k)
    (mul_nonneg hR (pow_nonneg (inv_nonneg.mpr hb.le) _)) (recovery_kernel_nonneg n N k)
    (recovery_kernel_price A N k hb hb1 buffer T smooth hR values a z)
  obtain ⟨inner,outer,sub,inside,plateau,center,_,segment⟩ :=
    atlasTaylorWindow_spec A.part A.chart A.cutoff A.radius_pos (fun i ↦ (A.regular i).2.2) A.plateau
  have source (i : idx) (w : CriticalEmbedding.E n)
      (hw : w ∈ atlasTaylorWindow A.part A.chart i A.radius) :
      ‖iteratedFDeriv ℝ N (maximalTensorCoordinates (A.chart i) T) w‖ ≤ B/u^N :=
    (le_div_iff₀ (pow_pos hu N)).mpr (by rw [mul_comm]; exact top i w hw)
  have gap := maximalChartTensorSmoothing_moment_error N k hk hb hb1
    A.part A.chart A.maximal A.subordinate A.cutoff (fun i ↦ (A.regular i).1)
    (fun i ↦ (A.regular i).2.2) T smooth e (A.maximal a) hz (Fintype.card idx)
    (B:=B/u^N) (div_nonneg hB (pow_nonneg hu.le _)) hP hJ (Finset.card_le_univ _)
    (fun i ↦ atlasTaylorWindow A.part A.chart i (A.radius/2))
    (fun i ↦ atlasTaylorWindow A.part A.chart i A.radius)
    inner outer sub (fun i ↦ subset_closure.trans (inside i))
    (fun i hi ↦ center i (e.symm z) ((A.part.mem_fintsupport_iff _ i).mp hi))
    (segment K kernel.2.2.1 b hb buffer) plateau source weights charts
  have integrable := (scaledMomentKernel_contDiff kernel.1 b).continuous.locallyIntegrable
    (μ:=(volume : Measure (CriticalEmbedding.E n)))
  have smoothS := maximalChartTensorSmoothing_contMDiff volume integrable
    A.part A.chart A.maximal A.subordinate (fun i ↦ (A.regular i).1)
    (fun i ↦ (A.regular i).2.1) (fun i ↦ (A.regular i).2.2) smooth
  have regS : ContDiffAt ℝ k (maximalTensorCoordinates e S) z :=
    ((maximalTensorCoordinates_contDiffOn (A.maximal a) smoothS).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  have regT : ContDiffAt ℝ k (maximalTensorCoordinates e T) z :=
    ((maximalTensorCoordinates_contDiffOn (A.maximal a) smooth).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  rw [iteratedFDeriv_sub_apply regS regT] at gap
  exact recovery_width_bound hk hb hu hR hB high error
    (iteratedFDeriv ℝ k (maximalTensorCoordinates e T) z)
    (iteratedFDeriv ℝ k (maximalTensorCoordinates e S) z) averaged gap

/-- All constants are chosen from the buffered atlas and the requested
finite order alone. The two source bounds are needed on the outer
Taylor windows. The resulting estimate holds on each full support,
for every transition to the chart in which the tensor is observed. -/
theorem Smoothing.BufferedScalarAtlas.exists_tensor_jet_recovery (ag : BufferedScalarAtlas idx n M)
    (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (c : idx → CriticalEmbedding.E n) (s : {v : ℝ // 0 < v}), (s:ℝ) ≤ 1 →
    ∀ (b u : ℝ), 0 < b → b ≤ 1 → 2*b ≤ ag.radius → 0 < u →
    ∀ T : TensorSection (I:=IM) (M:=M),
      ContMDiff IM ((IM).prod 𝓘(ℝ,Form)) ∞
        (fun x ↦ TotalSpace.mk' Form x (continuousTensorSection T x)) →
    ∀ R B : ℝ, 0 ≤ R → 0 ≤ B →
    (∀ i, ∀ w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius,
      ‖chartTensorField (ag.nativeCharts c s i) T w‖ ≤ R) →
    (∀ i, ∀ w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius,
      u^N * ‖iteratedFDeriv ℝ N (chartTensorField (ag.nativeCharts c s i) T) w‖ ≤ B) →
    ∀ a, ∀ z ∈ ag.observationSet c s a, ∀ k ≤ N,
      b^k * ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s a) T) z‖ ≤
        C * (R+B*(b/u)^N) := by
  classical
  obtain ⟨P,J,hP,hJ₁,prices⟩ := ag.exists_native_observation_prices (N+1)
  have hJ := zero_le_one.trans hJ₁
  let high (k : ℕ) := tensorAtlasGainCost k (Fintype.card idx) P J
    (kernelJetBudget volume (smoothingKernel n N) k)
  let error (k : ℕ) := tensorAtlasGainCost k (Fintype.card idx) P J 3
  let bill (k : ℕ) := high k + error k
  have hp (k : ℕ) : 0 ≤ high k :=
    tensorAtlasGainCost_nonneg k _ hP hJ (recovery_kernel_nonneg n N k)
  have he (k : ℕ) : 0 ≤ error k :=
    tensorAtlasGainCost_nonneg k _ hP hJ (by norm_num)
  have hb (k : ℕ) : 0 ≤ bill k := add_nonneg (hp k) (he k)
  let C := (∑ k ∈ Finset.range (N+1), bill k) + 1
  have pos : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun k _ ↦ hb k)) zero_lt_one
  refine ⟨C,pos,?_⟩
  intro c s hs b u hpos hunit buffer hu T smooth R B hR hB values top a z hz k hk
  let A := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have paid : bill k ≤ C :=
    (Finset.single_le_sum (s:=Finset.range (N+1)) (f:=bill)
      (fun i _ ↦ hb i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_right zero_le_one)
  have active := prices c s hs a z hz
  have inside : z ∈ (A.chart a).target := (A.regular a).2.2 hz
  have raw (i : idx) (w : CriticalEmbedding.E n)
      (hw : w ∈ atlasTaylorWindow A.part A.chart i A.radius) :
      ‖maximalTensorCoordinates (A.chart i) (continuousTensorSection T) w‖ ≤ R := by
    rw [← chartTensorField_eq_maximalCoordinates]
    exact values i w hw
  have source (i : idx) (w : CriticalEmbedding.E n)
      (hw : w ∈ atlasTaylorWindow A.part A.chart i A.radius) :
      u^N * ‖iteratedFDeriv ℝ N
        (maximalTensorCoordinates (A.chart i) (continuousTensorSection T)) w‖ ≤ B := by
    rw [← chartTensorField_eq_maximalCoordinates]
    exact top i w hw
  rw [chartTensorField_eq_maximalCoordinates]
  exact recover_at_observation A N k hk hpos hunit buffer hu (continuousTensorSection T)
    smooth hR hB raw source a z inside hP hJ
    (fun i hi l hl ↦ (active i hi).1 l (by omega))
    (fun i hi l hl hl' ↦ (active i hi).2 l hl (by omega))
    ((le_add_of_nonneg_right (he k)).trans paid)
    ((le_add_of_nonneg_left (hp k)).trans paid)

#print axioms Smoothing.BufferedScalarAtlas.exists_tensor_jet_recovery
end CriticalEmbedding.Convergence
end
