import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.Convergence.PhysicalEntryScale
import CriticalEmbedding.Convergence.PhysicalComparisonUnits

/-!
# The first array of the installed smoothed comparison

In a material chart the actual comparison position is the reference in
native target units plus the smoothed perturbation multiplied by the
native slope, up to a constant. The j-th jet of its first array therefore
uses the (j+1)-st derivative of the smoothed position. Three derivatives
of the input are available. For j ≥ 2 the kernel must pay only j−2
inverse widths, leaving a full width after multiplying by b^(j−1).
-/

noncomputable section
open Function Set Filter Metric MeasureTheory Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

/-- This is the actual manifold smoothing pair at physical width s*b.
Both the normal array and the installed map use its first component. -/
def physicalComparisonFirstArray (A : BufferedScalarAtlas ι n M) (c : ι → X) (s : {r : ℝ // 0 < r})
    (m : ℕ) (b μ : ℝ) (F W : M → Y) (D : Demand) (a : ι) : X → X →L[ℝ] Y :=
  let Q := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
  let Fbar := installedPosition F Q.1 ((s : ℝ)*μ)
  fderiv ℝ (nativePosition (Fbar ∘ ((A.chart a).symm : X → M)) (c a) s)

/-- Target translation appears only as one constant depending on the
chosen material chart, even if the chosen origin is outside its target. -/
private theorem comparison_native_position (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (μ : ℝ) (F U : M → Y) (a : ι) :
    let e := A.chart a
    let w := U ∘ ((A.nativeCharts c s a).symm : X → M)
    let Fbar := installedPosition F U ((s : ℝ)*μ)
    nativePosition (Fbar ∘ (e.symm : X → M)) (c a) s =
      nativeReferenceMap A c s F a + μ • w - fun _ => (s : ℝ)⁻¹ • Fbar (e.symm (c a)) := by
  intro e w Fbar
  funext y
  change (s : ℝ)⁻¹ • ((F (e.symm (c a + (s : ℝ) • y)) + ((s : ℝ)*μ) • U (e.symm (c a + (s : ℝ) • y))) -
      Fbar (e.symm (c a))) =
    (s : ℝ)⁻¹ • F (e.symm (c a + (s : ℝ) • y)) + μ • U (e.symm (c a + (s : ℝ) • y)) -
      (s : ℝ)⁻¹ • Fbar (e.symm (c a))
  rw [smul_sub,smul_add,smul_smul,← mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul]

private theorem comparison_jet_norm_smul {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ} (c : ℝ) (L : U [×k]→L[ℝ] Z) :
    ‖c • L‖ = |c| * ‖L‖ := by
  by_cases h : c = 0
  · simp [h]
  have upper := ContinuousMultilinearMap.opNorm_smul_le c L
  have lower := ContinuousMultilinearMap.opNorm_smul_le c⁻¹ (c • L)
  rw [Real.norm_eq_abs] at upper
  rw [smul_smul, inv_mul_cancel₀ h, one_smul, Real.norm_eq_abs, abs_inv] at lower
  refine le_antisymm upper ?_
  calc
    |c| * ‖L‖ ≤ |c| * (|c|⁻¹ * ‖c • L‖) := mul_le_mul_of_nonneg_left lower (abs_nonneg _)
    _ = ‖c • L‖ := by rw [← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr h).ne', one_mul]

/-- Estimate on the full ordered multilinear jet before multiplying by
a width. The term from the constant target translation vanishes. -/
private theorem comparison_first_array_jet (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (m : ℕ) {b μ : ℝ} (hb : 0 < b) (hμ : 0 ≤ μ)
    (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W) (D : Demand)
    (a : ι) (z : X) (hz : z ∈ A.observationSet c s a) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s m b μ F W D a) z‖ ≤
      ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F a)) z‖ +
      μ*‖iteratedFDeriv ℝ (j+1) (A.smoothMap c s m b W ∘ (A.nativeCharts c s a).symm) z‖ := by
  let U := A.smoothMap c s m b W
  let e := A.nativeCharts c s a
  let ref := nativeReferenceMap A c s F a
  let w := U ∘ (e.symm : X → M)
  have hw : ContDiffAt ℝ (j+1 : ℕ) w z := by
    have target : z ∈ e.target := nativeOuterCutoff_support_in_chart (A.supportCutoff a) (c a) s hz
    exact (((A.smoothMap_contMDiff c s m b hW).contMDiffAt.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (A.smoothChart a) (c a) s)
        target)).contDiffAt).of_le (by simp)
  have hr : ContDiffAt ℝ (j+1 : ℕ) ref z := (nativeReferenceMap_smooth A c s F hF a z hz).of_le (by simp)
  have hp : (smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D).1 = U :=
    (A.smoothMap_eq_physical c s m hb W).symm
  let k := (s : ℝ)⁻¹ • installedPosition F U ((s : ℝ)*μ) ((A.chart a).symm (c a))
  have array : physicalComparisonFirstArray A c s m b μ F W D a =
      fderiv ℝ (ref + μ • w - fun _ => k) := by
    change fderiv ℝ (nativePosition
      (installedPosition F (smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W D).1 ((s:ℝ)*μ) ∘
        ((A.chart a).symm : X → M)) (c a) s) = _
    rw [hp,comparison_native_position A c s μ F U a]
  rw [array,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  change ‖iteratedFDeriv ℝ (j+1) (ref + μ • w - fun _ => k) z‖ ≤
    ‖iteratedFDeriv ℝ (j+1) ref z‖ + μ*‖iteratedFDeriv ℝ (j+1) w z‖
  have hs : ContDiffAt ℝ (j+1 : ℕ) (μ • w) z := hw.const_smul μ
  have hsum : ContDiffAt ℝ (j+1 : ℕ) (ref + μ • w) z := hr.add hs
  rw [iteratedFDeriv_sub_apply (f := ref + μ • w) (g := fun _ : X => k) hsum contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : j+1 ≠ 0) k, Pi.zero_apply, sub_zero,
    iteratedFDeriv_add_apply (f := ref) (g := μ • w) hr hs,
    iteratedFDeriv_const_smul_apply (a := μ) (f := w) hw]
  exact (norm_add_le _ _).trans_eq (by rw [comparison_jet_norm_smul μ (iteratedFDeriv ℝ (j+1) w z), abs_of_nonneg hμ])

private theorem comparison_fee_le_sum (f : ℕ → ℝ) {j J : ℕ} (hj : j ≤ J) :
    f j ≤ ∑ i : Fin (J+1), max 0 (f i.val) := by
  let i : Fin (J+1) := ⟨j,by omega⟩
  exact (le_max_right 0 (f j)).trans (Finset.single_le_sum
    (f := fun l : Fin (J+1) ↦ max 0 (f l.val)) (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i))

set_option maxHeartbeats 1400000 in
/-- The finite price depends on the atlas, the elected grade and the actual
moment kernel. It precedes the material scale, input map and incoming high
norms. This is precisely the gain of three derivatives on the displacement. -/
theorem exists_smoothed_displacement_first_array_gain (A : BufferedScalarAtlas ι n M) (m J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ b : ℝ, 0 < b → b ≤ 1 → 2*b ≤ A.radius →
      ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W), ∀ j : ℕ, 2 ≤ j → j ≤ J →
      ∀ a z, z ∈ A.observationSet c s a →
        b^(j-2)*‖iteratedFDeriv ℝ (j+1) (A.smoothMap c s m b W ∘ (A.nativeCharts c s a).symm) z‖ ≤
          C*‖A.lowPosition c s W hW‖ := by
  classical
  choose P T hP hT estimate using fun k : ℕ => A.exists_smoothMap_gain_bound (V := Y) k
  let fee := fun k : ℕ => atlasJetCost (Fintype.card ι) (P k) (T k) (3+k) *
    kernelJetBudget volume (smoothingKernel n m) k
  let C := ∑ k : Fin (J+1), max 0 (fee k.val)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro c s hs b hb hb1 hbr W hW j hj hl a z hz
  let k := j-2
  let R := ‖A.lowPosition c s W hW‖
  have hR : 0 ≤ R := norm_nonneg _
  have visits := (A.lowPosition_norm_le_iff c s W hW hR).mp (le_refl R)
  have exactGain := estimate k c s hs m b hb hb1 hbr W hW R hR
    (fun i t ht y hy => visits i t ht y (A.native_window_subset_cutoff c s hs i (subset_closure hy))) a z hz
  have order : j+1 = 3+k := by dsimp [k]; omega
  have feeBound : fee k ≤ C := comparison_fee_le_sum fee (by dsimp [k]; omega)
  have cancel : b^k*(b⁻¹)^k = 1 := by rw [← mul_pow,mul_inv_cancel₀ hb.ne',one_pow]
  rw [order]
  calc
    _ ≤ b^k*(fee k*(R*(b⁻¹)^k)) := mul_le_mul_of_nonneg_left exactGain (pow_nonneg hb.le _)
    _ = (b^k*(b⁻¹)^k)*(fee k*R) := by ring
    _ = fee k*R := by rw [cancel,one_mul]
    _ ≤ C*R := mul_le_mul_of_nonneg_right feeBound hR

/-- On the same physical comparison, the smoothed contribution to every
weighted high entry is bounded by one *positive* power of the smoothing
width. The reference term uses the same physical source and scale. -/
theorem exists_physicalComparisonFirstArray_weighted_bound (A : BufferedScalarAtlas ι n M) (m J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ b μ : ℝ, 0 < b → b ≤ 1 → 2*b ≤ A.radius → 0 ≤ μ →
      ∀ (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W) (D : Demand)
        (j : ℕ), 2 ≤ j → j ≤ J → ∀ a z, z ∈ A.observationSet c s a →
        b^(j-1)*‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s m b μ F W D a) z‖ ≤
          b^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F a)) z‖ +
            (b*μ)*(C*‖A.lowPosition c s W hW‖) := by
  obtain ⟨C,hC,gain⟩ := exists_smoothed_displacement_first_array_gain A m J
  refine ⟨C,hC,?_⟩
  intro c s hs b μ hb hb1 hbr hμ F W hF hW D j hj hJ a z hz
  have summed := comparison_first_array_jet A c s m hb hμ F W hF hW D a z hz j
  have remainder := gain c s hs b hb hb1 hbr W hW j hj hJ a z hz
  have order : j-1 = (j-2)+1 := by omega
  let R := ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F a)) z‖
  let V := ‖iteratedFDeriv ℝ (j+1) (A.smoothMap c s m b W ∘ (A.nativeCharts c s a).symm) z‖
  calc
    _ ≤ b^(j-1)*(R + μ*V) := mul_le_mul_of_nonneg_left summed (pow_nonneg hb.le _)
    _ = b^(j-1)*R + (b*μ)*(b^(j-2)*V) := by rw [order,pow_succ]; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left remainder (mul_nonneg hb.le hμ))

/-- Reserve the perturbation share before choosing the material coordinates,
scale, reference or installation. Every incoming map in the same low ball
uses this allowance at every smaller amplitude. The second conclusion adds
the actual smoothed contribution to the installed reference's half-price row. -/
theorem exists_physicalComparisonFirstArray_perturbation_cap
    (A : BufferedScalarAtlas ι n M) (m J : ℕ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    ∃ C cap : ℝ, 0 ≤ C ∧ 0 < cap ∧ cap < 1 ∧
      ∀ h u : ℝ, 0 < h → h ≤ cap → 0 < u → u ≤ 1 →
        let b := u*h^ε
        0 < b ∧ b ≤ 1 ∧ 2*b ≤ A.radius ∧
          ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
          ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
          ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
            (b*μ)*(C*‖A.lowPosition c s W hW‖) ≤ 1/2 ∧
              ∀ (F : M → Y) (hF : ContMDiff IM IY ∞ F) (D : Demand) a j,
                2 ≤ j → j ≤ J → ∀ z ∈ A.observationSet c s a,
                  b^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F a)) z‖ ≤ 1/2 →
                  b^(j-1)*‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s m b μ F W D a) z‖ ≤ 1 := by
  obtain ⟨C,hC,actual⟩ := exists_physicalComparisonFirstArray_weighted_bound A m J
  have paid := fixedSourceThreshold_spec (mul_nonneg hC hρ) hε (show 0 < (1/2 : ℝ) by norm_num)
  have tube := coupledMomentWidth_spec A.radius_pos hε
  let cap := min (fixedSourceThreshold (C*ρ) ε (1/2)) (coupledMomentWidth A.radius ε)
  refine ⟨C,cap,hC,lt_min paid.1 tube.1,(min_le_left _ _).trans_lt paid.2.1,?_⟩
  intro h u hh hcap hu hu1 b
  have width := tube.2.2 h u hh (hcap.trans (min_le_right _ _)) hu hu1
  have half : b*(C*ρ) ≤ 1/2 := by
    simpa only [pow_one] using paid.2.2 h u hh (hcap.trans (min_le_left _ _)) hu hu1
      1 le_rfl (C*ρ) (mul_nonneg hC hρ) le_rfl
  refine ⟨width.1,width.2.1,width.2.2,?_⟩
  intro c s hs μ hμ hμ1 W hW low
  have scaled : b*μ ≤ b := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ1 width.1.le
  have gain : (b*μ)*(C*‖A.lowPosition c s W hW‖) ≤ 1/2 :=
    (mul_le_mul scaled (mul_le_mul_of_nonneg_left low hC) (mul_nonneg hC (norm_nonneg _)) width.1.le).trans half
  refine ⟨gain,?_⟩
  intro F hF D a j hj hJ z hz reference
  exact (actual c s hs b μ width.1 width.2.1 width.2.2 hμ F W hF hW D j hj hJ a z hz).trans
    ((add_le_add reference gain).trans_eq (by norm_num))

/-- Pay the fixed source and the actual smoothed displacement separately.
There is a common entrance allowance for every smooth incoming map in the
low ball and every tensor in its physical coupled smoothing. -/
theorem exists_physicalComparisonFirstArray_cap (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (m J : ℕ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧ ∀ h u : ℝ, 0 < h → h ≤ cap → 0 < u → u ≤ 1 →
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W),
      ‖A.lowPosition c s W hW‖ ≤ ρ → ∀ (D : Demand) (j : ℕ), 2 ≤ j → j ≤ J →
      ∀ a z, z ∈ A.observationSet c s a →
        let b := u*h^ε
        b^(j-1)*‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s m b μ F W D a) z‖ ≤ 1 := by
  obtain ⟨C,move,hC,hmove,_,perturb⟩ := exists_physicalComparisonFirstArray_perturbation_cap A m J hε hρ
  obtain ⟨K,hK,source⟩ := exists_fixed_source_weighted_table (A.observationSet c s)
    (fun a => nativeOuterCutoff_hasCompactSupport (A.compactCutoff a) (c a) s)
    (nativeReferenceMap A c s F) (nativeReferenceMap_smooth A c s F hF) 1 J
  have ref := source ε (1/2) hε (by norm_num)
  let cap := min (fixedSourceThreshold K ε (1/2)) move
  refine ⟨cap,lt_min ref.1 hmove,(min_le_left _ _).trans_lt ref.2.1,?_⟩
  intro h u hh ht hu hu1 μ hμ hμ1 W hW hw D j hj hJ a z hz b
  have hr := ref.2.2 h u hh (ht.trans (min_le_left _ _)) hu hu1 1 a j (by omega) hJ z hz
  have first : b^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F a)) z‖ ≤ 1/2 := by
    rwa [norm_iteratedFDeriv_fderiv]
  obtain ⟨_,_,_,rows⟩ := perturb h u hh (ht.trans (min_le_right _ _)) hu hu1
  exact (rows c s hs μ hμ hμ1 W hW hw).2 F hF D a j hj hJ z hz first

/-- The two low entries are paid by the true fixed source and the uniform
low smoothing estimate, with no dependence on the order of the moment
kernel and no smallness claim for the value of the first array. -/
theorem exists_physicalComparisonFirstArray_low_price (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (m : ℕ) (b μ : ℝ), 0 < b → 2*b ≤ A.radius → 0 ≤ μ → μ ≤ 1 →
      ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ → ∀ (D : Demand)
        (j : ℕ), j ≤ 1 → ∀ a z, z ∈ A.observationSet c s a →
        ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s m b μ F W D a) z‖ ≤ L := by
  obtain ⟨K,hK,reference⟩ := exists_compact_coefficient_jet_price (A.observationSet c s)
    (fun a => nativeOuterCutoff_hasCompactSupport (A.compactCutoff a) (c a) s)
    (nativeReferenceMap A c s F) (nativeReferenceMap_smooth A c s F hF) 1 1
  obtain ⟨C,hC,smooth⟩ := A.exists_lowPosition_smoothing_bound (F := Y)
  refine ⟨K+C*ρ,add_nonneg hK (mul_nonneg hC.le hρ),?_⟩
  intro m b μ hb hbr hμ hμ1 W hW hlow D j hj a z hz
  have ref : ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F a)) z‖ ≤ K := by
    rw [norm_iteratedFDeriv_fderiv]
    exact reference a j hj z hz
  have bound := (smooth c s hs m b hb hbr W hW).trans (mul_le_mul_of_nonneg_left hlow hC.le)
  have vel := (A.lowPosition_norm_le_iff c s _ _ (mul_nonneg hC.le hρ)).mp bound a (j+1) (by omega) z hz
  exact (comparison_first_array_jet A c s m hb hμ F W hF hW D a z hz j).trans
    (add_le_add ref ((mul_le_mul_of_nonneg_left vel hμ).trans (mul_le_of_le_one_left (mul_nonneg hC.le hρ) hμ1)))

/-- Choose later allowances for the same fixed reference, leaving block zero
and its initial amplitude untouched. Every incoming state satisfying its
standard low bound receives a first-array table at the next block's grade.
The tensor in its pair is the original-metric demand of its own position. -/
theorem exists_actual_comparison_first_array_tail (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (g : Reference.Draft.Metric n M) (B : ℕ → TransferBlock) (initial : ℕ → ℝ)
    (hi : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ analytic : ℕ → ℝ, analytic 0 = initial 0 ∧ (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
      physicalInitialAmplitude A B analytic ρ hρ = physicalInitialAmplitude A B initial ρ hρ ∧
      ∀ r (p : PhysicalIterationState (n := n) (M := M)),
        p.amplitude ≤ physicalUniformThreshold A B analytic ρ hρ (r+1) →
        ‖p.low A c s‖ ≤ ρ → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
        let b := p.width*p.amplitude^(B (r+1)).ε
        let σ := (s : ℝ)*μ
        let D := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
        ∀ j : ℕ, 2 ≤ j → j ≤ (B (r+2)).grade → ∀ a z, z ∈ A.observationSet c s a →
          b^(j-1)*‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B (r+1)).grade b μ F p.position D a) z‖ ≤ 1 := by
  choose cap positive below table using fun r : ℕ => exists_physicalComparisonFirstArray_cap A c s hs F hF
    (B (r+1)).grade (B (r+2)).grade (B (r+1)).ε_pos hρ.le
  let analytic : ℕ → ℝ
    | 0 => initial 0
    | r+1 => min (initial (r+1)) (cap r)
  have booked (r : ℕ) : 0 < analytic r ∧ analytic r ≤ initial r := by
    cases r with
    | zero => exact ⟨hi 0,le_rfl⟩
    | succ j => exact ⟨lt_min (hi _) (positive j),min_le_left _ _⟩
  refine ⟨analytic,rfl,booked,physicalInitialAmplitude_initial_congr A B B analytic initial ρ hρ rfl rfl,?_⟩
  intro r p entry low μ hμ hμ1 b σ D j hj hJ a z hz
  have hcap : p.amplitude ≤ cap r := (entry.trans (min_le_left _ _)).trans (min_le_right _ _)
  exact table r p.amplitude p.width p.positive hcap p.width_pos p.width_le_one
    μ hμ.le hμ1 p.position p.smooth low D j hj hJ a z hz

/-- The initial state has identically zero smoothed displacement at every
width and every kernel order. Its actual comparison is its installed
reference; no later source cap is used to change the first amplitude. -/
theorem physicalComparisonFirstArray_zero (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (m : ℕ) (b μ : ℝ) (F : M → Y) (D : Demand) (a : ι) :
    physicalComparisonFirstArray A c s m b μ F 0 D a =
      fderiv ℝ (nativePosition (F ∘ ((A.chart a).symm : X → M)) (c a) s) := by
  let K := scaledMomentKernel ((s : ℝ)*b) (smoothingKernel n m)
  have zero : chartSmoothing volume K A.part A.chart A.cutoff (0 : M → Y) = 0 := by
    simpa only [zero_smul] using chartSmoothing_const_smul volume K A.part A.chart A.cutoff 0 (0 : M → Y)
  have pair : (smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff (0 : M → Y) D).1 = 0 := zero
  simp only [physicalComparisonFirstArray,pair,installedPosition,smul_zero,add_zero]

theorem PhysicalEntryAtScale.comparisonFirstArray
    {A : BufferedScalarAtlas ι n M} {c : ι → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {F : M → Y} {μ h : ℝ}
    {hp : 0 < h} {hsmall : h < 1} {threshold : ℕ → ℝ} {ρ : ℝ} {J : ℕ}
    (entry : PhysicalEntryAtScale A c s hs B g F μ h hp hsmall threshold ρ J)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (m : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (D : Demand) (j : ℕ) (hj : 2 ≤ j) (hJ : j+1 ≤ J) (a : ι) (z : X)
    (hz : z ∈ A.observationSet c s a) :
    b^(j-1)*‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s m b μ F 0 D a) z‖ ≤ 1 := by
  rw [physicalComparisonFirstArray_zero,norm_iteratedFDeriv_fderiv]
  have base := (div_le_iff₀ hμ).mp (entry.referencePosition a z hz (j+1) (by omega) hJ)
  have bound : h*μ ≤ 1 := (mul_le_of_le_one_right hp.le hμ1).trans hsmall.le
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb hb1)).trans (base.trans bound)

end CriticalEmbedding.Convergence
end
