import CriticalEmbedding.Convergence.PhysicalSprayGraphEntry

/-!
# Initial first-array coefficient jets at the installed reference

The physical update is Fᵢ₊₁=Fᵢ+sσᵢVᵢ. Dividing target coordinates by
the fixed scale s turns its contribution into σᵢ times the local native
displacement. Differentiation gives an exact finite sum on the chosen chart.

The first block is priced at its already chosen h₀ and material scale.
The raw graph's native table pays its share. The remaining price is the
finite sum of the actual displacement jets, with each stage's own slope.
This concerns the weighted high derivatives of the first array. The
separate unweighted low bounds retain their geometric hypotheses.
-/

noncomputable section
open Filter Manifold Bundle Set Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) referenceJetFormSeminorm
    {«D» : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»] : SeminormedAddCommGroup (ChartForm «D») :=
  inferInstanceAs (SeminormedAddCommGroup («D» →L[ℝ] («D» →L[ℝ] ℝ)))

/-- A raw physical stage has multiplier sσ. Its native contribution at
every point of the same chart has multiplier σ. -/
theorem nativeReferenceMap_installed_step (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (P Q V : M → Y) (σ : ℝ)
    (step : Q = P + ((s : ℝ)*σ) • V) (a : «ι») :
    nativeReferenceMap A c s Q a = nativeReferenceMap A c s P a +
      σ • (V ∘ ((A.nativeCharts c s a).symm : X → M)) := by
  subst Q
  funext z
  let x := (A.nativeCharts c s a).symm z
  change (s : ℝ)⁻¹ • (P x + ((s : ℝ)*σ) • V x) = (s : ℝ)⁻¹ • P x + σ • V x
  rw [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ s.property.ne', one_mul]

/-- Exact signed position identity for the actually performed finite
prefix. The scale and chart stay fixed even when stage slopes change. -/
theorem nativeReferenceMap_installed_sum (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F V : ℕ → M → Y) (slope : ℕ → ℝ) (m : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i) (a : «ι») :
    nativeReferenceMap A c s (F m) a = nativeReferenceMap A c s (F 0) a +
      ∑ i ∈ Finset.range m, slope i • (V i ∘ ((A.nativeCharts c s a).symm : X → M)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nativeReferenceMap_installed_step A c s _ _ _ _ (step m (by omega)) a,
      ih (fun i hi ↦ step i (by omega)), Finset.sum_range_succ]
    abel

/-- The uncentered reference array and the centered native graph differ
by a constant target vector. Every positive derivative is identical. -/
theorem nativeReferenceMap_eq_centered_jet (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (a : «ι») (z : X) (hz : z ∈ A.observationSet c s a) (j : ℕ) (hj : j ≠ 0) :
    iteratedFDeriv ℝ j (nativeReferenceMap A c s F a) z =
      iteratedFDeriv ℝ j (nativePosition (F ∘ ((A.chart a).symm : X → M)) (c a) s) z := by
  let v := (s : ℝ)⁻¹ • F ((A.chart a).symm (c a))
  have centered : nativePosition (F ∘ ((A.chart a).symm : X → M)) (c a) s =
      nativeReferenceMap A c s F a - fun _ ↦ v := by
    funext y
    change (s : ℝ)⁻¹ • (F ((A.chart a).symm (c a + (s : ℝ) • y)) - F ((A.chart a).symm (c a))) =
      (s : ℝ)⁻¹ • F ((A.chart a).symm (c a + (s : ℝ) • y)) - (s : ℝ)⁻¹ • F ((A.chart a).symm (c a))
    rw [smul_sub]
  rw [centered, iteratedFDeriv_sub_apply ((nativeReferenceMap_smooth A c s F smooth a z hz).of_le (by simp))
    contDiffAt_const, iteratedFDeriv_const_of_ne hj v, Pi.zero_apply, sub_zero]

/-- The signed tensor identity of every native derivative order. After
the finite sum is differentiated, only derivatives of the supplied actual
displacements appear. Smoothness is used just for the raw graph and the
stages before m. -/
theorem nativeReferenceMap_installed_jet (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F V : ℕ → M → Y) (slope : ℕ → ℝ) (m : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (a : «ι») (z : X) (hz : z ∈ A.observationSet c s a) (j : ℕ) :
    iteratedFDeriv ℝ j (nativeReferenceMap A c s (F m) a) z =
      iteratedFDeriv ℝ j (nativeReferenceMap A c s (F 0) a) z +
        ∑ i ∈ Finset.range m, slope i •
          iteratedFDeriv ℝ j (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z := by
  let W := fun i ↦ V i ∘ ((A.nativeCharts c s a).symm : X → M)
  have target := nativeOuterCutoff_support_in_chart (A.supportCutoff a) (c a) s hz
  have q := contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (A.smoothChart a) (c a) s) target
  have hW (i : ℕ) (hi : i ∈ Finset.range m) : ContDiffAt ℝ j (W i) z :=
    (((smooth i (Finset.mem_range.mp hi)).contMDiffAt.comp z q).contDiffAt).of_le (by simp)
  have hS (i : ℕ) (hi : i ∈ Finset.range m) : ContDiffAt ℝ j (slope i • W i) z := by
    change ContDiffAt ℝ j (fun y => slope i • W i y) z
    exact (hW i hi).const_smul (slope i)
  have sumReg : ContDiffAt ℝ j (∑ i ∈ Finset.range m, slope i • W i) z := by
    rw [show (∑ i ∈ Finset.range m, slope i • W i) =
      (fun y ↦ ∑ i ∈ Finset.range m, (slope i • W i) y) by funext y; rw [Finset.sum_apply]]
    exact ContDiffAt.sum (f := fun i ↦ slope i • W i) hS
  rw [nativeReferenceMap_installed_sum A c s F V slope m step a, iteratedFDeriv_add_apply
    ((nativeReferenceMap_smooth A c s (F 0) raw a z hz).of_le (by simp)) sumReg,
    iteratedFDeriv_sum_apply hS]
  congr 1
  exact Finset.sum_congr rfl (fun i hi ↦ iteratedFDeriv_const_smul_apply (hW i hi))

/-- A general weighted bound at the fixed installed chart, with order j
of the first array charged at order j+1 of each displaced position. Prices
may vary with the chart, the point and the derivative order. -/
theorem installed_firstArray_jet_budget (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F V : ℕ → M → Y) (slope : ℕ → ℝ) (m : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (a : «ι») (z : X) (hz : z ∈ A.observationSet c s a) (j : ℕ)
    (w rawPrice : ℝ) (hw : 0 ≤ w) (stagePrice : ℕ → ℝ)
    (rawJet : w * ‖iteratedFDeriv ℝ (j+1) (nativeReferenceMap A c s (F 0) a) z‖ ≤ rawPrice)
    (stages : ∀ i < m, w * ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
      stagePrice i) :
    w * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F m) a)) z‖ ≤
      rawPrice + ∑ i ∈ Finset.range m, |slope i| * stagePrice i := by
  rw [norm_iteratedFDeriv_fderiv, nativeReferenceMap_installed_jet A c s F V slope m step raw smooth a z hz (j+1)]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) hw).trans
  rw [mul_add, Finset.mul_sum]
  refine add_le_add rawJet (Finset.sum_le_sum ?_)
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm w]
  exact mul_le_mul_of_nonneg_left (stages i (Finset.mem_range.mp hi)) (abs_nonneg _)

/-- An absolute native raw chart bound drawn from the preselected graph.
At width at most one its contribution to a positive first-array row is at
most μh₀/2. This uses the original common scale and the actual raw table. -/
theorem raw_firstArray_jet_share (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F : M → Y) (raw : ContMDiff IM IY ∞ F)
    (μ h : ℝ) (hμ : 0 < μ) (J : ℕ) (graph : NativeSourcePositiveJets A F μ h J s)
    (a : «ι») (z : X) (hz : z ∈ A.observationSet c s a) (j : ℕ) (hj : 1 ≤ j) (hJ : j+1 ≤ J)
    (width : ℝ) (hw : 0 ≤ width) (hw1 : width ≤ 1) :
    width^(j-1) * ‖iteratedFDeriv ℝ (j+1) (nativeReferenceMap A c s F a) z‖ ≤ (h/2)*μ := by
  rw [nativeReferenceMap_eq_centered_jet A c s F raw a z hz (j+1) (by omega)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hw hw1)).trans
  have hphys : c a + (s : ℝ) • z ∈ tsupport (A.cutoff a) := by
    change z ∈ tsupport (nativeOuterCutoff (A.cutoff a) (c a) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  exact (div_le_iff₀ hμ).mp (graph a (c a) s le_rfl z hphys (j+1) (by omega) hJ)

/-- Prepay the first array of the attained terminal reference at the
already selected largest block-zero width. Every subsequent repetition
in the same block uses a smaller actual width and inherits the same budget. -/
theorem installed_initial_firstArray_table_le (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F V : ℕ → M → Y) (slope : ℕ → ℝ) (m J : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (μ h₀ ε : ℝ) (hμ : 0 < μ) (hp : 0 < h₀) (hh1 : h₀ ≤ 1) (hε : 0 < ε)
    (rawTable : NativeSourcePositiveJets A (F 0) μ h₀ (J+1) s)
    (target : ℝ) (price : «ι» → ℕ → ℕ → ℝ)
    (stageRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ J →
      (h₀^ε)^(j-1) * ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        price a j i)
    (paid : ∀ a j, 2 ≤ j → j ≤ J → (h₀/2)*μ + ∑ i ∈ Finset.range m, |slope i| * price a j i ≤ target) :
    ∀ h u : ℝ, 0 < h → h ≤ h₀ → 0 < u → u ≤ 1 →
      ∀ a j, 2 ≤ j → j ≤ J → ∀ z ∈ A.observationSet c s a,
        (u*h^ε)^(j-1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F m) a)) z‖ ≤ target := by
  intro h u hh hle hu hu1 a j hj hJ z hz
  have hW : 0 ≤ h₀^ε := Real.rpow_nonneg hp.le _
  have hW1 : h₀^ε ≤ 1 := Real.rpow_le_one hp.le hh1 hε.le
  have width : u*h^ε ≤ h₀^ε :=
    (mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) hu1).trans (Real.rpow_le_rpow hh.le hle hε.le)
  have less := pow_le_pow_left₀ (mul_nonneg hu.le (Real.rpow_nonneg hh.le _)) width (j-1)
  apply (mul_le_mul_of_nonneg_right less (norm_nonneg _)).trans
  exact (installed_firstArray_jet_budget A c s F V slope m step raw smooth a z hz j
    ((h₀^ε)^(j-1)) ((h₀/2)*μ) (pow_nonneg hW _) (price a j)
    (raw_firstArray_jet_share A c s (F 0) raw μ h₀ hμ (J+1) rawTable a z hz j (by omega)
      (by omega) (h₀^ε) hW hW1)
    (fun i hi ↦ stageRows i hi a z hz j hj hJ)).trans (paid a j hj hJ)

/-- The unit bound when the whole first-array budget is assigned to the
installed reference alone. -/
theorem installed_initial_firstArray_table (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F V : ℕ → M → Y) (slope : ℕ → ℝ) (m J : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (μ h₀ ε : ℝ) (hμ : 0 < μ) (hp : 0 < h₀) (hh1 : h₀ ≤ 1) (hε : 0 < ε)
    (rawTable : NativeSourcePositiveJets A (F 0) μ h₀ (J+1) s)
    (price : «ι» → ℕ → ℕ → ℝ)
    (stageRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ J →
      (h₀^ε)^(j-1) * ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        price a j i)
    (paid : ∀ a j, 2 ≤ j → j ≤ J → (h₀/2)*μ + ∑ i ∈ Finset.range m, |slope i| * price a j i ≤ 1) :
    ∀ h u : ℝ, 0 < h → h ≤ h₀ → 0 < u → u ≤ 1 →
      ∀ a j, 2 ≤ j → j ≤ J → ∀ z ∈ A.observationSet c s a,
        (u*h^ε)^(j-1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F m) a)) z‖ ≤ 1 :=
  installed_initial_firstArray_table_le A c s F V slope m J step raw smooth μ h₀ ε hμ hp hh1 hε
    rawTable 1 price stageRows paid

/-- Allocate a chosen nonnegative part of the first-array budget to the
finite installation, in the actual slope units used by each native stage. -/
def referenceJetStageShare (budget : ℝ) (m : ℕ) (σ : ℝ) : ℝ :=
  budget / ((m : ℝ)+1) / |σ|

theorem referenceJetStageShare_sum {budget : ℝ} (hb : 0 ≤ budget) (m : ℕ) (slope : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, |slope i| * referenceJetStageShare budget m (slope i)) ≤ budget := by
  let quota := budget / ((m : ℝ)+1)
  have hquota : 0 ≤ quota := by dsimp [quota]; positivity
  have stage (i : ℕ) : |slope i| * referenceJetStageShare budget m (slope i) ≤ quota := by
    by_cases hz : slope i = 0
    · simpa only [hz,abs_zero,zero_mul] using hquota
    · have hn := abs_ne_zero.mpr hz
      change |slope i| * (quota / |slope i|) ≤ quota
      exact le_of_eq (by field_simp [hn])
  calc
    _ ≤ ∑ _i ∈ Finset.range m, quota := Finset.sum_le_sum (fun i _ ↦ stage i)
    _ = (m : ℝ) * quota := by simp [nsmul_eq_mul]
    _ ≤ ((m : ℝ)+1)*quota := mul_le_mul_of_nonneg_right (by linarith) hquota
    _ = budget := by
      dsimp [quota]
      have hn : (m : ℝ)+1 ≠ 0 := by positivity
      field_simp [hn] <;> ring

/-- Half of the unit budget allocated across the finite installation. -/
def referenceJetStageAllowance (m : ℕ) (σ : ℝ) : ℝ := referenceJetStageShare (1/2) m σ

theorem referenceJetStageAllowance_sum (m : ℕ) (slope : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, |slope i| * referenceJetStageAllowance m (slope i)) ≤ (1/2 : ℝ) :=
  referenceJetStageShare_sum (by norm_num) m slope

/-- A quarter of the unit budget allocated across the actual installation.
At each positive slope this is exactly 1/(4(m+1)|σ|). -/
def referenceJetStageQuarter (m : ℕ) (σ : ℝ) : ℝ := referenceJetStageShare (1/4) m σ

theorem referenceJetStageQuarter_sum (m : ℕ) (slope : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, |slope i| * referenceJetStageQuarter m (slope i)) ≤ (1/4 : ℝ) :=
  referenceJetStageShare_sum (by norm_num) m slope

/-- The raw graph costs at most one quarter, since h₀ ≤ 1/2 and μ ≤ 1.
An independent nonnegative budget funds the true installed stage terms.
The target only has to dominate their combined shares. -/
theorem installed_reference_firstBlock_allocated (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (blocks : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
    (F V : ℕ → M → Y) (slope : ℕ → ℝ) (m : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (rawTable : NativeSourcePositiveJets A (F 0) μ (physicalInitialAmplitude A blocks analytic ρ hρ)
      ((blocks 1).grade + 1) s)
    (budget target : ℝ) (hb : 0 ≤ budget) (ht : 1/4 + budget ≤ target)
    (stageRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ (blocks 1).grade →
      ((physicalInitialAmplitude A blocks analytic ρ hρ)^(blocks 0).ε)^(j-1) *
        ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageShare budget m (slope i)) :
    ∀ h u : ℝ, 0 < h → h ≤ physicalInitialAmplitude A blocks analytic ρ hρ → 0 < u → u ≤ 1 →
      ∀ a j, 2 ≤ j → j ≤ (blocks 1).grade → ∀ z ∈ A.observationSet c s a,
        (u*h^(blocks 0).ε)^(j-1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F m) a)) z‖ ≤ target := by
  let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
  obtain ⟨hp,half,_⟩ := physicalInitialAmplitude_spec A blocks analytic ρ hρ ha
  have hsmall : h₀ ≤ 1 := half.trans (by norm_num)
  have rawShare : (h₀/2)*μ ≤ 1/4 :=
    (mul_le_of_le_one_right (div_nonneg hp.le (by norm_num)) hμ1).trans (by linarith only [half])
  exact installed_initial_firstArray_table_le A c s F V slope m (blocks 1).grade step raw smooth μ h₀
    (blocks 0).ε hμ hp hsmall (blocks 0).ε_pos rawTable target (fun _ _ i ↦ referenceJetStageShare budget m (slope i))
    stageRows (fun _ _ _ _ ↦ by linarith only [ht,rawShare,referenceJetStageShare_sum hb m slope])

/-- At the manuscript's first amplitude, the raw graph's existing native
jet table and the stated finite primitive displacement prices pay the
entire high first-array class of Fₘ. The same s and h₀ were chosen before
these stages; no later high-norm threshold occurs at block zero. -/
theorem installed_reference_firstBlock_coefficients (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (blocks : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
    (F V : ℕ → M → Y) (slope : ℕ → ℝ) (m : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (rawTable : NativeSourcePositiveJets A (F 0) μ (physicalInitialAmplitude A blocks analytic ρ hρ)
      ((blocks 1).grade + 1) s)
    (stageRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ (blocks 1).grade →
      ((physicalInitialAmplitude A blocks analytic ρ hρ)^(blocks 0).ε)^(j-1) *
        ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageAllowance m (slope i)) :
    ∀ h u : ℝ, 0 < h → h ≤ physicalInitialAmplitude A blocks analytic ρ hρ → 0 < u → u ≤ 1 →
      ∀ a j, 2 ≤ j → j ≤ (blocks 1).grade → ∀ z ∈ A.observationSet c s a,
        (u*h^(blocks 0).ε)^(j-1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F m) a)) z‖ ≤ 1 :=
  installed_reference_firstBlock_allocated A c s blocks analytic ρ hρ ha F V slope m step raw smooth
    μ hμ hμ1 rawTable (1/2) 1 (by norm_num) (by norm_num) stageRows

/-- Reserve one half for the smoothed displacement on block zero, including
all repetitions. One quarter was paid by the raw graph and one quarter by
the actual finite stage jets at the preselected scale and amplitude. -/
theorem installed_reference_firstBlock_half (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (blocks : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
    (F V : ℕ → M → Y) (slope : ℕ → ℝ) (m : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (rawTable : NativeSourcePositiveJets A (F 0) μ (physicalInitialAmplitude A blocks analytic ρ hρ)
      ((blocks 1).grade + 1) s)
    (stageRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ (blocks 1).grade →
      ((physicalInitialAmplitude A blocks analytic ρ hρ)^(blocks 0).ε)^(j-1) *
        ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i)) :
    ∀ h u : ℝ, 0 < h → h ≤ physicalInitialAmplitude A blocks analytic ρ hρ → 0 < u → u ≤ 1 →
      ∀ a j, 2 ≤ j → j ≤ (blocks 1).grade → ∀ z ∈ A.observationSet c s a,
        (u*h^(blocks 0).ε)^(j-1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F m) a)) z‖ ≤ 1/2 :=
  installed_reference_firstBlock_allocated A c s blocks analytic ρ hρ ha F V slope m step raw smooth
    μ hμ hμ1 rawTable (1/4) (1/2) (by norm_num) (by norm_num) stageRows

/-- The elected spray source and one actual finite installation give both
the initial normalized metric/position state and all high first-array rows
of its terminal reference. The actual Vᵢ pay the position coefficient price;
their complete Gram errors pay the metric price. -/
theorem RealizedSprayNativeClass.blockEntrance_and_referenceJets (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (hn : 7 ≤ n)
    (blocks : ℕ → TransferBlock) (g g' : Reference.Draft.Metric n M) (analytic : ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
    (b : M → E (2*n+1)) (δ : ℝ) (f fRef uRef : M → E (2*n-1))
    (H : CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (C a η : ℝ)
    (source : RawHorizontalReference hn g g' b δ f uRef H C a η)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hs : (s : ℝ) ≤ 1)
    (hgrade : (blocks 0).grade ≤ (blocks 1).grade + 1)
    (native : RealizedSprayNativeClass A g' H fRef uRef (initialCriticalGraph hn δ uRef b)
      μ (physicalInitialAmplitude A blocks analytic ρ hρ) ((blocks 1).grade + 1) s)
    (F V : ℕ → M → Y) («D» : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
    (slope : ℕ → ℝ) (m : ℕ) (start : F 0 = initialCriticalGraph hn δ uRef b)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (split : ∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w)
    (hslope : ∀ i < m, 0 < slope i) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (hD : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i))
    (metricRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j ≤ (blocks 0).grade,
      ‖iteratedFDeriv ℝ j (nativeInstallationStage F «D» slope i (A.chart a) (c a) s) z‖ ≤
        initialStageTolerance μ slope m (physicalInitialAmplitude A blocks analytic ρ hρ / 2) i)
    (positionRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ (blocks 1).grade →
      ((physicalInitialAmplitude A blocks analytic ρ hρ)^(blocks 0).ε)^(j-1) *
        ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageAllowance m (slope i)) :
    let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
    let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h₀ < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    BlockEntrance (PhysicalIterationStandard A c s hs blocks g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A blocks analytic ρ hρ) ρ 0 (PhysicalIterationState.first h₀ hp hsmall) ∧
    ∀ h u : ℝ, 0 < h → h ≤ h₀ → 0 < u → u ≤ 1 → ∀ a j, 2 ≤ j → j ≤ (blocks 1).grade →
      ∀ z ∈ A.observationSet c s a,
        (u*h^(blocks 0).ε)^(j-1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F m) a)) z‖ ≤ 1 := by
  intro h₀ hp hsmall
  have raw : ContMDiff IM IY ∞ (F 0) := by rw [start]; exact source.graphSmooth
  have all (i : ℕ) (hi : i ≤ m) : ContMDiff IM IY ∞ (F i) := by
    induction i with
    | zero => exact raw
    | succ i ih =>
      have hm : i < m := by omega
      rw [step i hm]
      exact (ih hm.le).add ((show ContDiff ℝ ∞ (fun v : Y ↦ ((s : ℝ)*slope i) • v) from
        contDiff_id.const_smul _).contMDiff.comp (smooth i hm))
  refine ⟨RealizedSprayNativeClass.blockEntrance hn A blocks g g' analytic ρ hρ ha b δ f fRef uRef H
    C a η source μ hμ ((blocks 1).grade+1) hgrade c s hs native F «D» slope m start split hslope all hD metricRows,?_⟩
  exact installed_reference_firstBlock_coefficients A c s blocks analytic ρ hρ ha F V slope m step raw
    smooth μ hμ hμ1 (by rw [start]; exact native.graphJets) positionRows

/-- The same entrance with the half-budget needed for a later block-zero
operation at nonzero accumulated displacement. The metric and placement
estimates still refer to the identical finite history. -/
theorem RealizedSprayNativeClass.blockEntrance_and_referenceJets_half (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (hn : 7 ≤ n)
    (blocks : ℕ → TransferBlock) (g g' : Reference.Draft.Metric n M) (analytic : ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
    (b : M → E (2*n+1)) (δ : ℝ) (f fRef uRef : M → E (2*n-1))
    (H : CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (C a η : ℝ)
    (source : RawHorizontalReference hn g g' b δ f uRef H C a η)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hs : (s : ℝ) ≤ 1)
    (hgrade : (blocks 0).grade ≤ (blocks 1).grade + 1)
    (native : RealizedSprayNativeClass A g' H fRef uRef (initialCriticalGraph hn δ uRef b)
      μ (physicalInitialAmplitude A blocks analytic ρ hρ) ((blocks 1).grade + 1) s)
    (F V : ℕ → M → Y) («D» : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
    (slope : ℕ → ℝ) (m : ℕ) (start : F 0 = initialCriticalGraph hn δ uRef b)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (split : ∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w)
    (hslope : ∀ i < m, 0 < slope i) (smooth : ∀ i < m, ContMDiff IM IY ∞ (V i))
    (hD : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i))
    (metricRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j ≤ (blocks 0).grade,
      ‖iteratedFDeriv ℝ j (nativeInstallationStage F «D» slope i (A.chart a) (c a) s) z‖ ≤
        initialStageTolerance μ slope m (physicalInitialAmplitude A blocks analytic ρ hρ / 2) i)
    (positionRows : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ (blocks 1).grade →
      ((physicalInitialAmplitude A blocks analytic ρ hρ)^(blocks 0).ε)^(j-1) *
        ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i)) :
    let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
    let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h₀ < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    BlockEntrance (PhysicalIterationStandard A c s hs blocks g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A blocks analytic ρ hρ) ρ 0 (PhysicalIterationState.first h₀ hp hsmall) ∧
    ∀ h u : ℝ, 0 < h → h ≤ h₀ → 0 < u → u ≤ 1 → ∀ a j, 2 ≤ j → j ≤ (blocks 1).grade →
      ∀ z ∈ A.observationSet c s a,
        (u*h^(blocks 0).ε)^(j-1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F m) a)) z‖ ≤ 1/2 := by
  intro h₀ hp hsmall
  have raw : ContMDiff IM IY ∞ (F 0) := by rw [start]; exact source.graphSmooth
  have all (i : ℕ) (hi : i ≤ m) : ContMDiff IM IY ∞ (F i) := by
    induction i with
    | zero => exact raw
    | succ i ih =>
      have hm : i < m := by omega
      rw [step i hm]
      exact (ih hm.le).add ((show ContDiff ℝ ∞ (fun v : Y ↦ ((s : ℝ)*slope i) • v) from
        contDiff_id.const_smul _).contMDiff.comp (smooth i hm))
  refine ⟨RealizedSprayNativeClass.blockEntrance hn A blocks g g' analytic ρ hρ ha b δ f fRef uRef H
    C a η source μ hμ ((blocks 1).grade+1) hgrade c s hs native F «D» slope m start split hslope all hD metricRows,?_⟩
  exact installed_reference_firstBlock_half A c s blocks analytic ρ hρ ha F V slope m step raw
    smooth μ hμ hμ1 (by rw [start]; exact native.graphJets) positionRows

#print axioms installed_initial_firstArray_table_le
#print axioms referenceJetStageQuarter_sum
#print axioms RealizedSprayNativeClass.blockEntrance_and_referenceJets_half
#print axioms installed_reference_firstBlock_half
#print axioms nativeReferenceMap_installed_jet
#print axioms installed_firstArray_jet_budget
#print axioms installed_reference_firstBlock_coefficients
#print axioms RealizedSprayNativeClass.blockEntrance_and_referenceJets

end CriticalEmbedding.Convergence
end
