import CriticalEmbedding.Coefficients.NativePrefixChartReadings
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets

/-! Positive derivatives of the actual post-pulse position when its
prefunded pulse-scale chart is read at the narrower terminal radius. -/

noncomputable section
open Function Set Filter Manifold Bundle GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily Installation.FiniteStageMetricBudget
  Installation.NativeAccelerationJets Installation.DonorGramJets Convergence Convergence.Smoothing

local notation "X" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Y" N:arg => EuclideanSpace ℝ (Fin N)
private abbrev Rad := {r : ℝ // 0<r}

/-- A centered rescaled position loses exactly one power of the
radius to its normalization. The center may lie outside the smooth
patch as only the derivative at the indicated point is used. -/
theorem centered_native_positive_norm {n N : ℕ} (f : X n → Y N)
    (c : X n) (s : Rad) (z : X n) (k : ℕ)
    (sm : ContDiffAt ℝ (k+1 : ℕ) f (c+(s:ℝ) • z)) :
    ‖iteratedFDeriv ℝ (k+1) (nativePosition f c s) z‖ =
      (s:ℝ)^k*‖iteratedFDeriv ℝ (k+1) f (c+(s:ℝ) • z)‖ := by
  let affine := fun y : X n => c+(s:ℝ) • y
  let offset := (s:ℝ)⁻¹ • f c
  have expand : nativePosition f c s = ((s:ℝ)⁻¹ • (f ∘ affine)) - fun _ => offset := by
    funext y
    exact smul_sub _ _ _
  have aff : ContDiff ℝ ∞ affine := contDiff_const.add (contDiff_id.const_smul _)
  have pull : ContDiffAt ℝ (k+1:ℕ) (f ∘ affine) z := sm.comp z (aff.contDiffAt.of_le (by simp))
  have scaled := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero s.property.ne') (k+1) z
  simp only [inv_inv] at scaled
  rw [expand,iteratedFDeriv_sub_apply (pull.const_smul _) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : k+1 ≠ 0) offset,Pi.zero_apply,sub_zero,
    iteratedFDeriv_const_smul_apply pull]
  change ‖(s:ℝ)⁻¹ • iteratedFDeriv ℝ (k+1) (fun y => f (c+(s:ℝ) • y)) z‖=_
  rw [scaled,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr s.property),abs_of_nonneg (pow_nonneg s.property.le _),pow_succ]
  field_simp [s.property.ne'] <;> ring

/-- Centering does not require differentiability at the subtracted value. -/
theorem centered_native_smooth {n N k : ℕ} (f : X n → Y N) (c : X n) (s : Rad) (z : X n)
    (smooth : ContDiffAt ℝ k f (c+(s:ℝ) • z)) : ContDiffAt ℝ k (nativePosition f c s) z := by
  let affine := fun y : X n => c+(s:ℝ) • y
  have aff : ContDiff ℝ k affine := contDiff_const.add (contDiff_id.const_smul _)
  exact ((smooth.comp z aff.contDiffAt).sub contDiffAt_const).const_smul _

/-- A positive-order derivative of the first array on a pulse window
has the additional factor (terminal/pulse)^k on terminal coordinates. -/
theorem centered_weighted_firsts {n N J : ℕ} (O : Set (X n)) (opened : IsOpen O)
    (pulse term : Rad) (cost : ℝ) (f localMap : X n → Y N)
    (same : EqOn f localMap O) (regular : ContDiffOn ℝ ∞ localMap O)
    (weights : WeightedJetBound J pulse O (fderiv ℝ localMap) cost)
    (c z : X n) (seen : c+(term:ℝ) • z∈O) (k : ℕ) (hk : k≤J) :
    ‖iteratedFDeriv ℝ (k+1) (nativePosition f c term) z‖ ≤ ((term:ℝ)/(pulse:ℝ))^k*cost := by
  let x := c+(term:ℝ) • z
  have eqAt : f=ᶠ[𝓝 x] localMap := same.eventuallyEq_of_mem (opened.mem_nhds seen)
  have smooth : ContDiffAt ℝ (k+1:ℕ) f x :=
    ((regular.congr (fun _ hx => same hx)).contDiffAt (opened.mem_nhds seen)).of_le (by simp)
  rw [centered_native_positive_norm f c term z k smooth,(eqAt.iteratedFDeriv ℝ (k+1)).eq_of_nhds]
  have bound := weights.2 k hk x seen
  rw [norm_iteratedFDeriv_fderiv] at bound
  have eq : (term:ℝ)^k=((term:ℝ)/(pulse:ℝ))^k*(pulse:ℝ)^k := by
    rw [← mul_pow,div_mul_cancel₀ _ pulse.property.ne']
  rw [eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (pow_nonneg (div_nonneg term.property.le pulse.property.le) _)

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (X n) M]
  [IsManifold 𝓘(ℝ,X n) ∞ M]

/-- Read the genuine post-pulse chart from its carried state. Only
positive jets are compared, so the chosen chart center is unrestricted. -/
theorem PrefixChartReadings.terminal_positive {data : Recipe M m k} {bank : InitialColumns M N m k}
    {F : M → Y N} {chart : OpenPartialHomeomorph M (X n)} {O : Set (X n)} {J : ℕ}
    {width : Fin m → Rad} {pulse : Rad} {slopes : Fin m → ℝ} {pSlope L B a C cap : ℝ}
    (read : PrefixChartReadings data bank F chart O J width pulse slopes pSlope L B a C cap)
    (opened : IsOpen O) (term : Rad) (center z : X n) (seen : center+(term:ℝ) • z∈O)
    (j : ℕ) (order : j≤J+2) :
    let pre := historyMap (n:=n) data bank F width slopes pulse pSlope (m+1)
    ‖iteratedFDeriv ℝ (j+1) (nativePosition (pre ∘ (chart.symm : X n → M)) center term) z‖ ≤
      ((term:ℝ)/(pulse:ℝ))^j*C :=
  centered_weighted_firsts O opened pulse term C _ _ read.after.map_eq read.post_smooth read.first_bound
    center z seen j order

/-- Split the terminal position on its actual open domain. The
uncharged constant offset disappears in every positive order. -/
theorem final_native_jet_addition {n N : ℕ} (final old inc : X n → Y N) (O : Set (X n))
    (S : Set (X n)) (z : X n) (seen : z∈S) (inside : z∈O) (opened : IsOpen O)
    (shift : Y N) (k J : ℕ) (order : k+1≤J) (μ B oldCost : ℝ)
    (hp : 0<μ) (same : EqOn final (fun y => (old+inc) y-shift) O)
    (smooth : ContDiffAt ℝ (k+1:ℕ) old z)
    (delta : JetBudget J nativeScale O S (μ⁻¹ • inc) B)
    (prior : ‖iteratedFDeriv ℝ (k+1) old z‖≤oldCost) :
    ‖iteratedFDeriv ℝ (k+1) final z‖≤oldCost+μ*B := by
  let q := μ⁻¹ • inc
  have hq : ContDiffAt ℝ (k+1:ℕ) q z :=
    (delta.1.contDiffAt (opened.mem_nhds inside)).of_le (by exact_mod_cast order)
  have qcost : ‖iteratedFDeriv ℝ (k+1) q z‖≤B := by
    simpa only [nativeScale,one_pow,one_mul] using delta.2.2 (k+1) order z seen
  have undo : μ • q=inc := by dsimp only [q]; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have eqLocal : final=ᶠ[𝓝 z] (old+μ • q)-fun _ => shift := by
    rw [undo]
    exact same.eventuallyEq_of_mem (opened.mem_nhds inside)
  rw [(eqLocal.iteratedFDeriv ℝ (k+1)).eq_of_nhds,
    iteratedFDeriv_sub_apply (smooth.add (hq.const_smul _)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : k+1≠0) shift,Pi.zero_apply,sub_zero,
    iteratedFDeriv_add_apply smooth (hq.const_smul _),iteratedFDeriv_const_smul_apply hq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg hp.le]
  exact add_le_add prior (mul_le_mul_of_nonneg_left qcost hp.le)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
