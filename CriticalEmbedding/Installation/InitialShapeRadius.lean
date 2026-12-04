import CriticalEmbedding.Installation.NativeShapeTransform
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection

/-!
# A small initial divided second form for the same actual immersion

TeX 2284–2289 asks that the actual initial second form divided by
`L_* = A/r₀` be small at every required finite grade.  The true projected
coordinate Hessian is smooth on the genuine chart target.  Native scaling
gains one power of the radius even at derivative order zero.  Compactness
then gives one positive radius after the map, amplitude and grade are fixed.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Filter Topology GlobalEmbedding.Paper
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Installation

open PolarGap

private local instance jet1Group {n N : ℕ} : NormedAddCommGroup (E n →L[ℝ] E N) := inferInstance
private local instance jet1Space {n N : ℕ} : NormedSpace ℝ (E n →L[ℝ] E N) := inferInstance
private local instance jet2Group {n N : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E N) := inferInstance
private local instance jet2Space {n N : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E N) := inferInstance

private theorem norm_smul_multilinear {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : ℕ} (a : ℝ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) W) :
    ‖a • T‖ = |a| * ‖T‖ := by
  rw [norm_smul, Real.norm_eq_abs]

private theorem smul_smul_multilinear {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : ℕ} (a b : ℝ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) W) :
    a • b • T = (a*b) • T := smul_smul a b T

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

/-- The entire bilinear native second-form array, using the actual first
derivative's orthogonal normal projection. -/
def nativeSecondFormArray (f : E n → E N) (y : E n) : E n →L[ℝ] E n →L[ℝ] E N :=
  (ContinuousLinearMap.compL ℝ (E n) (E N) (E N)
    (firstJetNormal (fderiv ℝ f y)).starProjection).comp (fderiv ℝ (fderiv ℝ f) y)

/-- The same physical normal projection applied to the actual inverse-chart
Hessian, before choosing a center or a radius. -/
def chartSecondFormArray (F : M → E N) (e : OpenPartialHomeomorph M (E n))
    (z : E n) : E n →L[ℝ] E n →L[ℝ] E N :=
  (ContinuousLinearMap.compL ℝ (E n) (E N) (E N)
    (normalSpace (I := 𝓘(ℝ, E n)) F (e.symm z)).starProjection).comp
      (fderiv ℝ (fderiv ℝ (F ∘ (e.symm : E n → M))) z)

set_option synthInstance.maxHeartbeats 120000 in
/-- Smoothness uses the actual normal field of the same immersion. -/
theorem contDiffOn_chartSecondFormArray (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) :
    ContDiffOn ℝ ∞ (chartSecondFormArray F e) e.target := by
  let f := F ∘ (e.symm : E n → M)
  have hf : ContDiffOn ℝ ∞ f e.target := fun z hz =>
    (((hF _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).contDiffWithinAt
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) e.target :=
    hf.fderiv_of_isOpen e.open_target (by simp)
  have hH : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) e.target :=
    hD.fderiv_of_isOpen e.open_target (by simp)
  have hPglobal := smooth_immersion_normal_projection F hF hi
  have hP : ContDiffOn ℝ ∞
      (fun z => (normalSpace (I := 𝓘(ℝ, E n)) F (e.symm z)).starProjection) e.target :=
    fun z hz => (((hPglobal _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).contDiffWithinAt
  let L := ContinuousLinearMap.compL ℝ (E n) (E N) (E N)
  have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := E N →L[ℝ] E N) (F := (E n →L[ℝ] E N) →L[ℝ] E n →L[ℝ] E N) L
  exact (ContDiff.fun_comp_contDiffOn (g := L) hL hP).clm_comp hH

omit [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] in
set_option synthInstance.maxHeartbeats 120000 in
/-- The actual full native array equals the radius times its physical
coordinate representative. This is an operator identity on both slots. -/
theorem nativeSecondFormArray_eq_scaled (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) :
    nativeSecondFormArray (nativePosition (F ∘ (e.symm : E n → M)) c s) y =
      (s : ℝ) • chartSecondFormArray F e (c + (s : ℝ) • y) := by
  have hf : ContDiffAt ℝ 2 (F ∘ (e.symm : E n → M)) (c + (s : ℝ) • y) :=
    (((hF _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he hy)).contDiffAt).of_le (by norm_num)
  have hnormal := native_firstJetNormal_eq F e he c s y hy
    ((hF _).mdifferentiableAt (by simp))
  have hp := congrArg (fun K : Submodule ℝ (E N) => K.starProjection) hnormal
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change (firstJetNormal (fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y)).starProjection
    (fderiv ℝ (fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s)) y v w) = _
  rw [hp, native_hessian_apply _ c s y v w hf, map_smul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Every derivative retains the extra radius factor, including order zero.
Only the genuine chart germ is used. -/
theorem iteratedFDeriv_nativeSecondFormArray (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (j : ℕ) (y : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) :
    iteratedFDeriv ℝ j (nativeSecondFormArray
      (nativePosition (F ∘ (e.symm : E n → M)) c s)) y =
      (s : ℝ)^(j+1) • iteratedFDeriv ℝ j (chartSecondFormArray F e)
        (c + (s : ℝ) • y) := by
  let Q := chartSecondFormArray F e
  have hc : Continuous (fun z : E n => c + (s : ℝ) • z) := by fun_prop
  have hU : IsOpen {z : E n | c + (s : ℝ) • z ∈ e.target} := e.open_target.preimage hc
  have heq : nativeSecondFormArray (nativePosition (F ∘ (e.symm : E n → M)) c s) =ᶠ[nhds y]
      (fun z => (s : ℝ) • Q (c + (s : ℝ) • z)) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact nativeSecondFormArray_eq_scaled F hF e he c s z hz
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  have hQ : ContDiffAt ℝ j Q (c + (s : ℝ) • y) :=
    ((contDiffOn_chartSecondFormArray F hF hi e he).contDiffAt (e.open_target.mem_nhds hy)).of_le (by simp)
  have ha : ContDiffAt ℝ j (fun z : E n => c + (s : ℝ) • z) y := by fun_prop
  have hQc : ContDiffAt ℝ j (fun z => Q (c + (s : ℝ) • z)) y :=
    ContDiffAt.fun_comp (g := Q) (f := fun z : E n => c + (s : ℝ) • z) y hQ ha
  rw [iteratedFDeriv_const_smul_apply' hQc]
  have hs := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    Q c (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at hs
  rw [hs, smul_smul_multilinear, pow_succ']

set_option synthInstance.maxHeartbeats 160000 in
/-- The actual initial divided second-form array is small at every required
finite grade, including grade zero, once its absolute radius is decreased. -/
theorem exists_native_initial_shape_radius (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : Set (E n)) (hK : IsCompact K) (hKe : K ⊆ e.target)
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (J : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ s₀ →
      ∀ c y : E n, c + (s : ℝ) • y ∈ K → ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j (nativeSecondFormArray
          (nativePosition (F ∘ (e.symm : E n → M)) c s)) y‖ / μ ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    hK e.open_target hKe (chartSecondFormArray F e)
    (contDiffOn_chartSecondFormArray F hF hi e he)
  let B := ∑ j ∈ Finset.range (J+1), C j / μ
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => div_nonneg (hC j) hμ.le)
  have hBj (j : ℕ) (hj : j ≤ J) : C j / μ ≤ B :=
    Finset.single_le_sum (fun i _ => div_nonneg (hC i) hμ.le)
      (Finset.mem_range.mpr (by omega))
  refine ⟨min 1 (ε/(B+1)), lt_min zero_lt_one (div_pos hε (by linarith)), ?_⟩
  intro s hs c y hy j hj
  have hs1 : (s : ℝ) ≤ 1 := hs.trans (min_le_left _ _)
  have hsmall : (s : ℝ) * B ≤ ε := by
    have hmul : (s : ℝ) * (B+1) ≤ ε :=
      (le_div_iff₀ (by linarith : 0 < B+1)).mp (hs.trans (min_le_right _ _))
    nlinarith [s.property]
  have hpow : (s : ℝ)^(j+1) ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one s.property.le hs1 (by omega : 1 ≤ j+1)
  rw [iteratedFDeriv_nativeSecondFormArray F hF hi e he c s j y (hKe hy),
    norm_smul_multilinear, abs_of_nonneg (pow_nonneg s.property.le _)]
  calc
    _ ≤ (s : ℝ)^(j+1) * C j / μ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound j _ hy) (pow_nonneg s.property.le _)) hμ.le
    _ = (s : ℝ)^(j+1) * (C j/μ) := mul_div_assoc ..
    _ ≤ (s : ℝ) * B := mul_le_mul hpow (hBj j hj) (div_nonneg (hC j) hμ.le) s.property.le
    _ ≤ ε := hsmall

set_option synthInstance.maxHeartbeats 160000 in
/-- The same actual immersion and amplitude use one radius for every block
of a finite physical menu. The menu may be empty. -/
theorem exists_finite_native_initial_shape_radius {ι : Type*} [Finite ι]
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target)
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (J : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ i, ∀ (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ s₀ →
      ∀ c y : E n, c + (s : ℝ) • y ∈ K i → ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j (nativeSecondFormArray
          (nativePosition (F ∘ ((e i).symm : E n → M)) c s)) y‖ / μ ≤ ε := by
  classical
  choose r hr hb using fun i =>
    exists_native_initial_shape_radius F hF hi (e i) (he i) (K i) (hK i) (hKe i) μ ε hμ hε J
  obtain ⟨s₀, hs₀, hmin⟩ := (finite_range r).isCompact.exists_forall_le'
    (f := id) (a := (0 : ℝ)) continuousOn_id (by rintro _ ⟨i, rfl⟩; exact hr i)
  exact ⟨s₀, hs₀, fun i s hs c y hy j hj =>
    hb i s (hs.trans (hmin (r i) ⟨i, rfl⟩)) c y hy j hj⟩

#print axioms contDiffOn_chartSecondFormArray
#print axioms nativeSecondFormArray_eq_scaled
#print axioms iteratedFDeriv_nativeSecondFormArray
#print axioms exists_native_initial_shape_radius
#print axioms exists_finite_native_initial_shape_radius

end CriticalEmbedding.Installation
