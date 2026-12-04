import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorBounds
import CriticalEmbedding.Installation.NativeJets

/-! TeX 2495–2497 and 3324–3329. Actual translated, dilated charts of the
physical atlas and positive-order transition bounds uniform in all centers
and in every common native radius at most one. -/

noncomputable section
open Function Set Manifold IsManifold CriticalEmbedding.Installation
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Origin and physical radius of one native chart on the model space. -/
def nativeCoordinateHomeomorph (c : E) (s : {a : ℝ // 0 < a}) : E ≃ₜ E where
  toFun x := (s : ℝ)⁻¹ • (x - c)
  invFun y := c + (s : ℝ) • y
  left_inv x := by simp [smul_smul, s.property.ne', add_comm c]
  right_inv y := by simp [smul_smul, s.property.ne']
  continuous_toFun := continuous_const.smul (continuous_id.sub continuous_const)
  continuous_invFun := continuous_const.add (continuous_const.smul continuous_id)

variable [TopologicalSpace M]

/-- Recenter and dilate the actual physical coordinate map. Its underlying
open source in the manifold is the original chart source. -/
def nativeChart (e : OpenPartialHomeomorph M E) (c : E) (s : {a : ℝ // 0 < a}) :
    OpenPartialHomeomorph M E := e.transHomeomorph (nativeCoordinateHomeomorph c s)

theorem nativeChart_apply (e : OpenPartialHomeomorph M E) (c : E) (s : {a : ℝ // 0 < a}) (x : M) :
    nativeChart e c s x = (s : ℝ)⁻¹ • (e x - c) := rfl

theorem nativeChart_symm_apply (e : OpenPartialHomeomorph M E) (c : E) (s : {a : ℝ // 0 < a}) (y : E) :
    (nativeChart e c s).symm y = e.symm (c + (s : ℝ) • y) := rfl

variable [ChartedSpace E M]

theorem nativeChart_mem_maximalAtlas [IsManifold 𝓘(ℝ,E) ∞ M] {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (c : E) (s : {a : ℝ // 0 < a}) :
    nativeChart e c s ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := by
  apply (nativeChart e c s).mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    have ht : ContDiff ℝ ∞ (fun v : E => (s : ℝ)⁻¹ • (v-c)) :=
      contDiff_const.smul (contDiff_id.sub contDiff_const)
    exact (ht.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).contMDiffWithinAt
  · intro y hy
    have ht : ContDiff ℝ ∞ (fun v : E => c + (s : ℝ) • v) :=
      contDiff_const.add (contDiff_const.smul contDiff_id)
    exact ((contMDiffAt_symm_of_mem_maximalAtlas he hy).comp y ht.contMDiff.contMDiffAt).contMDiffWithinAt

/-- The centers of two native charts are independent. Subtracting the second
center differs by a constant from the normalization of nativePosition; this
constant vanishes only after taking a positive derivative. -/
theorem iteratedFDeriv_nativeTransition_succ (e d : OpenPartialHomeomorph M E)
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (ce cd : E) (s : {a : ℝ // 0 < a}) (j : ℕ) (y : E)
    (hy : cd + (s : ℝ) • y ∈ d.target ∩ d.symm ⁻¹' e.source) :
    iteratedFDeriv ℝ (j+1) ((nativeChart e ce s) ∘ (nativeChart d cd s).symm) y =
      (s : ℝ)^j • iteratedFDeriv ℝ (j+1) ((e : M → E) ∘ d.symm) (cd+(s : ℝ)•y) := by
  let f := (e : M → E) ∘ d.symm
  have hf : ContDiffAt ℝ (j+1 : ℕ) f (cd + (s : ℝ) • y) :=
    ((maximalTransition_contDiffOn he hd).contDiffAt
      ((d.isOpen_inter_preimage_symm e.open_source).mem_nhds hy)).of_le (by simp)
  have ha : ContDiffAt ℝ (j+1 : ℕ) (fun z : E => cd + (s : ℝ) • z) y :=
    contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
  have hn : ContDiffAt ℝ (j+1 : ℕ) (nativePosition f cd s) y :=
    contDiffAt_const.smul ((hf.comp y ha).sub contDiffAt_const)
  let a := (s : ℝ)⁻¹ • (f cd - ce)
  have same : ((nativeChart e ce s) ∘ (nativeChart d cd s).symm) =
      nativePosition f cd s + fun _ => a := by
    funext z
    change (s : ℝ)⁻¹ • (f (cd+(s : ℝ)•z) - ce) =
      (s : ℝ)⁻¹ • (f (cd+(s : ℝ)•z) - f cd) + (s : ℝ)⁻¹ • (f cd - ce)
    rw [← smul_add, sub_add_sub_cancel]
  rw [same, iteratedFDeriv_add_apply hn contDiffAt_const, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),
    Pi.zero_apply, add_zero]
  exact iteratedFDeriv_nativePosition_succ f cd s j y hf

/-- One compact physical overlap bounds every positive native derivative
with the precise residual factor s^j, uniformly in both native origins. -/
theorem exists_nativeTransition_jet_bounds (e d : OpenPartialHomeomorph M E)
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (A : Set E) (hA : IsCompact A) (hsub : A ⊆ d.target ∩ d.symm ⁻¹' e.source) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ ce cd (s : {a : ℝ // 0 < a}) j y,
      cd + (s : ℝ) • y ∈ A →
      ‖iteratedFDeriv ℝ (j+1) ((nativeChart e ce s) ∘ (nativeChart d cd s).symm) y‖ ≤
        (s : ℝ)^j * C (j+1) := by
  obtain ⟨C,hC,hbound⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    hA (d.isOpen_inter_preimage_symm e.open_source) hsub ((e : M → E) ∘ d.symm) (maximalTransition_contDiffOn he hd)
  refine ⟨C, hC, ?_⟩
  intro ce cd s j y hy
  rw [iteratedFDeriv_nativeTransition_succ e d he hd ce cd s j y (hsub hy), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg s.property.le _)]
  exact mul_le_mul_of_nonneg_left (hbound _ _ hy) (pow_nonneg s.property.le _)

/-- For each elected finite order the physical finite atlas fixes J before
any radius, grid origins, or number of translated charts is chosen. The
conclusion is exactly the transition power bound used in the global jet
estimates. The compact blocks are in the observation chart's coordinates. -/
theorem exists_finite_nativeTransition_power_bound [Fintype ι]
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (A : ι → ι → Set E) (hA : ∀ i l, IsCompact (A i l))
    (hsub : ∀ i l, A i l ⊆ (e l).target ∩ (e l).symm ⁻¹' (e i).source) (n : ℕ) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ i l ce cd (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ 1 →
      ∀ j, 1 ≤ j → j ≤ n → ∀ y, cd + (s : ℝ) • y ∈ A i l →
      ‖iteratedFDeriv ℝ j ((nativeChart (e i) ce s) ∘ (nativeChart (e l) cd s).symm) y‖ ≤ J^j := by
  classical
  choose C hC hh using fun i l => exists_nativeTransition_jet_bounds (e i) (e l) (he i) (he l)
    (A i l) (hA i l) (hsub i l)
  let S (i l : ι) := ∑ j ∈ Finset.range (n+1), C i l j
  have hS i l : 0 ≤ S i l := Finset.sum_nonneg (fun j _ => hC i l j)
  let J : ℝ := max 1 (∑ i, ∑ l, S i l)
  have hJ : 1 ≤ J := le_max_left _ _
  refine ⟨J, hJ, ?_⟩
  intro i l ce cd s hs j hj hjn y hy
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hsum : C i l (q+1) ≤ S i l := Finset.single_le_sum (f := C i l) (fun j _ => hC i l j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  have hin : S i l ≤ ∑ m, S i m := Finset.single_le_sum (fun m _ => hS i m) (Finset.mem_univ l)
  have hout : (∑ m, S i m) ≤ ∑ p, ∑ m, S p m := Finset.single_le_sum
    (fun p _ => Finset.sum_nonneg (fun m _ => hS p m)) (Finset.mem_univ i)
  have hpow : (s : ℝ)^q ≤ 1 := pow_le_one₀ s.property.le hs
  calc
    _ ≤ (s : ℝ)^q * C i l (q+1) := hh i l ce cd s q y hy
    _ ≤ C i l (q+1) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (hC i l _)
    _ ≤ J := hsum.trans (hin.trans (hout.trans (le_max_right _ _)))
    _ ≤ J^(q+1) := by simpa only [pow_one] using (pow_le_pow_right₀ hJ hj)

#print axioms nativeChart_mem_maximalAtlas
#print axioms iteratedFDeriv_nativeTransition_succ
#print axioms exists_nativeTransition_jet_bounds
#print axioms exists_finite_nativeTransition_power_bound

end CriticalEmbedding.Convergence.Smoothing
end
