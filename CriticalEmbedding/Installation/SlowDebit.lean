import CriticalEmbedding.Reference.MetricReserve

/-!
# Actual smooth slow tensor debits from the selected scalar potentials

Fixed TeX 2080–2097 constructs H5 before the H2 map and the absolute
installation radius. The scalar potentials and coefficient functions below
are the actual global functions. Their differential squares are formed on
the original tangent fibers, and their finite weighted sum is a smooth
symmetric tensor. Compactness then supplies the relative A² price before
any later amplitude or horizontal approximation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
noncomputable section
open Bundle Manifold Filter Set Topology ContinuousLinearMap
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Installation.SlowDebit

open CriticalEmbedding.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The square of the differential of the actual scalar potential. -/
def phaseSquare (φ : M → ℝ) : CovariantTwoTensorField n M := fun x =>
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (mvfderiv 𝓘(ℝ, E n) φ x) (mvfderiv 𝓘(ℝ, E n) φ x)

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
@[simp] theorem phaseSquare_apply (φ : M → ℝ) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    phaseSquare (n := n) φ x v w =
      mvfderiv 𝓘(ℝ, E n) φ x v * mvfderiv 𝓘(ℝ, E n) φ x w := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness uses the existing tangent Hom charts of the same manifold. -/
theorem phaseSquare_smooth (φ : M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ φ) :
    IsSmoothSymmetricTensor (phaseSquare (n := n) φ) := by
  let I := 𝓘(ℝ, E n)
  let J := 𝓘(ℝ, ℝ)
  let T := TangentSpace I (M := M)
  let G : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  refine ⟨fun x => ⟨fun v w => mul_comm _ _⟩, ?_⟩
  intro x
  apply (contMDiffAt_hom_bundle _).2
  refine ⟨contMDiffAt_id, ?_⟩
  let A := inTangentCoordinates I J id φ (mfderiv I J φ) x
  have hA : ContMDiffAt I 𝓘(ℝ, E n →L[ℝ] ℝ) ∞ A x :=
    (hφ x).mfderiv_const (by simp)
  let Q := (precompR (E n) G).flip
  have hgram := (Q.contDiff.comp_contMDiffAt hA).clm_comp hA
  apply hgram.congr_of_eventuallyEq
  let e := trivializationAt (E n) T x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  ext v w
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp [phaseSquare, A, Q, G, inTangentCoordinates, inCoordinates, I, J, mvfderiv]
  change mvfderiv I φ y (e.symm y v) * mvfderiv I φ y (e.symm y w) =
    mvfderiv I φ y (e.symmL ℝ y v) * mvfderiv I φ y (e.symmL ℝ y w)
  simp only [e.symmL_apply hy]

variable {ι : Type*}

/-- Repeated labels contribute repeatedly; their actual scalar weights are
combined only through the stated finite sum. -/
def weightedPhaseSum (s : Finset ι) (c φ : ι → M → ℝ) :
    CovariantTwoTensorField n M := fun x => ∑ i ∈ s, c i x • phaseSquare (n := n) (φ i) x

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
@[simp] theorem weightedPhaseSum_apply (s : Finset ι) (c φ : ι → M → ℝ)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    weightedPhaseSum (n := n) s c φ x v w = ∑ i ∈ s, c i x *
      (mvfderiv 𝓘(ℝ, E n) (φ i) x v * mvfderiv 𝓘(ℝ, E n) (φ i) x w) := by
  simp [weightedPhaseSum]

theorem weightedPhaseSum_smooth (s : Finset ι) (c φ : ι → M → ℝ)
    (hc : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (c i))
    (hφ : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (φ i)) :
    IsSmoothSymmetricTensor (weightedPhaseSum (n := n) s c φ) := by
  refine ⟨fun x => ⟨fun v w => ?_⟩, ?_⟩
  · change weightedPhaseSum (n := n) s c φ x v w = weightedPhaseSum (n := n) s c φ x w v
    simp only [weightedPhaseSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (mvfderiv _ (φ i) x v) (mvfderiv _ (φ i) x w)]
  · exact ContMDiff.sum_section fun i hi =>
      (hc i hi).smul_section (phaseSquare_smooth (φ i) (hφ i hi)).2

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- Nonnegative actual weights give a nonnegative debit on every tangent
vector, without any independence assumption on the scalar potentials. -/
theorem weightedPhaseSum_nonneg (s : Finset ι) (c φ : ι → M → ℝ)
    (hc : ∀ i ∈ s, ∀ x, 0 ≤ c i x) (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
    0 ≤ weightedPhaseSum (n := n) s c φ x v v := by
  rw [weightedPhaseSum_apply]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi x) (mul_self_nonneg _)

/-- A single compactness price for a fixed smooth symmetric tensor, with
either sign allowed. The original supplied metric supplies the norm. -/
theorem exists_uniform_tensor_absolute [CompactSpace M] (g : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H) :
    ∃ L > (0 : ℝ), ∀ x v, |H x v v| ≤ L * g.inner x v v := by
  have hn : IsSmoothSymmetricTensor (-H) :=
    ⟨fun x => ⟨fun v w => congrArg Neg.neg ((hH.1 x).eq v w)⟩, hH.2.neg_section⟩
  obtain ⟨C, hC, hupper⟩ := Reference.exists_uniform_tensor_upper g H hH
  obtain ⟨D, hD, hlower⟩ := Reference.exists_uniform_tensor_upper g (-H) hn
  refine ⟨1 + C + D, by linarith, ?_⟩
  intro x v
  have hg : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hc := hupper x v
  have hd := hlower x v
  change -(H x v v) ≤ D * g.inner x v v at hd
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hC hg, mul_nonneg hD hg]

/-- Once the actual potentials and slow weights are fixed, construct the
entire H5 amplitude family with one relative bound before choosing A. -/
theorem weightedPhaseSum_amplitude_family [CompactSpace M]
    (g : Reference.Draft.Metric n M) (s : Finset ι) (c φ : ι → M → ℝ)
    (hc : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (c i))
    (hφ : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (φ i)) :
    ∃ L > (0 : ℝ), ∀ A : ℝ,
      IsSmoothSymmetricTensor (A^2 • weightedPhaseSum (n := n) s c φ) ∧
      ∀ x v, |(A^2 • weightedPhaseSum (n := n) s c φ) x v v| ≤ L * A^2 * g.inner x v v := by
  have hH := weightedPhaseSum_smooth s c φ hc hφ
  obtain ⟨L, hL, hb⟩ := exists_uniform_tensor_absolute g _ hH
  refine ⟨L, hL, fun A => ⟨?_, ?_⟩⟩
  · exact ⟨fun x => ⟨fun v w => congrArg (A^2 * ·) ((hH.1 x).eq v w)⟩,
      hH.2.const_smul_section⟩
  · intro x v
    change |A^2 * weightedPhaseSum (n := n) s c φ x v v| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg A)]
    exact (mul_le_mul_of_nonneg_left (hb x v) (sq_nonneg A)).trans_eq (by ring)

#print axioms phaseSquare_apply
#print axioms phaseSquare_smooth
#print axioms weightedPhaseSum_apply
#print axioms weightedPhaseSum_smooth
#print axioms weightedPhaseSum_nonneg
#print axioms exists_uniform_tensor_absolute
#print axioms weightedPhaseSum_amplitude_family

end CriticalEmbedding.Installation.SlowDebit
