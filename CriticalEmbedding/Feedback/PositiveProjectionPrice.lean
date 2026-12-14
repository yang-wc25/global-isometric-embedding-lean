import CriticalEmbedding.Coefficients.PhysicalCoefficientWindow
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Module Manifold IsManifold MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
open scoped BigOperators ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 200000
variable {n : ℕ}
variable {q : ℕ}
local notation "X" => CriticalEmbedding.E n
/-- Riesz identification on the fixed Euclidean space of registered
stress coordinates used by the finite-dimensional spectral reader. -/
def registeredStressCoordinateMetric (n : ℕ) :
    StressCoordinateModel n≃L[ℝ]StrongDual ℝ (StressCoordinateModel n) :=
  (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv

theorem registeredStressCoordinateMetric_positive (n : ℕ) (v : StressCoordinateModel n) (nz : v≠0) :
    0<registeredStressCoordinateMetric n v v :=
  real_inner_self_pos.mpr nz

#print axioms registeredStressCoordinateMetric_positive

theorem _root_.CriticalEmbedding.Endpoint.exists_physical_projection_positive_jet_price
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (Mrow R_B : ℝ) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (b : {s : ℝ // 0 < s}) (Ω Z : Set X) (row : X → S →L[ℝ] CriticalEmbedding.E q),
      IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, Function.Surjective (row x)) →
      ContDiffOn ℝ ∞ row Ω →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
      (∀ x ∈ Z, ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)‖ ≤ R_B) →
      ForcingJet N b Ω Z (fun x ↦ metricKernelProjection met (row x)) fee := by
  obtain ⟨A,hA,operator⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W := CriticalEmbedding.E q) met positive R_B N
  let m₀ := max 1 Mrow
  have one : 1 ≤ m₀ := le_max_left _ _
  let cost := fun k : ℕ ↦ (k.factorial:ℝ)*A*m₀^k
  have nonneg (k : ℕ) : 0 ≤ cost k := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) (pow_nonneg (zero_le_one.trans one) _)
  refine ⟨∑ k ∈ Finset.range (N+1), cost k,Finset.sum_nonneg (fun k _ ↦ nonneg k),?_⟩
  intro b Ω Z row op inside onto regRow inner inverse
  let proj := (metricKernelProjection met : (S →L[ℝ] CriticalEmbedding.E q) → (S →L[ℝ] S))
  have smooth := contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const regRow
    (fun _ _ ↦ positive) onto
  refine ⟨smooth,smooth.of_le (by simp),Finset.sum_nonneg (fun k _ ↦ nonneg k),?_⟩
  intro k hk x hx
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := metricRowRightInverse h (row x)
  have right : (row x).comp R = ContinuousLinearMap.id ℝ (CriticalEmbedding.E q) := by
    apply ContinuousLinearMap.ext
    exact metricRowRightInverse_rightInverse h (fun v hv ↦ real_inner_self_pos.mpr hv) (row x) (onto x (inside hx))
  obtain ⟨regular,outer⟩ := operator (row x) R right (inverse x hx)
  obtain ⟨nbhd,«near»,reg⟩ := regular.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,hO,openO,pointO⟩ := mem_nhds_iff.mp «near»
  have nearU : Ω ∩ row ⁻¹' O ∈ 𝓝 x := inter_mem (op.mem_nhds (inside hx))
    ((regRow.continuousOn.continuousAt (op.mem_nhds (inside hx))).preimage_mem_nhds (openO.mem_nhds pointO))
  obtain ⟨U,hU,openU,pointU⟩ := _root_.mem_nhds_iff.mp nearU
  have smoothU : ContDiffOn ℝ (k : ℕ∞ω) row U := (regRow.mono (fun _ hz ↦ (hU hz).1)).of_le (by simp)
  have maps : MapsTo row U O := fun _ hy ↦ (hU hy).2
  have chain := norm_iteratedFDerivWithin_comp_le (reg.mono hO) smoothU (n := k) le_rfl
    openO.uniqueDiffOn openU.uniqueDiffOn maps pointU (C := A) («D» := m₀/(b:ℝ))
    (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen i openO pointO]; exact outer i (hi.trans hk))
    (fun i hi hik ↦ by
      rw [iteratedFDerivWithin_of_isOpen i openU pointU,div_pow]
      apply (le_div_iff₀ (pow_pos b.property i)).2
      rw [mul_comm]
      have power : m₀ ≤ m₀^i := by simpa only [pow_one] using pow_le_pow_right₀ one hi
      exact (inner i hi (hik.trans hk) x hx).trans ((le_max_right 1 Mrow).trans power))
  rw [iteratedFDerivWithin_of_isOpen k openU pointU] at chain
  calc
    _ ≤ (b:ℝ)^k*((k.factorial:ℝ)*A*(m₀/(b:ℝ))^k) := mul_le_mul_of_nonneg_left chain (pow_nonneg b.property.le _)
    _ = cost k := by dsimp only [cost]; rw [div_pow]; field_simp [b.property.ne'] <;> ring
    _ ≤ _ := Finset.single_le_sum (fun l _ ↦ nonneg l) (Finset.mem_range.mpr (by omega))

#print axioms CriticalEmbedding.Endpoint.exists_physical_projection_positive_jet_price


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
