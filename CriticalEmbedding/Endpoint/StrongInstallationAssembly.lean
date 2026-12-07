import CriticalEmbedding.Installation.StrongCoefficientBudget
import CriticalEmbedding.Endpoint.FiniteInstallationAssembly

/-!
# Native strong coefficients in the actual finite installation

The compiled strong-coefficient estimate prices a whole finite harmonic
sum before the old positive-derivative bounds and the next spatial width
are chosen. Several such sums can multiply the actual transported frame
columns. One common width ratio pays all channels and the resulting vector
field has a native jet budget.

The endpoint consumes this budget on the native expression of the actual
map difference. No basepoint value is subtracted. Thus its zeroth jet pays
physical height, and its first jet pays physical projected derivative.
The finite installation records the same map sequence and its differences.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Offline
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation
open Installation.DonorGramJets Installation.NativeAccelerationJets

variable {n N a : ℕ} {ι κ : Type*}
local notation "X" => E n
local notation "V" => E N

/-- The actual scalar row in the native strong-coefficient table. The
phase offset is retained and may differ between different channels. -/
def nativeStrongCoefficient (I : Finset ι) (phase q : ι → X → ℝ) (angle : ι → ℝ)
    (c : X) (s : {r : ℝ // 0 < r}) (y : X) : ℝ :=
  ∑ i ∈ I, q i (c + (s : ℝ) • y) * Real.cos (angle i + nativePhase (phase i) c s y)

/-- All columns here are the supplied actual native columns, including
their derivatives. The harmonic sums do not replace them by frozen vectors. -/
def nativeStrongFramePacket (channels : Finset κ) (I : Finset ι)
    (phase : ι → X → ℝ) (q : κ → ι → X → ℝ) (angle : κ → ι → ℝ)
    (frame : κ → X → V) (c : X) (s : {r : ℝ // 0 < r}) (y : X) : V :=
  ∑ k ∈ channels, nativeStrongCoefficient I phase (q k) (angle k) c s y • frame k y

/-- Finite addition is performed on the actual vector-valued fields and
their derivatives on one open buffer. Empty lists are included. -/
theorem nativeJetBudget_finset_sum {J : ℕ} {O S : Set X} (openO : IsOpen O) (inside : S ⊆ O)
    (channels : Finset κ) (field : κ → X → V) (price : κ → ℝ)
    (paid : ∀ k ∈ channels, JetBudget J nativeScale O S (field k) (price k)) :
    JetBudget J nativeScale O S (fun y ↦ ∑ k ∈ channels, field k y) (∑ k ∈ channels, price k) := by
  refine ⟨ContDiffOn.sum (fun k hk ↦ (paid k hk).1),
    Finset.sum_nonneg (fun k hk ↦ (paid k hk).2.1), ?_⟩
  intro j hj y hy
  have order : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply (fun k hk ↦
    ((paid k hk).1.contDiffAt (openO.mem_nhds (inside hy))).of_le order)]
  simp only [one_pow, one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦
    by simpa only [nativeScale, one_pow, one_mul] using (paid k hk).2.2 j hj y hy)

/-- Apply the actual strong-coefficient theorem to every channel at one
common ratio. The vector price precedes all old derivative costs, centers,
widths, phases and the later choices of coefficient and frame fields. -/
theorem exists_native_strong_frame_budget (J : ℕ) (channels : Finset κ) (I : Finset ι)
    (phase : ι → X → ℝ) (K Ω : Set X) (compactK : IsCompact K) (openΩ : IsOpen Ω)
    (inside : K ⊆ Ω) (smoothPhase : ∀ i ∈ I, ContDiffOn ℝ ∞ (phase i) Ω)
    (value : ι → ℝ) (valueNonnegative : ∀ i ∈ I, 0 ≤ value i)
    (columnPrice : κ → ℝ) (columnNonnegative : ∀ k ∈ channels, 0 ≤ columnPrice k) :
    ∃ price : ℝ, 0 < price ∧ ∀ Q : κ → ι → ℝ,
      (∀ k ∈ channels, ∀ i ∈ I, 0 ≤ Q k i) →
      ∃ δ : ℝ, 0 < δ ∧ δ = (1 + ∑ i ∈ I, ∑ k ∈ channels, Q k i)⁻¹ ∧ δ ≤ 1 ∧
        ∀ (c : X) (s : {r : ℝ // 0 < r}) (oldWidth : ι → {r : ℝ // 0 < r}),
          (s : ℝ) ≤ 1 → (∀ i ∈ I, (s : ℝ) / (oldWidth i : ℝ) ≤ δ) →
          ∀ (O S : Set X) (q : κ → ι → X → ℝ) (angle : κ → ι → ℝ) (frame : κ → X → V),
            IsOpen O → S ⊆ O →
            MapsTo (fun y ↦ c + (s : ℝ) • y) O Ω → MapsTo (fun y ↦ c + (s : ℝ) • y) S K →
            (∀ k ∈ channels, ∀ i ∈ I, ContDiffOn ℝ (J + 1 : ℕ) (q k i) Ω) →
            (∀ k ∈ channels, ∀ i ∈ I, ∀ z ∈ (fun y ↦ c + (s : ℝ) • y) '' S,
              |q k i z| ≤ value i) →
            (∀ k ∈ channels, ∀ i ∈ I, ∀ j : ℕ, 1 ≤ j → j ≤ J + 1 →
              ∀ z ∈ (fun y ↦ c + (s : ℝ) • y) '' S,
                (oldWidth i : ℝ)^j * ‖iteratedFDeriv ℝ j (q k i) z‖ ≤ Q k i) →
            (∀ k ∈ channels, JetBudget (J + 1) nativeScale O S (frame k) (columnPrice k)) →
            JetBudget (J + 1) nativeScale O S
              (nativeStrongFramePacket channels I phase q angle frame c s) price := by
  classical
  obtain ⟨B, positive, scalar⟩ := ThirdBatch07.strong_coefficient_budget_consumer J I phase K Ω
    compactK openΩ inside smoothPhase value valueNonnegative
  let price := 1 + (2 : ℝ)^(J + 1) * B * ∑ k ∈ channels, columnPrice k
  have totalNonnegative : 0 ≤ ∑ k ∈ channels, columnPrice k := Finset.sum_nonneg columnNonnegative
  have pricePositive : 0 < price := by
    dsimp only [price]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (by positivity) positive.le)
      totalNonnegative)
  refine ⟨price, pricePositive, ?_⟩
  intro Q nonnegative
  let total := fun i ↦ ∑ k ∈ channels, Q k i
  have totalPositive (i : ι) (hi : i ∈ I) : 0 ≤ total i :=
    Finset.sum_nonneg (fun k hk ↦ nonnegative k hk i hi)
  obtain ⟨δ, hδ, formula, small, use⟩ := scalar total totalPositive
  refine ⟨δ, hδ, formula, small, ?_⟩
  intro c s oldWidth hs ratio O S q angle frame openO subsetO maps observations regular values derivatives columns
  have one (k : κ) (hk : k ∈ channels) :
      JetBudget (J + 1) nativeScale O S
        (nativeStrongCoefficient I phase (q k) (angle k) c s) B := by
    apply use c s oldWidth hs ratio O S (q k) (angle k) openO subsetO maps observations
      (regular k hk) (values k hk)
    intro i hi j hj hJ z hz
    exact (derivatives k hk i hi j hj hJ z hz).trans
      (Finset.single_le_sum (fun k' hk' ↦ nonnegative k' hk' i hi) hk)
  have rows (k : κ) (hk : k ∈ channels) :
      JetBudget (J + 1) nativeScale O S
        (fun y ↦ nativeStrongCoefficient I phase (q k) (angle k) c s y • frame k y)
        ((2 : ℝ)^(J + 1) * B * columnPrice k) :=
    JetBudget.smul openO subsetO (one k hk) (columns k hk)
  apply JetBudget.le (nativeJetBudget_finset_sum openO subsetO channels _ _ rows)
  change (∑ k ∈ channels, (2 : ℝ)^(J + 1) * B * columnPrice k) ≤ price
  rw [← Finset.mul_sum]
  exact le_add_of_nonneg_left zero_le_one

/-- The two low entries of a complete native table are measured on the
same function. In particular its value need not vanish at the origin. -/
theorem nativeJetBudget_value_derivative {J : ℕ} {O S : Set X} {f : X → V} {price : ℝ}
    (paid : JetBudget J nativeScale O S f price) (order : 1 ≤ J) {y : X} (hy : y ∈ S) :
    ‖f y‖ ≤ price ∧ ‖fderiv ℝ f y‖ ≤ price := by
  constructor
  · simpa only [nativeScale, pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      paid.2.2 0 (Nat.zero_le J) y hy
  · simpa only [nativeScale, one_pow, one_mul, norm_iteratedFDeriv_one] using
      paid.2.2 1 order y hy

section Manifold

variable {M η : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype η]
local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

/-- Identify a native strong packet with the complete difference of the
physical maps on a neighborhood. Its finite native budget then supplies
the endpoint's physical displacement germ with its correct width factor. -/
def installationDisplacementGerm_of_native_table (A : BufferedScalarAtlas η n M)
    (f : M → V) (smooth : ContMDiff IM IV ∞ f) (s : {r : ℝ // 0 < r})
    (slope price : ℝ) (nonzero : slope ≠ 0) (p : M) (i : η)
    (member : p ∈ A.observationBody i) (c : X) (J : ℕ) (order : 1 ≤ J)
    (O S : Set X) (packet : X → V)
    (observed : (s : ℝ)⁻¹ • (A.chart i p - c) ∈ S)
    (same : nativeInstallationDisplacement f (A.chart i) c s slope =ᶠ[
      𝓝 ((s : ℝ)⁻¹ • (A.chart i p - c))] packet)
    (paid : JetBudget J nativeScale O S packet price) :
    InstallationDisplacementGerm A f s slope price p := by
  have bounds := nativeJetBudget_value_derivative paid order observed
  apply installationDisplacementGerm_of_coordinates A f smooth s slope price nonzero p i member c
  · rw [same.eq_of_nhds]
    exact bounds.1
  · rw [same.fderiv_eq]
    exact bounds.2

/-- The measured physical path is never reconstructed from a separate
recurrence. Every local packet must represent its actual consecutive
difference. Charts, origins and native representatives may vary with p. -/
theorem finiteInstallationNativeSteps_of_native_tables (A : BufferedScalarAtlas η n M)
    (F : ℕ → M → E (criticalDim n)) (m : ℕ) (width : ℕ → {r : ℝ // 0 < r})
    (slope cost : ℕ → ℝ) (smooth : ∀ j ≤ m, ContMDiff IM 𝓘(ℝ, E (criticalDim n)) ∞ (F j))
    (nonzero : ∀ j < m, slope j ≠ 0) (nonnegative : ∀ j < m, 0 ≤ cost j)
    (tables : ∀ j < m, ∀ p : M, ∃ (i : η) (c : X) (O S : Set X)
      (packet : X → E (criticalDim n)), p ∈ A.observationBody i ∧
      (width j : ℝ)⁻¹ • (A.chart i p - c) ∈ S ∧
      nativeInstallationDisplacement (F (j + 1) - F j) (A.chart i) c (width j) (slope j) =ᶠ[
        𝓝 ((width j : ℝ)⁻¹ • (A.chart i p - c))] packet ∧
      JetBudget 1 nativeScale O S packet (cost j)) :
    FiniteInstallationNativeSteps A F m width slope cost := by
  intro j hj
  refine ⟨nonnegative j hj, ?_⟩
  intro p
  obtain ⟨i, c, O, S, packet, member, observed, same, paid⟩ := tables j hj p
  exact ⟨installationDisplacementGerm_of_native_table A _
    ((smooth (j + 1) (by omega)).sub (smooth j hj.le)) (width j) (slope j) (cost j)
    (nonzero j hj) p i member c 1 le_rfl O S packet observed same paid⟩

/-- The high strong table can be used directly; its first two entries
suffice for the endpoint height account. The actual packet and map
difference are preserved when the observation order is lowered. -/
theorem finiteInstallationNativeSteps_of_high_native_tables (A : BufferedScalarAtlas η n M)
    (F : ℕ → M → E (criticalDim n)) (m : ℕ) (width : ℕ → {r : ℝ // 0 < r})
    (slope cost : ℕ → ℝ) (grade : ℕ → ℕ)
    (smooth : ∀ j ≤ m, ContMDiff IM 𝓘(ℝ, E (criticalDim n)) ∞ (F j))
    (nonzero : ∀ j < m, slope j ≠ 0) (nonnegative : ∀ j < m, 0 ≤ cost j)
    (tables : ∀ j < m, ∀ p : M, ∃ (i : η) (c : X) (O S : Set X)
      (packet : X → E (criticalDim n)), p ∈ A.observationBody i ∧
      (width j : ℝ)⁻¹ • (A.chart i p - c) ∈ S ∧
      nativeInstallationDisplacement (F (j + 1) - F j) (A.chart i) c (width j) (slope j) =ᶠ[
        𝓝 ((width j : ℝ)⁻¹ • (A.chart i p - c))] packet ∧
      JetBudget (grade j + 1) nativeScale O S packet (cost j)) :
    FiniteInstallationNativeSteps A F m width slope cost := by
  intro j hj
  refine ⟨nonnegative j hj, ?_⟩
  intro p
  obtain ⟨i, c, O, S, packet, member, observed, same, paid⟩ := tables j hj p
  exact ⟨installationDisplacementGerm_of_native_table A _
    ((smooth (j + 1) (by omega)).sub (smooth j hj.le)) (width j) (slope j) (cost j)
    (nonzero j hj) p i member c (grade j + 1) (by omega) O S packet observed same paid⟩

/-- Integrate the already proved strong native prices into the actual
projected height budget. The returned finite installation retains every
map, every index and every complete increment of the supplied history. -/
theorem exists_finite_installation_to_of_native_tables [CompactSpace M] [T2Space M]
    (auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas η n M) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : E (criticalDim n) →L[ℝ] E a)
      (F : ℕ → M → E (criticalDim n)) (m : ℕ) (width : ℕ → {r : ℝ // 0 < r})
      (slope cost : ℕ → ℝ) (grade : ℕ → ℕ) (L value : ℝ),
      (∀ j ≤ m, ContMDiff IM 𝓘(ℝ, E (criticalDim n)) ∞ (F j)) →
      (∀ j < m, 0 < slope j) → (∀ j < m, 0 ≤ cost j) →
      (∀ j < m, ∀ p : M, ∃ (i : η) (c : X) (O S : Set X) (packet : X → E (criticalDim n)),
        p ∈ A.observationBody i ∧ (width j : ℝ)⁻¹ • (A.chart i p - c) ∈ S ∧
        nativeInstallationDisplacement (F (j + 1) - F j) (A.chart i) c (width j) (slope j) =ᶠ[
          𝓝 ((width j : ℝ)⁻¹ • (A.chart i p - c))] packet ∧
        JetBudget (grade j + 1) nativeScale O S packet (cost j)) →
      (C * ‖P‖) * installationDerivativeCost slope cost m ≤ L →
      (C * ‖P‖) * installationValueCost width slope cost m ≤ value →
      ∃ installed : FiniteInstallationTo auxiliary (P ∘ F 0) P (F m) L value,
        installed.K = m ∧ installed.F = F ∧ installed.U = (fun j ↦ F (j + 1) - F j) := by
  obtain ⟨C, positive, use⟩ := exists_finite_installation_to_of_native_steps auxiliary A a
  refine ⟨C, positive, ?_⟩
  intro P F m width slope cost grade L value smooth slopes prices tables derivativeBudget valueBudget
  exact use P F m width slope cost L value (fun j hj ↦ (slopes j hj).le)
    (finiteInstallationNativeSteps_of_high_native_tables A F m width slope cost grade smooth
      (fun j hj ↦ (slopes j hj).ne') prices tables) derivativeBudget valueBudget

end Manifold

#print axioms exists_native_strong_frame_budget
#print axioms installationDisplacementGerm_of_native_table
#print axioms finiteInstallationNativeSteps_of_high_native_tables
#print axioms exists_finite_installation_to_of_native_tables

end CriticalEmbedding.Endpoint
end
