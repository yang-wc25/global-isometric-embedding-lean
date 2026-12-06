# C07.H7Cross.R11 — actual native strong-scalar budget with a pre-price ceiling

This is a complementary consumer leaf in the existing I02c/H7 subgraph and Issue 1 ledger. It creates no second master graph and no public declaration. Its sole eventual canonical path is `CriticalEmbedding/ThirdBatch07/StrongCoefficientBudgetChecks.lean`. The original election, signed allocation, common-map installation, old physical geometry and final H7 theorem remain with their existing owners. The private proof and independent anonymous consumer have not been written or run at this phase.

# Pre-strength budget for the native signed Fourier scalar

Candidate anonymous consumer in CriticalEmbedding/ThirdBatch07/StrongCoefficientBudgetChecks.lean. One exact proposition, zero new public declarations. The true coefficient and its actual signed data must later be identified by the original owner. No target coefficient budget occurs among the premises.

## Exact context

```lean
import CriticalEmbedding.Installation.NativeAccelerationJets

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.NativeAccelerationJets
namespace CriticalEmbedding.ThirdBatch07
variable {n : ℕ} {ι : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
```

## Complete anonymous type

```lean
example
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω)
    (V : ι → ℝ) (hV : ∀ i ∈ I, 0 ≤ V i) :
    ∃ B > (0 : ℝ), ∀ (Q : ι → ℝ), (∀ i ∈ I, 0 ≤ Q i) →
      ∃ δ > (0 : ℝ), δ = (1 + ∑ i ∈ I, Q i)⁻¹ ∧ δ ≤ 1 ∧
      ∀ (c : D) (s : {w : ℝ // 0 < w}) (r : ι → {w : ℝ // 0 < w}),
        (s : ℝ) ≤ 1 → (∀ i ∈ I, (s : ℝ) / (r i : ℝ) ≤ δ) →
        ∀ (O S : Set D) (q : ι → D → ℝ) (angle : ι → ℝ),
          let point := fun y : D => c + (s : ℝ) • y
          IsOpen O → S ⊆ O → Set.MapsTo point O Ω → Set.MapsTo point S K →
          (∀ i ∈ I, ContDiffOn ℝ (J+1 : ℕ) (q i) Ω) →
          (∀ i ∈ I, ∀ z ∈ point '' S, |q i z| ≤ V i) →
          (∀ i ∈ I, ∀ k : ℕ, 1 ≤ k → k ≤ J+1 → ∀ z ∈ point '' S,
            (r i : ℝ)^k * ‖iteratedFDeriv ℝ k (q i) z‖ ≤ Q i) →
          JetBudget (J+1) nativeScale O S
            (fun y => ∑ i ∈ I, q i (point y) * Real.cos (angle i + nativePhase (φ i) c s y)) B
```

## Derivation and price order

1. Put g=J+1. For each retained i, apply Installation.exists_native_periodic_profile_jet_bound to the actual fixed physical φᵢ, p=Real.cos, its period 2π, the chosen compact-in-open buffer, and g. Choose the resulting Pᵢ>0 before Q, q, angle, c, s, and r. This keeps every unattenuated terminal-angle derivative through g, including the first derivative of nativePhase. Choose B=1+∑ᵢ 2^g(Vᵢ+1)Pᵢ. It is positive for the empty packet and any nonnegative Vᵢ on I, with no need for a nonempty observation.
2. Only now introduce nonnegative Qᵢ. Let Qsum=∑ᵢQᵢ and δ=(1+Qsum)⁻¹. The conclusion explicitly identifies this δ, so a downstream scale construction can substitute the same numerical threshold. Then 0<δ≤1 and Qᵢ≤Qsum for each i∈I. At a subsequently admissible s this gives s≤rᵢ and (s/rᵢ)Qᵢ≤δQsum≤1. No finite-width assumption is inferred from an empty observation set.
3. The affine Φ maps O into Ω. C^g of qᵢ on Ω gives C^g of qᵢ∘Φ on O. At each y∈S the order-zero derivative costs |qᵢ(Φy)|≤Vᵢ, using norm_iteratedFDeriv_zero and Real.norm_eq_abs. The physical budget is required at that same Φy.
4. Use NativeCircleJets.previous_width_positiveJets at J with the true physical rᵢ^(j+1) bounds, j≤J. Its explicit ratio retains all native positive-order derivatives 1 through J+1. Combine its bound ≤1 with the value bound to get JetBudget g nativeScale O S (qᵢ∘Φ) (Vᵢ+1). This argument remains genuine at J=0, when the coefficient derivative of order one is still needed.
5. C^g on O for the native cosine follows from the fixed smooth φᵢ composed with Φ, scalar dilation by 1/s, the offset and cosine. On S use the Pᵢ selected in step 1 with Φ(S)⊆K and s≤1 to obtain the whole native cosine budget Pᵢ. This part is not reduced by δ or the earlier widths.
6. Apply NativeAccelerationJets.JetBudget.smul to the two actual real-valued fields, preserving ordinary multiplication via real scalar action. It gives the row price 2^g(Vᵢ+1)Pᵢ. Sum the row budgets by finite induction with JetBudget.add (empty zero smooth, all its derivatives zero), or by the finite-jet sum inequality already used in R7. Use JetBudget.le to reach B. The squared Gram and donor-column price are not needed.
7. Signed scalar coefficients are included in qᵢ. A sine at angle θ is represented by the same cosine profile at offset θ−π/2. Coincident frequencies can be left as multiple finite labels or collected with their signed amplitudes; material support splitting and identification with the actual Dₐ remain separate obligations. The absolute other half of H7 and geometric assertions about end maps do not follow from this anonymous statement.

## Checked reuse and scope

* Installation.exists_native_torusFourier_jet_bound and Installation.exists_native_finiteFourier_jet_bound purchase fixed real coefficients, not arbitrary selected qᵢ with later old-width positive prices Qᵢ. Installation.PeriodicNativeJets.exists_native_field_ceiling allows joint material/angle dependence, but puts its material ceiling R before its final H. It does not provide the displayed pre-Q budget B. NativeCircleJets.previous_width_positiveJets gives precisely the missing small prefactor on positive derivatives of a physical field but does not itself price a terminal Fourier sum. No public existing export with this full order and the same fields was identified in the inspected project source tree.
* Q2/StrongDonorGram and R9/MaskedTerminalQuadratic require budgets for the already chosen scalar field. R11 would supply one from the separated true finite expansion; it would not select a physical expansion or supply the pre-C Vᵢ, the fixed phase family, or uniform Qᵢ across later widths. For an actual sum, exact chart identification is required on O, or in neighborhoods of S together with regularity on O. The full J+1 ordinary regularity of the qᵢ on Ω is explicit even when only derivatives on Φ(S) are quantitatively bounded.
* The one import NativeAccelerationJets already transitively contains NativePhaseJets, NativeCircleJets, and DonorGramJets.nativeScale. Public inputs: Installation/NativePhaseJets.lean:107, Git f9d7c0c2965e8ea583ce806c849d056e0f6725d0; Installation/NativeCircleJets.lean:101, Git a5f6a0d3ab6f72431a6dad76c1d236e79f57a836; Installation/NativeAccelerationJets.lean:27/30/67/73, Git ee71b7160c7c263dea1551c6d3897382b15b3701. Every path starts at CriticalEmbedding. The archived import traversal c07-r11-import-closure.json records 21 project sources and 3371 mathlib modules, no missing project source and zero added modules beyond the R5 transitive imports. Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. Existing Mathlib/kernel build status is distinct from the syntax and proof of the proposed anonymous statement.

## Frozen private proof and independent consumer

The complete anonymous head above, including its final LF, is 1195 UTF-8 bytes, Git `92de1179232c1fb8bec3a8c0e1d2fd8a25c2b469`, SHA256 `d3cac08cdb18de7d59a5a58ddcef71b89ded6f8d7a340e727ce4ee3bc6ede6de`. Without the final LF it is 1194 bytes, Git `202f70aa05bc0435578c73722d54276b5e1ec063`. The canonical private head below replaces only the initial `example` token. It has 1238 bytes, Git `357eeafb599eb47f67e3c19a2bfb2bf87a36a6d8`, SHA256 `fb66c378ba450febcb1e5bcc7757c0eba704f31f6914967aa44bd0d7452168ce`; every parameter, quantifier, domain and conclusion is otherwise identical.

```lean
private theorem strong_coefficient_budget_consumer
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω)
    (V : ι → ℝ) (hV : ∀ i ∈ I, 0 ≤ V i) :
    ∃ B > (0 : ℝ), ∀ (Q : ι → ℝ), (∀ i ∈ I, 0 ≤ Q i) →
      ∃ δ > (0 : ℝ), δ = (1 + ∑ i ∈ I, Q i)⁻¹ ∧ δ ≤ 1 ∧
      ∀ (c : D) (s : {w : ℝ // 0 < w}) (r : ι → {w : ℝ // 0 < w}),
        (s : ℝ) ≤ 1 → (∀ i ∈ I, (s : ℝ) / (r i : ℝ) ≤ δ) →
        ∀ (O S : Set D) (q : ι → D → ℝ) (angle : ι → ℝ),
          let point := fun y : D => c + (s : ℝ) • y
          IsOpen O → S ⊆ O → Set.MapsTo point O Ω → Set.MapsTo point S K →
          (∀ i ∈ I, ContDiffOn ℝ (J+1 : ℕ) (q i) Ω) →
          (∀ i ∈ I, ∀ z ∈ point '' S, |q i z| ≤ V i) →
          (∀ i ∈ I, ∀ k : ℕ, 1 ≤ k → k ≤ J+1 → ∀ z ∈ point '' S,
            (r i : ℝ)^k * ‖iteratedFDeriv ℝ k (q i) z‖ ≤ Q i) →
          JetBudget (J+1) nativeScale O S
            (fun y => ∑ i ∈ I, q i (point y) * Real.cos (angle i + nativePhase (φ i) c s y)) B
```

The existing proof agent will supply this private proof and only necessary private local helpers. The existing audit agent will independently supply a complete anonymous example with the frozen head, using an explicit application of the private theorem. Root alone assembles that example, an unabridged type check and the actual `#print axioms strong_coefficient_budget_consumer` query in this same namespace and source file. The eventual exact private kernel name is to be checked against `_private.CriticalEmbedding.ThirdBatch07.StrongCoefficientBudgetChecks.0.CriticalEmbedding.ThirdBatch07.strong_coefficient_budget_consumer`; no query of an erased anonymous example is credited as its axiom check.

Before either body is authorized, root must publish this complete plan/head on the latest main with expected_sha and force=false, and root and the existing independent auditor must each read every published file back in full at that immutable commit. Canonical compilation, an actual strict independent consumer invocation and exact private-name standard-axiom validation remain later gates. This plan and its import inventory are not evidence of a Lean invocation. No new native queue, team, descendant, timer or automatic wake is created. The four earlier native requests and all their frozen recursive source/config inputs remain untouched. All/Checks and the accepted ten public theorems plus five definitions remain unchanged.

The quantifier order in the head deliberately exposes the formula for δ as an equality in the conclusion. The choice of B is existential; its proof-design expression is not an identity a caller may infer after an arbitrary existential elimination. This leaf supplies an actual finite scalar expression from lower raw hypotheses, not the geometric identity between that expression and an already installed signed donor field. Once the latter identity is given on the required open buffer, its output can supply the full scalar-budget premise of Q2 and R9.
