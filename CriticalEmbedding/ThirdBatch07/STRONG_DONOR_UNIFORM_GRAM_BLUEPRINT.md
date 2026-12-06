# R12: uniform full strong Gram as an anonymous Q2 consumer

This is a refinement of the existing ThirdBatch07 I02c/H7 subgraph, immediately downstream of Q2. The master `DEPENDENCY_GRAPH.md`, original Installation owner and all previous node registrations remain authoritative. The only proposed Lean path is `CriticalEmbedding/ThirdBatch07/StrongDonorUniformGramChecks.lean`; no public name is introduced. Q2 remains pending native acceptance. This phase-one document contains complete declarations and the micro-DAG, with no Lean proof bodies.

## Exact source context

```lean
import CriticalEmbedding.ThirdBatch07.StrongDonorGram

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.ThirdBatch07.TerminalMixedGram
namespace CriticalEmbedding.ThirdBatch07
variable {n N : ℕ} {κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
```

## Frozen private proof declaration

```lean
private theorem strong_donor_uniform_gram_consumer
    (J : ℕ) (L : Finset κ) (B : κ → ℝ) (hB : ∀ j ∈ L, 0 ≤ B j) :
    ∃ K > (0 : ℝ), ∀ (Q : κ → ℝ), (∀ j ∈ L, 0 ≤ Q j) →
      ∃ δ > (0 : ℝ), δ = (1 + ∑ j ∈ L, Q j)⁻¹ ∧ δ ≤ 1 ∧
      ∀ (μ C t : ℝ), 0 < μ → 1 ≤ C → 0 ≤ t → t ≤ δ →
        ∀ (O S : Set D) (b : κ → D → ℝ) (Vd : κ → D → V),
          IsOpen O → S ⊆ O →
          (∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j)) →
          (∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O) →
          (∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1) →
          (∀ j ∈ L, positiveJets J S (Vd j) (t * Q j)) →
          let strong := (μ/(2*C)) • packetPosition L b Vd
          JetBudget J nativeScale O S
            (fun x => (μ^2)⁻¹ • gramOperator strong x) (K / C^2)
```

## Frozen independent anonymous declaration

```lean
example
    (J : ℕ) (L : Finset κ) (B : κ → ℝ) (hB : ∀ j ∈ L, 0 ≤ B j) :
    ∃ K > (0 : ℝ), ∀ (Q : κ → ℝ), (∀ j ∈ L, 0 ≤ Q j) →
      ∃ δ > (0 : ℝ), δ = (1 + ∑ j ∈ L, Q j)⁻¹ ∧ δ ≤ 1 ∧
      ∀ (μ C t : ℝ), 0 < μ → 1 ≤ C → 0 ≤ t → t ≤ δ →
        ∀ (O S : Set D) (b : κ → D → ℝ) (Vd : κ → D → V),
          IsOpen O → S ⊆ O →
          (∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j)) →
          (∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O) →
          (∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1) →
          (∀ j ∈ L, positiveJets J S (Vd j) (t * Q j)) →
          let strong := (μ/(2*C)) • packetPosition L b Vd
          JetBudget J nativeScale O S
            (fun x => (μ^2)⁻¹ • gramOperator strong x) (K / C^2)
```

The private theorem and the independent example must have identical binders and conclusions after removing their declaration labels. The independent example will invoke the private theorem on these complete inputs. The final checks source will also contain an actual complete type query and `#print axioms strong_donor_uniform_gram_consumer`; only the executed output can satisfy the axiom gate. Its private kernel name is expected to be `_private.CriticalEmbedding.ThirdBatch07.StrongDonorUniformGramChecks.0.CriticalEmbedding.ThirdBatch07.strong_donor_uniform_gram_consumer` and must be matched exactly.

## Micro-DAG and mathematical boundary


1. Put h=2^J, B₀=∑ⱼBⱼ. Choose K=1+4h³B₀² before Q, δ, μ, C, t, the parameterized fields and their domains. This strictly positive choice permits an empty donor family. The displayed proposition requires only existence of this K.
2. For the subsequently chosen nonnegative Q set d=1+∑ⱼQⱼ and δ=d⁻¹. Then d≥1, 0<δ≤1 and δQⱼ≤1 for every j∈L. On every admitted 0≤t≤δ, tQⱼ≤1. The native grade-J positiveJets hypothesis prices the actual derivatives of orders 1 through J+1, including order one when J=0. Monotonicity in the explicitly stated price gives positiveJets at 1=1·1. No division by an individual Qⱼ is needed when Qⱼ=0.
3. Apply `StrongDonorGram.strong_gramOperator_divided_slow_column_jets` with its **same** family L,b,Vd, true scalar prices B, same J,O,S, and parameters μ′=μ/C, C′=1, t′=1, Q′ⱼ=1. Its raw premises follow from the preceding step, the original full scalar budgets, the genuine column regularity and ∥Vdⱼ∥≤1 on S. C≥1 gives μ′>0. These are parameters of a specialization of the existing mathematical statement. The actual physical map stays fixed.
4. The position inside this Q2 instance is exactly the position in the displayed head: (μ/C)/(2·1)=μ/(2C). Its two donor price sums are both B₀, so h³B₀²/1²+1·h³(2B₀B₀+B₀²)=4h³B₀². Q2 includes all ordered mutual donor pairs in one full Riesz operator even when their supports and axes overlap.
5. Q2 returned the divisor (μ/C)², while the desired divisor is μ². Apply `NativeAccelerationJets.JetBudget.const_smul` to the complete operator field with the constant (C²)⁻¹. For C≥1 this constant has absolute value (C²)⁻¹. On simplifying the actual field, (C²)⁻¹·((μ/C)²)⁻¹=(μ²)⁻¹. The resulting cost 4h³B₀²/C² is at most K/C². Only numerical identities, constant linear scaling, and `JetBudget.le` remain in this step.
6. The finite coefficient mode lists for R11 and the donor columns in the present statement are different index families. When using both estimates, R11 places Bⱼ before the physical amplitude positive prices; the present δ operates on the bare-column prices Qⱼ. One may impose both exact families of ratio restrictions at their common terminal s after proving uniform post-C raw bounds, as in the R11–Q2 wiring note. Physical realization and common-width comparisons stay with the geometric owners. R11 is private to its own file; the proposed check needs only Q2 as its single import.
7. Empty L, S or O require no additional witnesses for strict positivity of K and δ. Zero-dimensional D or V and equal fields attached to distinct labels do not change the algebra. For fixed C the conclusion makes no claim on the physical t choices until the actual raw column jets and the ratio inequality have been supplied. The norm is the full operator norm; no test slot or dimension factor is inserted.

The candidate has no Lean body, source or claim. The Q2 specialization is the direct nontrivial input; an attempted deduction by dropping the nonnegative t term of Q2 at its original C would have the wrong inequality direction. The zero-public checks design preserves its private verification role.

## Two-phase implementation and verification

1. Review the latest main, the unchanged root controls/pins and the existing claims. Publish this complete context, both headers, this dependency graph and the Q2/R11 reuse handoff under the existing own scope with latest `expected_sha` and `force=false`. The root and the original independent reviewer each fetch the full fixed-commit files before any proof body is written.
2. Only after that double readback, the original proof agent writes the private proof. The original independent reviewer supplies the complete example and checks actual equality with the frozen header. No new agent, branch, lock or concurrent native queue is created. The source imports only Q2 and does not access a generated R11 private name or duplicate its proof.
3. After its dependencies and the original four queued requests finish their actual gates, perform the real producer Lake build and strict Lean invocation, followed by the independent complete-type/axiom consumer gate under the existing shared lock. Preserve the full command, source/config identities, timestamps, raw logs and actual exit codes. A static script or reviewed candidate is not a successful native run.
4. The public `All.lean` and accepted `Checks.lean` entry points remain unchanged until the required native, independent and package integration gates are observed. Acceptance remains ten theorems and five definitions at phase one. The actual scalar amplitude budgets, common physical width comparisons and elected normal-column data remain original owner obligations; the exact paper Theorem 1 is still open.

## Sources

The statement consumes `StrongDonorGram.strong_gramOperator_divided_slow_column_jets`, current frozen Q2 source Git `284c2afdef30604e1b60a8dde0d9fda19c5e5bd5`, archived at commit `5dbe31fd39682adbf37ac63462b4b302421a42c8`. It reuses `NativeAccelerationJets.JetBudget.const_smul` and `JetBudget.le`; it constructs no new Gram operator or scalar-profile library. The original raw `DonorGramJets.total_gram_jets` remains unchanged. See [H7_STRONG_GRAM_WIRING.md](H7_STRONG_GRAM_WIRING.md) for both direct and explicit-price uses and the separate R9 tangent boundary. The paper is the fixed `60a95780c6dbbfca98a43b67b6837965cf17ff1d` TeX, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
