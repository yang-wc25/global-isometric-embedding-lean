# C07.H7Cross.R10 — complete typed consumption of the masked tangent slow strain

This is an anonymous-consumer refinement of the existing I02c/H7 graph and original ThirdBatch07 ownership. It creates no public API and does not replace the original normal-strain or tangent-lift interfaces. Root, proof, reuse and audit have independently read the complete proposed type and the eight proof blocks. The old full normal tensor exits already exist in NewBatch09; the genuinely separate use here is the signed linear discrepancy with the actual rank-one fast field of a masked finite material packet.

## Exact scope and staging

Reserve only `CriticalEmbedding/ThirdBatch07/MaskedTangentStrainChecks.lean`. It will contain the private proof `CriticalEmbedding.ThirdBatch07.masked_tangent_strain_consumer`, necessary private helpers, and one full anonymous example independently supplied by the original auditor. The original proof role writes the private proof; the original audit role writes the complete anonymous consumption and the actual type/axiom query fragment; root appends that fragment inside the same module before the final namespace end. This keeps the private proof visible to its consumer and avoids pretending that a discarded Lean anonymous example has a later queryable name. Reuse checks the physical old first frame and the actual tangent-lift inputs. Original native diagnostics take priority. No new public name, direct agent, descendant, branch, scheduler or parallel native queue is introduced.

The complete anonymous type including final LF is 2191 UTF-8 bytes, Git d66030ceab9c0aea7c7153973a5052d0761c3f7f. Without final LF it is the originally reviewed 2190 bytes, Git 1ebcd4223b015218cf0aec964094158123905149, SHA-256 2078690e47019eb518dbcdd354e7ed51ccf873b44d2991618135a067e79c567e. The private proof head is exactly the same complete string with its initial `example` token replaced by `private theorem masked_tangent_strain_consumer`; no proposition token, binder order, instance or hypothesis changes. Both heads are byte-checked at assembly. Their complete identities are recorded below.

Before any proof body or anonymous-consumer body, root publishes this complete interface/DAG and the reuse boundaries against latest main using expected_sha and force=false, and root plus the original auditor each fetch and compare every published file in full at the immutable commit. Only after both readbacks may source work begin. The actual R4/R5 dependency gates remain pending. The three imports already lie in the existing lakefile dependency graph; no package pin, lakefile or original source is changed. Two missing local read-only source replicas (NewBatch09.GramOperators and BilinearSeries) will be restored only from a fixed checked commit, without overwriting existing files.

Acceptance requires actual explicit Lake and strict source checks of the assembled module, an independently executed strict full-module replay by the original audit, and actual #print axioms for the exact private kernel constant with only standard Lean axioms. The private name will be resolved and printed by Lean; the evidence parser must match that unique complete name, not a substring or the axioms of its dependencies. The standard public-name runner mode is preserved. Native waiting or static source review never counts as a pass. This adds zero accepted public theorems/definitions even after a successful consumer check; the existing accepted inventory is ten theorems and five definitions, and Theorem 1 remains OPEN.

## Source-level boundaries

The output is for a true μ²-scaled tangent packet. Applying the same result to R9's μ-scaled main position requires an additional μ⁻¹ in the divided strain price. R9's arbitrary tangent size Lt alone does not identify a Fourier tangent packet, its dual lift, or its slow widths. All actual signed phase/covector identities and normal-table errors remain inputs owned by original Installation and the coefficient/incidence teams. The original raw old first frame has to be bought from that same map; it is never an assumed bound on the new linear discrepancy. `OLD_MIXED_REUSE.md` and `TANGENT_STRAIN_REUSE.md` fix these exact reuse boundaries and pinned endpoints.

## Complete head identities

```json
{
  "anonymous_with_final_lf": {
    "bytes": 2191,
    "git": "d66030ceab9c0aea7c7153973a5052d0761c3f7f",
    "sha256": "d5aeec3e56b0bf11af7e462eb3267eed28d2e8399f1528f4395dbc55f4dc9de6"
  },
  "anonymous_without_final_lf": {
    "bytes": 2190,
    "git": "1ebcd4223b015218cf0aec964094158123905149",
    "sha256": "2078690e47019eb518dbcdd354e7ed51ccf873b44d2991618135a067e79c567e"
  },
  "private_with_final_lf": {
    "bytes": 2230,
    "git": "ca790b402cdacbc7cdd5f6f73f103a515ab21856",
    "sha256": "66788ffa5802e6a25640012f9fa8b59c0e72e2528d21459e5f0c9fe4e945340a"
  }
}
```

# Divided linear strain of the actual masked tangent packet

Proposed typed anonymous consumer. The proposed checks source would contain one private proof of the displayed proposition for axiom inspection and one complete anonymous example consuming it. No public declaration is requested. The two ordered maps use the existing bounded bilinear `CriticalEmbedding.NewBatch09.orderedGram`.

## Exact context

```lean
import CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
import CriticalEmbedding.Installation.NativeCircleTensor
import CriticalEmbedding.NewBatch09.GramOperators

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets
namespace CriticalEmbedding.ThirdBatch07
variable {n d N : ℕ} {ι : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
```

## Complete anonymous type

```lean
example
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω) :
    ∃ H > (0 : ℝ), ∀ (A μ : ℝ) (M P R : ι → ℝ) (c : D) (s : {w : ℝ // 0 < w})
      (rm rT ru : ι → {w : ℝ // 0 < w}) (t : ℝ), 0 < μ → (s : ℝ) ≤ 1 →
      0 ≤ t → t ≤ 1 →
      (∀ i ∈ I, (s : ℝ) / (rm i : ℝ) ≤ t ∧
        (s : ℝ) / (rT i : ℝ) ≤ t ∧ (s : ℝ) / (ru i : ℝ) ≤ t) →
      ∀ (O S : Set D) (m : ι → D → ℝ) (T : ι → D → F →L[ℝ] V)
        (u : ι → D → (Fin 2 → F) × (Fin 2 → F)) (angle : ι → ℝ) (old : D → V),
      IsOpen O → S ⊆ O → DifferentiableOn ℝ old O →
      JetBudget J nativeScale O S (fderiv ℝ old) A →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      (∀ i ∈ I, JetBudget (J+1) (rm i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (m i) (M i)) →
      (∀ i ∈ I, JetBudget (J+1) (rT i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (T i) (P i)) →
      (∀ i ∈ I, JetBudget (J+1) (ru i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (u i) (R i)) →
      let k := fun a : Fin 2 => (a.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun (i : ι) (y : D) => angle i + nativePhase (φ i) c s y
      let pos := fun (y : D) => ∑ i ∈ I, m i (point y) • T i (point y)
        (harmonicPrimitive L k (u i (point y)).1 (u i (point y)).2 (θ i y))
      let fast := fun (y : D) => ∑ i ∈ I, (fderiv ℝ (φ i) (point y)).smulRight
        (m i (point y) • T i (point y)
          (harmonicPrimitiveVelocity L k (u i (point y)).1 (u i (point y)).2 (θ i y)))
      let mixed := fun (y : D) (L : D →L[ℝ] V) =>
        NewBatch09.orderedGram (fderiv ℝ old y) L + NewBatch09.orderedGram L (fderiv ℝ old y)
      JetBudget J nativeScale O S
        (fun y => (μ^2)⁻¹ • mixed y (fderiv ℝ ((μ^2) • pos) y) - mixed y (fast y))
        (H * A * t * (∑ i ∈ I, M i * P i * R i))
```

Header fingerprint (UTF-8, excluding fence and newline): 2190 B; Git 1ebcd4223b015218cf0aec964094158123905149; SHA-256 2078690e47019eb518dbcdd354e7ed51ccf873b44d2991618135a067e79c567e.

## Dependency and normalization checks

1. Fix only the grade J, the finite family I of genuine smooth phases, and K compact in the open set Ω. Apply `MaskedFourModeSlowVelocity.exists_masked_fourModePrimitive_slow_velocity_budget` (R5) to each i∈I. Denote the positive constants by hᵢ. The uniform witness is H = 6·2^J·(1+∑ᵢhᵢ). A, μ, every material price, the center, the four kinds of scale, t, the native domains, the masks/transports/material coefficients/phases' offsets, and the old graph come after H. Retained raw JetBudgets give A≥0 and Mᵢ,Pᵢ,Rᵢ≥0 even when the observed set is empty.
2. For each of the three strictly positive physical widths, s/r≤t≤1 implies s≤r. On the same (O,S,Φ), put pᵢ=MᵢPᵢRᵢ and W=∑pᵢ. Each actual rank-one rapid map Gᵢ has value (dφᵢ(Φ)v)·mᵢ(Φ)·Tᵢ(Φ)[Vᵢ(θᵢ)] on v by `ContinuousLinearMap.smulRight_apply`. The position row Yᵢ uses the primitive of those very ordered coefficients. For every fixed ‖v‖≤1, R5 gives the J-jet budget of Eᵢ(v)=DYᵢ(v)−Gᵢ(v) at hᵢpᵢ(s/rmᵢ+s/rTᵢ+s/ruᵢ)≤3hᵢpᵢt. Take the finite sum of the vector errors using the common native jet grade. With h=1+∑hᵢ, ∑Eᵢ(v) costs ≤3htW.
3. On O each native Yᵢ is C^(J+1) by affine pullback of the actual raw fields, smoothness of the finite sine/cosine primitive in its coefficient and angle, and evaluation of Tᵢ. Each Gᵢ is C^J as an operator by `ContDiffOn.fderiv_of_isOpen` for φᵢ, the affine pullback, and `ContDiffOn.smulRight`. Hence Dpos and fast are C^J, and `fderiv_fun_sum` identifies the native (Dpos−fast)v with ∑Eᵢ(v) on O. Equality on this open set transfers iterated derivatives at every observation in S, including boundary points of S. This argument uses R5 directional estimates and finite trigonometric regularity, with no R6 cost.
4. Let L(y)=Dold(y). The supplied grade-J JetBudget already gives its full operator-valued C^J on O. To price the fixed test (L v) at A, compose with the evaluation CLM at v, of norm ≤‖v‖≤1. Use `ContinuousLinearMap.iteratedFDeriv_comp_left` on the C^j germ of L at each observation and the multilinear composition norm bound. This uses only local regularity on O. `DifferentiableOn ℝ old O` ensures that the displayed L actually is the derivative of the specified old map throughout the native open set.
5. For x∈O, `fderiv_const_smul` (or the local differentiable derivative rule) gives D(μ²·pos)(x)=μ²·Dpos(x). Linearity of both slots of the existing orderedGram and μ>0 give (μ²)⁻¹·mixed(x,D(μ²·pos)(x))=mixed(x,Dpos(x)). The identity on O, and its resulting equality of germs at S, justify division *before* the jet estimate without losing μ-dependence. For normalized R9 main = μ·pos the algebra instead gives μ⁻¹·mixed(x,Dpos(x)), hence μ⁻¹ in the price.
6. The output evaluated at independent unit-ball directions v,w is exactly ⟨L v,E(w)⟩ + ⟨E(v),L w⟩. This follows from `NewBatch09.orderedGram_apply` and the equalities on O above. `JetBudget.bilinear` with `innerSL ℝ`, its norm ≤1, and `JetBudget.add` gives 2^J·A·3htW+2^J·3htW·A=HAtW. No bound on the size of the rapid field enters this linear estimate. The sign and the slot order are both retained.
7. `NewBatch09.orderedGram` is itself a continuous bilinear map. Composing its outer CLM and evaluating the inner CLM on the two actual C^J fields, then adding, subtracting, and multiplying by the constant scalar, proves operator-norm C^J for this exact discrepancy. Apply `NativeCircleTensor.norm_jet_of_unit_slots` to that field and the preceding independent unit-ball estimates. This admits J=0, zero source or target dimension, the empty family and the empty observation set. No basis or polarization factor is charged.
8. The μ² normalization is the tangential one. To use the estimate at a terminal installation, its owner must identify the actual tangent position with this finite native family (or the same germs up to a position-independent vector), on the same old chart, with the three physical price/width inputs. In particular, the dual tangent lift and its width bounds must realize the signed Fourier coefficient vectors. `TangentPrimitive.coefficient_pair` and `ParameterizedTangent.position_mixed_strain` relate true lifts to old covectors under their geometric hypotheses; applying them to the elected table and old chart is a separate input to the overall installation. The remaining fast pairings are explicitly present.

## Local overlap audit

`NewBatch09.orderedGram_apply` is the original ⟨Av,Dw⟩ pairing. Its finite expansion and `NewBatch09.chartGramTensor_jet_le` provide existing algebra/jet bounds for genuine derivative arguments. `NativeTangentConnection.slowStrain_of_divided_position` prices the sine covariant slow term pointwise. `TangentGramJets.orderedGram_native_jets` prices a pair of positions. The finite sum of rapid operators here is only specified as a rank-one sum and need not integrate to a position. The public quadratic R7 Gram discards the sign of an entire velocity and cannot give its linear pairing with the arbitrary old frame. R5 already provides the signed same-row input needed for this short anonymous consumer. The original NewBatch09 and Installation owner APIs remain canonical; the proposed checks module adds no public theorem.
