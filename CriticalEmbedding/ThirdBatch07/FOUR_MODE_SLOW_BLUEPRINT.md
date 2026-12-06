# C07.H7Cross.R4: the true four-mode velocity and its material excess

TeX 1968–1990, 2067–2069, 2087–2098, 2187–2195. This is an interface candidate for the unmasked four-mode residual position on a single native chart. The datum `φ` is the fixed real lift of the elected material character; the named `angle` is a constant offset. No restriction on the value or nonvanishing of its differential is needed. This complete interface has been independently reviewed by the existing reuse, proof and audit agents. At this freeze it has no Lean proof body or native result; implementation starts only after publication and complete readback.

```lean
theorem exists_fourModePrimitive_slow_velocity_budget
    (J : ℕ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (R : ℝ) (c : D) (s r : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (r : ℝ) →
      ∀ (O S : Set D) (u : D → (Fin 2 → F) × (Fin 2 → F)),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      ContDiffOn ℝ (J + 1 : ℕ) u Ω →
      WeightedJetBound (J + 1) r ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ (angle : ℝ) (v : D), ‖v‖ ≤ 1 →
      let k := fun i : Fin 2 => (i.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun y : D => angle + nativePhase φ c s y
      let pos := fun y : D => harmonicPrimitive L k (u (point y)).1 (u (point y)).2 (θ y)
      let fast := fun y : D => (fderiv ℝ φ (point y) v) •
        harmonicPrimitiveVelocity L k (u (point y)).1 (u (point y)).2 (θ y)
      let excess := fun y : D => fderiv ℝ pos y v - fast y
      (∀ y ∈ O, excess y = (s : ℝ) • harmonicPrimitive L k
        (fderiv ℝ u (point y) v).1 (fderiv ℝ u (point y) v).2 (θ y)) ∧
        JetBudget J nativeScale O S excess (H * ((s : ℝ) / (r : ℝ)) * R)
```

**Identity and rate.** The order-k coefficient in the original twice primitive is multiplied by `−k⁻²`, for k equal to 1 or 2. Differentiating the angle gives precisely `harmonicPrimitiveVelocity`; the coefficient derivative yields the same twice primitive applied to `D u`. The native derivative of `φ(c+sy)/s` is the physical derivative at `c+sy`. Differentiating the varying material tuple contributes exactly one `s`. The resulting equality on the open buffer identifies the derivatives of the observed excess at every point of S.

For an estimate linear in the raw input price, use `previous_width_positiveJets` and `first_slot_jets` on the pullback of the entire coefficient tuple. They give the complete native J-jet of its fixed directional derivative at cost `(s/r)R`. Each of the four coefficient projections has operator norm at most one. The four scalar factors are cos or sin of the first or second harmonic of the same offset and native angle. Apply `exists_native_periodic_profile_jet_bound` at grade J to these four fixed smooth periodic factors. `JetBudget.smul`, constant scaling by the primitive factors of absolute value at most one, and finite addition give the stated cost, with H depending only on J and the original compact phase data. In particular H can precede R as well as all stage scales, charts and offsets. This argument covers J=0 at input grade 1.

**Reuse and limits.**

* `Installation.FourierMeanDebit` (`9fd1edcd504823fe47f61255fdf2e71530e31ff2`) already supplies `harmonicPrimitive_hasDerivAt`, `harmonicPrimitiveVelocity`, period, and same-coefficient signs. `Installation.FourPartMean` (`14b4fc735c03d6ac3cafd7620d9a7babedc42eea`) already supplies `TerminalFourierData.residualVelocity_eq_primitive_sum`; that identity reads the angular profile derivative at the material point with its covector and masks frozen. It does not differentiate the map with spatially variable coefficients.
* `NativePhaseJets` (`f9d7c0c2965e8ea583ce806c849d056e0f6725d0`) already supplies `fderiv_nativePhase` and `exists_native_periodic_profile_jet_bound`. `NativeCircleJets` (`a5f6a0d3ab6f72431a6dad76c1d236e79f57a836`) and `NativeAccelerationJets` (`ee71b7160c7c263dea1551c6d3897382b15b3701`) supply the width gain and the directional derivative budget. No new general periodic, affine pullback, or first-slot lemma is called for.
* There is a second exact route at the single-frequency level: `NativeCircleStage.circle_velocity` (`b0ef5197cb7910858e6496ec9b3528f13ef20ed7`) with scalar amplitude 1, frame columns `k⁻² A_k, k⁻² B_k`, angle `kθ`, and circle scale 1 already splits the true velocity into its rapid and slow terms, including the native sign. `NativeCircleJets.velocity_jet_bounds` already estimates that slow term at cost t times a polynomial in a common input price. Applied twice, these also give a bound with a constant depending on the raw price. The proposed extra interface identifies both frequencies of the actual vector primitive in one equality and exposes linear dependence on the raw varying tuple. It does not replace either of those one-circle declarations.
* `R3` prices the position itself at grade `J+1`. Its arbitrary-price constant does not by itself show that the difference of two O(1) velocities gains `s/r`. Nor does one need to assume bounded angular values, an estimate for `excess`, a second spare material derivative when J=0, old global frames, or a target metric.

**Mask and transport.** For the actual map `m(x) T(x) R(x)`, the material product rule leaves three terms after removal of the rapid part. They are `D m(v) • T R`, `m • (D T(v)) R`, and `m • T (D R(v) − fast)`. A single old width for the residual coefficient tuple is sufficient for the present candidate. To price the two additional terms one must have the actual native pullbacks of the physical mask and the physical linear transport and their separate physical weighted bounds through J+1 at widths `r_m` and `r_T`. A common native factor may majorize `s/r`, `s/r_m`, and `s/r_T`; keeping the three individual prices is also valid. A mere unrestricted J+1 bound on a native mask or transport supplies no width gain. For example, a constant profile at a fixed nonzero vector and a truly fast scalar mask with derivative of order one gives a slow term of order one even if a separately chosen s/r tends to zero. The actual phase lift and its smooth chart information stay with the character owner, and construction of the true transported normal inclusion and its width price stays with the original geometric owners. The full masked/transported statement is outside this prospective single-profile leaf.

**Claim boundary.** The prior installation circle velocity, pulse velocity, and Fourier angular identities retain their existing owners. Root has read the initial 601 Issue comments and all continuous boundary-overlapping increments, now 681 comments through 7461620161. The genuine variable four-vector total derivative minus this same angular reading has no duplicate registered public endpoint. The last checked main is a01a62f60a43ed02e7ffd19735c09ee1aa4693da; after the Q1 plan commit 9d5a55c5, the two commits and 107 changed paths belong only to ThirdBatch05 and ThirdBatch08. The existing root coordination files, DAG and input pins are unchanged. Actual publication will again use the latest main and a non-forced expected-SHA update. This is a refinement of I02c/H7 and the existing C07 claim, not a separate project ledger.

## Module context

```lean
import CriticalEmbedding.Installation.FourierMeanDebit
import CriticalEmbedding.Installation.NativeAccelerationJets

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.NativeAccelerationJets

namespace CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity

variable {n d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "Coeff" => (Fin 2 → F) × (Fin 2 → F)
```

The file is `CriticalEmbedding/ThirdBatch07/FourModeSlowVelocity.lean`. Its sole public declaration is `exists_fourModePrimitive_slow_velocity_budget` under this namespace. The original phase and first-slot modules are already in these imports' transitive closure.

## Eight proof steps and dependencies

1. Fix the grade, the physical compact block and the real phase. Fix both integer frequencies 1 and 2, their four coefficient projections and their scalar trigonometric profiles. The two signed primitive multipliers are −1 and −1/4. Each coordinate projection from the normed product and finite function space is linear of norm at most one.
2. For each of the four fixed profiles use `exists_native_periodic_profile_jet_bound` at grade J, with period 2π and the same original phase and physical compact block. The four positive ceilings are selected before R, the coefficient tuple, the native chart, the widths, the phase offset and the direction. A valid common H is 2^J times the sum of the four ceilings. Each fixed profile is smooth on the entire real line.
3. Introduce the stage data. The physical affine map maps O into Ω, so the pulled-back coefficient tuple is C^(J+1) on O and the lifted angle is smooth there. The affine derivative in direction v is s·v, and `fderiv_nativePhase` identifies the derivative of the offset angle with Dφ(c+s·y)v. This derivative identity holds throughout O.
4. Freeze the coefficient tuple at the point. The two nonzero integer frequencies discharge the premise of `harmonicPrimitive_hasDerivAt`; after composing with the lifted angle its contribution is exactly the public fast term. With the angle frozen, the primitive is linear in the four coefficients. Applying the product rule to the genuinely varying position and subtracting the fast term gives the displayed excess identity on O, including the single factor s on the physical coefficient derivative.
5. Use the J+1 physical weighted bounds at the image of S (and their explicit nonnegative price). For each order j+1 ≤ J+1, `previous_width_positiveJets` gives the positive jets of the full native coefficient tuple with common price (s/r)R. This consumes s≤r and the raw budget, independently of the trigonometric ceilings.
6. Use `first_slot_jets` on the actual pulled-back tuple with fixed v and ‖v‖≤1. This supplies every grade-j jet of the tuple’s directional derivative for 0≤j≤J on S at cost (s/r)R and its smoothness on O. Each of its four coordinate projections retains that bound by the continuous-linear postcomposition bound. At each point of O these projected fields equal the corresponding components of s·Du(c+s·y)v from step 4.
7. Each of the four native scalar profiles is smooth on O, and the estimates from step 2 apply at S because its image lies in K and s≤1. Multiply each scalar jet by its matching projected derivative jet from step 6 using `JetBudget.smul`. Multiply by its signed primitive factor using `JetBudget.const_smul` and its absolute value bound 1. Adding the four genuine terms using `JetBudget.add` costs at most H(s/r)R.
8. The finite sum from step 7 agrees with the public excess on the open O by step 4, so its smoothness transfers on O and its iterated derivatives agree on S⊆O. Return the equality and the JetBudget for the defined excess together. Grade zero uses only the first physical coefficient derivative. An empty observation set and a zero raw price require no extra assumptions.

Steps 1–2 feed 7; 3 feeds 4 and 6; 5 feeds 6; 4 and 7 feed 8.

## Reproducible source identities

| Declaration or source | Original Git blob |
| --- | --- |
| `Installation.FourierMeanDebit`, angular derivative and the signed primitive | `9fd1edcd504823fe47f61255fdf2e71530e31ff2` |
| `Installation.NativePhaseJets`, offset-native-angle derivative and periodic ceilings | `f9d7c0c2965e8ea583ce806c849d056e0f6725d0` |
| `Installation.NativeCircleJets`, previous-width positive-jet estimate | `a5f6a0d3ab6f72431a6dad76c1d236e79f57a836` |
| `Installation.NativeAccelerationJets`, first slot and jet arithmetic | `ee71b7160c7c263dea1551c6d3897382b15b3701` |
| `Installation.DonorGramJets`, nativeScale | `97dee1bec7480f333c73b917f69c924e166e820c` |
| `Installation.Bridges`, weighted physical jet contract | `b167aff72aa62aafe6e96b0430229a7e6eaa5da5` |
| mathlib `Analysis/Calculus/ContDiff/Bounds.lean`, linear postcomposition norm | `adac59ccb38760300d506eba9cd68b9e6b9ee483` at mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Existing `ThirdBatch07.FourModeResidualJets`, position-only consumer | `1f52e3685375bfbcdce1cddf498dbeed95188546` |

The namespace of `fderiv_nativePhase` and `exists_native_periodic_profile_jet_bound` is `CriticalEmbedding.Installation`. The first-slot theorem and weighted jet arithmetic are in `CriticalEmbedding.Installation.NativeAccelerationJets`. The original circle split, `NativeCircleStage` at `b0ef5197cb7910858e6496ec9b3528f13ef20ed7`, and frozen angular synthesis, `FourPartMean` at `14b4fc735c03d6ac3cafd7620d9a7babedc42eea`, delimit this leaf. Root checked the full claim stream through 7461620161 and the tree at `a01a62f60a43ed02e7ffd19735c09ee1aa4693da`. No matching two-frequency variable material excess at this quantifier order was recorded.


## Frozen declaration and roles

The theorem header above is exactly 1437 UTF-8 bytes including its final LF, Git blob `842b6266055141b4efdc6a7577037779d70abf4c`, SHA256 `aafce9d1aefad5a0f659196eb812be9d345162e25c0cd6740fe44b4ac38cfd99`. It has one public declaration. The producer is `CriticalEmbedding/ThirdBatch07/FourModeSlowVelocity.lean`; the full-signature independent consumer is `CriticalEmbedding/ThirdBatch07/FourModeSlowIndependentChecks.lean`. The existing reuse agent implements this source, the existing proof agent checks the mathematical decomposition while continuing Q1, and the existing audit agent supplies the independent consumer. Root alone executes and publishes the accepted packet under the existing shared build lock and `expected_sha`, `force=false`. There are no new agents, descendants, branches, scheduled tasks or automatic wake-ups.

The compared R3 source was locally accepted by its actual producer and independent full-signature tests at this freeze; its source publication is separate. R4 imports only already-published original modules and does not depend on an unpublished R3 theorem or an interface axiom. The R3 comparison explains the precise additional width gain required for H7.

The fixed paper is `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The actual mask and normal transport, their separate old widths, elected coefficient fields and same-chart character identity remain the original geometric owner's inputs. This leaf does not assert the full transported velocity, full main Gram, old-background Fourier cancellation, second array, global installation/correction/convergence or Theorem 1.

Acceptance requires the unchanged complete head, actual strict producer and anonymous full-signature consumer, explicit Lake compilation, `#print axioms` containing only standard Lean axioms, and full source/hash readback after the main CAS. Failed attempts and their exact source identities must be retained. These are future verification obligations at this freeze, not reported successes.
