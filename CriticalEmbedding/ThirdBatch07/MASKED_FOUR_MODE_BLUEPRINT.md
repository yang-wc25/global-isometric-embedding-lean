# C07.H7Cross.R5: three physical widths in the actual masked transported velocity

The complete interface below was frozen after a read-only reuse comparison. Existing arbitrary-width product budgets permit acting on the actual four coefficient vectors before using the R4 velocity result. This endpoint fixes the scalar H before all three raw input budgets and requires only physical C^(J+1) regularity of each material field. The mathematical data are the unscaled terminal row in TeX 2067–2069 and 2187–2195 of the paper at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, source blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The existing root, reuse, proof and independent-audit roles have reviewed the unchanged full head and eight-step argument. There is no Lean proof body or native result for R5 at this freeze; those follow publication and full readback.

## Module and public interface

The sole producer file is `CriticalEmbedding/ThirdBatch07/MaskedFourModeSlowVelocity.lean`. It imports one project module.

```lean
import CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity

namespace CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity

variable {n d N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
```

```lean
theorem exists_masked_fourModePrimitive_slow_velocity_budget
    (J : ℕ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (M P R : ℝ) (c : D) (s rm rT ru : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (rm : ℝ) → (s : ℝ) ≤ (rT : ℝ) → (s : ℝ) ≤ (ru : ℝ) →
      ∀ (O S : Set D) (m : D → ℝ) (T : D → F →L[ℝ] V)
        (u : D → (Fin 2 → F) × (Fin 2 → F)),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      JetBudget (J + 1) rm Ω ((fun y : D => c + (s : ℝ) • y) '' S) m M →
      JetBudget (J + 1) rT Ω ((fun y : D => c + (s : ℝ) • y) '' S) T P →
      JetBudget (J + 1) ru Ω ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ (angle : ℝ) (v : D), ‖v‖ ≤ 1 →
      let k := fun i : Fin 2 => (i.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun y : D => angle + nativePhase φ c s y
      let row := fun y : D => harmonicPrimitive L k (u (point y)).1 (u (point y)).2 (θ y)
      let fast := fun y : D => (fderiv ℝ φ (point y) v) •
        harmonicPrimitiveVelocity L k (u (point y)).1 (u (point y)).2 (θ y)
      let pos := fun y : D => m (point y) • T (point y) (row y)
      let excess := fun y : D => fderiv ℝ pos y v - m (point y) • T (point y) (fast y)
      (∀ y ∈ O, excess y =
        ((s : ℝ) * fderiv ℝ m (point y) v) • T (point y) (row y) +
        m (point y) • (((s : ℝ) • fderiv ℝ T (point y) v) (row y)) +
        m (point y) • T (point y) ((s : ℝ) • harmonicPrimitive L k
          (fderiv ℝ u (point y) v).1 (fderiv ℝ u (point y) v).2 (θ y))) ∧
        JetBudget J nativeScale O S excess
          (H * M * P * R * ((s : ℝ) / (rm : ℝ) + (s : ℝ) / (rT : ℝ) + (s : ℝ) / (ru : ℝ)))
```

## Eight proof steps

1. Write Q(F)=(Fin 2→F)×(Fin 2→F). Fix the single continuous bilinear map of norm at most one from (F→L V)×Q(F) to Q(V), `mapCoeff(T,u)=((fun i => T(u.1 i)),(fun i => T(u.2 i)))`. Its two linearity assertions follow by evaluating finite coordinates. For each coordinate, `T.le_opNorm` and `norm_le_pi_norm` followed by `norm_fst_le` or `norm_snd_le` give ‖T(u_ki)‖≤‖T‖‖u‖. Reassemble with `pi_norm_le_iff_of_nonneg` and `norm_prod_le_iff`. Mathlib packages the fixed map using `LinearMap.mk₂`, `LinearMap.mkContinuous₂` and `LinearMap.mkContinuous₂_norm_le` at constant one. No public wrapper or dimension factor is needed.
2. Apply `exists_fourModePrimitive_slow_velocity_budget` with output fibre V, fixed φ, physical compact K and open Ω at the requested native grade J. It gives a positive B before its coefficient budget and before all stage data. Put E=2^(J+1). Choose H=B·E², before M,P,R and before all centers, widths, fields, observations, offsets and unit directions.
3. Introduce actual data. Let r=min(rm,min(rT,ru)), with positive value, s≤r and r≤each old width. Let W=Φ''S where Φ(y)=c+s·y. Then W⊆Ω by either original image hypothesis. Reuse each physical JetBudget at width r: for every j≤J+1, r^j≤rᵢ^j since both widths are nonnegative; multiplying by the nonnegative actual derivative norm preserves the inequality. The price and smoothness on Ω stay the same for each field. This is a one-line order comparison on the original physical weights. It introduces no inverse affine map, geometry, or higher derivatives.
4. On the physical domain Ω and W apply `JetBudget.bilinear hΩ hWΩ mapCoeff norm_mapCoeff_le_one` to T and u at their new common width r. This produces price E·P·R for x↦mapCoeff(T x,u x). Apply `JetBudget.smul hΩ hWΩ` to m and this mapped tuple, paying another E. Thus the actual effective four-vector coefficient tuple `uEff x = m x • mapCoeff(T x,u x)` has `JetBudget (J+1) r Ω W uEff (E²*M*P*R)`. The two original APIs quantify an arbitrary strictly positive width; the proof does not specialize them to nativeScale.
5. For every physical x and real t the primitive at coefficients uEff x equals `m x • T x (harmonicPrimitive L k (u x).1 (u x).2 t)`. The same identity holds for harmonicPrimitiveVelocity with those same coefficients. Both identities follow by applying `map_sum`, `map_smul`, `Finset.smul_sum` and commuting real scalars in the two signed harmonic sums of FourierMeanDebit. As functions of y the effective R4 position is thus exactly pos, so the fderivs also agree; the effective R4 angular reading equals `m(Φ y) • T(Φ y)(fast y)` by linearity at that very y. No estimate or differentiation of a different angular table occurs.
6. Feed only the actual uEff, r and physical price from step 4 to R4. For all y∈O its true derivative minus its fast angular derivative equals s times the same primitive evaluated on `D uEff(Φ(y)) v`. Its JetBudget is bounded by B·(s/r)·(E²MPR). This uses the same offset, native center, direction and physical phase as in the public statement. Only the fixed grade J+1 and physical raw inputs are required.
7. Compute `D uEff(x)v` at x=Φ(y), using the scalar product rule and continuous bilinear differentiation of the fixed mapCoeff. It is `Dm(x)v • mapCoeff(T x,u x) + m x • mapCoeff(DT(x)v,u x) + m x • mapCoeff(T x,Du(x)v)`. This is an equality of four actual coefficients. The primitive is linear in the tuple at fixed angle. Apply it to the three summands and place s on Dm, DT and Du, respectively. Along with step 5 this gives exactly the three physical terms in the public equality. No residual error, separately chosen column derivative, isometry or vanishing assumption enters this differentiation.
8. All three original physical prices are nonnegative by their own JetBudget records, even when S is empty. Since s>0 and r is the pointwise minimum of three positive numbers, s/r is their largest reciprocal ratio; in particular `s/r ≤ s/rm+s/rT+s/ru`. Multiply by the nonnegative H M P R and apply `JetBudget.le` to step 6, transferring the budget along the exact function identity of step 5. This proves the stated uniform bound, including grade zero and zero prices.

Steps 1 and 3 feed 4, steps 2 and 4 feed 6, steps 5 and 7 identify the literal physical excess, and steps 6 and 8 close its JetBudget.

## Direct reuse and source identities

| Existing source | Role in v2 |
| --- | --- |
| R4 `ThirdBatch07.FourModeSlowVelocity`, frozen blueprint commit `f14d0776b310e34f9efbed1e3a87f78ceb7eaecb`, initial code snapshot `c43c0a19b84f377ea1fb3210f544eb2b3e8769f4` | The only direct import and the sole native velocity producer. Use its full strong quantifier order and equality/jet conjunction for the effective physical tuple with target V. Its first native build is still queued during this candidate review. |
| `Installation.NativeAccelerationJets`, `ee71b7160c7c263dea1551c6d3897382b15b3701` | Theorems `JetBudget.bilinear` (line 36) and `JetBudget.smul` (line 67) both take arbitrary positive physical width r and use the grade J+1 Leibniz factor E. `JetBudget.le` (line 30) enlarges the final price. |
| `Installation.Bridges`, `b167aff72aa62aafe6e96b0430229a7e6eaa5da5` | WeightedJetBound (line 24) actually asserts r^j times the ordinary physical derivative norm is ≤ its nonnegative price at each observation. This directly supports reducing radii before multiplying fields. |
| `Installation.FourierMeanDebit`, `9fd1edcd504823fe47f61255fdf2e71530e31ff2` | The definitions of both primitives are finite sums of real scalar multiples of the very same four vectors. Both commute with x-dependent m(x)T(x) at the displayed fixed point; their frequencies/signs stay the original ones. |
| Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` | `LinearMap.mk₂` and `LinearMap.mkContinuous₂` bundle the fixed coordinatewise application. `ContinuousLinearMap.le_opNorm`, `pi_norm_le_iff_of_nonneg` and the max product norm give the unit continuity constant. The Fréchet derivative product and affine chain rules evaluate actual physical fields. |
| R3 `ThirdBatch07.FourModeResidualJets`, `1f52e3685375bfbcdce1cddf498dbeed95188546` | The earlier position producer remains useful to the wider packet. This proof no longer needs the position-only result or the smoothness-to-infinite-order hypothesis it asks of u. |

The neighboring C07 mixed-Gram and circle/pulse/polar endpoints were also checked by their complete statements, as detailed below. Existing pointwise isometric-polar preservation and formal four-mode Gram results freeze the marked material point. The present identity differentiates all three independently priced physical factors at that same point. R5 would consume their physical bounds, while their actual geometric construction remains with the current owners. No R5 source or proof result is claimed by this freeze.

## Neighboring interfaces and unchanged ownership

| Source and exact Git blob | Boundary retained by R5 |
| --- | --- |
| `PulseStage`, `cf5d9df20458050e54e838e26a7b0901210b55d3` | Its normalPosition_fderiv splits a scalar amplitude and one joint pulse profile, without three separately paid physical widths and a differentiated independent transport. |
| `PulseNativeTransport`, `9b3ce8636e5d39c419ffa0c76bf3b528ed17b12c`; `PulseLinearTransport`, `5ea3a5c801bf7e675d03307e8bb457615d2b4b01`; `FourPartMean`, `14b4fc735c03d6ac3cafd7620d9a7babedc42eea` | Fixed-material-point transport and true angular Gram identities commute with an already evaluated map; they do not account for the new DT term. |
| `PulseJointMaterialJets`, `3e862337f230b1e7ecc896de26469d9c89d0ad57`; `PulseWidthChain`, `b9316da6cfd4e43b89ecb42b58b3df7849ceb56f` | These are pulse-specific joint estimates; R5 concerns the same elected four-vector primitive and its mask/transport. |
| `NativeCircleStage`, `b0ef5197cb7910858e6496ec9b3528f13ef20ed7`; `NativeCircleJets`, `a5f6a0d3ab6f72431a6dad76c1d236e79f57a836` | Circle derivative and generic previous-width tools are reused upstream. R5 imports their actual R4 consumer and the existing arbitrary-width product tools. |
| `ThirdBatch07.TransportedResidualGram`, `0be96edcf206c9f756c7c27d76aae0f8705c8fea` | Its exact local vector expansion and mixed Gram with donors do not identify the self-velocity excess of the transported row. |
| `ShapeResponse`, `7a17ee19ebf224cfc03a92d97366811fc6c2a068`; `UniformPolar`, `4d3ba3fd12e532ac33cec943a949a066abe09da0` | These remain possible geometric sources for a true T and its physical jet prices. R5 assumes those specific raw inputs, without constructing or replacing T. |

Root checked the original 601 Issue entries and all consecutive boundary-overlapping increments. The latest ownership snapshot contains 718 distinct comments through 7462145251. The latest checked main is 621e2f0496b338654b7cadf9d2e280243748096a. The recent ThirdBatch02 fixed-ball normal-pair producer, ThirdBatch09 smoothed shape floor, and ThirdBatch10 integer-carrier derivative address different actual data; their paths and responsibilities are unchanged. No duplicate three-width material-excess endpoint was found.

The complete public head above has 2032 UTF-8 bytes including its final LF, Git blob `c4a350c2ff74bdc348f6a60dd7a07dba263e6c4e`, SHA256 `f93732f34898b7ee47e3b37b3de4a7bd8122d1742a11350b4e5fa5209d9e3af1`. Only `CriticalEmbedding/ThirdBatch07/MaskedFourModeSlowVelocity.lean`, its full-signature consumer `CriticalEmbedding/ThirdBatch07/MaskedFourModeSlowIndependentChecks.lean`, this blueprint and existing own-prefix validation records belong to the refinement. Its one public name is `CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity.exists_masked_fourModePrimitive_slow_velocity_budget`; the fixed tuple application and width-order facts are private helpers, not new public general-purpose APIs.

R4 remains a genuine proof-body dependency whose first native acceptance is pending at this freeze. R5 source acceptance and publication require the actual accepted R4 source and its main provenance; a prospective interface cannot be supplied as an axiom. The earlier local R5 draft used R3 and an infinite-order u hypothesis. It was superseded before any R5 ownership registration or source implementation; this frozen head uses only three actual finite-grade physical JetBudget inputs and one R4 import. The mask may be signed, T need not be isometric, and none of the finite Euclidean dimensions or observation sets must be nonempty.

The same three direct agents continue. After this phase-one plan is published and fully read back, the reuse agent owns the one producer, the proof agent reviews the precise product identity and budget, and the independent auditor supplies the complete unchanged anonymous consumer. Root remains the sole remote writer and serializes actual native work under the existing shared critical lock. No new team, descendant, branch, automatic report or wake-up is created. Publication uses actual latest main, expected_sha and force=false, followed by full content/Git-blob readback. Strict Lean, explicit Lake, full-type checks and actual #print axioms with only standard Lean axioms remain required acceptance gates.

This is the single-row material velocity estimate. The actual physical mask, common normal transport and elected coefficients, their uniform old-scale budgets, finite-row sum, fast/main Gram comparison, old-background Fourier cancellation, normalized second array and complete H7 still require their registered producers. Global installation/correction/convergence and the exact Theorem 1 remain open.
