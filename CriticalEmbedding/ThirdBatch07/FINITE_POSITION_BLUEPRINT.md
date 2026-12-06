# C07.H7Cross.R8 — the same masked position at finite material regularity

This is the next fine dependency of I02c/H7 in the existing master graph and Issue 1. It closes the finite-position input identified while wiring the actual R7 packet to Q3. The plan is frozen before any R8 proof body. The current accepted count remains ten theorems and five definitions; the main theorem is OPEN.

Only two new source paths are reserved after registration: `CriticalEmbedding/ThirdBatch07/MaskedFourModeFinitePosition.lean` with the unique public theorem `CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition.exists_masked_fourModePrimitive_finite_position_budget`, and `CriticalEmbedding/ThirdBatch07/MaskedFourModeFinitePositionIndependentChecks.lean` with its complete anonymous consumer and actual kernel axiom query. All helpers are private. The existing three direct roles continue: reuse implements this bridge, proof cross-reviews the actual Q3 use, audit writes and validates the independent consumer.

The complete public head below, including its final newline, is 1326 UTF-8 bytes, Git `41a85af86018a3658c6a546dea89062f6a255f7b`, SHA-256 `930b49db88b671bb21bba90fde5133ecc18e91aa039b908f6db8352565a8c968`. Root and all three original roles have reviewed it and the local evaluation/positive-order argument. R5 and R6 are pending actual native acceptance, so R8 cannot be accepted merely by consuming their frozen statements. The R7 plan is at ad7f5142df31c6c5071157f4a104016d81b9b15c, and the native/Fourier handoff is at 371cfae2605b6ccfd7ec3fc4440e00643e2501d4. There is no new generic jet-promotion API or library dependency.

# Finite regularity of the actual masked four-mode position

Phase-one specification within the existing third #7 terminal packet. TeX 1968–1990 and 2067–2069 fixes the physical four-vector primitive in the transported weak fibre. Its grade-J+1 position estimate is also the input needed to extract the masked scalar coefficients used in Q3. R3 and the general periodic joint-field theorem assume smooth-to-infinite-order physical material fields; the present physical data are only C^(J+1).

## Module context and full public head

```lean
import CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
import CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
open CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity

namespace CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition

variable {n d N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
```

```lean
theorem exists_masked_fourModePrimitive_finite_position_budget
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
      ∀ angle : ℝ,
      let k := fun i : Fin 2 => (i.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun y : D => angle + nativePhase φ c s y
      let pos := fun y : D => m (point y) • T (point y)
        (harmonicPrimitive L k (u (point y)).1 (u (point y)).2 (θ y))
      JetBudget (J + 1) nativeScale O S pos (H * M * P * R)
```

## Proof DAG and exact existing APIs

1. At fixed J,φ,K,Ω choose C_s>0 from R5 `exists_masked_fourModePrimitive_slow_velocity_budget` and C_f>0 from R6 `exists_masked_fourModePrimitive_fast_velocity_budget`. Both precede M,P,R, all widths, fields, offsets and directions. Choose H=3+C_f+3C_s. All actual physical JetBudgets give nonnegative M,P,R, including the empty observation set. The answer takes no slot, velocity ceiling or output budget as input.
2. The three raw fields are C^(J+1) on Ω. Composition with the same physical affine point Φ preserves this finite smoothness on O. The finite sine/cosine formula and the C∞ native angle give C^(J+1) for the literal primitive position; `ContDiffOn.clm_apply` and `ContDiffOn.smul` give it for pos=m∘Φ·(T∘Φ)(primitive). Therefore `ContDiffOn.fderiv_of_isOpen` gives C^J for the full derivative field on O. This uses no regularity of the true physical m,T,u beyond J+1.
3. At each y∈S the raw zero jets at Φy bound the actual mask by M, transport operator norm by P, and tuple sup norm by R. Every cosine or sine vector has norm≤R via the finite-function and product max norms. In the exact second primitive the four absolute multipliers are at most 1,1,1/4,1/4, using |sin|,|cos|≤1 and the two named integer frequencies. The triangle inequality gives ‖primitive‖≤(5/2)R≤3R. Consequently ‖pos(y)‖≤3 M P R. This valid grade-zero computation is independent of y's angle and works without dividing by any material price.
4. Weaken each actual C^(J+1) JetBudget to its grade-J version with the same price. Apply R6 to these finite-grade data and R5 to the original grade-J+1 data at exactly the same native center, all four widths, scalar offset, material fields and fixed unit direction v. The R5 fast subtrahend equals the R6 fast field by linearity of T and commutation of real scalar factors. Since each ratio s/rᵢ≤1, R5's excess costs at most 3 C_s M P R.
5. The exact pointwise vector identity Dpos(y)v = fast(y,v) + (Dpos(y)v−fast(y,v)) yields a JetBudget at every fixed unit v with price (C_f+3C_s)MPR by `JetBudget.add` and `JetBudget.le`. This is an equality of functions on O before any higher jets are taken. The bound is jointly uniform for all such fixed v, which is necessary to recover a full CLM norm.
6. For j≤J and y∈S let c₀(z)=fderiv ℝ pos z. Step 2 gives its C^j germ at y. Apply the genuine local theorem `(ContinuousLinearMap.apply ℝ V v).iteratedFDeriv_comp_left` to c₀ and take its value on arbitrary j spatial vectors. This identifies `D^j(z↦c₀(z)v)(y)(w)` with `(D^j c₀(y)(w))v`. Then `ContinuousMultilinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_le_of_unit_norm` and the uniform estimates of step 5 bound ‖D^j c₀(y)‖ by the very same price. This is a local application, with no dimension loss, and works for j=0 and a zero-dimensional source.
7. Rewrite that norm by the exact mathlib identity `norm_iteratedFDeriv_fderiv` to obtain ‖D^(j+1)pos(y)‖≤(C_f+3C_s)MPR. Combine the j+1 part with the separately computed zero jet from step 3 and enlarge both prices to H M P R. NativeScale=1 removes all extra weights. The public result is the complete finite-grade JetBudget for the actual masked position.
8. For Q3's scalar amplitude choose the value space F as the ambient output, keep the original mask and u, and instantiate the auxiliary transport as the constant identity. It has arbitrary-width JetBudget with price 1: `ContinuousLinearMap.norm_id_le` and vanishing positive derivatives of a constant suffice even in dimension zero. This gives the full budget of the masked weak vector m·P. Postcompose with the fixed norm≤1 functional `innerSL ℝ (e k)` to obtain the actual scalar amplitude m·⟨e_k,P⟩, with the same constants and exactly one copy of m. The genuine moving frame remains `T_i(Φ y)(e k)`, with its separately priced physical old derivatives; it is not absorbed into that scalar.

## Reuse audit and boundaries

* `FourModeResidualJets.exists_fourModePrimitive_native_jetBudget`, source `1f52e3685375bfbcdce1cddf498dbeed95188546`, controls an unmasked primitive with u∈C∞ and its H after R. `PeriodicNativeJets.exists_native_field_ceiling` (`c1eb93cee850d498274d42594f765a752d8206fa`) also demands C∞ for the spatial material field. `NativeCircleProfilePrice.exists_unit_circle_jets` (`f0a1730c2b8e01976aaef0452a0ad70be93c32f1`) uses physical smoothness to infinite order and a single circle. Fixed-amplitude character bounds do not by themselves yield this variable-coefficient, finite-regularity position. No public old endpoint in the inspected tree already produces this exact result.
* R5 frozen head `c4a350c2ff74bdc348f6a60dd7a07dba263e6c4e`, current unverified source `290ed4a61ae08468727ae8c1a85a2ee583e0019c`. R6 frozen head `9f3380072e33a01706f9abd2042eab4ba309b026`, current queued source `0ad4f75df8818508de4a7963def5953c8fef69fd`. `FourierMeanDebit.harmonicPrimitive` (`9fd1edcd504823fe47f61255fdf2e71530e31ff2`) fixes the signs and denominators for the zeroth order. Use both existing scalar direction estimates; do not reprove their periodic or affine prices.
* Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`: `ContinuousLinearMap.iteratedFDeriv_comp_left` in `ContDiff/Basic.lean:250` needs a local ContDiffAt germ; `norm_iteratedFDeriv_fderiv` (`ContDiff/FTaylorSeries.lean:934`, blob `992f465e952bbf3a7d723f3421e210b6bc1fd891`) converts to positive position order. The alternative `iteratedFDeriv_clm_apply_const_apply` in `ContDiff/Comp.lean:563` (blob `e6c0c59e63096669d9f85c48ec8e52c43624d987`) asks for global ContDiff. Its Within variant at 541 could also be used on O; the local fixed evaluation route has no global hypothesis.
* This is a concrete position consumer. It adds neither a generic CLM promotion theorem nor a new general periodic-product result. The actual physical eigenframe, same-table identification, full packet Gram and cancellation remain outside the head. Root must recheck live ownership and independently freeze this precise head/scope before any source implementation.

