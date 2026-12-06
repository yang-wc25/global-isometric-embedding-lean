# C07.H7Cross.R6: native fast velocity from three finite-grade physical budgets

This is the frozen phase-one interface for a complementary leaf of the existing C07.H7Cross dependency subgraph. Root, reuse, proof and independent audit have checked the complete statement and original pinned APIs. TeX 1968–1990, 2067–2069 and 2187–2195 at paper commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. This would price the transported rapid contribution at the original lifted material angle and physical derivative of its phase. R5 separately prices the difference from the derivative of the same position. No R6 proof body or native result exists at this freeze; registration, publication and full readback precede implementation.

## Producer imports and sole frozen public head

```lean
import CriticalEmbedding.Installation.FourierMeanDebit
import CriticalEmbedding.Installation.NativeAccelerationJets

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.NativeAccelerationJets

namespace CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity

variable {n d N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
```

```lean
theorem exists_masked_fourModePrimitive_fast_velocity_budget
    (J : ℕ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (M P R : ℝ) (c : D) (s rm rT ru : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (rm : ℝ) → (s : ℝ) ≤ (rT : ℝ) → (s : ℝ) ≤ (ru : ℝ) →
      ∀ (O S : Set D) (m : D → ℝ) (T : D → F →L[ℝ] V)
        (u : D → (Fin 2 → F) × (Fin 2 → F)),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      JetBudget J rm Ω ((fun y : D => c + (s : ℝ) • y) '' S) m M →
      JetBudget J rT Ω ((fun y : D => c + (s : ℝ) • y) '' S) T P →
      JetBudget J ru Ω ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ (angle : ℝ) (v : D), ‖v‖ ≤ 1 →
      let k := fun i : Fin 2 => (i.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun y : D => angle + nativePhase φ c s y
      let fast := fun y : D => (fderiv ℝ φ (point y) v) •
        (m (point y) • T (point y)
          (harmonicPrimitiveVelocity L k (u (point y)).1 (u (point y)).2 (θ y)))
      JetBudget J nativeScale O S fast (H * M * P * R)
```

This treats v as one direction fixed during spatial differentiation; the order of quantifiers gives a common bound for all directions in the closed unit ball. At each point the two orders of scalar factors in R5 and in this head coincide by real scalar commutation and linearity of T. No assumption is made about pointwise phase size, nonzero covector, mask size separately, an isometry, or a previously bounded fast velocity.

## Eight steps and actual old contracts

1. For frequencies k=1,2 write the actual `harmonicPrimitiveVelocity` as the sum of its four terms: the cosine term has scalar weight −cos(kθ)/k on the physical sine acceleration coefficient u.2; the sine term has weight sin(kθ)/k on u.1. The four weights are fixed smooth 2π-periodic functions of a single lifted angle. This is the definition in `FourierMeanDebit`, not a freely chosen phase table.
2. Call `exists_native_periodic_profile_jet_bound φ hK hΩ hKΩ hφ` on each of the four scalar functions at grade J. Obtain four positive ceilings Cᵢ before any material prices, centers, widths, fields, offsets or v. Also call `exists_nativePhase_positive_jet_ceiling φ hK hΩ hKΩ hφ (J+1)` to obtain Dφ≥1 before stage data. With L_J=2^J select H=L_J^4·(Σ Cᵢ)·Dφ^(J+1), which is positive.
3. Introduce the stage fields at their bought positive physical widths. Let Φ(y)=c+s·y. For f=m,T,u use `GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c (inv_ne_zero s.property.ne') j y` to identify the j-th derivative of f∘Φ with the s^j-scaled physical derivative. Taking the norm and using s^j≤r_f^j gives the native grade-J budgets M,P,R. This works for j=0 and J=0. Smoothness on O is ordinary affine composition with the physical C^J data. No material derivative of order J+1 is needed for this step.
4. On O, the actual shifted angle is smooth, so each fixed trigonometric scalar field is C^J. On S its order-j norm is bounded by the appropriate Cᵢ from step 2 because Φ(S)⊆K. The four coordinate projections from the sup-norm finite pair of pairs into F have norm≤1. Applying the fixed projection's `norm_iteratedFDeriv_comp_left` to u∘Φ gives the four vector fields at cost R each.
5. Apply `JetBudget.smul` to each signed scalar and the correctly exchanged coefficient, then add the four using `JetBudget.add`. This prices the true `harmonicPrimitiveVelocity` at L_J·(Σ Cᵢ)·R. Its pointwise identification follows by expanding the original two-frequency sum and commuting real scalars. The zeroth-grade estimate only uses the values of the four coefficients and the bounded periodic weights.
6. On O, `fderiv_nativePhase φ c s y` identifies the actual native angle derivative with the physical covector dφ(Φ y). On S each positive order j+1≤J+1 of the native phase is ≤Dφ^(j+1)≤Dφ^(J+1). Apply `NativeAccelerationJets.first_slot_jets J O S hO hSO (nativePhase φ c s) v hv ...` to produce the scalar field `y ↦ fderiv ℝ φ (Φ y) v` at grade J with price Dφ^(J+1), using open-set equality to transport derivatives. The extra order belongs only to the fixed smooth phase on its physical compact block; no derivative of an actual material factor is consumed here.
7. Evaluate the native transported vector by `JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ (F →L[ℝ] V)) ContinuousLinearMap.norm_id_le` on T∘Φ and the actual velocity from step 5. Multiply by m∘Φ using `JetBudget.smul`, and then multiply by the physical covector slot from step 6 using the same public theorem. With the harmonic multiplication from step 5 these are precisely four factors L_J, yielding the stated H·M·P·R. None of these bounds contains an angle or unit direction chosen before H.
8. Reassemble the literal fast function and its JetBudget. The R5 grade J+1 raw fields imply these weaker grade J inputs, so R5 and R6 evaluate at exactly the same c,s,Φ,angle,v,m,T,u. For a future finite packet one would sum velocity fields before applying either Gram or slow-mean comparison. This candidate on its own ends at one real vector-valued weighted directional field.

## Reuse and ownership checks

* The two direct imports already provide the required APIs. `Installation.FourierMeanDebit` is `9fd1edcd504823fe47f61255fdf2e71530e31ff2`. `NativePhaseJets` (`f9d7c0c2965e8ea583ce806c849d056e0f6725d0`) supplies `fderiv_nativePhase` at 34, the positive phase ceiling at 82 and the scalar periodic ceiling at 107. `NativeAccelerationJets` (`ee71b7160c7c263dea1551c6d3897382b15b3701`) supplies `JetBudget.bilinear/smul/add` at 36/67/73 and `first_slot_jets` at 119. `Bridges` (`b167aff72aa62aafe6e96b0430229a7e6eaa5da5`) defines the actual weighted physical jets.
* The pinned artifact `GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling` is already public at `src/Initialization/Initialization/Geometry/CenteredRescaling.lean:21`, Git `6f2ee96b8c6a3aa290261c6144e87381f7d87e6f`, package `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The original `NativeCircleProfilePrice` (`f0a1730c2b8e01976aaef0452a0ad70be93c32f1`) contains the equivalent short private physical-field calculation at line 17. There is no need to reprove affine calculus or request a future radius, physical higher derivative, whole-angle bound or global frame.
* `NativeCircleStage` (`b0ef5197cb7910858e6496ec9b3528f13ef20ed7`) and `NativeCircleJets.velocity_jet_bounds` (`a5f6a0d3ab6f72431a6dad76c1d236e79f57a836`) cover the rapidly differentiated single-circle field but buy combined O(1) bounds and require positive-order coordinate bounds. `NativeCharacterJets` (`2237e6f3386ad5fef26cfabfcb8cf46b57fe66c7`) handles formal scalar character profiles and actual phase lifts. `FourPartMean.residualVelocity_eq_primitive_sum` (`14b4fc735c03d6ac3cafd7620d9a7babedc42eea`) identifies Fourier synthesis at a marked point. None of these statements produces the given vector field with three independent finite-grade physical price inputs and H before M,P,R.
* R3's original `FourModeResidualJets` (`1f52e3685375bfbcdce1cddf498dbeed95188546`) controls displacement with C∞ physical u and a ceiling bought after R. R4 and R5 price derivative *excesses*; R6 would price the actual complementary transported rapid direction using grade J material data. The phase election, local normal transport, master-axis waves and original Fourier cancellation remain with the original owners. No full velocity operator, packet Gram, missing global geometry or theorem is asserted by this candidate.

## Frozen identity, ownership and acceptance gates

The complete head has 1382 UTF-8 bytes including final LF, Git blob 9f3380072e33a01706f9abd2042eab4ba309b026 and SHA256 4d0fcb82c90c3d836dd8307b93fb51d36d6342dd48a01e5cd31d80cf04378fb5. Only CriticalEmbedding/ThirdBatch07/MaskedFourModeFastVelocity.lean and its full-signature independent consumer MaskedFourModeFastIndependentChecks.lean, this blueprint and the own-prefix evidence records belong to R6. The only public name is CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity.exists_masked_fourModePrimitive_fast_velocity_budget. All calculation helpers stay private. This is not an additional common DAG or ledger.

The independent proof role checked the original CenteredRescaling theorem directly: it is the all-order identity for f(q+T^-1 z), not the centered position divided by T^-1. Calling it at T=s^-1 yields exactly s^j times the physical j-th derivative, including grade zero. The only derivative beyond J belongs to the fixed smooth phase. The independent auditor checked all four signs and the exchanged cosine/sine acceleration slots in FourierMeanDebit. There is no new isometric transport, angle-size, source-dimension or target-remainder assumption.

The original 601 Issue entries and all consecutive increments through 7462538433 were read before this freeze. Latest inspected main is 8af627fbbff082f9bf6f72f49736efc8788897ed. Recent ThirdBatch02 maximal-chart normal pairs, ThirdBatch05 actual bundle-section root exceptions, ThirdBatch08 law domination/Gaussian witnesses, ThirdBatch09 same global smoothing pair and NewBatch10 finite polynomial differentiation concern different actual inputs. No same three-width, raw-grade-J transported rapid-row producer was found. Original Installation, old NewBatch07, the other windows, global definitions and Lake/package controls remain with their owners.

R3 has actually been accepted and published at 74a82624c2c166d37011e7518f60aab671e68fda (ten total theorems and five definitions). R4/R5 and Q1/Q2/Q3 are still separate pending native candidates at this freeze. R6 directly imports only original accepted modules; it does not assume R4 or R5 as a theorem. The future use of R5 and R6 together requires both to pass their actual gates. RESIDUAL_SELF_GRAM_REUSE.md records the precise shortest route and the warning that a rapid operator need not be an integrable position gradient. That file is a read-only integration audit, not another registered public theorem or a claimed kernel result.

The same three direct agents continue: reuse owns the R6 producer, proof independently checks its estimates and actual contracts, and audit writes the unchanged full-head consumer. Root is the sole remote writer. After this blueprint has been published from actual latest main with expected_sha and force=false, root and audit read it back in full before implementation. Actual producer strict Lean, independent complete-type consumption, explicit Lake targets and printed standard-only axioms are required for acceptance. No new team, descendant, branch, timer, automatic wake-up, replacement lock or foreign process interruption is authorized by this plan.

The complete H7, finite sum and all its cross terms, true elected fields and physical budgets, master waves, slow means and old-background Fourier cancellation, normalized terminal shape, global installation/correction/convergence and Theorem 1 remain open.
