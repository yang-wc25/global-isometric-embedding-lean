# Independent consumer plan for character conversion, scalar density and sampling

This packet proposes five native queries. Three query the registered producers. Two query the independent consumers specified below. The first consumer makes the complex Fourier expansion and the two original real coefficient tables agree on one finite spectrum for a finite family of observations. The second converts one set of target-independent sampling weights into explicit vector-valued trigonometric coefficients for an arbitrary family of fibers. The existing Installation polynomial and Coefficients integer character determine all signs and normalizations. [Original polynomial](../Installation/TerminalHaar.lean#L74) · [Existing character conversion](FourierAngleBridge.lean) · [Scalar density plan](TORUS_POLYNOMIAL_DENSITY_PLAN.md) · [Sampling plan](TORUS_SAMPLING_PLAN.md)

## Public names and sources

| Producer module | Native query under `CriticalEmbedding.NewBatch05` |
| --- | --- |
| `FourierAngleBridge` | `mFourier_eq_physical_integer_character` |
| `TorusPolynomialDensity` | `exists_torusPolynomial_uniform_approximation` |
| `TorusSamplingWeights` | `exists_torusPolynomial_sampling` |

The proposed reader is `CriticalEmbedding/NewBatch05/ChecksTorusApproximation.lean`. The following two declaration specifications share these imports and namespace. The code blocks give public types, before implementation of the reader.

```lean
import CriticalEmbedding.NewBatch05.FourierAngleBridge
import CriticalEmbedding.NewBatch05.TorusPolynomialDensity
import CriticalEmbedding.NewBatch05.TorusSamplingWeights

noncomputable section

universe u v

open scoped BigOperators
open CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalHaar

namespace CriticalEmbedding.NewBatch05.ChecksTorusApproximation
```

## One physical spectrum for finitely many observations

```lean
theorem common_spectrum_fourier_readings
    {P J : Type*} [Fintype P] [Fintype J]
    (h : J → C(AngularTorus P, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    let e : UnitAddCircle ≃ₜ Real.Angle :=
      AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)
    let angle : UnitAddTorus P ≃ₜ AngularTorus P :=
      Homeomorph.piCongrRight (fun _ : P => e)
    ∃ (S : Finset (P → ℤ))
      (p : J → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)),
      ∀ j, (p j).1.support ⊆ S ∧ (p j).2.support ⊆ S ∧
        (∀ θ : AngularTorus P, |torusPolynomial (p j) θ - h j θ| < ε) ∧
        (∀ t : UnitAddTorus P,
          torusPolynomial (p j) (angle t) =
            (∑ k ∈ S, (⟨(p j).1 k, -((p j).2 k)⟩ : ℂ) *
              UnitAddTorus.mFourier k t).re)
```

1. Apply UT32 to each `h j` at the given `ε`. Choose one family `p` from these witnesses, keeping every strict physical error bound. With `classical` in the proof take `S := Finset.univ.biUnion (fun j : J => (p j).1.support ∪ (p j).2.support)`. Membership in either actual support gives membership in `S`. The two displayed subset predicates form without requiring a public decidable-equality instance for the frequency type.
2. At `θ = angle t`, unfold the original `torusPolynomial`. Enlarge each of its sums to `S` by `Finsupp.sum_of_support_subset` with the summand `fun k a => a * (integerRowCharacter k θ).cos` or its sine counterpart. Both summands vanish at zero. This works even if the two supports differ.
3. Apply UT31 at the given `k,t`, with the same `e` and `angle` as its public type. `Real.Angle.coe_toCircle` identifies the real and imaginary parts of the resulting character. For `a = (p j).1 k`, `b = (p j).2 k` and `φ = integerRowCharacter k (angle t)`, `Complex.mul_re` gives `Re((a−ib)χ) = a cos φ + b sin φ`. Move real part through the finite sum using `Complex.reCLM` and `map_sum`, then `Finset.sum_add_distrib` gives the displayed equality. The positive character uses `k`, and the complex coefficient's imaginary part is `-b`. Both the Fourier equality and the approximation refer to the same `p` and the same physical reading. [Finite sums on a support superset](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Finsupp/Basic.lean#L57) · [Complex reading of an angle](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L344)

The physical error is uniform in angle and in the finite observation index. At `J = Fin 0` the union is empty. At `P = Fin 0` the only frequency is zero, the complex character is one, and its sine contribution vanishes. In particular the joint statement allows scalar density to choose finite coefficients with zeros or cancellations.

## Target-independent weights give explicit coefficients in every fiber

```lean
theorem sampled_family_frequency_coefficients
    {P : Type*} [Fintype P] (ε δ M : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ (m : ℕ) (τ : Fin m → AngularTorus P)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ))
      (S : Finset (P → ℤ)),
      (∀ j, (p j).1.support ⊆ S ∧ (p j).2.support ⊆ S) ∧
      ∀ (Y : Type v) (E : Y → Type u)
        [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
        (F : ∀ y, AngularTorus P → E y),
        let a : (P → ℤ) → (∀ y, E y) := fun k y =>
          ∑ j, (p j).1 k • F y (τ j)
        let b : (P → ℤ) → (∀ y, E y) := fun k y =>
          ∑ j, (p j).2 k • F y (τ j)
        let Q : ∀ y, AngularTorus P → E y := fun y θ =>
          ∑ k ∈ S, ((integerRowCharacter k θ).cos • a k y +
            (integerRowCharacter k θ).sin • b k y)
        ∀ (y : Y) (θ : AngularTorus P),
          Q y θ = (∑ j, torusPolynomial (p j) θ • F y (τ j)) ∧
          ((∀ j, ‖F y (τ j)‖ ≤ M) →
            (∀ j, dist (τ j) θ < δ → ‖F y (τ j) - F y θ‖ ≤ ε / 2) →
            ‖Q y θ - F y θ‖ < ε)

end CriticalEmbedding.NewBatch05.ChecksTorusApproximation
```

1. Specialize the registered UT33 at the target universe `u`, keeping its `m, τ, p` and its vector inequality. Choose `S` from those tables using the finite union in the first consumer's proof. The scalar tables, all centers and the support are fixed before introducing `Y`, `E`, their structures, the data `F`, or any query. The two finite-union proofs may share a private helper. The second consumer does not depend logically on the first.
2. In one fiber `E y`, abbreviate `x j := F y (τ j)`. Expand `torusPolynomial (p j) θ` on `S` as in the first proof. In its scalar action on `x j`, `add_smul`, `Finset.sum_smul` and `smul_smul` distribute the two sums. Real multiplication commutes, so `(a_jk * cos φ) • x j = cos φ • (a_jk • x j)` and the sine identity holds with `b_jk`. Commute the finite sums over samples and frequencies via `Finset.sum_comm` and collect with `Finset.smul_sum` and `Finset.sum_add_distrib`. This proves the exact pointwise formula for `Q` with no metric or continuity estimates on `F`. In particular the coefficient at each frequency uses actual sampled **vectors**, hence has the type of the requested fiber. [Finite sums and scalar action](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/BigOperators.lean#L37)
3. For the error implication use the one UT33 witness at target `E y`, original `θ`, sample family `x`, and `w := F y θ`. The two premises in the head are its displayed norm conditions specialized to those actual readings. Rewrite using the unconditional formula for the same `Q`. A second choice of weights after `y`, `θ` or the target norm is not involved. This supplies an explicit common-spectrum expansion and a strict error wherever both bounds hold, even when the fibers vary with `y`.

No topology on `Y`, trivialization of `E`, cross-fiber subtraction, or completeness of a fiber is used. All sample norms and differences at `y` use the same chosen norm on `E y`. A caller working in a varying prescribed norm can fix the fiber and norm at its query before checking these inequalities. Obtaining a common physical bound `M` and angular scale `δ` from geometric continuity is a separate mathematical step. Smoothness of the sampled sections, a bound on the size of integer frequencies, a preserved physical adjoint floor and a constructed endpoint are outside the two displayed conclusions. The statement covers `Y` empty, `P` empty, zero target fibers and `M = 0`. Finite-sum algebra also works for an empty sample index; UT33 itself supplies actual centers for the nonempty physical torus. [Physical scope](../CompactParametrix/FIXED_ENERGY_FOURIER_HANDOFF.md) · [Sampling and slow-variable regularity inventory](TORUS_APPROXIMATION_REUSE_REVIEW.md)

## Independent verification gate

The source owner registered UT31 in comment `7447007607` and UT32–33 in comment `7447244013`. Their plan hashes in order are `2407e97eafdf76b0c10ab051765587c8dd07d3c72e2f1a9a91a7535b5bedd7c6`, `33b49fc01c8c718a2506ab51ad9da205cb0eeaf321dafd53afe54b6d172b9e56`, and `4c56188a26daef25b2b74fab2c3716851aa0624268c13195a72f7c4c9f356855`. The reader's two proposed native names are `CriticalEmbedding.NewBatch05.ChecksTorusApproximation.common_spectrum_fourier_readings` and `CriticalEmbedding.NewBatch05.ChecksTorusApproximation.sampled_family_frequency_coefficients`. After review and whole-source strict producer success for all three dependencies, the intended independent import will freeze the three actual source/object pairs and the reader, then reparse all five `#print axioms` results against the explicit public names. Each compiler attempt needs its own exact snapshot, exit, receipt and raw log. This document records the proposed interface and proof obligations. No reader was created or executed in preparing it. [UT31 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447007607) · [UT32–33 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447244013)
