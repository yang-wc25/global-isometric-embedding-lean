# The actual cubic equations on one unit-pivot fiber

**Registered phase-one contract; proof bodies are not yet authorized.** Choose the chart defined by the actual CP generator ideal and localize at the specified witness coordinate; its spectrum maps onto the corresponding NI1 subset. At fixed row coordinates, identify every homomorphism from this ring to a commutative coefficient algebra with an invertible scalar and a solution of the explicit dehomogenized equations. The two directions recover the original entries. This includes every residue field. A proof would supply the algebraic input for removing one redundant scale on this chart. The ensuing dimension calculation remains separate.

## Proposed header

```lean
import CriticalEmbedding.ThirdBatch06.CubicPolynomial
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Away.Basic

namespace CriticalEmbedding.ThirdBatch06

theorem cubicWitness_unitPivotFiber {K R S Y ρ β ν J : Type*} [Field K]
    [CommRing R] [Algebra K R]
    [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]
    [Fintype ρ] [Fintype β] [Fintype ν] [DecidableEq (ρ × (ρ × ν))]
    (b : Module.Basis β K S) (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K)
    (x : ρ × β → R) (i₀ : ρ × (ρ × ν)) :
    let P := cubicWitnessPolynomial ρ b F q e m
    let B := MvPolynomial ((ρ × β) ⊕ (ρ × (ρ × ν))) K
    let I := Ideal.span (Set.range P)
    let pivot := Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr i₀))
    let H := Localization.Away pivot
    let inc : B →+* H := (algebraMap (B ⧸ I) H).comp (Ideal.Quotient.mk I)
    let w : ρ × (ρ × ν) → H := fun i => inc (MvPolynomial.X (Sum.inr i))
    let g : ((ρ × β) ⊕ (ρ × (ρ × ν))) →
        MvPolynomial ((ρ × β) ⊕ {i // i ≠ i₀}) K :=
      Sum.elim (fun u => MvPolynomial.X (Sum.inl u)) (fun i =>
        if h : i = i₀ then 1 else MvPolynomial.X (Sum.inr ⟨i, h⟩))
    let chartPoints := {φ : H →+* R //
      (∀ k : K, φ (inc (MvPolynomial.C k)) = algebraMap K R k) ∧
      ∀ u : ρ × β, φ (inc (MvPolynomial.X (Sum.inl u))) = x u}
    let normalized := {y : {i // i ≠ i₀} → R //
      ∀ j, MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.bind₁ g (P j)) = 0}
    ∃ E : chartPoints ≃ Rˣ × normalized,
      (∀ φ, ((E φ).1 : R) = φ.1 (w i₀)) ∧
      (∀ φ k, (E φ).2.1 k = (↑((E φ).1⁻¹) : R) * φ.1 (w k.1)) ∧
      ∀ p i, (E.symm p).1 (w i) = (p.1 : R) *
        (Equiv.funSplitAt i₀ R).symm (1, p.2.1) i
```

## Reuse and first new implication

* CP2 evaluates the existing polynomial at an actual row table and matrix over `K`. CT2 identifies that same reading with the ordinary transpose. PJ1 gives some pivot for a given nonzero matrix over `K`. The published pivot handoff describes a substitution on a normalized field-valued point. NI1 identifies the off-zero prime-spectrum subset and its given `K`-evaluation points. None of those contracts gives the two inverse maps of the above fibers over `R` or evaluates the actual reduced polynomial family there. The finite basis supplies row coordinates; the proof need not choose any real form, tensor extension of `S`, nonzero polynomial, or finite enumeration of `J`.
* The first new identity is the scalar law for every multiplier `d : R` at arbitrary coordinates `x,v`. Evaluating `P j` at `(x, d • v)` gives `d` times its value at `(x,v)`. Expand CP1 once. Evaluation of every term has two factors depending only on `x` and exactly one witness entry. Commutativity and distribution over the finite sum prove the identity even if terms cancel or `R` has zero divisors. This is a statement about an evaluation of the *specific formal polynomial*; checking a collection of `K`-valued test points would not prove it over a finite field. No separate public homogeneity wrapper is required. [CP1 and CP2](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b373d2079fa5c0419b1a57d98b2cc202709572e5/CriticalEmbedding/ThirdBatch06/CubicPolynomialBlueprint.md)
* The prime spectrum of `H` maps onto exactly the part of `Z` on this pivot. `PrimeSpectrum.range_comap_of_surjective` for `Ideal.Quotient.mk I` gives the first zero locus, and `PrimeSpectrum.localization_away_comap_range` restricts to the corresponding distinguished open. A prime there cannot contain all witness variables. This identifies the actual NI1 chart in the ambient spectrum. Keeping the CP ideal itself also retains its equations on algebras with nilpotents.
* For a chart point `φ`, the polynomial hom `φ.1.comp inc` is the evaluation at the fixed rows `x` and witness entries `v i := φ.1 (w i)`, by its values on coefficients and variables (`MvPolynomial.ringHom_ext`). The quotient kills each generator. `IsLocalization.Away.algebraMap_isUnit` and mapping a unit along `φ.1` make `v i₀` a unit. Take its `IsUnit.unit`, retain that unit as the first coordinate, and divide the other entries by it. `MvPolynomial.aeval_bind₁ (Sum.elim x y) g (P j)` evaluates the normalized equation at the same rows and entries reconstructed by `Equiv.funSplitAt`. The scalar law transports the zero equations. [Substitution](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Monad.lean#L254-L256) · [Units](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Group/Units/Defs.lean#L495-L503)
* Conversely, scale the normalized entries by the supplied unit and evaluate the polynomial ring. The scalar law gives zero on all generators, so `Ideal.span_le` and `Ideal.Quotient.lift` descend this evaluation to `B ⧸ I`. The pivot now evaluates to the supplied unit, allowing `IsLocalization.Away.lift` to extend it uniquely to `H`. `IsLocalization.ringHom_ext`, `Ideal.Quotient.ringHom_ext` and polynomial generator extensionality determine the hom by its rows, coefficients and witnesses. `Units.mul_inv_cancel_left`, `Units.inv_mul_cancel_left` and coordinate extensionality give the other inverse. This identifies the **represented chart's points** for all `R` by explicit formulas; a separate functor-naturality theorem or scheme isomorphism is outside the head. [Quotient map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Ideal/Quotient/Defs.lean#L144-L154) · [One-element localization](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Localization/Away/Basic.lean#L147-L159)

**Scope of a pivot.** A unit pivot is exactly what a point of its distinguished open over `R` requires. For a field this is a nonzero entry. Over an arbitrary ring, the field-valued argument that picks a single pivot from a nonzero witness does not extend. For example, in `R = K × K`, entries `(1,0)` and `(0,1)` generate the unit ideal and neither is a unit. The two opens can cover `Spec R` without one containing the entire point defined over `R`. If every entry is zero over a field, there is no pivot to normalize. An empty witness-coordinate index has no `i₀`; the theorem introduces no nonemptiness hypothesis. Taking `R = K` and `x (a,s) = b.repr (A a) s` recovers the actual fixed-row chart via CP2. No assertion about the dimensions of projection images follows from a type equivalence of point fibers.

## Ownership check

The fixed manuscript line 1615 charges a projective witness in a four-direction incidence. SignedPencils P01.04.a chooses the geometric right pair and freezes the whole linear table, P01.04.b pays the independent-score rank, P01.04.c owns the projective parameter count and direction closure, and P01.05.a–c own the moving constructible projections, real strata and common election. The proposed head holds the coefficient data and chart fixed. `Coefficients.Continuation.existsInvertibleRectangularPivot` selects an invertible minor at an exact matrix rank. Its result concerns a row and column submatrix, whereas the `i₀` above is a supplied single witness-coordinate pivot. Mathlib's graded `Proj`–`Spec` chart theorem concerns homogeneous localization of a chosen graded ring and does not identify these two concrete sets of solutions. The existing CT criterion already gives invariance of the zero equations under a single nonzero scalar over `K`. That specialization on its own needs no new theorem. [Manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605-L1617) · [Original assignments](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d6947e211407ab4b1a39ad8478d4589446c80876/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md#L274-L279) · [Mathlib projective chart](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean#L846)

The read-only ownership check queried live `main` at `d6947e211407ab4b1a39ad8478d4589446c80876` and fetched all 871 Issue #1 comments through `7465132715`. The comparison from the last full ThirdBatch06 archive `b373d2079fa5c0419b1a57d98b2cc202709572e5` contained two commits touching ThirdBatch07 and ThirdBatch09 only. I checked the repository's Lean path inventory, the existing ThirdBatch06 plans and pivot handoff, the SignedPencils leaf assignments, related Coefficients interfaces, and claims matching witness fibers, dehomogenization, polynomial substitution or an invertible pivot. The closest registrations were CP1–3 `7461680243`, PJ1 `7462878173`, SM1 `7464241355`, NI1 `7464723785`, and B10's generic polynomial-substitution degree bound `7445192398`. I found no matching contract in those sources. Native invocations, Lean bodies and new claims for this proposal: zero.

## Registration and internal proof DAG

Claim [7465302071](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7465302071) registers only this ThirdBatch06 algebraic chart contract. The earlier proposal and its one-line wording clarification are preserved in `verification/unit-pivot-phase1-proposals.json`. The public header is exactly 1956 UTF-8 bytes including its final LF, SHA-256 `de5c3279f1cf8ed8b92a745fe0c2d4eb483ef789e4ac90f5ada7ca8c11f9fd87`. The reader has 1763 bytes and SHA-256 `452abfa5e24e298bfaf2d13c4c7d119abd375e66634d9df17123fd788fed92d3`. Their common binder-and-conclusion suffix has 1652 bytes and SHA-256 `4d587b4eaa2fec4f30ecf5eda2c9f083468ecf1eeb0e239f473460d14db27999`.

All terms in the following obligations use precisely the context and `P`, `B`, `I`, `H`, `inc`, `w`, `g`, `chartPoints`, `normalized` from that header. Put `N y := (Equiv.funSplitAt i₀ R).symm (1,y)` and `ev v := MvPolynomial.aeval (Sum.elim x v)`. These are local abbreviations, not new public definitions.

| Existing-DAG node | Exact internal obligation | Dependencies |
| --- | --- | --- |
| `T306.UP-SCALE` | For every `d : R`, `v : ρ × (ρ × ν) → R`, and `j`, `ev (d • v) (P j) = d * ev v (P j)` for the actual CP polynomial. | CP1; polynomial evaluation and finite sums |
| `T306.UP-SUBST` | For every complementary tuple `y` and label `j`, `MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.bind₁ g (P j)) = ev (N y) (P j)`. | CP1; `aeval_bind₁`; `funSplitAt` |
| `T306.UP-FWD` | Every `φ : chartPoints` has a unit `u` with value `φ.1 (w i₀)`; the tuple `k ↦ (↑(u⁻¹) : R) * φ.1 (w k.1)` belongs to the displayed `normalized` subtype. | SCALE; SUBST; quotient generator equations; localization sends pivot to a unit |
| `T306.UP-BWD` | Every pair `p : Rˣ × normalized` gives a point `φ : chartPoints` with `φ.1 (w i) = (p.1 : R) * N p.2.1 i` for every original witness coordinate. | SCALE; SUBST; quotient lift; away lift |
| `T306.UP-INVERSE` | The specified forward and backward maps are mutual inverses, including equality of the complete ring homomorphisms, not just equality at the pivot. | FWD; BWD; localization/quotient/polynomial extensionality; units extensionality |
| `T306.UP1` | The one public theorem packages that same equivalence and all three frozen coordinate formulas. | INVERSE |
| `T306.UP-AUDIT` | A sole-import anonymous reader repeats the complete header and prints the actual public type and axioms. | UP1 |

The internal obligations create no extra public declaration names and remain separately inspectable proof targets within `CubicWitnessUnitPivot.lean`. No point-fiber equivalence is called a ring isomorphism, scheme isomorphism or dimension estimate. The chosen generator ideal is not replaced by its radical.

## Integration boundary

Both canonical Lean files remain absent in this phase-one publication. Only after coordinator and independent fixed-commit full readbacks may the original proof role write the producer in intake and the original reuse role write the importing reader in intake. The original audit role reviews both; no new agent or descendant is used. The single current cubic-package-02 request and its ten inputs remain frozen.

After the existing joint, PJ/WP/SQ, SM1 and NI1 requests have each reached their required real gates, the UP1 successor may add these two canonical sources. Its four serial native stages under the existing shared lock are explicit Lake build of `CriticalEmbedding.ThirdBatch06.CubicWitnessUnitPivotChecks`, strict producer, strict reader with complete type and standard-axiom output, and default Lake build. The source set then has eighteen canonical files. This is a future plan, not an invocation or acceptance. Historically accepted declarations remain eleven public and six anonymous; global `publicFreeze` remains false and the exact main theorem remains OPEN.
