# Independent reader for the unit-pivot fiber

Proposed file `CriticalEmbedding/ThirdBatch06/CubicWitnessUnitPivotChecks.lean`. It imports only the producer module and applies `CriticalEmbedding.ThirdBatch06.cubicWitness_unitPivotFiber b F q e m x i₀` to the full contract. The original producer block has 1956 bytes, SHA-256 `de5c3279f1cf8ed8b92a745fe0c2d4eb483ef789e4ac90f5ada7ca8c11f9fd87`. The reader block below has 1763 bytes, SHA-256 `452abfa5e24e298bfaf2d13c4c7d119abd375e66634d9df17123fd788fed92d3`. The binder-and-conclusion suffix beginning at `{K R S Y` has 1652 bytes, SHA-256 `4d587b4eaa2fec4f30ecf5eda2c9f083468ecf1eeb0e239f473460d14db27999` and is byte-identical in both. Counts include the final LF.

```lean
import CriticalEmbedding.ThirdBatch06.CubicWitnessUnitPivot

namespace CriticalEmbedding.ThirdBatch06

example {K R S Y ρ β ν J : Type*} [Field K]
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

**What the reader checks.** For the actual label polynomials `P j`, the quotient uses precisely `I = Ideal.span (Set.range P)` before localizing at the image of the chosen witness variable. This chooses a scheme structure for the equations. NI1 supplies a constructible subset in the prime spectrum and its field-valued membership test; that set alone does not determine the quotient on points over rings with nilpotents.

A ring map from the localization must both agree with `algebraMap K R` on constants and send every row coordinate to the specified `x u`. Each label has the same `x`, the same `i₀`, and the same unit scale. The output records the image of the actual pivot, the normalized value of every other witness coordinate, and the value of every witness coordinate under the inverse map. The `normalized` subtype tests `MvPolynomial.bind₁ g (P j)` at those row and free coordinates for every original label. No finiteness of `J`, reducedness of `R`, or field structure on `R` is required. Membership in a single distinguished open over `R` requires the pivot to be a unit. When `R = K` this reduces to a nonzero coordinate. With `x (a,s) = b.repr (A a) s`, CP2 identifies the resulting evaluations with the actual readings at that same row table.

**Available projective API.** Pinned `AlgebraicGeometry.Proj.basicOpenIsoSpec 𝒜 f f_deg hm` identifies a positive-degree homogeneous open with the spectrum of the degree-zero homogeneous localization `HomogeneousLocalization.Away 𝒜 f`. The producer uses the **full** ordinary `Localization.Away pivot`, retaining the invertible scalar. The library isomorphism requires a grading on the quotient and does not furnish the generator identities in this contract. The reader asserts an equivalence of the displayed point fibers with these coordinate identities. A natural transformation, coordinate-ring isomorphism, projective dimension bound, and projected-image dimension theorem would each require a separate statement. [Proj.basicOpenIsoSpec and its hypotheses](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean#L154-L176) · [Ordinary localization lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Localization/Away/Basic.lean#L147-L156)

Future native verification should elaborate the sole-import reader against the built producer and inspect `#check @CriticalEmbedding.ThirdBatch06.cubicWitness_unitPivotFiber` and `#print axioms CriticalEmbedding.ThirdBatch06.cubicWitness_unitPivotFiber`. This is the proof-free reader registered in claim 7465302071. Its complete header remains frozen; body authorization requires both fixed-commit phase-one readbacks. Native invocations: zero.
