# Identify the period-one Fourier monomial with the physical radian character

This pre-claim plan proposes one source, `CriticalEmbedding/NewBatch05/FourierAngleBridge.lean`, and one public declaration, `CriticalEmbedding.NewBatch05.mFourier_eq_physical_integer_character`. `UnitAddTorus.span_mFourier_closure_eq_top` uses the period-one torus. The project evaluates sine and cosine on an integer row of actual radian angles. The proposed equality identifies each term on these two spaces, including its sign and scale.

## Complete proposed header

```lean
import Mathlib.Analysis.Fourier.AddCircleMulti
import CriticalEmbedding.Installation.TerminalHaar

noncomputable section

namespace CriticalEmbedding.NewBatch05

theorem mFourier_eq_physical_integer_character (P : Type*) [Fintype P] :
    let e : UnitAddCircle ≃ₜ Real.Angle :=
      AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)
    let angle : UnitAddTorus P ≃ₜ CriticalEmbedding.Installation.TerminalHaar.AngularTorus P :=
      Homeomorph.piCongrRight (fun _ : P => e)
    ∀ (n : P → ℤ) (u : UnitAddTorus P),
      UnitAddTorus.mFourier n u =
        (((CriticalEmbedding.Coefficients.Continuation.integerRowCharacter n (angle u) :
          Real.Angle).toCircle) : ℂ)

end CriticalEmbedding.NewBatch05
```

The type `P` has only a `Fintype` instance. Classical finite-set operations may be scoped inside the proof. The unit circle is the existing `UnitAddCircle = AddCircle (1 : ℝ)`. The physical space is the original `TerminalHaar.AngularTorus P = P → Real.Angle`. The period-two-pi quotient underlying `Real.Angle` has its existing topology. The two typed local terms reuse the original rescaling homeomorphism and the ordinary finite product; the statement adds no homeomorphism, character, chart or public instance.

## Reuse and proof sequence

1. In Mathlib, `AddCircle.equivAddCircle p q hp hq` is an additive equivalence and `AddCircle.homeomorphAddCircle p q hp hq` uses exactly that function. Both periods must be nonzero; here they are $1$ and $2\pi$, with positivity of $\pi$ supplying the second condition. On a real representative the function is $x\mapsto x(p^{-1}q)$. Hence the direction in the header sends the class of a turn coordinate $u$ to the radian class of $2\pi u$. The inverse sends a radian representative $\theta$ to $\theta/(2\pi)$. `Homeomorph.piCongrRight` applies this same map in every coordinate with the given product topology. [Rescaling and equations on representatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Instances/AddCircle/Defs.lean#L500) · [Product homeomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Homeomorph/Lemmas.lean#L253)
2. For every $x$ in the period-one circle prove locally `(e x).toCircle = AddCircle.toCircle x`. Use `AddCircle.homeomorphCircle_apply (T := (1 : ℝ)) one_ne_zero x`. Its left side expands to `(homeomorphAddCircle 1 (2 * Real.pi) ...).trans homeomorphCircle'` evaluated at $x$. The forward function of `homeomorphCircle'` is `Real.Angle.toCircle`. The equality uses the original quotient maps and does not require choosing an argument or lift. [Circle functions and their comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L420)
3. For $k\in\mathbb Z$ and $x$ on the unit circle, `fourier_apply` is the complex coercion of `AddCircle.toCircle (k • x)`. Apply step 2 to $k\,x$, then the existing additive equivalence's `map_zsmul` gives $e(k\,x)=k\,e(x)$. This yields the complex value of `(k • e x).toCircle`. To invoke the homomorphism API, expose the underlying `AddCircle.equivAddCircle` explicitly, since the bare `Homeomorph` type does not contain an additive law. The source convention is the **positive** exponential, also shown by `fourier_coe_apply`. [One-dimensional monomial](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Fourier/AddCircle.lean#L123)
4. Unfold only `UnitAddTorus.mFourier`, whose value is the product of the coordinate monomials, and rewrite `integerRowCharacter_apply` as the sum $\sum_i n_i\,\theta_i$. The equality of the finite product in `Circle` and the image of that finite sum follows by finite-set induction from `Real.Angle.toCircle_add` and `Real.Angle.toCircle_zero`. Take the ordinary complex coercion, which preserves multiplication and one. The empty product is $1$, and the empty angular row is zero with image $1$. This argument covers nonpositive frequencies and repeated coordinate values. [Product monomial and density](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L50) · [Actual integer row](../Coefficients/Continuation/TorsionCharacterDetection.lean#L19) · [Radian character addition and zero](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L342)

The intended direct imports above supply the period-one monomials and the original radian torus with its integer-row evaluator. `TerminalHaar` already uses the coefficient family's existing `integerRowCharacter`. Its scoped measurable and Haar instances are unnecessary for the evaluation identity. UT27's smooth atlas, finite-product smoothness, integration and derivative APIs do not enter this proof.

## Consequence and boundary

Pulling a scalar approximation back along the inverse of the displayed product homeomorphism would transfer its period-one finite frequencies to the physical torus. If a coefficient is $a\in\mathbb C$ and the physical integer angle is $\phi$, then `Real.Angle.coe_toCircle` gives $\operatorname{Re}(a\,\phi.\mathrm{toCircle})=(\operatorname{Re}a)\cos\phi-(\operatorname{Im}a)\sin\phi$. In the project's existing polynomial, the sine term is added, so its coefficient here is $-\operatorname{Im}a$. The proposed theorem proves the monomial identity. Choosing one finite spectrum, obtaining uniform errors or constructing smooth bundle-valued coefficients remains later work. [Original polynomial evaluation](../Installation/TerminalHaar.lean#L74)

## Source and ownership state

The source and declaration search in the synchronized project at `228db5b7bac1a11cc653fa677eb3756f5f41fd6e` found no candidate `FourierAngleBridge.lean` and no existing named physical `integerRowCharacter` equality for `UnitAddTorus.mFourier`. Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`, and `globalEmbedding` to `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The original integer character and torus polynomial remain with Coefficients and Installation. The manuscript's geometric rows, reference election and physical Fourier endpoint keep their original owners. This is a source-reviewed proposal. Implementation awaits coordinator and independent proof review and a fresh Issue ownership check and registration. No new claim or compiler run was made for this plan.
