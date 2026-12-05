# UT32 candidate: uniform scalar approximation on the physical torus

Proposed file `CriticalEmbedding/NewBatch05/TorusPolynomialDensity.lean`. Its single public declaration would be `CriticalEmbedding.NewBatch05.exists_torusPolynomial_uniform_approximation`. For a continuous real observable and a strictly positive tolerance it will construct **two finite real coefficient tables in the existing Installation representation**, giving that strict error at every physical angle. The candidate is a scalar consequence of Mathlib's published uniform density and the registered UT31 conversion. This plan precedes claim, source creation and compilation.

## Complete proposed header

```lean
import CriticalEmbedding.NewBatch05.FourierAngleBridge
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section

open CriticalEmbedding.Installation.TerminalHaar

namespace CriticalEmbedding.NewBatch05

theorem exists_torusPolynomial_uniform_approximation
    {P : Type*} [Fintype P] (h : C(AngularTorus P, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ),
      ∀ θ : AngularTorus P, |torusPolynomial p θ - h θ| < ε

end CriticalEmbedding.NewBatch05
```

Here `AngularTorus P` is the original product `P → Real.Angle` of radian angle quotients of period $2π$. The second import identifies exactly which linear-span elimination is used. The registered UT31 import in turn imports `Mathlib.Analysis.Fourier.AddCircleMulti` and `CriticalEmbedding.Installation.TerminalHaar`. The closure argument uses the sup norm solely on the unit torus; the final physical error is pointwise with the same $ε$ everywhere. There is no need to install the original scoped Haar, measurable-space, or compact-angle instances on the physical side to state the result. Classical finite-support operations may be scoped to the proof.

## Dependency and proof sequence

1. **Use precisely UT31's coordinates.** Define its same two local typed terms
   `e : UnitAddCircle ≃ₜ Real.Angle := AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)` and `angle : UnitAddTorus P ≃ₜ AngularTorus P := Homeomorph.piCongrRight (fun _ : P => e)`. After reducing the outer lets of `mFourier_eq_physical_integer_character P`, its conclusion is `∀ k u, UnitAddTorus.mFourier k u = (((integerRowCharacter k (angle u) : Real.Angle).toCircle) : ℂ)`. Here `integerRowCharacter` is the existing `CriticalEmbedding.Coefficients.Continuation` declaration. Pull the given physical observable **to the unit torus** as `hc : C(UnitAddTorus P, ℂ) := ⟨fun u => (h (angle u) : ℂ), Complex.continuous_ofReal.comp (h.continuous.comp angle.continuous)⟩`. Returning to a physical input $θ$ will use `angle.symm θ`. This keeps the same integer frequency and the positive character convention. [Accepted UT31 header and scale](FOURIER_ANGLE_BRIDGE_PLAN.md) · [UT31 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447007607)

2. **Take one approximation in the sup norm.** In `C(UnitAddTorus P, ℂ)`, take `S := Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := P)))`. For `hc ∈ closure (S : Set C(UnitAddTorus P, ℂ))`, rewrite with `← Submodule.topologicalClosure_coe` and `UnitAddTorus.span_mFourier_closure_eq_top`. Apply `Metric.mem_closure_iff.mp` at the same $ε$ with `hε` to get $q∈S$ and $\operatorname{dist}(hc,q)<ε$. This is the orientation used by the verified pinned circle proof; `dist_eq_norm` yields $\|hc-q\|<ε$. The existing multidimensional declaration is uniform closure for arbitrary `[Fintype P]`. There is no Fourier-series summability or $L²$ hypothesis. [Multidimensional uniform density](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L135) · [Existing closure/elimination pattern](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/PlanarFourierKernelApproximation.lean#L74)

3. **Extract one finite complex table.** With `v := UnitAddTorus.mFourier (d := P)`, `Finsupp.mem_span_range_iff_exists_finsupp.mp hq` gives `c : (P → ℤ) →₀ ℂ` and the equation
   `c.sum (fun k z => z • UnitAddTorus.mFourier k) = q`.
   Its orientation is finite sum **equals** $q$. At $u$, apply the equation in the reverse direction for the value of $q(u)$. To evaluate the sum, push the continuous linear evaluation `ContinuousMap.evalCLM` through the finite sum by `map_sum` and through scalar multiplication by its linearity. Equivalently use the finite sum of function values after `Finsupp.sum` is unfolded. Complex scalar multiplication on complex values is multiplication. The resulting identity is
   $$q(u)=\sum_{k\in c.\mathrm{support}} c(k)\,\mathrm{mFourier}_k(u).$$
   [Exact span eliminator](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean#L180) · [Evaluation map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/ContinuousMap/Algebra.lean#L630)

4. **Map the two real components with their actual supports.** Take
   `a := Finsupp.mapRange Complex.re (by simp) c` and
   `b := Finsupp.mapRange (fun z : ℂ => -z.im) (by simp) c`.
   Map evaluation gives $a(k)=\Re c(k)$ and $b(k)=-\Im c(k)$. Both supports are subsets of $c.\mathrm{support}$. Individual support equality is generally false, for instance for a purely imaginary coefficient. The original `torusPolynomial (a,b) θ` adds a cosine sum on $a.\mathrm{support}$ to a sine sum on $b.\mathrm{support}$. Express these sums as `a.sum (fun k t => t * (integerRowCharacter k θ).cos)` and the corresponding sine expression for $b$. Use the published additive declaration `Finsupp.sum_mapRange_index`, with the simple premise $0\cdot\cos φ=0$ or $0\cdot\sin φ=0$, to express both as sums over the original $c$. The alternative `Finsupp.sum_of_support_subset` with `Finsupp.support_mapRange` gives the same expansion if the explicit Finset form is easier. [Map with finite support](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Finsupp/Defs.lean#L312) · [General mapRange sum identity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Finsupp/Basic.lean#L75) · [Published additive name in use](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Ideal/Operations.lean#L1333) · [Literal Installation sum](../Installation/TerminalHaar.lean#L74)

5. **Identify the actual polynomial exactly.** For $φ=\mathrm{integerRowCharacter}(k,\mathrm{angle}(u))$, UT31 and `Real.Angle.coe_toCircle` give the complex monomial $\cos φ+i\sin φ$. `Complex.mul_re` gives
   $$\Re\big(c(k)\,\mathrm{mFourier}_k(u)\big)=a(k)\cos φ+b(k)\sin φ.$$
   Real part carries finite sums to finite sums, for example via `Complex.reCLM` and `map_sum`. After `Finset.sum_add_distrib`, Step 4 gives `torusPolynomial (a,b) (angle u) = (q u).re`. The negative imaginary coefficient is required because the original sine table enters with a plus sign. [Real/imaginary parts of the physical character](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L344) · [Real-part CLM](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Basic.lean#L152)

6. **Return the same strict tolerance.** Give the witness $(a,b)$. For any physical $θ$, take $u=\mathrm{angle}^{-1}(θ)$. By `Homeomorph.apply_symm_apply`, Steps 1 and 5 identify the two actual values. Now
   $$|\mathrm{torusPolynomial}(a,b,θ)-h(θ)|
      = |\Re(hc(u)-q(u))|
      \leq \|hc(u)-q(u)\|
      \leq \|hc-q\| < ε.$$
   The first equality uses `Complex.sub_re` and `abs_sub_comm`; the inequalities use `Complex.abs_re_le_norm` and `(hc - q).norm_coe_le_norm u`. Keep the final strict inequality from the closure witness. [Physical absolute error from complex uniform distance](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/PlanarFourierKernelApproximation.lean#L80)

When $P$ is empty, each torus is a singleton, every integer row is zero and the monomial is one. The same proof works; the constant cosine frequency already realizes every observable exactly. No point of $P$ is needed. If $h$ or either coefficient component vanishes, finite supports can be empty and the mapRange identities still apply. The decision procedures can stay local to the proof.

## Handoff and verification boundary

The B03 handoff at SHA-256 `e5f7318603da7188b3608cb975e69bed2261111bb217d1414b7de42e6b9ec64a` describes the scalar Fourier step inside the physical approximation argument. Its independent audit, SHA-256 `1913cbf512d5c9be94585910bf396e40722fd13ad32eafaa7b1efccad56759b4`, confirms the period rescaling, negative sine coefficient, common finite spectrum, material-fiber interpretation, and lower bound on the actual held restriction. Those documents also give a separate finite Fejér grid option. Their recorded status is zero new Lean declarations. This candidate isolates the scalar statement with the original `torusPolynomial` representation and the registered UT31 character conversion. The subsequent uniform sampling estimates, smooth slow coefficient sections, material metric error, and enlarged physical endpoint retain their stated scopes. [B03 Fourier handoff](../CompactParametrix/FIXED_ENERGY_FOURIER_HANDOFF.md) · [B03 independent audit](../CompactParametrix/FIXED_ENERGY_HANDOFF_AUDIT.md#L23) · [B05 sampling inventory](TORUS_APPROXIMATION_REUSE_REVIEW.md)

The reviewed local source snapshot is main `983d15ea009d299b36681396c7c952d5fdad224f`. The accepted UT31 plan SHA-256 is `2407e97eafdf76b0c10ab051765587c8dd07d3c72e2f1a9a91a7535b5bedd7c6` and B05's prior inventory SHA-256 is `525ce01cc6e7c92825cd1f625f1de7c94a22ba8ba1d6517a3eeddd2a77b67ca4`. At plan preparation the candidate UT32 source was absent. A future strict producer and independent native import/axiom query would require a verified UT31 object. This document creates no source, claim, compilation result, sampling producer or physical witness.
