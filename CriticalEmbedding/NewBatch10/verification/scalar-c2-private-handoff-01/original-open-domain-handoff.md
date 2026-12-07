# The nonzero-Hessian critical locus for a C² map from a plane to a line

**Reuse decision.** The one-dimensional critical-image step already has the required arbitrary-set strength. Use `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` on an endomorphism of the original target. The remaining local construction is a single C¹ regular-level chart with an exact image. The published project chart has a C∞ hypothesis. The fixed Mathlib implicit and inverse function APIs supply its C¹ version, including C¹ on a whole open parameter set, by shrinking the target of one and the same inverse chart.

## Caller and scope

The following is an unnamed contract for this branch. The rank-two source may be any finite-dimensional real normed space. Using the existing target model keeps the measure exactly the one required by the caller.

```lean
{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
(hdim : Module.finrank ℝ E = 2) {U R : Set E} (hU : IsOpen U)
(f : E → (Fin 1 → ℝ)) (hf : ContDiffOn ℝ 2 f U)
(hR : ∀ x ∈ R, x ∈ U ∧ fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ 2 f x ≠ 0) :
MeasureTheory.volume (f '' R) = 0
```

Write F for `Fin 1 → ℝ`. An arbitrary set R is allowed. The derivatives at points of R are the ambient derivatives of the same f, justified by C² on the open U. The argument starts at any x in R. Choose u,v with D(Df)(x)[u](v) nonzero and keep v fixed throughout this chart. Set h(y) = Df(y)(v). The fixed source's `iteratedFDeriv_two_apply` uses slot 0 for u and slot 1 for v. `ContDiffOn.fderiv_of_isOpen` with orders 2 and 1, followed by `ContDiffOn.clm_apply` at the constant v, gives C¹ of h on U. `fderiv_clm_apply` gives Dh(x)u = D(Df)(x)[u](v). Hence h(x)=0 and Dh(x) is onto F, since any nonzero vector spans this one-dimensional target. Every y in R satisfies h(y)=0, even though v was chosen using x.

## One C¹ graph for each chosen center

1. `GlobalEmbedding.Paper.regular_level_local_graph` requires `ContDiffOn ℝ ∞ h U`. Its conclusion at lines 27–40 gives the rank identity and the exact image of an open domain in ker Dh(x). To construct those data with an actual C¹ input, keep the local coordinates used in that file at lines 42–60. Put L = Dh(x), K = L.ker and take the continuous linear projection π onto K from `L.ker_closedComplemented_of_finiteDimensional_range`. The augmented map is T(y) = (h(y), π(y−x)). It is C¹ on U, and T(x)=(0,0). Rank–nullity gives finrank K + 1 = 2. K is the kernel of Dh(x).
2. `ContDiffAt.hasStrictFDerivAt` at order 1 and `HasStrictFDerivAt.implicitFunctionDataOfComplemented` give the data φ for T. `ImplicitFunctionData.isInvertible_fderiv_prodFun`, `toOpenPartialHomeomorph_coe` and `pt_mem_toOpenPartialHomeomorph_source` give invertibility of DT(x), the chart e with forward map T and x in e.source. Choose the continuous linear equivalence realizing DT(x). Since e.symm(e x)=x, `OpenPartialHomeomorph.contDiffAt_symm` at order 1 gives `ContDiffAt ℝ 1 e.symm (e x)`. Completeness on the finite-dimensional real source is supplied by `FiniteDimensional.complete ℝ E`.
3. **Shrink this same inverse once.** `ContDiffAt.eventually` takes the extra premise `n ≠ ∞`, satisfied at n=1, and gives C¹ of e.symm at every point of some neighborhood of e x. Intersect it with the open neighborhood e.target ∩ e.symm⁻¹(U). Openness of the latter is `e.isOpen_inter_preimage_symm hU`. Choose an open Ω containing e x inside the intersection. Set V = e.symm '' Ω, W = {t : K | (0,t) ∈ Ω} and g(t) = e.symm(0,t). V is open by `e.symm.isOpen_image_of_subset_source`, contains x and lies in U. W is open, contains 0, and g is C¹ at every t in W by composition with t ↦ (0,t). This argument pays for regularity of one function on its entire chosen W.
4. The same chart gives g '' W = V ∩ h⁻¹({0}). For t in W, use e(e.symm(0,t))=(0,t), whose first component is h(g(t)). Conversely, given y in V with h(y)=0, write y=e.symm(z) with z in Ω. Then e y=z, z.1=0, and t=z.2 is a witness in W with g(t)=y. This proves the whole local image assertion and does not parameterize R by assuming every zero of h is critical for f.

## Applying the one-dimensional Jacobian theorem to arbitrary subsets

For this chart take B = W ∩ g⁻¹(R) and q = f ∘ g. Since g(W) lies in U, q is C¹ on W. At each b in B its ambient derivative is zero by the chain rule and Df(g(b))=0. The exact image and h=0 on R give q '' B = f '' (R ∩ V). Rank–nullity above and `Module.finrank_fin_fun` provide the input to `ContinuousLinearEquiv.ofFinrankEq`. Choose e₁ : F ≃L[ℝ] K. Set s = e₁⁻¹(B) and p = q ∘ e₁ : F → F. For each z in s the chain rule gives `HasFDerivAt p 0 z`, hence `HasFDerivWithinAt p 0 s z`. The chosen within derivative is exactly the zero continuous linear map even if the subset has no unique derivative within it.

`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` accepts an arbitrary set s, a chosen derivative family satisfying `HasFDerivWithinAt` there, and its vanishing determinant at every point of s. With μ = volume on F and the constant zero family the determinant is zero. `ContinuousLinearMap.det` is the determinant of the underlying linear map, and `LinearMap.det_zero` gives 0 raised to finrank F, here 1. This positive-rank justification matters because in dimension zero the determinant of zero is 1. The result is volume(p '' s)=0. The set equality p '' s=q '' B is purely set-theoretic, using e₁.symm as witness in the reverse inclusion. Only input coordinates changed. An isometry, a volume on K, absolute continuity of a change of variables, measurability of B, and measurability of either image are all unnecessary.

Finally, apply `GlobalEmbedding.Paper.avoidance_image_null_of_locally_null` to these open V at every x in R. Its hypotheses ask for second countability of the source and a measure on the target. Finite-dimensional real E supplies second countability. A different v, K and chart may be chosen at each x. The conclusion covers all of R, including the empty set.

## Boundary and fixed source locations

This supplies a source-level route for the nonzero-Hessian branch at C². The twice-flat C² branch needs its own endpoint estimate. The cubic T29 call assumes order 3 on that locus, and the T29 order-1 call assumes order 2 for the restricted curve map. Neither condition is inferred from C¹ regularity of g. The review does not alter T29, the smooth T26 public contract or their registrations. The nonzero-Hessian branch remains with its original owner. No proof body, new claim, native run, mount or lock operation was made.

* Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Hessian and finite-order charts use `Analysis/Calculus/ContDiff/FTaylorSeries.lean:949`, `ContDiff/Defs.lean:907,1035`, `ContDiff/Comp.lean:500`, `FDeriv/CompCLM.lean:143`, `ContDiff/RCLike.lean:61`, `Analysis/Calculus/Implicit.lean:144,171,178,321,350–376`, `ContDiff/Operations.lean:888` and `Topology/OpenPartialHomeomorph/Basic.lean:85–96`.
* At the same pin, coordinate identification uses `Topology/Algebra/Module/FiniteDimension.lean:426`. The null-image theorem and its section parameters are in `MeasureTheory/Function/Jacobian.lean:99–101,248,645–653`. Determinant calculation uses `Topology/Algebra/Module/Determinant.lean:23` and `LinearAlgebra/Determinant.lean:267–273`.
* globalEmbedding pin `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, `GlobalEmbedding/Paper/RegularLevelLocalGraph.lean:27–116` and `GlobalEmbedding/Paper/AvoidanceCountableLocalNull.lean:21–38`. B10's existing `EqualDimRegularZeros.lean:108` also uses the same arbitrary-set Jacobian theorem. TB10.N01.C5 concerns a buffered nonzero vertical derivative and a pushforward law. Its contract is independent of this zero-derivative image calculation.
