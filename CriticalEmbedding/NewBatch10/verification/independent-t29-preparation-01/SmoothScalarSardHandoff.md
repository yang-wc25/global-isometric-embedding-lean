# Scalar excess-one Sard handoff for a smooth open domain

**Conclusion.** In the scalar plane-to-line base of the open-domain smooth Sard argument, the same candidate flat-image theorem can be used twice, with two different source spaces. On the twice-flat subset use order two on the original two-dimensional E. At each nonzero-Hessian critical point restrict to the Hessian-selected regular curve and use order one on the graph's one-dimensional kernel K. The latter application is conditional on native acceptance of T29. It requires neither a parameter perturbation nor any measure on K. No new Lean declaration or proof body is produced by this report.

## A caller's target with no supplied chart or regular direction

Let F denote the actual normed finite-product target `Fin 1 → ℝ`. A text-level consumer contract, written without assigning a public name, is

```lean
{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
(hE : Module.finrank ℝ E = 2) {U R : Set E} (hU : IsOpen U)
(f : E → (Fin 1 → ℝ)) (hf : ContDiffOn ℝ ∞ f U)
(hR : R ⊆ {x | x ∈ U ∧ fderiv ℝ f x = 0}) :
MeasureTheory.volume (f '' R) = 0
```

Here R is any subset; in particular the full critical set on U can be used. With target F of dimension one, a linear differential fails to be onto precisely when it is zero. A nonzero value c of the differential has c 0 ≠ 0; every w:F is the multiple (w 0 / c 0) • c. No measurability, compactness, orientation, globally selected Hessian direction, fixed regular-level chart, injective chart Jacobian or parameter-family premise belongs in this contract. If f is itself an externally fixed slice of a family, this statement handles that same slice. It does not assert a simultaneous choice for uncountably many external parameters.

## Two branches, with the actual interfaces

1. **Split R at derivative order two.** Put R₀ = {y∈R | D²f(y)=0} and R₁ = {y∈R | D²f(y)≠0}, where D² means `iteratedFDeriv ℝ 2 f y`. Their union is R. On R₀ apply the proposed `CriticalEmbedding.NewBatch10.volume_image_eq_zero_of_iteratedFDeriv_eq_zero` to the same f and set, with m=1, k=2 and 2<3. Smoothness on open U gives ambient C³ at every point of R₀. For j=1, `norm_iteratedFDeriv_one` at FTaylorSeries:944 and Df(y)=0 supply the zero multilinear map; for j=2, membership does so. These are exactly the two required positive orders. The conclusion is the outer-measure value on f '' R₀.

2. **Pick the Hessian witness only at a fixed x∈R₁.** Extensionality for the nonzero continuous multilinear map D²f(x) gives m₀:Fin 2→E with D²f(x)(m₀) ≠ 0. Set u=m₀ 0 and v=m₀ 1. `iteratedFDeriv_two_apply` (FTaylorSeries:949) gives the precise slot order
   `D²f(x)(m₀) = D(Df)(x)(u)(v)`.
   Freeze v here; set h(y)=Df(y)(v), valued in F. In `contDiffOn_infty_iff_fderiv_of_isOpen` (ContDiff/Defs:898) the derivative term gives Df smooth on U; `ContDiffOn.clm_apply` (ContDiff/Comp:500) applies it to the constant v. At x, `fderiv_clm_apply` (FDeriv/CompCLM:143) gives Dh(x)(u)=D(Df)(x)(u)(v): the derivative of the constant-vector argument vanishes. This is nonzero. Since F is one-dimensional, the multiple above shows Dh(x) is surjective; for a prescribed w, use (w 0 / (Dh(x)(u)) 0) • u as preimage. Membership in R gives h(x)=0, and the same fixed h vanishes on **all** R. The witnesses u,v may change with x. No assertion of Hessian nonvanishing throughout a whole ball is needed.

3. **Use the upstream graph at this x, h and U.** The full effective input of `GlobalEmbedding.Paper.regular_level_local_graph` (RegularLevelLocalGraph:27–40) consists of finite-dimensional real normed additive groups E,F, an open U, h:E→F smooth on U, x∈U, h(x)=0 and surjectivity of its actual Fréchet derivative Dh(x). It returns the rank identity
   `finrank ℝ K + finrank ℝ F = finrank ℝ E`, with **K=(fderiv ℝ h x).ker**. It also returns V:Set E, W:Set K, g:K→E, and all of `IsOpen V`, `x∈V`, `V⊆U`, `IsOpen W`, `0∈W`, `ContDiffOn ℝ ∞ g W`, and `g '' W = V ∩ h ⁻¹' {0}`. Instantiating `Module.finrank_fin_fun ℝ` at Fin 1 gives finrank F=1, hence finrank K=1. This K is the kernel of Dh(x), not the kernel of Df(x); the latter would have dimension two at this critical point. The theorem's public conclusion contains no equation g(0)=x and none is needed.

4. **Transport exactly the original subset.** Define B=W∩g⁻¹'R₁ and q=f∘g on all K. For y∈R₁∩V, h(y)=0, so the graph equality supplies some t∈W with g(t)=y. This same t lies in B. Conversely, for t∈B, g(t)∈R₁ and g(t)∈g '' W⊆V. Therefore
   `g '' B = R₁ ∩ V` and `q '' B = f '' (R₁ ∩ V)`.
   The equality is set-theoretic; injectivity of g, a measurable parameterization, a canonical witness and closedness of R₁ do not enter. Taking the entire curve W would not be justified: for f(s,t)=s²+t³ and h=2s, Df vanishes at the origin but f on the line s=0 is t³.

5. **Apply T29 to K and the restricted source set.** If t∈B, t∈W and g(t)∈R₁⊆U. The two open neighborhoods W and U turn the smooth-within statements into ambient `ContDiffAt` statements at t and g(t). Composition gives q ambient C² at t. The actual chain rule `fderiv_comp` (FDeriv/Comp:176) says Dq(t)=Df(g(t))∘Dg(t)=0. Order-one multilinear vanishing follows as in step 1. Use the identical T29 theorem with E:=K, f:=q, s:=B, m=1, k=1 and rank K=1<2. It yields volume(q '' B)=0. W and g depend on x but the measure always remains the same volume on F.

6. **Glue without measurability.** The preceding construction gives precisely
   `∀ x ∈ R₁, ∃ V, IsOpen V ∧ x ∈ V ∧ volume (f '' (R₁ ∩ V)) = 0`.
   Use `GlobalEmbedding.Paper.avoidance_image_null_of_locally_null` (AvoidanceCountableLocalNull:21–38) with X:=E, Z:=F, μ:=volume, R:=R₁ and this f. Its only topological/measure classes are `TopologicalSpace X`, `SecondCountableTopology X`, `MeasurableSpace Z`. The source is second countable by `FiniteDimensional.proper_real` and `secondCountable_of_proper`. The proof extracts a countable subcover of the arbitrary subset R₁ via `HereditarilyLindelofSpace.isLindelof` and `elim_countable_subcover`, then applies `measure_mono_null` and `measure_biUnion_null_iff`. It never requires R₁, its image or the chart slices to be measurable. Finally image distributes over the finite union R₀∪R₁, so subadditivity gives volume(f '' R)=0. The empty-set cases use the same universal local premise vacuously.

## Finite regularity and ownership

For an original f of class C³, the chosen h generally has only C² regularity. The smooth-only graph theorem above cannot itself be specialized to that hypothesis. A separately justified finite-order C² implicit chart would suffice for step 5 on the nonzero-Hessian locus. For original f only C², a C¹ graph gives a C¹ restriction q, with no supplied ambient C² regularity; the same k=1 T29 call on q is then unavailable. A one-dimensional differentiable critical-image-null argument remains possible on this branch: identify K and F via a continuous linear equivalence and apply `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` (Jacobian:645) to the endomorphism on the pulled-back subset, using the zero within derivative there. The twice-flat R₀ endpoint for only C² also needs its own estimate; the two uses of T29 above do not prove that finite-regularity theorem. T26's actual smooth equal-dimensional public hypothesis is unchanged.

The documented T29 registration 7464026573 reserves the nonzero-Hessian curve branch and positive-rank induction for their original owners. Renewal 7464428601 and archive notice 7464606231 explicitly retain an API/reuse audit only. The candidate caller statement above gives no new public name. Using the above as a local argument in an already-owned caller can stay in that caller's existing scope. Adding a public B10 theorem or undertaking the excluded branch would require release/agreement of the original scope and a separate registration. No new ledger census, remote action, claim, Lean execution or lock operation was performed here.

## Fixed source identities

Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`; globalEmbedding pin `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The cited files were read locally.

- `GlobalEmbedding/Paper/RegularLevelLocalGraph.lean` — Git blob `47549bd8825463e0667aebfefadf76709de97932`.
- `GlobalEmbedding/Paper/AvoidanceCountableLocalNull.lean` — Git blob `291e193832e830dfc57b9943dcad15858c0ea080`.
- `Mathlib/Analysis/Calculus/ContDiff/Defs.lean` — Git blob `c589e5644a4a5d3317e398c306ec04bea45041fd`.
- `Mathlib/Analysis/Calculus/ContDiff/Comp.lean` — Git blob `e6c0c59e63096669d9f85c48ec8e52c43624d987`.
- `Mathlib/Analysis/Calculus/ContDiff/FTaylorSeries.lean` — Git blob `992f465e952bbf3a7d723f3421e210b6bc1fd891`.
- `Mathlib/Analysis/Calculus/FDeriv/CompCLM.lean` — Git blob `6c8da1e83ab3c16724395d878ad1cfb8d1c2d2f0`.
- `Mathlib/Analysis/Calculus/FDeriv/Comp.lean` — Git blob `c9148360ef7e4d811b131e05f6f34e299f4333da`.
- `Mathlib/MeasureTheory/Function/Jacobian.lean` — Git blob `31b6014f2af1bf819e84799e91261cccbc9ef01c`.
