# Unused annular Schwartz weights for the actual cutoff coefficient

TeX 2620 sets `Y = (x-z)/d`. Lines 2722–2729 cut the final covector on a larger ball about its surviving anchor, spend unused Schwartz weights on differentiated cutoffs and reconstruct the normal with the incoming compact forcing. Lines 2733–2736 distinguish the derivative scale from the envelope width. The source is `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

The proposed file `CriticalEmbedding/NewBatch08/ForcingSupportedCutoffAnnulus.lean` imports the verified `ForcingSupportedCutoffJets` and `PacketWeights`, both in this team's public namespace. This plan reserves no source on its own. It proposes two public declarations. The reuse agent will await registration before creating a Lean source.

## Derivative support from a literal ball plateau

```lean
theorem packetWeight_ge_plateauRadius_of_mem_tsupport_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} (hO : IsOpen O) (χ : E → ℝ) (p : E) (radius : ℝ)
    {d : ℝ} (hd : 0 < d) (hball : ∀ y ∈ O ∩ Metric.ball p radius, χ y = 1)
    {x : E} (hx : x ∈ O) (hderiv : x ∈ tsupport (fderiv ℝ χ)) :
    1 + radius / d ≤ packetWeight d x p
```

The support set is closed topological support, so boundary points are included. If such an `x` were in the ball, the open intersection with `O` would give `χ =ᶠ[𝓝 x] fun _ ↦ 1`. Applying `Filter.EventuallyEq.fderiv` gives `fderiv ℝ χ =ᶠ[𝓝 x] 0`, which contradicts `hderiv` by `notMem_tsupport_iff_eventuallyEq`. Thus `radius ≤ ‖x-p‖`. Positivity of `d` and the actual definition `packetWeight d x p = 1 + ‖x-p‖/d` give the result. The conclusion remains valid for nonpositive radius; the endpoint below uses `0 ≤ radius` to obtain a positive reserve.

## Whole-window finite jets with residual weights

Use the same typeclasses as W8j. `k` is derivative order, `K` is the number of weight powers retained and `N` counts the unused powers. `d > 0` sets the packet radius; the subtype `r` is the independent positive derivative width. `U ⊆ O` is arbitrary. All regularity of the priced operator fields, cutoff and covector lives on the open set `O`. Only pricing on `U ∩ tsupport (fderiv ℝ χ)` is requested. The forcing is supported inside the ball plateau; no smoothness or numerical bound for the forcing is assumed.

The following full header uses a literal `let F` for the actual moving-chart commutator. The output weights multiply the norm *after* taking the ordinary derivative. No derivative of the nonsmooth norm in `packetWeight` is taken.

```lean
theorem projectedCovectorCoefficient_cutoff_annulus_jets
    (H : E → S ≃L[ℝ] StrongDual ℝ S) (B : E → S →L[ℝ] W)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare E) (j : E → S ≃ₗ[ℝ] SymmetricSquare E)
    (P : E → V) (c : E → StrongDual ℝ E) (T : E → StrongDual ℝ S) (χ : E → ℝ)
    (k K N : ℕ) (r : {t : ℝ // 0 < t}) {O U : Set E} (hO : IsOpen O) (hU : U ⊆ O)
    (p : E) (radius : ℝ) (hradius : 0 ≤ radius) (d : ℝ) (hd : 0 < d)
    (hball : ∀ y ∈ O ∩ Metric.ball p radius, χ y = 1)
    (hforcing : tsupport T ⊆ O ∩ Metric.ball p radius)
    (hP : ∀ x ∈ O, ContDiffAt ℝ 2 P x)
    (hinj : ∀ x ∈ O, Function.Injective (fderiv ℝ P x))
    (hc₁ : ∀ x ∈ O, DifferentiableAt ℝ c x) (hcO : ContDiffOn ℝ k c O)
    {AR AJ Ac Aχ : ℝ} (hAc : 0 ≤ Ac)
    (hR : JetBudget k r O (U ∩ tsupport (fderiv ℝ χ))
      (fun x ↦ metricRowRightInverse (H x) (B x)) AR)
    (hJ : JetBudget k r O (U ∩ tsupport (fderiv ℝ χ))
      (fun x ↦ relativeStressChart j₀ (j x)) AJ)
    (hχ : JetBudget (k+1) r O (U ∩ tsupport (fderiv ℝ χ)) χ Aχ)
    (hc : ∀ i ≤ k, ∀ x ∈ U ∩ tsupport (fderiv ℝ χ),
      packetWeight d x p ^ (K+N) * ((r : ℝ)^i * ‖iteratedFDeriv ℝ i c x‖) ≤ Ac) :
    let F := fun x ↦ projectedCovectorCoefficient (H x) (B x) (j x) P
      (fun y ↦ χ y • c y) (T x) x -
      χ x • projectedCovectorCoefficient (H x) (B x) (j x) P c (T x) x
    ContDiffOn ℝ k F O ∧ ∀ i ≤ k, ∀ x ∈ U,
      packetWeight d x p ^ K * ((r : ℝ)^i * ‖iteratedFDeriv ℝ i F x‖) ≤
        ((8 : ℝ)^k * ‖contractionKernelCovectorOperator j₀.toLinearMap‖ *
          AR * AJ * Ac * (Aχ / (r : ℝ))) / (1 + radius/d)^N
```

Taking `K=0` gives a uniform finite weighted-width jet table over `U`. Taking `N=0` preserves all input weight powers. The case `radius=0` gives reserve one; the hypotheses then force the forcing to vanish. For `radius/d = C*h^(-ν)` with `C>0`, the explicit reserve implies the paper's bound `C^(-N)h^(Nν)` whenever `h>0`. This latter scalar substitution is an interpretation of the displayed estimate. The proposed Lean source does not assert that a geometric cutoff, profile or inverse exists.

## Proof on the two regions

1. `hball` and `hforcing` imply the exact forcing plateau of W8s and W8j. On the annulus `U ∩ tsupport (fderiv ℝ χ)`, the actual input bound `hc` and `1 ≤ packetWeight` give an ordinary W8j input budget `Ac`. W8j then gives `ContDiffOn ℝ k F O`, even if the annulus or `U` is empty. The numerical cap `hAc` also covers this empty case.
2. At each `x` in that annulus, set `w = packetWeight d x p`. It is strictly positive. Restrict the existing `R,J,χ` budgets to `{x}` and give the covector the cap `Ac/w^(K+N)` there. This is a consequence of `hc`, with no desired bound for `F` supplied. Applying W8j to `{x}` retains the common derivatives on the full open `O`. Multiply the output by `w^K`. The first theorem, positivity and `w^(K+N)=w^K*w^N` give the remaining divisor `(1+radius/d)^N`. This step retains the requested `K` output weights while spending exactly `N` powers from the raw covector table.
3. At each `x ∈ U` outside `tsupport (fderiv ℝ χ)`, the true derivative field is zero on a neighborhood of `x`. Intersect that neighborhood with `O`. At every point of this new neighborhood the W8s support identity gives `F=0`, as `mixedStressCovector` is linear in the cutoff covector. Thus `F =ᶠ[𝓝 x] 0`. Transport **all** ordinary derivatives using `Filter.EventuallyEq.iteratedFDeriv` before applying the pointwise norm bound. Vanishing at a single observation point would not suffice.

## Existing results and ownership

`ForcingSupportedCutoffJets.lean` strictly compiled with source SHA256 `87fd435348d9023f90fbea5f65dca9850dc641d2056e46dcdf6df62273259850`. Its only finite-jet endpoint handles the full moving `H,B,j`; the new endpoint calls that public theorem on an actual domain and singleton windows. W8s supplies the exact cutoff commutator throughout the open buffer, and `PacketWeights.lean` supplies positivity and the explicit physical packet weight. Existing W6c `observationCutoff_velocity_tail_le` treats `fderiv` of an outer scalar-modulated packet. Its ball test is a useful precedent, while its conclusion prices a different geometric operation from the covector-before-normal solve here.

The physical normalized row, its normal Riesz interpretation and the `EA` placement remain with original Q01.02 and B09's coefficient owners. The actual `c` Schwartz input here is restricted to the differentiated cutoff support, and its construction for the Gaussian/carrier parametrix remains upstream. No chart transport, shape coefficient, inverse or phase solver is duplicated. The local complete inventory was compared to main `c3d6c9fa51784459d99e52f9c9dc6fd025bea538`: all 60 changed Lean and Markdown files since `eba67350` were fetched at the pinned head and checked for a competing covector-annulus endpoint. Root retains responsibility for the live Issue claim check.
