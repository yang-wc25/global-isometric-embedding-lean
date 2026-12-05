# B04.K3: actual homogeneous Hardy projections

This plan precedes implementation of `DegreeProjections.lean`. It refines the
completed-space step at fixed TeX lines 1753–1763. It does not take original
window 6's Fredholm/index producer or B03's exterior-trace work.

Reuse `finiteDiagonal` and `finiteDimensional_range_finiteDiagonal` from H3a,
and `finite_degree_le`, `degree_raise`, `hardyShift_single`, and the actual
adjoints from H1b. The DAG is `(H1b,H3a) -> K3`; K3 has no dependence on an
assumed Koszul harmonic decomposition.

For every natural `m,k`, construct the actual finite set
`{α : HardyIndex m | degree α = k}`. Define `hardyDegreeProjection m k`
as `finiteDiagonal (fun _ => 1)` on that set, with type
`HardySpace m →L[ℂ] HardySpace m`. Required exact statements are:

```text
P_k x α = if degree α = k then x α else 0
FiniteDimensional ℂ P_k.toLinearMap.range
P_k.adjoint = P_k
P_k.comp P_l = if k = l then P_k else 0
(∀ k, P_k x = 0) ↔ x = 0
P_(k+1).comp S_j = S_j.comp P_k
P_k.comp S_j.adjoint = S_j.adjoint.comp P_(k+1)
P_0.comp S_j = 0
S_j.adjoint.comp P_0 = 0
```

All statements concern the actual complete coefficient Hilbert space,
including `m=0` where only the degree-zero layer exists. The last four use
`j : Fin m`, which supplies positivity when a coordinate is present.
Finite-dimensionality and projection formulas must be produced, not added as
hypotheses. The common-kernel detection follows from actual coordinates and
does not assume convergence of a formal infinite sum of projections.

The finite complex exterior Hilbert factor, total holomorphic-plus-exterior
degree projections, their invariance under the same actual Koszul operator,
and the harmonic-kernel computation remain separate open edges. In particular,
a finite sup-norm product of Hardy spaces is not silently identified with a
Hilbert orthogonal sum. K3 is added to a separate verification packet after
its source and full axiom trace have actually passed.

## K3b: strong finite-degree exhaustion

Root refines K3 in `DegreeCompletion.lean`. Define the actual cutoff
`finiteDiagonal 1 (finite_degree_le K).toFinset`. Prove its pointwise
formula, equality to `∑ k ∈ Finset.range (K+1), P_k`, and convergence of
its value on each actual `x : HardySpace m` to x. Reuse the genuine
`lp.hasSum_single` and the monotone cofinal finite degree sets. This is
strong convergence on each vector, never operator-norm convergence. The
complete coefficient space and m=0 are retained. K3b depends only on K3
and existing Mathlib finite-set filters; no Hilbert tensor or sphere unitary
is silently assumed.
