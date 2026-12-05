# The cutoff before normal reconstruction

This is an interface and ownership review. It adds no Lean declaration.
The source manuscript is pinned at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
file blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.

## The two operations in the manuscript

At TeX 2511–2532 the comparison is the actual immersion
$\bar F=F_*+\mu S_bW$. The paper fixes one metric on symmetric tensors.
Its normalized row is $\mathcal B=AE^t\mathrm{II}(\bar F)/\mu$, with true
normal frame $E$ and positive strength multiplier $A$. Its tangential
lift is $J=d\bar F\,\bar g^{-1}$. At 2575–2589 the normal coefficient for
forcing $T$ is $e_T(c)=(\mathcal B^t)^+(\operatorname{sym}\nabla c-T/2)$.
The physical placement is $\mu Jc+EAe_T(c)$.

At 2722–2729 and 2962–2966 the covector is cut and the normal is then
reconstructed with the original compact forcing. At 2784–2785 the
primary uses this order with zero forcing. At each point the resulting
difference is

$$
e_T(\chi c)-\chi e_T(c)
  =(\mathcal B^t)^+\left(d\chi\odot c+\tfrac{\chi-1}{2}T\right).
$$

The last forcing term vanishes when the cutoff is one on the support of
the original forcing. The differentiated-cutoff term remains. Multiplying
an already reconstructed physical position by the scalar omits that
normal term.

At 3019–3024 the paper places tensors in a common observation bundle
and permits fixed outer observation cutoffs in the integrals, with
Gaussian error on the differentiated-cutoff region. That statement does
not identify the outer factor as a scalar applied to a reconstructed
position. A W6c-style estimate for a prescribed scalar times a given
position has separate inputs.

## Available actual operators

| Source | Usable declaration and scope |
| --- | --- |
| `Installation/TangentPrimitive.lean`, lines 24, 32, 51 and 62 | `coefficient P c` uses `dualTangentLift (fderiv ℝ P y) (c y)`. `coefficient_pair` and `coefficient_derivative_pair` give actual tangential and differentiated pairings. The latter gives $(D c[v])(w)-\langle D^2P[v,w],J_Pc\rangle$ for $P$ of class $C^2$ at the point, injective $DP$, and differentiable $c$. `coefficient_differentiableAt` supplies the regularity of the same lift. |
| Pinned Mathlib, `Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean`, lines 92–100 | `IsCovariantDerivativeOn.leibniz` gives $\nabla(\chi c)=\chi\nabla c+(d\chi).\mathrm{smulRight}(c)$ for a specified actual connection and differentiable sections. Specialization requires identifying the cotangent connection of the given comparison. |
| Pinned parallelizable export, `GlobalEmbedding.Paper.SymmetricBilinearDescend`, `SymmetricBilinearDescendEvaluation` and `SymmetricBilinearDescendUnique` | `symmetricBilinearDescend`, `symmetricBilinearDescend_product`, and `symmetricBilinearDescend_unique` descend a symmetric bilinear reading to the existing exact stress quotient. Finite dimensionality converts the resulting linear functional on a model stress fiber to a continuous one. |
| `Foundations/Phase1/WeightedPhysicalReading.lean`, line 25 | `mixedStressCovector j ξ c` is the existing symmetric mixed covector reading on the full stress model. Evaluation on the quotient class of a product $v,w$ gives $(\xi(v)c(w)+\xi(w)c(v))/2$. |
| `Foundations/Phase1/MetricProjection.lean`, lines 171–174, and `CovectorReading.lean`, lines 26–44 | `metricRowCoefficient H B l = l.comp (metricRowRightInverse H B)` applies the concrete weighted row inverse to any stress functional. To assert that its composition with B equals all of l, `metricRowCoefficient_comp` requires a positive stress metric, a surjective row, and $l$ zero on $\ker B$. An arbitrary input forcing need not satisfy the last hypothesis. |
| `Foundations/Phase1/StressMetric.lean`, line 133, and `TrueFormBundle.lean`, line 83 | `stressMetricFlat g x` is one concrete stress Riesz map. `stressTrueSecondFormNormal F hF x` is a genuine second-form row with range in the normal space. Identifying these with the metric chosen for the computation and the normalized row additionally requires the actual positive $A$, normal frame $E$, and $\mu$. |

The project source and manifest use the public parallelizable export at
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

## A pointwise bridge and the remaining producer

In one real chart, define the stress reading $L_P(c)$ by descending
the symmetrization of the actual map
$(v,w)\mapsto\langle DP(v),D(J_Pc)(w)\rangle$. This is bilinear in the
two tangent slots. Linearity of the existing lift in $c$, its actual
tangent pairing, and the native scalar-product derivative give

$$
L_P(\chi c)-\chi L_P(c)=
   \operatorname{mixedStressCovector}(j,d\chi,c).
$$

The proof checks this on symmetric products and uses uniqueness of descent.
For any fixed row and stress metric, applying the **same**
`metricRowCoefficient H B` to $L_P(c)-T/2$ yields the displayed
coefficient difference with the original $T$. This gives a testable
real covector coefficient. Identifying that covector with the physical
normal vector requires the normal Riesz identification and the original
frame and strength. The arbitrary-input coefficient equation does not
need the forcing to annihilate the kernel.

Original Correction `Phase1/PROOF_BLUEPRINT.md`, Q01.01–02, explicitly
assigns the normalized physical shape-adjoint solve, strain, residual
and projected normal to that group. Q01.06 and Q02.01 also own the
actual covector cutoff and its estimates in the constructed pure and
primary responses. A complementary pointwise cutoff commutator would
need a separate narrow claim. Its conclusion would not supply the
uniform inverse derivative bounds, chart agreement, complex amplitudes,
Gaussian tail estimates or full finite response.

The Issue #1 inventory at this review contained 255 comments through
7443125081. The B08 cutoff claim 7442387946 concerns a scalar on an
already given observation position; 7442470394 and 7442999049 concern
weighted sampled self-pair diagonals and their actual finite intensities.
B09's five recent `Transfer/*.lean` additions read back at main
`4c15bdc83fef604e1c24cfa37496c17e6ca54516` treat residual and material
chart prices. The reviewed sources contain no compiled general physical
$e_T(\chi c)-\chi e_T(c)$ identity. These findings leave the original
physical response and reconstruction ownership intact.

## Independent mathematical check on a circle arc

Take the unit-speed immersion \(P(t)=(\cos t,\sin t)\) on an interval
about zero. Its unit tangent is \(P'(t)=(-\sin t,\cos t)\), and its
inward unit normal is \(E(t)=P''(t)=(-\cos t,-\sin t)\). The induced
metric is \(dt^2\), so \(J(\alpha\,dt)=\alpha P'\) and
\(\mathrm{II}(\partial_t,\partial_t)=E\). Set the strength \(A=1\) and
the scale \(\mu=1\). In the unit stress and normal frames, with their
usual real Riesz identifications, the actual row is

\[
\mathcal B=A E^t\mathrm{II}/\mu=1,\qquad (\mathcal B^t)^+=1.
\]

Let \(c=dt\) and keep the forcing \(T=0\). Since \(t\) is arclength,
\(\operatorname{sym}\nabla c=0\). The coefficient and displacement
from TeX 2575–2589 are therefore

\[
e(c,0)=(\mathcal B^t)^+(\operatorname{sym}\nabla c-T/2)=0,
\qquad V(c,0)=\mu Jc+EAe(c,0)=P'.
\]

Choose a smooth cutoff \(0\leq\chi\leq1\) with transition germ
\(\chi(t)=1/2+t\) near zero. Such a transition is obtained by integrating
an even, nonnegative smooth bump that is constant and positive near
zero, normalizing its integral to one, and rescaling its argument.
Multiplication by a second cutoff supported on the arc and equal to
one around the transition preserves this germ and gives compact support.
For the cut covector, \(\operatorname{sym}\nabla(\chi\,dt)=
\chi'\,dt\otimes dt\). Reconstructing with the same \(T=0\) and the
same physical row gives \(e(\chi c,0)=\chi'\) and

\[
V(\chi c,0)=\chi P'+\chi' E,\qquad \chi V(c,0)=\chi P'.
\]

At \(t=0\), the two actual vectors are \((-1,1/2)\) and \((0,1/2)\).
Their difference is \(E(0)=(-1,0)\). Both calculations use identical
normal placement, strength and scale. The discrepancy comes from the
derivative of the cutoff in the covector before reconstruction.

This local immersion calculation checks the order of the two operations.
It supplies no counterexample to the high-dimensional embedding theorem.
It is a written mathematical check, with the seven W8 Lean declarations
listed separately in the cutoff plan.
