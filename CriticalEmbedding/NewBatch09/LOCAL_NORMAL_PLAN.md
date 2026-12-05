# Local immersion regularity and a weighted initial normal-strain bound

This graph precedes implementation. Main is the fully read-back B09 publication
`4c15bdc83fef604e1c24cfa37496c17e6ca54516`. All 260 Issue #1 comments
through 7443202285 have been checked. The sole write boundary is unchanged.
NS1–4 and PN1–4 remain separately under actual kernel verification; the graph
below does not change their frozen eight source files.

## Existing producers and nonoverlap

The pinned export `GlobalEmbedding.Paper.smooth_normed_frame_normal_projection`
already proves finite-order smoothness of the actual normal starProjection
from the same finite-order family A and its pointwise injectivity on the set.
Take A to be the actual derivative of F. Two applications of
`ContDiffOn.fderiv_of_isOpen`, then the existing continuous bilinear compL,
give the actual `Installation.nativeSecondFormArray F` regularity.
No new projection construction, inverse, or rank theorem is required.

The published InitialShapeRadius and its other consumers use global smooth
immersions and compact material sets. Source and claim review found no
existing finite-order local derivative-injectivity conclusion for this exact
array. The original producers of uniform shape prices, normal fields,
first-jet lower bounds, actual Q04 estimates, and global immersions remain
with their owners.

## Four small leaves

| Node | File and owner | Input and output |
|---|---|---|
| B09.LN1 | `Normal/LocalShapeRegularity.lean`, reuse/bridge | Open O, F C^(k+2) there, actual fderiv F pointwise injective on O. Produce C^k of the actual projected array, using the pinned smooth normal-projection theorem. |
| B09.LN2 | `Normal/LocalNormalStrain.lean`, proof | Feed LN1 into PN2 to remove its separate shape-regularity premise. Prove both ordinary and nonnegative-weighted complete normal-strain jet bounds for the same locally immersed F and genuine normal N. |
| B09.LN3 | `Normal/InitialWeightedStrain.lean`, root | Consume the already-selected PN3 radius. For positive delta <= 1 and a true WeightedJetBound J delta O N B, bound the divided weighted order-k strain by 2^(k+1) epsilon B for every k <= J at the same compact observation point. |
| B09.LN4 | `Normal/LocalChecks.lean`, independent audit | Exact finite-order and quantifier signatures, all public axioms, the k=0 differentiability requirement, and the material-window/compact-observation distinction. |

LN1 -> LN2; PN3 + the existing WeightedJetBound and binomial sum -> LN3;
LN1/2/3 -> LN4. LN3 does not reselect an initial radius or reprove the shape
radius theorem. All new Lean remains unverified until the same root's finite
shared queue supplies actual complete successful evidence.

## Fixed public signatures

LN1:
```text
contDiffOn_nativeSecondFormArray_of_injective_fderiv
  F hO k (hF : ContDiffOn R (k+2) F O)
  (hi : forall x in O, Injective (fderiv R F x)) :
  ContDiffOn R k (nativeSecondFormArray F) O
```

LN2:
`normalMixedTensor_projected_jet_le_of_immersion` and
`normalMixedTensor_projected_weighted_jet_le_of_immersion` retain PN2's
actual normality on the whole open O and N C^(max 1 k). They price only
the actual projected array and derivatives of N up through k; they do not
derive any uniform numerical bound from injectivity alone.

LN3:
`exists_finite_native_initial_weighted_normal_strain_radius` takes exactly
the fixed immersion, finite material compact menu, positive mu and epsilon,
and grade J from PN3. It chooses s0 first, before i/s/c/y/O, delta, B, N or k.
It then requires the same true chart-domain map for O, actual normality on O,
N C^(max 1 J), and the original WeightedJetBound J delta O N B.
For k <= J and the same y in O with c+s*y in K_i:

```text
delta^k * ||D^k normalMixedTensor(nativePosition(F o e_i.symm,c,s),N)(y)|| / mu
  <= 2^(k+1) * epsilon * B.
```

The constant is obtained from delta^k <= delta^d when d <= k and delta <= 1,
the actual weighted N-jet table, and sum choose(k,d)=2^k. It has no hidden
N^(k+1) charge. The true historical cross and quadratic Gram are still separate.

## Required boundaries

Rank-changing F cannot supply LN1; actual derivative injectivity is explicit.
This is a local hypothesis, not a global frame, parallelizability condition,
or a uniform lower singular-value estimate. At k=0 the shape is continuous
under F C2 and the normal cancellation still requires N C1.

WeightedJetBound includes nonnegativity of B even on empty O, but supplies
neither normality nor differentiability. The condition delta <= 1 is needed
because PN3 paid unweighted shape derivatives before delta was selected.
The compact K_i only constrains the observation y, not every point of O.
The output is therefore pointwise on those observations, not an unjustified
WeightedJetBound on the whole O. Empty material menus remain allowed,
and the native center c need not lie in a chart target.

These are supplementary local and initial-data consumers. Their assumptions
do not become assumptions of Theorem 1. No endpoint, corrected increment or
uniform future-history shape producer is claimed.
