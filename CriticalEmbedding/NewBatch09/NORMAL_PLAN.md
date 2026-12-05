# Genuine normal strain: complete tensor jets

This plan precedes implementation. Intake checked main
`3c062c7457e72334ad54216eae6aaa8e7902a554` and all 228 Issue #1 comments
through 7442683587. The 181 new SignedPencils files at that head were copied
with exact Git blob verification. No existing Lean source changed. All new
sources below remain inside the sole B09 namespace, separate from the frozen
Gram/atlas packages and the queued material-chart adapter.

The source is pinned TeX 2575–2585, 3057–3069 and 3529–3540. The objective is
the stated loss of one derivative on a genuine normal field in the comparison
linear strain. This is not the construction of that normal field, a symbol
inverse, Q04, or the elimination of the original history cross term.

## Reuse and nonoverlap

`Installation.NormalStrain.mixed_terms_hessian` already proves the exact two
ordered mixed terms in each pair of tangent directions, for real Euclidean
source and target and normality on a true neighborhood. Its modulated and
finite-sum extensions retain the full quadratic Gram. Those facts are reused.
`ShapeOperator.pairHessian` has the desired operator formula but is private;
the new public operator uses the same Mathlib `precompR` twice and `innerSL`.
No inaccessible private generated name or duplicated coordinate proof is used.

The existing `DonorGramJets.total_gram_jets` controls a quadratic Gram;
DonorJets and NativeCircleRowJets provide specific-wave scalar-slot bounds.
The new result concerns an arbitrary genuine normal field and the complete
bilinear-operator-valued tensor in every order. Original PhysicalHistoryCross
and the B08 packet bounds remain the providers for the unstructured historical
velocity cross. They do not have a genuine-normal premise that would permit
the derivative reduction here.

## Frozen leaves and ownership

| Leaf | File and owner | Exact input and output |
|---|---|---|
| B09.NS1 | `Normal/HessianPair.lean`, reuse/bridge | Define `normalHessianPair : H →L[ℝ] (X →L[ℝ] X →L[ℝ] H) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ`, evaluation equal to inner(z,Q(v,w)), and operator norm at most one. X is a real normed space and H a real inner-product space. |
| B09.NS2 | `Normal/NormalStrainJets.lean`, proof | On open O in E n, define the sum of the two actual ordered differential Grams, prove its whole-field EqOn with −2 times NS1 applied to N and the true Hessian of F, and derive every-order full operator-norm and weighted jet bounds. |
| B09.NS3 | `Normal/ChartNormalStrain.lean`, coordinator | For the same actual manifold maps F and N in a true maximal chart, transport genuine `normalSpace F` membership to the coordinate normality condition. Reuse the actual `chartTensorField_metricCrossTerm_eqOn` and `linearStrain` definitions to obtain the full chart-tensor jet bound with factor 2*abs(μ⁻¹). |
| B09.NS4 | `Normal/Checks.lean`, independent audit | Exact public signatures, complete axiom queries, the sign and factor two, neighborhood normality, and the retained quadratic/historical terms. |

The same three direct agents remain; no new team, descendant, branch or
scheduled job is introduced. The root owns the single finite build queue and
CAS publication. Each source must pass real compilation before it is counted.

## NS2 mathematical contract

The normal mixed tensor is

```text
normalMixedTensor F N x =
  orderedGram (fderiv ℝ F x) (fderiv ℝ N x) +
  orderedGram (fderiv ℝ N x) (fderiv ℝ F x).
```

Normality is `∀ y ∈ O, N y ∈ (range (fderiv ℝ F y))ᗮ`. For the EqOn identity
F is C² on O and N is differentiable there. For the order k estimate, F is
C^(k+2) and N is C^(max 1 k) on O. In particular k=0 still needs local
differentiability of N to differentiate the normality constraint. No separate
derivative constraint on N is assumed.

At x in O the complete tensor norm satisfies

```text
‖D^k normalMixedTensor(F,N)(x)‖ ≤
  2 * ∑_{d=0}^k choose(k,d) * ‖D^d N(x)‖ * ‖D^(k-d+2) F(x)‖.
```

For δ≥0 the weighted version places δ^k on the left, δ^d on N's jet and
δ^(k-d) on F's jet. Thus the largest priced derivative of N is k, not k+1.
Use the existing continuous bilinear derivative bound, actual EqOn derivative
congruence on the open set, and `norm_iteratedFDeriv_fderiv` twice. This is a
proof for the whole operator; estimates for a selected basis alone are not
substituted for it.

## Actual chart application and limitations

NS3 keeps `O ⊆ e.target`, the same two smooth global maps, and N's true
normal-space membership at e.symm(y) for every y in O. The identity
`fderiv_chart_repr_apply` sends each coordinate derivative into the actual
mfderiv image; it does not require a new global frame or parallelizability.
The existing `linearStrain μ F N` is μ⁻¹ times the complete metricCrossTerm,
so the norm price is exactly 2*abs(μ⁻¹) times the NS2 sum.

The true tensor from the unsmoothed history still includes
`metricCrossTerm (W-S_b W) N`, which generally needs derivatives of N through
k+1. Its quadratic self-Gram also remains. Neither term vanishes merely
because N is normal to the comparison map. The raw Hessian/μ price is not
claimed uniformly bounded in Q04; that requires the genuine normalized shape
tables supplied by the original geometric producers. This package neither
assumes such a uniform bound invisibly nor claims it as a consequence.
