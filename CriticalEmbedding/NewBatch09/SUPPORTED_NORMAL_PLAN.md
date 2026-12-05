# Support and global Euclidean regularity of the same generated normal field

This graph is fixed before any of its five Lean files is created. Intake
read all 348 Issue #1 comments through 7444410132 and synchronized main
`c3d6c9fa51784459d99e52f9c9dc6fd025bea538`: all 141 foreign changes after
`239525aa85eddb4a3c1dcd0d220c53b2c5295433` match their immutable Git blobs.
No existing Lean source, B09 source, root, Lake file or pin changed.
Only `CriticalEmbedding/NewBatch09/` is writable. The original three direct
agents continue; root retains the single shared-lock compiler queue.

## Reuse and scope

IL's actual coefficient is already the displayed half Gram inverse of the
actual ordered-entry operator. At a zero forcing its value is zero by
linearity, even where that operator is not injective. No new inverse,
projection, cutoff or independently chosen extension is introduced.

Mathlib already proves `contMDiff_of_tsupport`, `contMDiff_iff_contDiff`,
`HasCompactSupport.of_isClosed_subset`, `fderiv_of_notMem_tsupport`, and
`support_iteratedFDeriv_subset`. The last theorem handles every derivative
order, including zero, without a regularity premise. Those exports, the
existing IL coefficient regularity and strain, and the original
`Installation.WeightedJetBound` are used directly.

B08 retains cutoff-before-reconstruction for its actual covector and
stress-metric inverse. Its derivative-of-cutoff terms are not deleted by
this graph. This graph concerns a forcing whose *closed support already
lies inside* one open Euclidean material window, and the same pointwise IL
formula on the whole Euclidean domain. It does not construct that forcing,
its actual image condition, a uniform singular-value reserve, an atlas
extension on the manifold, or Q04.

## Frozen DAG and sole file owners

| Node | Sole file / owner | Exact output |
|---|---|---|
| SP1 | `Normal/SupportedNormalField.lean` / reuse | Define the literal IL normal displacement; prove zero forcing gives zero coefficient and displacement, closed-support containment and compact-support transfer. |
| SP2 | `Normal/SupportedNormalRegularity.lean` / proof | Produce local and global regularity of that same field at arbitrary grade `k : ℕ∞ω`, using the actual local row, forcing and column regularities. |
| SP3 | `Normal/SupportedNormalStrain.lean` / root | Prove global normal membership and the full global normalized strain identity for that same field, with no regularity premise outside the supporting window. |
| SP4 | `Normal/SupportedNormalJets.lean` / root | Extend an existing local original weighted table for that same field to all Euclidean space at the identical numerical price. |
| SP5 | `Normal/SupportedNormalChecks.lean`, `SUPPORTED_NORMAL_AUDIT.md` / independent audit | All complete signatures, every public axiom query, zero forcing/empty window regressions, support and outside-window derivative boundaries. |

Edges: IL4 -> SP1; SP1 + IL regularity + Mathlib support smoothness -> SP2;
SP1 + IL strain + Mathlib derivative support -> SP3;
SP1 + Mathlib iterated-derivative support + original weighted definition -> SP4;
all actual declarations -> SP5. CB is not a dependency of this graph.

## Fixed SP1 signatures

Write `Form n := E n →L[ℝ] E n →L[ℝ] ℝ`. All statements have the actual
parameters `(μ : ℝ) (F : E n → E p) (U : Fin q → E n → E p)` and
`(W : E n → Form n)`, with unrestricted natural `n,p,q`.

```text
inImageNormalDisplacement μ F U W x :=
  ∑ i, (inImageNormalCoefficient μ F U W x) i • U i x

inImageNormalCoefficient_eq_zero_of_forcing_eq_zero ... x
  (hW : W x = 0) : inImageNormalCoefficient μ F U W x = 0

inImageNormalDisplacement_eq_zero_of_forcing_eq_zero ... x
  (hW : W x = 0) : inImageNormalDisplacement μ F U W x = 0

tsupport_inImageNormalDisplacement_subset ... :
  tsupport (inImageNormalDisplacement μ F U W) ⊆ tsupport W

hasCompactSupport_inImageNormalDisplacement ...
  (hW : HasCompactSupport W) :
  HasCompactSupport (inImageNormalDisplacement μ F U W)
```

No injectivity, image membership, regularity, positivity of μ, nonempty
dimension or prescribed coefficient table is assumed in SP1.

## Fixed SP2 signatures

`contDiffOn_inImageNormalDisplacement` has the above parameters, implicit
`O : Set (E n)` and `k : ℕ∞ω`, and inputs

```text
hrow : ∀ i, ContDiffOn ℝ k (normalizedNormalShapeRow μ F (U i)) O
hW   : ContDiffOn ℝ k W O
hU   : ∀ i, ContDiffOn ℝ k (U i) O
hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ F U x)
```

It concludes `ContDiffOn ℝ k (inImageNormalDisplacement μ F U W) O`.
Its local coefficient regularity is produced by IL, not supplied separately.

`contDiff_inImageNormalDisplacement_of_tsupport` has the same actual inputs,
with `hO : IsOpen O` and `hbuf : tsupport W ⊆ O` before the regularity inputs,
and concludes `ContDiff ℝ k (inImageNormalDisplacement μ F U W)`.
The closed-support inclusion is used with SP1 and the existing Mathlib
support-local smoothness theorem. No regularity or rank outside O is needed.

## Fixed SP3 signatures

`inImageNormalDisplacement_mem_normal` takes `hbuf : tsupport W ⊆ O` and

```text
hn : ∀ i, ∀ x ∈ O,
  U i x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ
```

and concludes, for every `x : E n`,

```text
inImageNormalDisplacement μ F U W x ∈
  (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.
```

`inImage_normal_strain_eq_of_tsupport` takes the exact inputs of the published
`inImage_normal_strain_eqOn` (open O, F C2 on O, actual columns differentiable
and genuinely normal on O, actual rows and W C1 on O, actual entry operator
injective on O, and entries W in that same operator's image on O), adding
only `hbuf : tsupport W ⊆ O`. It concludes the function equality

```text
(fun x => μ⁻¹ • normalMixedTensor F
  (inImageNormalDisplacement μ F U W) x) = (fun x => -W x).
```

Inside O this is the existing full two-slot IL identity. Outside O, the
same N vanishes on a neighborhood, so its actual derivative is zero by the
existing support theorem. F is not asserted to be globally smooth, and the
statement does not require or infer that fact.

## Fixed SP4 signature

`inImageNormalDisplacement_weightedJetBound_univ` takes the same μ,F,U,W,
implicit O, `hbuf : tsupport W ⊆ O`, natural J, positive scale δ, real B and

```text
hlocal : Installation.WeightedJetBound J δ O
  (inImageNormalDisplacement μ F U W) B
```

and concludes the identical predicate with O replaced by `Set.univ`.
It preserves B exactly and retains its nonnegativity even for empty O.
No new regularity or open-set hypothesis is needed for this transfer:
all ambient jets outside the closed support are zero. This is a transfer
of a supplied position table; it does not manufacture that table or a
velocity/self-Gram budget. The separately registered CB graph supplies
coefficients, not automatically positions or velocities.

## Independent mathematical boundaries

The condition `tsupport W ⊆ O` cannot be replaced by mere
`Function.support W ⊆ O`. For example, with F(t)=(t,t²/2), U=(-t,1), μ=1,
the actual row is identically one on O=(0,1). Let W=t ψ(t) there and zero
elsewhere, where ψ is smooth, one near zero and zero for t≥1/2. The actual
entry operator has a uniform lower reserve and every fixed local derivative
table is finite. Yet the same half coefficient W/2 and displacement are not
differentiable at zero. Zero is in the closed support but not in O.

Even global smoothness of W alone does not repair a missing buffer: on
O=(0,∞), choose a graph with F'' normal pairing exp(-2/t²), and forcing
exp(-1/t²), flatly zero for t≤0. The actual row is injective at every point
of O but its inverse-generated coefficient diverges toward zero. This is
a counterexample to that weakened auxiliary lemma, not to Theorem 1.

An explicit multiplier χ, when used in another construction, still obeys
D(χN)=χ DN+(Dχ)⊗N. True normality cancels the cutoff derivative only from
the linear strain. Its full quadratic Gram retains both mixed terms and
the pure cutoff term. SP introduces no multiplier and deletes no such term.

No new source in this graph is verified until its own actual Lake, fresh
strict Lean and independent standard-only axiom checks complete. Publication
of IL or CB is not an end-to-end completion or a stopping condition.
