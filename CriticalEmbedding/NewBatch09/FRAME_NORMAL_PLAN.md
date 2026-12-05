# Actual normalized shape rows and finite normal coefficients

Before implementation, intake read all 277 Issue #1 comments through 7443389655,
including the interleaved 7443205438 and 7443222651 entries. Main
`83cdb6fdf70f87f272cbbf69e3e2d4e1eeca03a5` was synchronized from complete
nontruncated recursive trees: 308 exact Git blobs. The only modified existing
Lean file is B07's independent DependencyReport, which is imported by none of
the project Lean sources. All existing production imports and B09 sources are
unchanged. The current NS/PN/LN finite verification batch stays frozen.

Source contracts: pinned TeX 2521–2526, 2575–2593, 3057–3079. The new work
is only within `CriticalEmbedding/NewBatch09/Normal/`.

## Mandatory reuse

* Original `Installation.DonorJets.dividedRowError`, with its model
  coefficient set to zero, already gives the true absolute divided row at
  each pair of directions. Its source Git blob is
  `29e668e52f224b8ad4033e212ef099b828656be4`.
* `normalHessianPair`, PN1's exact normal/projected pairing, and PN2's
  full genuine-normal EqOn provide the complete tensor identity.
* Mathlib `norm_iteratedFDerivWithin_smul_le` supplies the scalar/row
  Leibniz estimate. Use B08's published
  `weighted_finset_sum_jet_le` for the actual finite sum. Its source blob
  is `3e85dcd8156a4a22fc6d3f263970bd0701024540`.
* Mathlib's actual adjoint/inner-product identities and Euclidean unit
  basis evaluation identify the strengthened-frame row. No new adjoint,
  projection, finite-sum calculus or basis construction is introduced.

Original `ShapeOperator.actualRow` and `ShapeArray.actualArray` are
transported new-minus-old rows. `NativeCircleRowJets.pairedRow` and the
original finite normal-sum increment theorem use selected slots. They are
not replaced or renamed as the new full absolute operator. All existing
owner boundaries remain; in particular B08's tangent-covector cutoff,
normal covector reconstruction and the original Q01/Q04 producers stay theirs.

## Fine graph and exact file ownership

| Node | File / owner | Public contract |
|---|---|---|
| FR1a | `FrameShapeRows.lean` / reuse | Define normalizedNormalShapeRow using the actual projected Hessian and mu inverse. Its evaluation equals the original dividedRowError with zero model. Prove its EqOn with the raw Hessian pairing under true normality and its full C^k regularity from F C^(k+2), U C^k and normality on open O. |
| FR1b | `StrengthenedFrameShape.lean` / reuse | The actual column U_i=frame(strength(e_i)) gives coordinate i of strength.adjoint(frame.adjoint(II))/mu. Only with an explicit self-adjoint strength may this be written strength(frame.adjoint(II))/mu. |
| FR2 | `FrameNormalStrain.lean` / proof | For the literal finite coefficient sum N=Sigma c_i U_i, prove the whole normalized mixed tensor EqOn and its complete order-k jet bound, using actual normalized rows. |
| FR3 | `WeightedFrameStrain.lean` / root | Split a nonnegative common scale across coefficient and normalized-row derivatives. From the two original WeightedJetBound tables, produce a true whole-O WeightedJetBound on the same normalized strain with constant 2^(J+1) Sigma C_i R_i. |
| FR4 | `FrameChecks.lean` / independent audit | All full signatures and exact public axiom queries; actual donor identity, factor minus two, strength transpose, grade zero, finite empty family, and remaining physical responsibilities. |

Dependencies: original donor + NS1/PN1 -> FR1a;
FR1a + Mathlib adjoints -> FR1b;
FR1a + PN2 + Mathlib scalar product + published B08 sum -> FR2;
FR2 + original WeightedJetBound + binomial sum -> FR3;
all -> FR4.
The same three direct agents continue, without descendants or extra compiler
queues. The new five sources are outside the currently frozen twelve-source
NS/PN/LN batch and cannot be counted before actual verification.

## Definitions and public names

```text
normalizedNormalShapeRow mu F U x =
  mu^-1 * normalHessianPair (U x) (nativeSecondFormArray F x)
```

The displayed multiplication is scalar action on the entire two-slot CLM.
FR1a names: normalizedNormalShapeRow,
normalizedNormalShapeRow_apply_eq_dividedRowError,
normalizedNormalShapeRow_eqOn_hessian,
contDiffOn_normalizedNormalShapeRow.
The row regularity uses normality before differentiating: its contraction
can be smooth even if the unpaired normal projection jumps in rank. No
local immersion or independent C^k shape-array assumption is required here.

FR1b names: normalizedNormalShapeRow_frame_apply and
normalizedNormalShapeRow_selfAdjoint_frame_apply. All coordinates use the
same actual frame, strength and Euclidean basis. The general formula has
strength.adjoint, not strength. The tensor target keeps its operator norm;
it is not equipped with an invented Hilbert structure.

FR2 names: finite_normal_strain_eqOn and finite_normal_strain_jet_le.
For a finite set s, open O, F C2, c_i and U_i differentiable on O, and U_i
normal to the actual derivative of F throughout O, the first conclusion is:

```text
mu^-1 * normalMixedTensor(F, y -> Sigma(i in s) c_i(y) U_i(y))
  = -2 * Sigma(i in s) c_i * normalizedNormalShapeRow(mu,F,U_i)   on O.
```

For order k require c_i C^(max 1 k), U_i differentiable, and each actual
normalized row C^k on O. Then at x in O:

```text
||D^k (mu^-1 * mixed)(x)|| <=
  2 * Sigma(i in s) Sigma(d=0..k)
      choose(k,d) ||D^d c_i(x)|| ||D^(k-d) S_i(x)||.
```

Thus derivatives of the coefficient stop at k; derivatives of U_i are not
charged independently above those already present in the actual row table.
F remains C2 when row regularity is supplied directly.

FR3 names: finite_normal_strain_weighted_jet_le and
finite_normal_strain_weightedJetBound. The first bound places delta^k on the
left and delta^d, delta^(k-d) on the two genuine factors, for delta >= 0.
The second takes positive delta and both original grade-J WeightedJetBound
tables with budgets C_i and R_i, and returns the whole-O grade-J budget
`2^(J+1) * Sigma(i in s) C_i R_i`. Unlike LN3, both factors are already
paid at this scale, so no delta <= 1 condition is imposed.

## Mathematical limits

The normalized row already contains mu inverse. No second mu inverse may be
introduced into its jet estimate. The algebra remains valid at mu=0, where
Lean's inverse is zero; the geometric construction separately fixes positive
mu. A zero-normalization identity is not an isometry conclusion.

True normality is required on O, and C1 displacement differentiability is
still required at k=0. The actual finite sum, not an independently specified
normal field, appears in the strain. All finite labels and both tensor
directions are retained.

These statements do not construct frame, strength, coefficients, normalized
shape price tables, or the chosen global correction. The step e0=(B^T)^+w0/2
also needs the genuine image condition and the same inverse, which are not
proved by a finite-row expansion. The normed space of all two-slot operators
is not generally Hilbert; the later pseudoinverse application must retain the
paper's actual symmetric-tensor Hilbert coordinates and their norm comparison.
Historical cross terms and the complete quadratic self-Gram remain separate.
