# Reuse for the energy identity of a square-zero differential

This source review identifies existing inputs to the argument at TeX lines 1753–1766. B04's `HilbertKoszul.lean` defines `hilbertKoszulDelta m` as the bounded sum of Hardy shifts tensored with coordinate contractions on `HardyKoszulSpace m`. Its `hilbertKoszulDelta_square` has conclusion `δ.comp δ = 0`, and `hilbertKoszulDirac m` is `δ + δ.adjoint`. The file uses the published exterior adjoint and the completeness of the finite tensor factor from B03. At the time of this review, B04's first K5 build had failed while elaborating the sum in the adjoint formula. The B04 sources describe the intended consumer.

For a complete real or complex Hilbert space `E`, let `δ : E →L[𝕜] E` satisfy `δ.comp δ = 0`. The two generic conclusions a consumer can derive are

```lean
‖(δ + δ.adjoint) x‖ ^ 2 = ‖δ x‖ ^ 2 + ‖δ.adjoint x‖ ^ 2
(δ + δ.adjoint).ker = δ.ker ⊓ δ.adjoint.ker
```

`ContinuousLinearMap.adjoint_inner_right δ (δ x) x` identifies the cross term `⟪δ x, δ.adjoint x⟫` with `⟪δ (δ x), x⟫`. Evaluating the square-zero equation at `x` makes this zero. `norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero` then gives the energy identity. Its statement uses products of norms with themselves, so `pow_two` converts it to the displayed powers. Vanishing of both nonnegative summands gives the forward kernel inclusion. The reverse inclusion follows by addition. [Adjoint.lean, line 125](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L125) · [Basic.lean, line 570](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Basic.lean#L570)

A consumer needing just the kernel equality can also use `ContinuousLinearMap.ker_self_comp_adjoint δ`, which states `(δ.comp δ.adjoint).ker = δ.adjoint.ker`. If `(δ + δ.adjoint) x = 0`, applying `δ` and using its square-zero equation gives `δ (δ.adjoint x) = 0`. The existing kernel lemma then gives `δ.adjoint x = 0`, and the original equation gives `δ x = 0`. For a harmonic vector in `δ.range`, `ContinuousLinearMap.orthogonal_range δ` identifies `δ.adjoint.ker` with `δ.rangeᗮ`. Its inner product with itself therefore vanishes. The argument applies to complete Hilbert spaces of arbitrary dimension and to arbitrary operator ranges. [Adjoint.lean, lines 199–235](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L199)

The remaining concrete steps are B04's total-degree projections, exactness on positive total degree, and identification of the even constants and odd zero space. Original window 6's `fredholmIndexTrace_eq_one_of_harmonic_line` consumes the actual even-to-odd Fredholm operator `T`, an intertwining pair of actions, a fixed nonzero vector `v`, `T.ker = ℂ ∙ v`, and `T.adjoint.ker = ⊥`. B04’s concrete harmonic calculation must supply those last two kernel identifications for the Fredholm consumer.

## Independent check of the proposed Dirac square

B04’s `KOSZUL_SQUARE_PLAN.md` uses the bounded differential $\delta=\sum_i S_i\otimes C_i$, the exterior creation operators $W_j=C_j^*$, and the signed commutators $K_{ji}=S_j^*S_i-S_iS_j^*$. Expanding the two mixed products in $D^2$ with $D=\delta+\delta^*$ gives

\[
\delta\delta^*=\sum_{i,j}S_iS_j^*\otimes C_iW_j, \qquad
\delta^*\delta=\sum_{i,j}S_j^*S_i\otimes W_jC_i.
\]

Substitute $S_iS_j^*=S_j^*S_i-K_{ji}$ into the first sum. The exterior relation $C_iW_j+W_jC_i=\delta_{ij}I$ leaves

\[
D^2=\Bigl(\sum_i S_i^*S_i\Bigr)\otimes I-\sum_{i,j}K_{ji}\otimes C_iW_j.
\]

This fixes both the minus sign and the order of the two indices. When $m=0$, both sums and $D$ are zero. When $m>0$, B04's sphere relation identifies the first Hardy factor with the identity. For $m=1$ every shift weight equals one. The Hardy commutator $S^*S-SS^*$ is then the projection onto constant functions, and $CW$ projects onto exterior degree zero. Thus $D^2$ acts as the identity on the complement of the one-dimensional vacuum, and as zero on the vacuum.

This is an independent hand calculation of B04's stated target and its boundary cases. Verification of their new Lean implementation remains with B04. This review contains no new Lean declaration.
