# Hilbert–Koszul energy on a homogeneous test tensor

The fixed manuscript studies harmonic vectors on total polynomial and exterior degree in lines 1753–1763. The following one-vector identity uses the bounded operators already defined on the actual Hardy–Koszul Hilbert tensor product. Its proof uses the exact square and scaled Hardy commutator, and retains the exterior degree through the actual exterior power.

## Proposed single public declaration

In namespace `CriticalEmbedding.NewBatch04`, open `CriticalEmbedding.CompactParametrix` and the tensor-product notation. Use the established local instance `hardyKoszulSpace_complete` to form the existing Hilbert adjoint.

```lean
theorem hilbertKoszulDirac_square_homogeneous_energy {m : ℕ} (hm : 0 < m)
    (a : HardyIndex m) (z : ℂ) (q : ℕ) (ω : ExteriorFiber m)
    (hω : ω ∈ ExteriorAlgebra.exteriorPower ℂ q (Fin m → ℂ)) :
    let y : HardyKoszulSpace m :=
      lp.single 2 a z ⊗ₜ[ℂ] exteriorHilbertEquiv m ω
    ((degree a : ℂ) + m) • hilbertKoszulDirac m (hilbertKoszulDirac m y) =
      ((degree a : ℂ) + q) • y +
        hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint y)
```

The assumptions allow every complex single-coordinate coefficient and every exterior vector in the stated power. Complex casts of the natural dimensions and degrees give the scalar action on the Hilbert tensor product. In particular the identity includes the vacuum degree and the one-dimensional boundary.

## Proof and sign convention

Write $x = e_a z$, $v=U_{\rm ext}\omega$, $k=|a|$, and $t=k+m$. Write $C_i$ for `exteriorHilbertOperator (exteriorContract i)`, $E_j$ for `exteriorHilbertOperator (exteriorCreate j)`, and $S_j$ for `hardyShift j`.

1. Evaluate `hilbertKoszulDirac_square_sub_id hm` at $y=x\otimes v$. It gives
   `D² y - y = -∑ i, ∑ j, ([S_j*, S_i] x) ⊗ (C_i (E_j v))`.
   The outer index is the contraction $i$ and the inner index the creation $j$. In `hardyCommutator j i`, the adjoint has index $j$. The overall minus comes directly from the proved square.
2. Multiply the vector identity by $t$, distribute over the finite sum, and move the scalar onto the first tensor factor. Substitute `hardyCommutator_scaled_single j i a z` and unfold `hardyCommutatorFactor`. Each scaled bracket is exactly `(if j = i then x else 0) - hardyShift i ((hardyShift j).adjoint x)`.
3. The first part collapses to a single sum with a minus sign. The second part has a plus sign and equals `hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint y)`. To prove the last equality, expand the public `hilbertKoszulDelta_adjoint` and apply `TensorProduct.mapL_tmul`, then use the public `hilbertKoszulDelta_tmul` and `map_sum`. The resulting outer creation index $j$ and inner contraction index $i$ interchange by `Finset.sum_comm`.
4. Evaluate `exteriorContract_create i i ω`, sum over $i$, and apply `exteriorNumber_apply` and `exteriorNumber_homogeneous q ω hω`. Transport that equality with `exteriorHilbertEquiv m` and `exteriorHilbertOperator_apply_equiv`. One obtains `(∑ i, C_i (E_i v)) + (q : ℂ) • v = (m : ℂ) • v`. This additive form also covers $q>m$ without introducing truncated subtraction. Tensor it with $x$ and combine it with the preceding calculation. The coefficient left on $y$ is $k+q$.

The implementation can import `CriticalEmbedding.NewBatch04.KoszulSquare`. It inherits the exact square, H4 and K1 endpoints. The proof of the double sum expands the public adjoint formula directly, as the helper `hilbertKoszulAdjoint_tmul` in the square producer is private. No compactness estimate or normalized derivative is needed in this identity.

For the planned kernel application, pair the displayed equality with a harmonic vector $h$. The proved self-adjointness of $D$ sends the (D²) term to zero when $Dh=0$. The actual adjoint pairing sends the last summand to zero when $δ^*h=0$. For $k+q>0$, the nonzero real scalar inside ℂ then yields a vanishing coefficient. Completeness of the test coordinates and the degree-zero vacuum are separate later inputs.

The source is `yang-wc25/global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d:papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. This is a design record pending registration and native verification.
