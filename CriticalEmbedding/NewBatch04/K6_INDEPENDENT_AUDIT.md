# Independent audit of the Hardy–Koszul square

`KoszulSquare.lean` proves two identities on the full Hilbert tensor space of K5. I checked the operator factors, the CAR calculation, the positive-dimension hypothesis in the identity subtraction, the strict compiler receipt and the two native axiom outputs. K6a is subsequent to the seven-producer fourth packet. That packet's 76-file base contains the K6 plan alone.

## Public statements

The namespace is `CriticalEmbedding.NewBatch04`. Write $S_i$ for the normalized Hardy shift, $C_i$ for Hilbert exterior contraction, $W_j$ for creation and $D$ for K5's self-adjoint Dirac operator. Both identities are equalities of continuous linear maps on `HardyKoszulSpace m`.

| Declaration | Hypothesis | Equality |
|---|---|---|
| `hilbertKoszulDirac_square` | Any natural $m$ | $D^2=(\sum_j S_j^*S_j)\otimes I-\sum_{i,j}[S_j^*,S_i]\otimes C_iW_j$ |
| `hilbertKoszulDirac_square_sub_id` | $0<m$ | $D^2-I=-\sum_{i,j}[S_j^*,S_i]\otimes C_iW_j$ |

Here $[S_j^*,S_i]=S_j^*S_i-S_iS_j^*$. On each pair of indices the two mixed terms contain $S_iS_j^*\otimes C_iW_j$ and $S_j^*S_i\otimes W_jC_i$. Adding and subtracting $S_j^*S_i\otimes C_iW_j$ gives the displayed sign and contraction-after-creation order by $C_iW_j+W_jC_i=\delta_{ij}I$. The source transports this CAR from the actual exterior algebra, uses square zero of the differential and its adjoint, then applies tensor-map extensionality on all simple tensors. K5 proves completeness of this very tensor space.

For $m>0$, the established identity gives $\sum_j S_j^*S_j=I$. For $m=0$, both sums and $D$ vanish while the constant tensor space is nonzero. The second theorem therefore requires positive dimension. For $m=1$, the unilateral shift gives $[S^*,S]=P_{\mathrm{const}}$, and $CW$ is the projection onto the empty exterior blade. Consequently $D^2-I=-P_{\mathrm{const}}\otimes P_{\varnothing}$, fixing the sign on a concrete vector. The two public declarations conclude operator equalities. Compactness of the difference, identification of the harmonic kernel and calculation of the index are further theorems.

## Compiler evidence

| Receipt | Exit | Time | Tracked source files | Raw log SHA-256 |
|---|---:|---:|---:|---|
| `k6a-square02` | 0 | 11.526 s | 19 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k6a-axioms02` | 0 | 2.171 s | 20 | `bb3f98739282d21b6a903941950d8f52cc1edb8725e62040f15edc90181302f4` |

Both receipts record `lake env lean -j 1 -DwarningAsError=true`. I recomputed each tracked source SHA-256 and both raw log hashes. All match their receipts before and after execution. The production source hash is `c91a1a3473238698356552d5871587b19f9f3ffea0d51b320faaa9c61ff25cf3`. The native query source hash is `b45188fba37feca280fc78ade76138593d1f53ac6aaabaf882a34a90c5554d96`. The production source, query file, target manifest and native output contain the same two public names in order. Each native closure is exactly `propext`, `Classical.choice`, and `Quot.sound`.
