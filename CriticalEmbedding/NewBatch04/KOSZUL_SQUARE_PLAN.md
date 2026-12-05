# K6a: exact square of the same Hilbert–Koszul operator

This two-theorem node is fixed before implementation. Root owns only
`CriticalEmbedding/NewBatch04/KoszulSquare.lean`; the original independent
reviewer checks it. The latest synchronized main is
`f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a` (921 foreign source/configuration
blobs, with the 241 published B04 blobs unchanged). The Issue inventory
was checked through `7443524185`. Published-source search found no other
actual Hardy–Koszul square identity. B03 CP16 remains the unique producer
of finite-factor tensor compactness, and CP17–19 of its claimed exterior
degree/parity projections.

Use exactly K5's `HardyKoszulSpace m`, `hilbertKoszulDelta m` and
`hilbertKoszulDirac m = δ + δ.adjoint`. No new operator is chosen. Write
`C_i = exteriorHilbertOperator (exteriorContract i)` and
`W_j = exteriorHilbertOperator (exteriorCreate j)` merely as notation for
the already constructed factors. The commutator is the original

\[
K_{ji}=\texttt{hardyCommutator j i}=S_j^*S_i-S_iS_j^*.
\]

The two public targets are:

1. `hilbertKoszulDirac_square (m : ℕ)` proves, for every `m`,

   \[
   D^2=\operatorname{mapL}\left(\sum_j S_j^*S_j,I_E\right)
        -\sum_{i,j}\operatorname{mapL}(K_{ji},C_i\circ W_j).
   \]

2. `hilbertKoszulDirac_square_sub_id (hm : 0 < m)` uses the published
   `hardyShift_sum_adjoint_comp hm` and proves

   \[
   D^2-I_T=-\sum_{i,j}\operatorname{mapL}(K_{ji},C_i\circ W_j).
   \]

All operations in these targets are genuine continuous linear maps on the
actual complete tensor space. The right-hand exterior factor is contraction
after creation, and the sign is negative. Both choices are fixed in the
statement and checked by the one-variable constant/vacuum example.

## Proof graph and boundary checks

K5 square-zero and genuine adjoint imply `(δ.adjoint)^2 = 0`; expanding
`D²` therefore leaves `δδ* + δ*δ`. Transport the already proved K1 CAR
through B03's same `exteriorHilbertEquiv`, without a new matrix/sign proof.
On an actual pure tensor, group the terms with the same indices `i,j`:
rewrite `S_i S_j*` using the actual `K_ji`, and combine
`C_i W_j + W_j C_i = if i=j then id else 0`. Tensor extensionality then
proves the full bounded-operator identity. The second theorem directly
consumes the existing sphere relation; it does not assume that relation.

For `m=0`, all differential and raw-square sums are empty, so the first
formula gives zero. The second formula explicitly requires `m>0` and is
not asserted at zero dimension. For `m=1`, the compact error has the
negative constant/vacuum sign. These mathematical checks do not replace
the actual Lean source and native axiom checks.

This node proves the exact algebraic square formula only. Turning each
summand into a compact tensor operator will consume B03 CP16 after its
immutable publication; no tensor-compactness theorem is duplicated here.
Fredholmness, grading restrictions, harmonic kernel, equivariant index and
the global embedding theorem remain separate obligations. K6a is excluded
from the frozen M2/M3/K5 package.
