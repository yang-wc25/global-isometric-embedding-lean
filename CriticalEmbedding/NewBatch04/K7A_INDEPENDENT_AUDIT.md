# Independent audit of the Hardy homotopy weights

`HomotopyWeights.lean` proves a uniform bound on the actual diagonal map on the full Hardy coefficient Hilbert space in each fixed exterior degree. In positive complex dimension its operator norm is at most the dimension. Its source SHA-256 is `c6bb335d001d1093d7170b3abab76d5dcdbb6be0b0403979d020ba1d075634d8`.

## Public declarations and boundary calculations

The eight declarations in `CriticalEmbedding.NewBatch04` are, in source order, `koszulHomotopyWeight`, `koszulHomotopyWeight_nonneg`, `koszulHomotopyWeight_le`, `koszulHomotopyWeight_zero`, `hardyHomotopyWeight`, `hardyHomotopyWeight_apply`, `hardyHomotopyWeight_single` and `hardyHomotopyWeight_norm_le`.

For Hardy degree $k$ and exterior index $q$, the scalar is $(k+m-1)/(k+q)$ with subtraction and division in the reals. At $k=q=0$, Lean real division gives zero for all $m$. For $m>0$ the numerator is nonnegative. When $k+q>0$, the natural degrees give $k+q\ge1$, and the upper bound follows from

$$m(k+q)-(k+m-1)=(m-1)(k+q-1)+q\ge 0.$$

The scalar bound applies to every natural $q$. It attains $m$ at $k=1,q=0$. In dimension zero, the only Hardy exponent has degree zero, and the formal scalar for $q>0$ is $-1/q$. This explains the positive-dimension hypothesis of the nonnegativity and operator estimates. In the exterior tensor product the sector $q>m$ vanishes. The Hardy scalar alone may still have a value at that index.

The operator is the existing `weightedDiagonal` applied to the complex coercion of these real scalars. Its evaluation acts on every Hardy vector and the single-vector formula allows arbitrary complex coefficients. The operator norm estimate comes from the proved simultaneous pointwise bound. The eight results supply the degree weight. They do not produce a full tensor homotopy, a derivative equality, or the harmonic-kernel formula.

## Compiler and native evidence

| Receipt | Result | Tracked source files | Raw log SHA-256 |
|---|---|---:|---|
| `k7a-weights-01` | Strict source compile, exit 0 | 3 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k7a-build-01` | Explicit Lake build, 2515 jobs, exit 0 | 4 | `6b7439f1172f862415daa3782df70b38365f5a95477074a7b07a6435c5c26c29` |
| `k7a-axioms-01` | Fresh native query of eight declarations, exit 0 | 4 | `666392a52c77ddea8694a0f61913031b0490baa5efe09db302d02674ab3d060a` |

I compared the eight actual source declarations with the public target manifest and native output in order. Every closure contains exactly `propext`, `Classical.choice` and `Quot.sound`. Both the raw log digests and all tracked source digests before and after agree with independent recomputation. K7a production and checks are excluded from the fifth packet.
