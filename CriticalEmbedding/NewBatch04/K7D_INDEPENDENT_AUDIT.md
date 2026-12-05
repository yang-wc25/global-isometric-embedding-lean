# Independent audit of the Hardy–Koszul square on a homogeneous test tensor

`KoszulEnergy.lean` contains one public theorem, `CriticalEmbedding.NewBatch04.hilbertKoszulDirac_square_homogeneous_energy`. Its source SHA-256 is `c7b3a3269d551997855ef2d62da7b8e1294ba7bdb43cfd6d77475045cdf693e9`. In positive dimension take a Hardy coordinate single of degree $k$ with arbitrary complex coefficient and tensor it with any vector of the actual exterior power of degree $q$ under the published Hilbert exterior equivalence. For the resulting test vector $y$, the theorem proves

$$(k+m)D^2y=(k+q)y+\delta\delta^*y.$$

The public premise on the exterior vector is membership in the actual exterior power submodule. The differential, its Hilbert adjoint and $D$ are exactly the bounded operators in K5. The proof scales the K6a negative error sum with the H4 commutator factorization. In each summand the commutator indices are $j,i$ and the exterior factor is contraction by $i$ after creation by $j$. Expansion gives the positive double sum $\delta\delta^*y$. The diagonal sum of contraction after creation on degree $q$ gives the difference of the ambient-dimension and exterior-degree multiples. This yields the coefficient $k+q$ on the input tensor. The additive calculation applies even to $q>m$, where the exterior sector vanishes.

For the vacuum, both sides vanish. For $k=0$ the adjoint differential kills the test and the formula gives $D^2 y=(q/m)y$. At exterior top degree $q=m$, the adjoint differential also kills the test and $D^2 y=y$. In dimension one, a scalar test of positive holomorphic degree has $\delta\delta^*y=y$, giving $D^2y=y$. The theorem treats the actual test vectors and imposes no hypothesis on the support or degree of a general harmonic vector. A later pairing argument is needed to derive a kernel statement.

| Receipt | Result | Tracked source files | Raw log SHA-256 |
|---|---|---:|---|
| `k7d-energy-02` | Strict source compile, exit 0 | 20 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k7d-build-02` | Explicit Lake build, 2884 jobs, exit 0 | 20 | `a8f3c702975f7474f3b1407607e895538ed27b91711c9489de0febf190b119de` |
| `k7d-axioms-02` | Fresh native query, one result, exit 0 | 22 | `ff56abae009122becffd17603f782ac54ff8b0791934e6f7ee6a3e47f5476b39` |

I recomputed the raw log hashes and every tracked source hash before and after all three successful commands. The single public source name matches the manifest, query and native output. The complete native axiom closure is `propext`, `Classical.choice` and `Quot.sound`. The first strict attempt failed during elaboration. The successful source has `set_option maxRecDepth 2048 in` scoped to the public equality. Warning-as-error remained enabled for strict compilation. K7d is outside the fifth packet.
