# Independent audit of the Hardy–Koszul coefficient tests

KernelCoordinates.lean gives two public theorems on the actual full Hardy–Koszul tensor space in all dimensions. Its SHA-256 is `c8f03582d1445fb377575a90fad6c1913181b78f20bf5ec375dc5ff2144a3bea`.

The first theorem, `hardyKoszul_inner_single_tensor`, evaluates the inner product with a single Hardy coefficient vector tensored with a single unit blade in the first slot. Its value is exactly the scalar coordinate of the arbitrary second vector under the same CP15 tensor equivalence. Placing the basis test in the first slot preserves the complex phase of the second vector.

The second theorem, `hardyKoszul_eq_smul_vacuum_of_nonvacuum_inner_eq_zero`, assumes that all the positive-total-degree coefficients of its input vanish and gives the explicit reconstruction as its vacuum coefficient times the actual K7c vacuum. A sum of a Hardy degree and a blade cardinality can be zero only at the zero exponent and empty blade. At dimension zero this is the sole coordinate, so the reconstruction still holds. The input hypothesis is a coordinate vanishing premise. The separate harmonic-kernel proof must derive this premise from the Dirac equation.

| Receipt | Exit | Tracked source files | Raw log SHA-256 |
|---|---:|---:|---|
| `k7e-axioms-01` | 0 | 16 | `5ddfd08e54da09f02fa18da32047132616768aa07161037605abda4db4a35b73` |
| `k7e-build-01` | 0 | 16 | `66c2748a54a72a130f204036ef8dfd90ed6f138e83dbd0b6a414f11b6987d1a4` |
| `k7e-coordinates-02` | 0 | 15 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

The explicit Lake build passed all 2880 jobs. I recomputed the unchanged source digest lists and all three raw log hashes. The public names, target manifest, query and native outputs agree in the same order. Both native closures consist of propext, Classical.choice and Quot.sound. The first source attempt failed its warnings-as-errors check on an unused simplification rule. The second attempt removed that rule. K7e lies outside the fifth packet.
