# Independent audit of exterior parity on the Hardy–Koszul space

The six public declarations in `HilbertKoszulParity.lean` concern the actual exterior grading on the entire Hardy tensor space. The source has SHA-256 `3fc06b0b7b57f144cbf9031cc05aa0131e925064674db527a5195a0da1582ed4`. Its direct imports are `HilbertVacuum` and `ExteriorScalar`. The second tensor factor in the definition is literally the full-space operator on the right side of B03's `exteriorParityInclusion_action` at commit `7c9e53c85b32a9cd14019ade16807e8ee0967d7a`. The first factor is the identity on the complete Hardy coefficient space.

The sign on the blade indexed by a finite set is minus one to the power of its cardinality, a real unit. The actual exterior-basis matrix is therefore diagonal and fixed by conjugate transpose. The sign action squares to the identity by functoriality of the exterior algebra. It anticommutes with left creation, because the algebra map negates each creating vector. Transport and the Hilbert adjoint identity give anticommutation with contraction. Summing the corresponding contraction tensors proves anticommutation with the actual bounded differential. For its adjoint the final source uses the previously proved finite expansion into adjoint Hardy shifts and creation operators. The same parity acts on each of these summands with the opposite sign. Adding the two equations gives anticommutation with the actual Dirac operator. The constant unit in exterior degree zero is fixed. In dimension zero the differential sum is empty and the only blade has positive parity.

| Receipt | Exit | Tracked files | Raw SHA-256 |
|---|---:|---:|---|
| `k8-parity-04` | 0 | 16 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k8-build-04` | 0 | 16 | `eda38e5ab0ec7c8f2b9491d6997c87ebd68e5f77571bd8ec386122219e395b12` |
| `k8-axioms-04` | 0 | 18 | `71ff93262856a833228349b9f7c02d35d96ee6cce0a250d514721bc4d449343a` |

I recomputed the log digests and the unchanged before-and-after input hashes. The explicit Lake build completed 2880 jobs. All six public names match the query, native output and target manifest. Each closure contains exactly `propext`, `Classical.choice` and `Quot.sound`. Attempts 01, 02 and 03 exited one and retain their respective elaboration diagnostics. Attempt 04 keeps the original types and increases no recursion or heartbeat option. This module follows the sixth packet. Restriction to the original even and odd sectors and the equivariant Fredholm index remain downstream.
