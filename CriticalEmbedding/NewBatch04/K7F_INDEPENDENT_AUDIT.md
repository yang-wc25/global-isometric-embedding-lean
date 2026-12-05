# Independent audit of the harmonic kernel

For every natural number `m`, the kernel of the bounded operator `hilbertKoszulDirac m` on the complete complex Hardy–Koszul space is the complex span of `hardyKoszulVacuum m`. The native type of `hilbertKoszulDirac_ker_eq_span_vacuum` has exactly one argument, `m`. Its only public declaration is in `HilbertHarmonicKernel.lean`, SHA-256 `1f3d524b642d034106fe7282c47a1c69baea49834a387934347fa202c5a96288`. K7c supplies norm one for the specified vacuum, so this span is a line.

Let `x` be an arbitrary vector in the Dirac kernel. The published CP20 kernel identity for a square-zero bounded differential and K5's actual square-zero equation imply that the Hilbert adjoint of the differential annihilates `x`. When `m > 0`, test against each normalized Hardy basis vector tensored with the actual blade indexed by `s`. The proof establishes that the blade belongs to exterior degree `s.card` and applies K7d's energy identity to that vector. Self-adjointness of the Dirac operator and the vanishing adjoint differential make the square term and the differential-adjoint term vanish after pairing with `x`. The remaining scalar is the complex conjugate of the total natural degree. It is nonzero on every positive-degree test vector. K7e now reconstructs `x` from its sole remaining vacuum coordinate. This argument uses first-slot conjugate linearity with explicit complex scalars.

When `m = 0`, the unique exponent has degree zero and every blade index has cardinality zero. K7e's full-space reconstruction applies vacuously to the positive tests. For the converse in every dimension, linearity and K7c's actual Dirac equation put every multiple of the vacuum in the kernel. The theorem applies directly to vectors in the completed space. Its proof requires neither a positive-degree vanishing hypothesis from the caller nor the construction of a bounded chain homotopy.

| Receipt | Exit | Tracked files | Raw log SHA-256 |
|---|---:|---:|---|
| `k7f-kernel-03` | 0 | 24 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `harmonic-density-build01` | 0 | 37 | `c918090bf16eec280a39a5be4f6079966d19c4563fdab9936ef9bf0e022bdeeb` |
| `k7f-kernel-03-axioms` | 0 | 25 | `6c8a6fe7363e0d1a896633f2aef58fdbeabe16d8c31840a48e873d5480b05a90` |

The warnings-as-errors compile passed. The joint Lake build completed 3239 jobs and includes this module. The fresh one-name query prints exactly `propext`, `Classical.choice` and `Quot.sound`. I recomputed every tracked digest for these receipts and checked the query and its raw output. The first failed strict attempt lacked the CP20 object file. Its actual Lake prerequisite then completed 2498 jobs. The second failed at the inner-product rewrite. The retained copy of that source has SHA-256 `3a47028e3c375674eec5f934e6e034277d2a294e28d45550d435f2d6a3a2c632`. The successful source instantiates three inner-product identities explicitly and preserves the theorem's type.
