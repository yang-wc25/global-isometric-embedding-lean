# First proof package for third-batch window 6

Two auxiliary inputs to the signed-pencil argument passed strict Lean checks. Their statements refer to lines 1605–1615 and 1941–1948 of the manuscript at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The five phase-one specification files were published at `db4ef9fe25b10b89895d678d6031a21c68ad0a34`. [Specification receipt](verification/phase1-publication.json)

| Input | Public declarations in `CriticalEmbedding.ThirdBatch06` | What the proof supplies |
| --- | --- | --- |
| Cubic witness, P01.04.b | `weightedReadings`, `weightedReadings_surjective`, `weightedReadings_rank_fibers` | Over any field, independent scores on finitely many labels and a nonzero weight for each label allow all selected readings to be prescribed simultaneously. For the full finite system, the rank is at least the number of selected labels and each nonempty fiber is the translate of the full operator’s kernel. |
| Physical contractions, P04.01.d | `contractionReadings`, `prescribedContractionTables`, `contractionReadings_prescribed`, `contractionReadings_physical` | Given skew real matrices `A,B,J` and symmetric `S`, four explicit real contraction tables produce `Ω=A+iB` and `T=S+iJ`. Substitution of the actual position and covector columns gives B06’s `phaseCompatibilityMatrix X F` and `phaseRowGram X F` for the same `X,F`. |

The original geometric producers still have to select surviving scores for the cubic witness and realize all prescribed raw tables through one fixed-value sphere variation across the marked groups. `FrozenWitness` belongs to a subsequent phase-one proposal. The unrestricted prescribed-metric Theorem 1 remains open.

## Native validation

| Check | Result | Raw output |
| --- | --- | --- |
| Strict Lean on `CubicWitness.lean` | Exit 0, 4.774 s | [cubic-02](verification/attempts/20261206T161917.187056Z-cubic-02.log) |
| Strict Lean on `ContractionCoordinates.lean` | Exit 0, 4.923 s | [contraction-03](verification/attempts/20261206T162808.630183Z-contraction-03.log) |
| `lake build CriticalEmbedding.ThirdBatch06.Checks` | Exit 0, 2,830 jobs | [explicit-checks-01](verification/attempts/20261206T163026.252607Z-explicit-checks-01.log) |
| Fresh strict Lean on `Checks.lean` | Exit 0, 6.734 s | [strict-checks-01](verification/attempts/20261206T163502.683675Z-strict-checks-01.log) |
| Default `lake build` | Exit 0, 2,608 jobs, 6.146 s | [default-release-01](verification/attempts/20261206T163658.542315Z-default-release-01.log) |

The fresh audit printed full types and axiom reports for all seven public declarations. `weightedReadings` uses `propext` and `Quot.sound`. Each of the other six also uses `Classical.choice`. Three anonymous regression proofs check (1) simultaneous interpolation over `ZMod 2` where every test vector lies in some weight kernel, (2) failure of surjectivity when the single selected weight is zero, and (3) the off-diagonal readings `Ω₀₁=4+8i`, `T₀₁=−2+4i` and `T₁₀=−2−4i` from explicit position-first raw tables. The root build checks the existing `PrescribedMetricTarget` proposition and its imports. The explicit target above checks this package. [Audit source](Checks.lean)

The first cubic attempt stopped at rank–nullity because the goal and the bound used two presentations of the same kernel. The successful proof identifies the operator before applying the dimension bound. The first two contraction attempts left four scalar goals under function-level addition or subtraction and reported unused simplification arguments. The final proof exposes the four real coordinate identities, then applies the skew or symmetric transpose equations. All three failed raw logs are retained. [Cubic attempt](verification/attempts/20261206T161751.log) · [Contraction attempt 1](verification/attempts/20261206T162032.407991Z-contraction-01.log) · [Contraction attempt 2](verification/attempts/20261206T162315.516567Z-contraction-02.log)

Lean 4.35.0 used Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Nine dependency source overlays use symbolic links, which caused Lake to report local changes. The byte audit compared 13,753 tracked Lean and control files across all ten locked packages with their pinned Git trees and found zero mismatches. The project-input receipt lists 11 matching imported files. The twelfth input, the root `CriticalEmbedding.lean`, independently matched baseline Git blob `d7b2493ce2fe760d1fb1ff320162a4323aa50853`. The default build replayed upstream module-system warnings. The three frozen package-source hashes matched before and after the release checks. [Package pins and byte checks](verification/pinned-package-source-check.json) · [Project input hashes](verification/project-source-inputs.json) · [Environment and build scope](verification/environment-and-scope.json)
