# Independent audit of continuous sphere symbols and the two sign actions

Eight production sources export 32 distinct declarations. I matched their SHA-256 hashes and extracted public names to the eight manifest entries, individual target lists, native outputs and combined query. The first six sources use Lean's module system. The final two use plain imports for their legacy P02 and coefficient-space dependencies. The joint build entry explicitly imports all eight producers, and the fresh joint query also uses plain imports.

| Production module | Public names | Mathematical scope |
|---|---:|---|
| `SphereCoordinateWords` | 4 | Coordinate words and exact Toeplitz multiplication for a holomorphic right factor. |
| `SphereNormalSymbols` | 3 | The ambient and compressed adjoints conjugate the symbol, and the unitary gives the exact mixed-word operator. |
| `SphereNormalSymbolSpan` | 2 | The exact algebraic span of mixed words and its uniform density in continuous scalar symbols. |
| `HilbertKoszulParity` | 6 | The exterior sign grading is a self-adjoint involution, anticommutes with the differential and Dirac operator, and fixes the vacuum. |
| `HardyDegreeInvolution` | 7 | The Hardy coefficient degree sign is a bounded self-adjoint involution that anticommutes with every coordinate shift. |
| `HilbertKoszulJointInvolution` | 7 | The tensor product of the Hardy and exterior signs commutes with the grading, differential and Dirac operator, and fixes the vacuum. |
| `SphereNormalSymbolCompact` | 2 | The compact product defect on mixed words and on their generated star algebra. |
| `SphereContinuousSymbolCompact` | 1 | The compact product defect for every pair of continuous complex scalar symbols in positive sphere dimension. |

The compact operator is exactly the ordered product of the two actual sphere Hardy Toeplitz operators minus the Toeplitz operator of the pointwise product. The proof constructs the approximating sequences from uniform density and obtains convergence in operator norm. The two sign actions apply to the complete coefficient Hilbert tensor even in dimension zero. This packet supplies scalar continuous-symbol compactness and parity. Matrix-symbol transport, identification of the antipodal sphere pullback, the equivariant Fredholm index and the manuscript's embedding theorem are separate results.

| Joint check | Exit | Tracked files | Actual result | Raw log SHA-256 |
|---|---:|---:|---|---|
| `continuous-parity-build01` | 0 | 46 | 3203 jobs in 8.551 s | `d036ca3238d32597c6c8cfe7539bdb6ee507a617a6161842fd1086366e58ec50` |
| `continuous-parity-axioms01` | 0 | 47 | 32 fresh queries in 3.666 s | `2cbd3981c991f807e074d21182c1d022744070193bb7b1cc8b2eb2bdc1a62289` |

The explicit Lake log contains seven module-format migration warnings from plain imports of module-format Mathlib sources. The fresh query ran with `-DwarningAsError=true` and printed the expected 32 names, each with exactly `propext`, `Classical.choice` and `Quot.sound`. I recomputed both joint raw hashes and their unchanged input lists, then verified the 24 individual receipt files named by the manifest. The word module proves its product theorem before its intertwining theorem, and its query preserves the published plan's target order. Both names are present. All 32 names are disjoint from the preceding 289 verified at commit `51681b9c78719bddd0a582f88438f776152a0541`. The working-copy gates would bring the cumulative count to 321 upon publication.
