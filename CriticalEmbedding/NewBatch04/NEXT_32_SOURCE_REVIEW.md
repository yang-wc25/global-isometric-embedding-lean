# Independent source inventory for the next 32 declarations

I matched the public names extracted from all eight production sources to the eight individual manifests and their fresh native outputs. There are 32 distinct names, none present in the preceding 289-name list. Every per-module native closure uses exactly `propext`, `Classical.choice` and `Quot.sound`. This inventory describes the inputs to a proposed joint check. It does not record a combined build or a publication.

| Production module | Count | Target manifest | Source SHA-256 |
|---|---:|---|---|
| `SphereCoordinateWords` | 4 | `SPHERE_COORDINATE_WORDS_AXIOM_TARGETS.json` | `ec2cfaf1e16366f713d87663065d227a3851f6bc7f67bde283df10ded16afead` |
| `SphereNormalSymbols` | 3 | `SPHERE_NORMAL_SYMBOL_AXIOM_TARGETS.json` | `44848ac78c15776e59f07da8fb32938eb71340cb3e8f195998c3488108cd30b9` |
| `SphereNormalSymbolSpan` | 2 | `NORMAL_SYMBOL_SPAN_AXIOM_TARGETS.json` | `03bf74848956f8624b204b595ae0f2fda7b3d4ee6a1599c43cc986bb25b53ae7` |
| `HilbertKoszulParity` | 6 | `HILBERT_PARITY_AXIOM_TARGETS.json` | `3fc06b0b7b57f144cbf9031cc05aa0131e925064674db527a5195a0da1582ed4` |
| `HardyDegreeInvolution` | 7 | `HARDY_DEGREE_INVOLUTION_AXIOM_TARGETS.json` | `bc5a662f87fe118bc95a3d7430d6a002140fe0f91bd5248ccc84efff17ba1c71` |
| `HilbertKoszulJointInvolution` | 7 | `HILBERT_KOSZUL_JOINT_INVOLUTION_AXIOM_TARGETS.json` | `5ae81ad7eddafa7ff30e7295b406abc1c192cff07c1af501f262dafa4f7c0e07` |
| `SphereNormalSymbolCompact` | 2 | `SPHERE_NORMAL_SYMBOL_COMPACT_AXIOM_TARGETS.json` | `dddfa6bd1711e9dd2a9515b37cbc033f81e51ab79c7f2736deedd58d22ebeb09` |
| `SphereContinuousSymbolCompact` | 1 | `SPHERE_CONTINUOUS_SYMBOL_COMPACT_AXIOM_TARGETS.json` | `0d7d937ec02224e513e186ce0a3ebfd7ea4a8111e192f892d844705f392308b4` |

Use ordinary `import` lines with no `module` header in the combined build entry and its native query. The two compact-defect producers use this format to consume the existing legacy coefficient-space and P02 compactness results. A legacy entry can import the other six module-format sources. Include all eight production imports explicitly. Concatenate the eight target manifests in the table order for the 32 fresh `#print axioms` commands and perform the explicit Lake build as a separate gate. In the word module the source proves the product theorem before the intertwining theorem, whereas the registered manifest and fresh query list the intertwining theorem first. Their sets agree exactly.

The 289-name preceding input was independently reconstructed in order from the actual manifests of the six preceding packets. The group sizes are 88, 66, 37, 48, 30 and 20. The 66 comprise 25 H5 names, 25 Koszul algebra names and 16 degree names. On a future cumulative validation, adding this packet would give 321 exact names. The 32 results include the scalar continuous-symbol compactness theorem, the exterior grading that anticommutes with the Dirac operator, and the distinct joint sign action that commutes with it. The matrix-valued symbol, sphere antipodal pullback identification, original equivariant Fredholm index and global embedding theorem require further work.
