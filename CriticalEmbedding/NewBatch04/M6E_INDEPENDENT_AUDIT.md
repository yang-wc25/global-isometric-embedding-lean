# Independent audit of the compact Toeplitz product defect

For every positive-dimensional complex unit sphere and any two continuous complex scalar symbols, the bounded operator `T f * T g - T (f * g)` on the actual sphere Hardy subspace is compact. Its Lean statement takes only the dimension, its positivity proof, and the two symbols. The two source modules use plain imports to consume the existing coefficient-space and P02 compactness results.

The first source, `SphereNormalSymbolCompact.lean` (SHA-256 `dddfa6bd1711e9dd2a9515b37cbc033f81e51ab79c7f2736deedd58d22ebeb09`), proves two cases. On mixed words, multiplication of scalar symbols concatenates the lists on each side of the normal form. Under the actual sphere-to-coefficient unitary, the defect becomes the H5 normal-monomial defect with the original factor order. Precomposing this compact operator by the unitary and postcomposing by its inverse proves compactness back on the sphere Hardy space. The generated star algebra case then follows by `Submodule.span_induction₂`, with separate additivity and complex homogeneity in each symbol. The only algebraic membership assumptions belong to this intermediate statement.

The second source, `SphereContinuousSymbolCompact.lean` (SHA-256 `0d7d937ec02224e513e186ce0a3ebfd7ea4a8111e192f892d844705f392308b4`), obtains actual approximating sequences for each input from M6d's uniform density. The bundled continuity of the symbol-to-operator map gives three operator-norm limits for the two inputs and their pointwise product. The sphere Hardy space has the completeness of its closed polynomial subspace. These facts meet the hypotheses of P02's existing compact multiplicative defect limit theorem. The resulting operator acts on the full Hilbert space of Hardy boundary values. Positive dimension is the condition used to define the normalized sphere measure.

| Receipt | Exit | Tracked files | Raw SHA-256 |
|---|---:|---:|---|
| `m6e1-strict-03` | 0 | 32 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m6e1-build-03` | 0 | 32 | `0ff5e18e0143f6b774e49a5917d37c5648f21d0dd2dd04b881abd31481c599b4` |
| `m6e1-axioms-03` | 0 | 34 | `f62f99bb344954b97c6749d5fc7802aaab6210e2ac38362be7ffc49750c46a2c` |
| `m6e2-strict-02` | 0 | 33 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `m6e2-build-02` | 0 | 33 | `6cb762178939379d805e992788af55a0faa83b63a399826dc0e1e40ea9a1cfbf` |
| `m6e2-axioms-02` | 0 | 35 | `25239790a26cc439a45cca096db14819939bb16e853330ef9057222d2fdb273f` |

The explicit Lake builds completed 3164 and 3165 jobs. The legacy build reports a module-header suggestion. Both direct warnings-as-errors compiles have empty successful logs. I recomputed each raw log and its unchanged tracked inputs. The two individual query lists, their native outputs, and the public declarations agree on precisely two names in the first module and one in the second. The three native closures each consist of `propext`, `Classical.choice` and `Quot.sound`. The two failed first-module attempts and the second module's initial linter failure are retained. This packet establishes the scalar compact defect. Matrix-valued symbols and the Fredholm index have separate proofs.
