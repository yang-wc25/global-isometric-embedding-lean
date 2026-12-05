# Persistent Gram family sublevel estimate

The author checked `Gram.lean` with Lean 4.35.0, one thread, and warnings
treated as errors. The checked source has SHA256
`586e45159b5f2c599349e82290c0864d2d52652d25f47edc755f1b9059dd1de0`
and Git blob `439ab18e1dde5e2729420f3082bea3aaf342bfd1`.

| Author check | Exit | Evidence under `Logs/production/` |
| --- | --- | --- |
| Initial source | 1 | `first-Gram.log` and `first-receipt.json` |
| Final source | 0 | Empty `second-Gram.log` and `second-receipt.json` |
| Exact declaration and kernel axioms | 0 | `Queries.lean` and `second-AuditFamilyBound.log` |

The first attempt required explicit arguments for the smooth projection
and the unit norm of the coefficient linear map. The final proof retains
the registered hypotheses. The native query returned `propext`,
`Classical.choice`, and `Quot.sound`. Its raw 2066-byte log has SHA256
`744f40accb829939ba55666af3a9acf290a49152137ab20c4e134df7d152e3ca`.
The final receipt has SHA256
`81465009abd533b35d15a1332cdd4464f9b7896cd92396a8d0edf3944684d94d`.
The author object has SHA256
`6170a24e0892a474e02d06f4255ebc6f01d11d80ca6c6ff0dfa6807592d26f21`.

The input inventory records the source and object hashes of the material
family and coefficient and measure interfaces. The two receipts preserve
the actual source and query commands. The source and query files can be
checked against an import prefix containing those compiled dependencies.

```sh
lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/FamilySublevel/Gram.lean
lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/FamilySublevel/Logs/production/Queries.lean
```

The second command imports the compiled family sublevel module.

## Independent source and canonical aggregate verification

The independent auditor freshly compiled the sole source and queried its
full exact declaration in a two-command batch taking 7.105 seconds. Both
commands exited 0. Its receipt SHA256 is
`9eb46f8cffac1b5581790582f21f36f92660a56d4f62378d19805e9fa9294aab`;
the raw query is byte-for-byte identical to the author and canonical fresh
queries. The 67-source dependency graph and all 66 predecessor object
provenance records were separately checked. Original evidence is under
Logs/independent/ and the mathematical audit is Audit.md.

| Canonical gate | Actual result | Seconds | Raw log SHA256 |
|---|---|---:|---|
| Explicit All and Checks | exit 0; 2940 jobs | 10.901521 | `10d9a38b4f91c69497ccd6827c7057a444585f5c651cb85f2aa71cd80e7cc91b` |
| Default lake build | exit 0; 2608 jobs | 1.851775 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Fresh strict one-name query | exit 0; exact declaration | 2.672027 | `744f40accb829939ba55666af3a9acf290a49152137ab20c4e134df7d152e3ca` |

The aggregate receipt is ../Logs/lake-family-sublevel-01/receipt.json,
SHA256 `a9e3fc0c07d92599f36cb3eb37824ba10eba4fabf8c7145acc3785148945ba27`.
All 74 project source/configuration inputs were unchanged before, after and
on current main synchronization. The complete exact declaration depends
only on propext, Classical.choice and Quot.sound.

## Quantifiers and remaining geometric inputs

One open material neighborhood U is selected before the arbitrary compact
material set T contained in U and before its model Haar measure mu. The
positive coefficient and cutoff and positive natural exponent denominator
are selected before the material point, original normalized quadratic and
threshold. They may depend on T and mu. The material space need not be
finite dimensional; compact T does not mean all of an infinite-dimensional
open U. Only the angular space is finite dimensional and nontrivial.

Only the reference angular slice is analytic. The actual Gram-normalized
quadratic readings are jointly smooth on their guard; B07's localized
measurable family supplies measurable global slices without imposing
regularity outside that guard. The zero-order value-window and positive
ray-order cases feed the published parametric cover theorem. No new
perturbed analyticity, global chart measurability or pre-existing desired
sublevel estimate is assumed. The supplied joint chart and actual Gram
coefficient family still have to be produced by geometric upstream work.
ReferenceFamily, ReferenceSublevel and RadialImmersion are separate scopes.
