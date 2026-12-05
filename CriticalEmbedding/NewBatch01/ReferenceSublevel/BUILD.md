# Author verification of the reference-family guard

The author compiled the only production source, `Gram.lean`, with Lean
4.35.0, one thread and warnings as errors. Its checked SHA256 is
`54da038c05190e497fe982be6493e5c1bbc6927380845f5429a4491164141ab9` and
its Git blob is `38237481664c4bb00410c4d99d8b58e3d2070327`.

| Check | Exit | Evidence in `Logs/production/` |
| --- | --- | --- |
| First source compilation | 0 | `first-Gram.log`, zero bytes |
| Native declaration and kernel axioms | 0 | `Queries.lean` and `first-AuditRefGram.log` |

The native query printed `propext`, `Classical.choice` and `Quot.sound`
for `exists_reference_family_gram_unit_sublevel_guard`. The 1858-byte
query log has SHA256 `2cbe721cd7d6ff6acd7a40a7caf6e7ccc1978ae6dcd3314d860e3bcf5f31df6a`.
The corresponding two-command receipt has SHA256
`fce05d6505c94c2520b4dd3a29c55d732006b799a4097363d8b82628fcbf4f77`.
The author object has SHA256
`cffe8708d25c57229fcff707dbc85e0140d6509bcfafbf1f702eeb60ae353488`.

`input-intake.json` records source and compiled-object hashes for the two direct
project imports and their key mathematical producers. From the project root,
with a matching import prefix, these commands check the source and original
queries. The second command imports the compiled new module.

```sh
lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/ReferenceSublevel/Gram.lean
lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/ReferenceSublevel/Logs/production/Queries.lean
```

## Independent and canonical verification

The independent fresh-source verification used 71 project sources and 70
prerequisite objects, then compiled this source and its exact query. Both
commands exited 0, in 5.889 seconds together. Its receipt SHA256 is
`e8be030360fa11d312cd48295c0976969e674b19c27439af27bc069a6d2361cd`.
The sole declaration has exactly `propext`, `Classical.choice` and `Quot.sound`.

The canonical aggregate also completed all three actual commands.

| Command | Exit | Seconds | Jobs or query |
| --- | --- | --- | --- |
| reference-sublevel | 0 | 9.084427122 | 2954 |
| default | 0 | 1.822118613 | 2608 |
| canonical-axioms | 0 | 2.673757922 | one exact native declaration |

All 78 project/control inputs were unchanged before and after. The receipt
`../Logs/lake-reference-sublevel-01/receipt.json` has SHA256
`c7076f16c160020dbd7d58580cee027087e736f8fad721c9c8822ff1a46657ff`. The fresh canonical query
output has SHA256 `2cbe721cd7d6ff6acd7a40a7caf6e7ccc1978ae6dcd3314d860e3bcf5f31df6a`,
identical to the author and independent exact query. These are successful
cached Lake builds plus an actual fresh strict query; they are not labelled
as a clean rebuild of all imported Mathlib sources. The default target
continues to define the requested embedding proposition and supplies no
proof of Theorem 1. AH20, AH21, AH22 and AH23 are separate later scopes.
