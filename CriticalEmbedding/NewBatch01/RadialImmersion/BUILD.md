# Positive radial immersion verification

The sole production source `Gram.lean` exports
`CriticalEmbedding.NewBatch01.mixedStress_gram_radial_immersion_at`.
Its frozen SHA256 is
`d69dee8710491385e580f6397d562b91fbc81f39d4c6a7db123abb45cd608b27`.
The exact source and inventory are in `Exports.json`.

| Actual gate | Exit | Seconds | Scope |
| --- | --- | --- | --- |
| First author strict source | 0 | 4.909976 | One production source, warnings as errors |
| First author exact native query | 0 | 3.024596 | The full type and kernel axioms |
| Independent strict source and query | 0 / 0 | 6.312 total | Fresh object, 65 project sources and 64 prerequisite objects |
| Canonical explicit Lake build | 0 | 9.987621316 | 2938 jobs, All and Checks |
| Default Lake build | 0 | 1.932756636 | 2608 jobs, public target definition |
| Fresh strict canonical native query | 0 | 2.589002771 | The exact one declaration |

The author receipt `Logs/strict-01/receipt.json` has SHA256
`ea6686e3adaf75b6740a7174736de6c6758819e46342866a415ecec116c4917d`.
Its 69 source/control inputs were unchanged. The strict author command
produced object SHA256
`16bf6db3694ab7de43b87f01977ae579adf21b25b839ccdb9189835331ab0394`.
That object is linked to this strict command, not to the later Lake command.
The independent receipt has SHA256
`efe3e1fc80e5e46a7db07ae7d657e3f797a0fe584ca8a390ec2f5bc6866fcb87`.

The complete canonical receipt is
`../Logs/lake-radial-immersion-01/receipt.json`, SHA256
`323b1b9a08e12f47911c12beff38176d558e298e4b418da4b0774beb2bf87c7b`.
All 72 canonical project/control inputs were unchanged. The explicit build
raw output has SHA256
`94575c434c8821cecb1e6b4e16cf095fc61524595d430acd5c673b268e2d8948`.
The fresh canonical query has SHA256
`ce5176c2500d810553c37c028ae8bcd23beb16dda9646d778ed1266fc28de22a`.

All exact kernel queries list only `propext`, `Classical.choice` and
`Quot.sound`. The independent query differs from the canonical printout
only in the display qualification of `Phase1.mixedStressPencil`; the
elaborated signature and axiom set are the same. `Audit.md` records that
comparison. No source attempt failed, and no interrupted or failed command
is counted as successful here. These are actual cached Lake builds and
fresh strict queries, not a clean recompile of all imported dependencies.

This scope proves a local immersion and explicit differential splitting.
It does not prove a Hausdorff comparison, physical sampling density,
uniform material bounds, or the global embedding theorem. The separate
RadialMeasure, GramCoefficients and NativeGram scopes are excluded.
