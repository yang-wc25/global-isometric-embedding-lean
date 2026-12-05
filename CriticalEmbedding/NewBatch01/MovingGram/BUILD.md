# Verification of the moving prescribed-cometric pencil

The single theorem is `CriticalEmbedding.NewBatch01.tangent_cometric_on_moving_kernel_chart`.
The successful production file `Family.lean` has SHA256
`789812cf1b20050934e252ad3b7ff632d896d441cd69b802ef280497fe1aecc3`
and Git blob `8717b88188ea7e229ed2067fed0105ba8677ab53`.

| Author command | Exit | Elapsed | Raw evidence under `Logs/production` |
| --- | --- | --- | --- |
| Strict source elaboration | 0 | 15.137 s | `first-Family.log` (empty) |
| Exact `#check @` and `#print axioms` on its public name | 0 | 2.666 s | `first-Queries.log` (2576 bytes) |

The first attempt passed both commands using Lean 4.35.0, `-j1` and
`-DwarningAsError=true`. The file uses the pending-instance depth already
recorded in the public pre-code head. The one query reported `propext`,
`Classical.choice` and `Quot.sound`. Its source, the production snapshot,
the two outputs, the runner and the complete receipt are kept together.

| Author artifact | SHA256 |
| --- | --- |
| Receipt | `44942bae8a1be7ea3e8ef3154e3152910750b8b04b6e8e3ed857002c2469cfb5` |
| Three source/object/producer-receipt inputs | `2c08f449a69c8832b4e40ae38d46a5b8c619cb6f314b9995f22c0386e3054ed3` |
| Query | `d5c498595e87123f8eb1041f346c691c4e4241c37bbf037c622f26da5e16aed3` |
| Query output | `39f830cc961a61e8f8e012a1198586831974562004ae175da3b020c9648376b2` |
| Author object | `b9c419bbaa69a08a16afd6c296a0b00c7e766d35aece042f3be23790769eeeba` |

The independent and aggregate runs are documented in `Audit.md`. The
explicit Lake build completed 3187 jobs, the default build 2608, and
the fresh single-name query passed. The aggregate check covered 85
unchanged input identities.

## Canonical verification

The actual explicit All/Checks, unchanged default root and fresh strict full-type query all exited zero with85 unchanged source/control inputs. The printed type has no depth ellipsis and the unique native closure contains only propext, Classical.choice and Quot.sound.

| Gate | Jobs | Seconds | Raw SHA256 |
| --- | --- | --- | --- |
| moving-gram | 3187 | 13.486057768 | `63ef74e94b34456685b700541f12069bb00c50efcec25b00da1894dd18969b8a` |
| default | 2608 | 1.827036875 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| canonical-axioms | one fresh query | 3.205551989 | `4fbb8f30473879fcf26399d563bce296a905870c7853d8ee4cbfbc1246e2d41a` |

[Canonical receipt](../Logs/lake-moving-gram-01/receipt.json), SHA256 `0422bc1cc7ea73e2052e4897fb0b66a822a66069260829c73aec1600255344ca`. These scoped cached builds do not prove Theorem1.
