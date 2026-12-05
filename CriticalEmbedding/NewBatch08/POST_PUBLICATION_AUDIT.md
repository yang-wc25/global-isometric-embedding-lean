# Published packet: exact readback and actual recompilation

This report concerns only the first B08 packet at immutable main commit
`6cfacc55d54803ceacdced0d56c8413a591d3cc0`. It does not certify the later
shoulder or multiplier drafts, and it does not prove Theorem 1.

## Remote content

All 76 published files were retrieved in full at that commit. Their UTF-8
bytes, SHA-256 values and Git blob hashes agree with the submitted files.
The isolated checkout used for the commands below was checked against all
76 retrieved files again when this report was generated. No source changed
during the completed commands.

The exact remote-file manifest and executable receipts are in
`Validation/PublishedReadback1/`. The original first packet contains eleven
Lean files, 35 public theorems and eight public definitions. Its `Checks`
entry queries all 43 declarations and contains five independent consumers.

## Actual commands and outcomes

Six direct source commands completed with
`lean -j1 -DwarningAsError=true` and exit code 0: `PacketWeights`,
`PacketShellSum`, `PacketShellPairSum`, `PacketPairJets`, `PacketFamilyJets`
and `NativePacketFamily`.

The next direct `SchwartzPacketJets` command was cancelled by this window
while still waiting for the common compilation lock. Its compiler had not
started and its queue receipt has no Lean exit code or compiler log. The
outer execution session returned 130. This cancelled queue entry is retained;
it is not counted as either a successful or failed Lean source check.

To reduce repeated queue acquisitions, the remaining gate was explicitly
changed to the following two commands on the same immutable readback:

| Actual command | Result | Raw log |
| --- | --- | --- |
| `lake build CriticalEmbedding.NewBatch08.Checks CriticalEmbedding` | exit 0, 3157 jobs; all eleven B08 packet modules actually rebuilt | `20261205T171444.644223Z-lake-build.log` |
| `lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch08/Checks.olean CriticalEmbedding/NewBatch08/Checks.lean` | exit 0; all 43 exact axiom queries | `20261205T171953.302754Z-Checks.log` |

The Lake log SHA-256 is
`bf94787107efed9f0ae95558cd2625af8600ba3420c0a710209ca1c457c98918`.
The final strict log SHA-256 is
`b3df7a294e72438c8aba8bc9b4074b352ba06facd0d7d48c1aaf68d8281b3776`.
The final 43 unique query names match the source query list exactly, in order.
Their complete axiom union is `propext`, `Classical.choice`, `Quot.sound`.

The original runner's `utc`/filename timestamps record submission to the
shared lock queue. They are not represented as compiler start timestamps.
Its `seconds` field measures the actual subprocess after acquiring the lock.
The newer main-checkout runner records queue and start times separately;
the archived original receipts have not been rewritten to invent those times.

## Scope and remaining obligations

The packet proves actual centered Schwartz derivative bounds, full finite
pair sums, explicitly normalized shell bounds and the real/Hermitian slot
identity. The full finite metric sum retains every ordered cross term.
Its shell counts, profile prices and input derivative budgets remain explicit
inputs. It does not produce the geometric sampling, actual carrier/chirp,
normal reconstruction, mean-response inversion or full global correction.

The unchanged public `CriticalEmbedding` root still imports a proposition
definition for the target. A successful build of that root is not a proof of
Theorem 1. Work continues on the separately registered W5 and W6 producers.
