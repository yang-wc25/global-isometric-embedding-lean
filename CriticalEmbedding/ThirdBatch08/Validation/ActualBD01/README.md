# Actual B03 / D01 events and the separately queued repair

This is an append-only evidence packet for the existing T8-B and T8-D claims. It adds no public Lean name, no canonical Lean file, no new claim and no acceptance gate. The original PendingSnapshot01 at commit `c6b25ae0459847da8d2f80cc5329fab36b6f6fcd` remains an accurate historical capture before these events; it is not rewritten.

## Completed native commands

| Attempt | Actual UTC interval | Native result | Meaning |
| --- | --- | --- | --- |
| B `b-checks-03` | 2026-12-06 20:38:47.615642–20:39:37.633768 | 0; wrapper 0 | Repaired independent reader passed; its actual `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`. B producer had separately passed in `b-native-02`; explicit Lake remains pending. |
| D `d-native-01` | 2026-12-06 20:39:37.634106–20:39:57.597447 | 1; wrapper 1 | Hermite.Basic and Hermite.Gaussian each returned 0 and produced five genuine native facets. GaussianVacuum returned 1; its reader was not started. |

The full raw receipts, command arrays, source snapshots and outputs (including the two genuinely empty Hermite logs) are in `records.json`. Each embedded UTF-8 text carries its exact length, Git blob and SHA-256. Original foreign sources appear only as immutable data inside this owned evidence packet. The D donor check was a full byte/hash check before execution and an identity/stat check afterward; it is not represented as a second complete byte rehash.

## D diagnosis and repair

The actual 384-byte error says that `Real.pow_div_factorial_le_exp (abs_nonneg x)` supplied a proof where an explicit real argument was expected. The pinned Mathlib declaration retains its section variable `x` as that first argument. The repair inserts exactly `|x| ` (four ASCII bytes): `Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m`. The frozen 178-byte public theorem head is unchanged; no condition, axiom, option or pin changed.

The failed 4126-byte producer has SHA-256 `9e02cdb5948508ee8e2accaa1a53ed06211711266ccf7aab0966d203fef25e1c`. The repaired 4130-byte candidate has SHA-256 `05d6d51a3f59656a693d1f8688ab7f6a3423704cc44d56a9ea43b3687dfa79a7`. Both exact texts are retained. The existing D02 request started waiting at 20:42:01.180004 UTC and is the sole native request of this window. The archived D02 receipt is the historical waiting receipt (zero steps, null exits), not a result; the separate light observation is explicitly timestamped 20:58:18.437943 UTC. Later actual execution results must be recorded separately.

## Subsequent gates and mathematical handoff

D02 uses the two genuinely verified D01 Hermite ancestors and recompiles only the repaired producer and its reader. After its actual success, the already frozen BCD runner must perform the six explicit module targets and the original default Lake target, followed by J1 native/Lake and E native/Lake. Static review found no downstream configuration needing a rewrite: BCD freezes the current project source dynamically, and J1/E require the real parent receipts. Old cache inventories and probe evidence retain their original meaning and hashes.

`N01_C2_QUANTITATIVE_REUSE.md` and `INDEPENDENT_N01_C2_ORIENTATION.md` record the mathematical handoff already posted in Issue #1 comment 7464734893. For `L=1+U`, the normalized ratio lies in `[L⁻²,L²]`, its derivative is at least `L⁻³`, and J1 may use `0≤ε≤L⁻²`. Under a continuous nonvanishing determinant and an actual ambient-germ identity, a real frame change preserves the absolute normalized variable and its derivative; global measurability and the physical sampling law remain separate obligations. These documents are source/mathematical reviews, not new Lean results. The upstream N01.C2, all physical producers and other owners keep their existing scopes.

The exact global Theorem 1 and the end-to-end dependency chain remain OPEN. This packet does not promote the Target proposition definition into a proof.
