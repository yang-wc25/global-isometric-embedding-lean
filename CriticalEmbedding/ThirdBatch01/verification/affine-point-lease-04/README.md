# Fourth A1 lease: verified inputs, unknown command terminal

This record follows the three actual busy opportunities preserved in
[the preceding runtime packet](../affine-point-reuse-02/RuntimeContinuation.md).
Those historical records remain unchanged. The fourth opportunity acquired the
original shared lock and completed the read-only input guard. Its first Lake
dependency command has no collected terminal result. A1 and Theorem 1 remain
**OPEN**.

## Retained actual observations

The complete tool return objects are preserved in [tool-returns.json](tool-returns.json).
The separately recorded collection failure is preserved in
[transport-loss-observation.json](transport-loss-observation.json).
These are newly serialized containers of the retained observations, not recovered
copies of inaccessible local receipt files. The same observations were first
published in [Issue #1 comment 7469362071](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7469362071)
and independently read back in full.

| Observation | Actual result |
| --- | --- |
| Lease start, chunk `31f61d`, session `90272` | `affine-projection-lease-04` acquired the existing lock at `2026-12-07T01:45:18.254099+00:00`; no terminal return |
| Guard start/poll, chunks `bbc130` / `405e0e` | Session `42355`, no output, still running |
| Guard terminal, chunk `7d56af` | Actual exit `0`; `FROZEN_INPUTS_VERIFIED` |
| First command submission, chunk `f58504` | Runner recorded `command_started` for `lake build +Mathlib.RingTheory.Artinian.Ring` |
| Later polls, chunks `fd20e8` / `aebab3` | Session `90272`, empty output, no terminal exit |
| Collection after the environment became offline | Transport recovery timed out after 45 seconds; no command or controller exit code |

The guard ran from `2026-12-07T01:45:34.123903+00:00` to
`2026-12-07T01:45:58.927375+00:00`. Its output records 54,392 preparation
records, 54,404 filesystem leaves, 2,684 complete artifact groups, seven unseeded
groups, 4,355 closure sources, 28 project sources, three configuration files,
ten package pins and nine toolchain records. It records the exact preparation
and activation digests and 1,102,548,992 free bytes on /tmp at that observation.
Its independent lock-attempt count is zero and `fd_stat_checked` is explicitly
false. This was a read-only check inside the root-observed acquired lease, not
a second locking process or a Lean proof command.

The last command receipt observed before loss of transport was `RUNNING`,
and its log then had zero bytes. The controller emits `command_started` before
the subprocess call. This record therefore asserts submission to that runner;
it does not establish that a Lean child was spawned or that any dependency
finished. Neither A1's producer nor its importing type/axiom query was submitted.
No second native invocation, replacement controller, retry queue or automatic
wake-up was started.

The exact collection error was:

```text
write_stdin failed: Unified exec process failed: exec-server transport disconnected; failed to resume exec-server session: recovery timed out after 45s
```

Both exit codes remain `null` under `UNKNOWN_AFTER_TRANSPORT_LOSS`.
Lock release is unobserved. Later session metadata saying `None` is not an
exit record. Neither the transport failure nor the empty log establishes a
Lean source error, a successful build, an out-of-memory event or a signal source.

## Frozen source and verifier identities

| Input | UTF-8 bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| Frozen public A1 head | 960 | `f6c171bd9a87f203e221659ffec13c90c7540e7a` | `1ce74c524c5f8f31bc9c39f9f08787c6540d831e9ad6203252baec27586116d5` |
| Uncompiled A1 producer | 4160 | `2b6f4596a0dc84cb2ef962b224a1d29c24c415d3` | `855e3351dc700c674f4c440d3f3f6c14bd38c549c4bc2a5c5ae8ce1d62004a73` |
| Unrun importing query | 411 | `3d86f7abf87ebb570394985868f96b655863aa18` | `e95c1d838bade4b09e104e4757aa128d6076c534cff318effa88360ce7b58184` |
| Actual runner revision | 9796 | `45d888c889bf2e04fa2806c76d788835747d5f167` | `799480b30b8c3c82d633bffd18c225927a3e242de6ac66c2310f8b6a4bb0aa91` |
| Read-only guard | 12123 | `dcf9dba4f179c4cce9a07f011adcc844f0b29f08` | `5251805bde1940f2eb6b685926e04b22251e3e363995083dd4b5ad270caaa610` |

The producer, query and runner revisions are retained in the
[original candidate/runtime packet](../affine-point-candidate-01/RuntimeCheckpoint.md).
The complete guard is in the
[preceding packet](../affine-point-reuse-02/verify_affine_runtime_under_lease.py.txt).
The guard's actual output records the pinned Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, as well as all eight other pins.

The independent 4,231-byte guard-review receipt was written before the
disconnection: Git `a22885bd248c2d78385e5d3c6e412e268506e516`,
SHA-256 `8da002d1fffd9a62619a5014588b5e805194864c1b5bb82d30c62e2e793950de`.
Its exact final JSON text is not available to this remote-only packaging step.
This packet preserves its known identity and does not invent a substitute
original. The later independent readback of the Issue announcement did inspect
the full retained tool return objects.

## Continuation boundary

When the execution environment is restored, first inspect the original session,
lease receipt, command receipt and raw log, preserving any terminal result and
any artifacts actually produced. The prior pristine inventory cannot simply be
assumed unchanged after a submitted Lake command. Any later explicitly recorded
recovery must check the actual inputs and existing lock state and must retain
this historical unknown status unless the original result is obtained.

The mathematical handoff at [CommonRotationNeighborhoodReuse.md](../../CommonRotationNeighborhoodReuse.md)
uses existing Stress interfaces and adds no declaration, axiom or acceptance.
All canonical Lean sources, `All.lean`, package configuration and previously
accepted component results remain unchanged by this packet. The required A1
producer build, complete imported type, actual `#print axioms`, independent
native review and subsequent aggregate integration remain unpaid.
