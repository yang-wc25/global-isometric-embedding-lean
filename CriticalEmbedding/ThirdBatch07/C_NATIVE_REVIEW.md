# Independent native review of the first nine C07 theorems

On 2026-12-06 the independent reviewer checked all nine theorem signatures against the published blueprints and ran both consumer files with Lean 4.35.0, compiler revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Every anonymous example uses the full frozen statement and supplies every argument to the actual public declaration. Each consumer also runs `#check @` and `#print axioms` on each theorem. Both commands ran from the project root under the shared build lock.

```sh
lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch07/IndependentChecks.lean
lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch07/TransportIndependentChecks.lean
```

| Consumer | UTC interval | Exit | Complete signatures accepted | Raw stdout/stderr bytes | SHA-256 of raw log |
|---|---|---:|---:|---:|---|
| IndependentChecks | 16:52:54–16:53:07 | 0 | 7 | 11,568 | `18681ff6f1cb3cd4882314b78df45d978bb27bd81aa05a6b69833a7e40a4c5d7` |
| TransportIndependentChecks | 16:55:49–16:55:55 | 0 | 2 | 4,053 | `7666d619980a71899c6dcb7e856c38c322b02367f5997cd6251f62f2a143e64e` |

Each of the nine kernel reports lists precisely `propext`, `Classical.choice` and `Quot.sound`. The reviewer matched the names in the raw output to the expected declaration list. The source Git blobs recorded before and after each run agree. The two consumer blobs are `96bbd387af0d5cf23b9d6ef26a8106533a054207` and `5c77d02692970c79b57aaf272fcbfbc7e0cc9d16`. The producer blobs are `d3762b8d` (terminal packet identity), `85b32e0a` (finite jets), `97a5f8f9` (full tensor), `9d18ae4a` (physical frame widths) and `0be96edc` (transported vector packet).

The checked conclusions concern the ordered mixed Gram of the actual main and strong positions in a native chart. They include a common finite-grade tensor bound, physical old-column inputs and the local vector residual represented in a fixed orthonormal basis. The estimate retains both differentiated-column contributions, pays the residual-fiber dimension for the basis expansion, and uses orthogonality on the common supports throughout the open chart. The geometry must still produce the same globally elected fields, valid local trivializations and overlap identifications, jointly controlled physical widths and derivative budgets. The complete H7 shape and Gram estimates, I04 installation, subsequent correction and convergence, and Theorem 1 remain open.
