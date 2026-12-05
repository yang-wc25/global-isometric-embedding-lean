# Rebuild of the published Hilbert energy and exterior parity sources

The independent audit checked two separate source revisions against their frozen packets and the remote full-file readbacks. The common Lake run then rebuilt their seven downloaded Lean sources. The two commits add 11 declarations in total.

| Source commit | Parent | Readback and comparison | Rebuilt sources | Declarations and examples |
| --- | --- | --- | ---: | --- |
| CP20 energy, `fe3b1384bb3308e73c09a433e51007c3d9841a4a` | `b74fc0943d1597a7ea45ca996b894b68a3b8a6b0` | 19 of 19 full texts and Git blobs matched. The change list had 17 paths. The existing harmonic plan and reuse review were byte-identical. | 2 | Two theorems, three independent examples |
| CP18/19 parity, `7c9e53c85b32a9cd14019ade16807e8ee0967d7a` | `b07dac267928fd39705a253f0706a4cfd34c16da` | 34 of 34 full texts and Git blobs matched. The change list had 30 paths. The two parity plans and the two shared preliminary Lake files were byte-identical. | 5 | Four theorems, three definitions, two abbreviations and eight independent examples |

The remote bytes were compared to the frozen text, SHA-256 and Git blob, and the comparison paths and blobs were checked individually. The two main updates used expected parents and disabled force. The SHA-256 hashes of `READBACK_ENERGY.json` and `READBACK_PARITY.json` are `9543490c7ff7d81ccf67d0aa86ce67a3297f35dbb0845f1c1fba87e4d33d2abc` and `a71a9ff5f41a9a1c1e4ae8f42614ff227d96ee3d07e6d09abd4ac6a41699d0dd` respectively.

## Source materialization and rebuild

All times below are UTC on 2026-12-05. The sequence was checked against both readbacks, the reset inventory and the actual Lake receipt.

| Event | Time | Elapsed until Lake began |
| --- | --- | ---: |
| Two CP20 files materialized from their readback | 19:24:01.914002 | 778.242560 s |
| Five CP18/19 files materialized from their readback | 19:27:00.100677 | 600.055885 s |
| Seven modules' reproducible local products removed | 19:27:19.404805 | 580.751757 s |
| Lake began rebuilding the downloaded sources | 19:37:00.156562 | 0 s |

The reset inventory covers 72 distinct products in the project's build directory. Each of the two modern-format energy modules had 16 products and each of the five ordinary-format parity modules had eight. All seven source digests in `Logs/parity-energy-postpublication-cache-reset.json` matched the downloaded files. The reset receipt has SHA-256 `51e96cf4bcac0c50d60ab5c3c421984e162fe66c8ddff7167f1c961785d9ed32`.

The explicit Lake command named all three consumers and the unchanged project root. Its raw output contains a separate `Built` line for each of the seven modules inventoried above. All 14 tracked project sources matched both receipt hash maps. Lake completed 2,684 jobs in 21.828431 seconds and exited zero. The raw log `Logs/selected-lake-parity_energy_post22.log` has SHA-256 `92dbb6d7d94f8cdb30f2292d62b334605e761a1be2ce843c3529251eab41ecf9` and its paired JSON has SHA-256 `e6be9572cb8753b78224e9a6ae341e6c335467e46a6a870c288ae6d425e40951`.

## Axiom coverage and compiler diagnostics

The 11 distinct printed names from this namespace exactly match the union of the three consumer query sets. All reported `propext`, `Classical.choice` and `Quot.sound`. The first set contains the CP20 energy and harmonic-kernel theorems. The other two sets contain the eight CP18 parity representation declarations and the single CP19 orthogonal-projection identity. The separately replayed original P02 trace results have their own namespace and are excluded from these counts.

Lake printed 12 module-format notices. Five came from the existing induced-metric module, two from the project target, two from the original P02 finite-sum trace, two from the original P02 exterior-parity trace, and one from the ordinary-format parity consumer's direct import of the Mathlib norm-number tactic. The explicit build and the final strict direct checks of all seven published sources returned zero. Including these two source packets, the published auxiliary scope comprises 49 theorems and 19 definitions or abbreviations in 29 Lean files. The concrete Hardy/Koszul calculation and Theorem 1 retain their separate proof obligations.
