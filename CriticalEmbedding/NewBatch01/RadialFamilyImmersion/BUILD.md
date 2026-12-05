# Native verification of the joint radial readout

`Gram.lean` exports the declaration
`CriticalEmbedding.NewBatch01.mixedStress_gram_family_radial_immersion_at`.
Its successful source SHA256 is
`4be643d02ee0f9d74a5926cdb39171ff87228d5b1c4ee29a36391f36e0c9246f`
and its Git blob is `cff43201450ed6cc5c4026e1bd40a9029e2f681a`.

| Author gate | Exit | Native evidence under `Logs/production` |
| --- | --- | --- |
| First elaboration | 1 | `first-Gram.lean.txt`, `first-Gram.log`, `first-receipt.json` |
| Second elaboration, 3.845 s | 0 | `second-Gram.lean.txt`, empty `second-Gram.log`, `second-receipt.json` |
| Type and axiom queries, 1.951 s | 0 | `Queries.lean`, `second-AuditFamilyImmersion.log` (2306 bytes) |

The initial failure concerned function inference in two applications of
`ContDiffAt.comp`. The final proof identifies both composands in the
ambient product. The declared hypotheses and conclusion are those
registered in `DAG.md`. Both gates used Lean 4.35.0 on one thread with
warnings as errors. The query printed `propext`, `Classical.choice`
and `Quot.sound`.

| Artifact | SHA256 |
| --- | --- |
| First receipt | `a34f160e3e8ff64cdd6982b19c2a4dc89f2c7f5c7bdbebf5386e2234b517ff61` |
| Final receipt | `dc2aed634c27ca9ec7c27c5d86ad0c5fa67e47e59c65785591b152ce3a38289f` |
| Direct input inventory in both runs | `612fbd7d37e6ff42cf7f9d16fb3b768eeb63cf3688dd74c2a15e26614ce94d32` |
| Query output | `8e673c7fe75160ad06b52e571cde453bd9b91f8583ab285b232472acbbb1590e` |
| Author output object | `ff6761911890418ba97a929aa56b9f4590cd00134b08b173cc17335d8359ba48` |

The inventory identifies the published Gram-family and fixed radial-chart
source bytes and their canonical objects. Both direct inputs were unchanged
before and after the checks. Every attempt's source snapshot, output, input
inventory and receipt is preserved along with the outer runner logs.

## Canonical verification

The actual explicit All/Checks build completed2940 jobs; the default root completed2608 jobs. The fresh strict query prints the one complete public type and its native axioms. All three gates exited zero with74 unchanged source/control inputs. These are scoped cached builds, not a clean proof of the main theorem.

| Gate | Seconds | Exit | Raw SHA256 |
| --- | --- | --- | --- |
| radial-family-immersion | 9.267507706 | 0 | `c9b293462ca63fc8cf473546bf7241a376399663f03e1c61c2d45d822625c9ed` |
| default | 1.686320596 | 0 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| canonical-axioms | 2.598819949 | 0 | `56c1c261105f7defb5454019ad1130ed161f33d39a67e3782e1f86d4aa61dafd` |

[Canonical receipt](../Logs/lake-radial-family-immersion-01/receipt.json), SHA256 `a7503a88f9d77be4f2d321ee8f14897ed58956acd5533fe8a676ebc1b3b0588b`. The exact public closure contains only propext, Classical.choice and Quot.sound.
