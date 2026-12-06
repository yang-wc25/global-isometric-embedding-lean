# Independent review of the NI1 public interface and reader

**GO for one public theorem and one anonymous reader.** I independently extracted the two fenced headers of the 9,258-byte `CubicNonzeroIncidence-PublicPlan.md` (SHA-256 `ddc0dfefd50cd7f4f19628f3606dd763beb8a6f3da9de7a85a4d242635735e59`).

| Header | UTF-8 bytes including final LF | SHA-256 |
| --- | ---: | --- |
| Public producer | 1,120 | `2b0585eb913aa4baf39905ee7650e5e0cef0283afc66d071ad7c0d8fcbdccbfc` |
| Importing reader | 995 | `9d251ee99949726f3a71afc08fd7b49fbf5bec19532fb8eed8efe76827e8bba0` |
| Shared binders and conclusion | 884 | `23e75ff994e27b94031a9347e26da271c41a9e84f2bd77d23200e7a520af0885` |

Replacing the unique `theorem cubicWitness_nonzero_incidence` command label by `example` reproduces the 1,089-byte historical header exactly. The reader replaces only the original three imports with `import CriticalEmbedding.ThirdBatch06.CubicNonzeroIncidence`. Its namespace and complete anonymous statement equal the historical bytes. The two local polynomial families and their spectral difference remain let-bindings. The sole proposed public name is `CriticalEmbedding.ThirdBatch06.cubicWitness_nonzero_incidence`. The reader can supply `(ρ := ρ)` and directly apply the theorem at the five fixed data arguments.

The planned native evidence covers an explicit Lake build of the reader target and its producer dependency, a strict producer elaboration, a fresh strict importing reader elaboration, and a default Lake build. The fresh importing run can execute the two queries on that same fully qualified public name. Retain its complete `#check @` type including all universes, the raw `#print axioms` output with `pp.all` and `pp.universes` disabled locally for that command, the per-stage exit codes and exact source hashes. Reject truncated types and any reported dependency outside `propext`, `Classical.choice`, `Quot.sound`. A private duplicate is unnecessary here because the public theorem itself is queryable. Neither canonical source existed during this review. Native invocations and new registrations in this review were zero.
