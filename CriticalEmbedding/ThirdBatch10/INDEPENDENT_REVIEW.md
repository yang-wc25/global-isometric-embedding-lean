# Independent native verification of TB10.N01

The explicit target build and a separate Lean audit process both accepted the reviewed production code. The result is one named theorem on the pushforward of restricted product measure and one anonymous application to an actual affine-contracted weighted law.

## Exact sources

| File | Bytes | Git blob | SHA-256 |
|---|---:|---|---|
| SubmersionSlicing.lean | 4485 | 3cd89cfff3484a29c8370215d146bf67856eca7f | 77d562a7eb85df3f87c0a78f037f654c47943ac18ff32b31d294434dfa45e7ef |
| Checks.lean | 2361 | 258a7db6fea7fdcf57ae3e631a0b03d9094bff96 | b8d3ba36925b704f73a48996f9fe7bdcc46de938da8160df979cd85d4912a1d0 |
| NativeVerification.lean, independent temporary query | 3048 | 9d21b64508d57fb30fa4f8af0e0f86a5efe74d0e | 07f679ed21cbf87d4d81ffe4ed38b0ded9836c213ead9e5c2cd1103dbc79edc5 |

The complete production header agrees with the registered signature. The named audit replay of the anonymous proof reproduces the 2022 source bytes starting at the original example after reversing its single change of declaration introducer. This replay lives only in the temporary audit module. The independent query hash matches the value recorded before execution.

## Explicit target and independent query

| Command | UTC on 2026-12-06 | Exit | Complete log SHA-256 |
|---|---|---:|---|
| lake build CriticalEmbedding.ThirdBatch10.Checks | 16:41:59–16:42:46 | 0 | a13d6cd6745101cfa61000e0d493d6f22de76060b9b96fbd12abbaa33b73fb74 |
| lake env lean -j 1 -R ../notes/audit ../notes/audit/NativeVerification.lean | 16:45:32–16:45:45 | 0 | 36f790dff1732b01d92c239e1775807e73ea45acc98edfc6b1a95062f05748d1 |

I read both complete logs, independently computed their hashes, and compared them to the command receipts. Each receipt records native_started=true, source_unchanged=true and the same two reviewed source hashes. The first log (6759 bytes) reports 2838 jobs and explicitly identifies the two local modules as Built in 4.2s and 2.8s. It shows compatibility hints about legacy imports, including one for the production module. The second log (1821 bytes) reports a naming linter hint for the implicit measurable-space instance in the temporary query.

The exact type ascription elaborates at universe u over every measurable space Y, measure μ and measurable B, real endpoints and positive c, and measurable f with the given absolute derivative floor along each fiber over the whole closed interval. The resulting left side uses f itself and the restricted product measure. The coefficient on the right is μ(B) times the inverse of ofReal c. I checked the complete printed type and each of the three actual transitive axiom outputs.

| Queried constant | Actual transitive axioms |
|---|---|
| CriticalEmbedding.ThirdBatch10.map_restrict_prod_Icc_le_of_abs_deriv_ge | propext, Classical.choice.{u}, Quot.sound.{u} |
| CriticalEmbedding.NewBatch07.Sublevel.map_withDensity_le_of_map_le_smul | propext, Classical.choice.{u}, Quot.sound.{u} |
| _private.NativeVerification.0.weightedConsumerReplay | propext, Classical.choice.{u}, Quot.sound.{u} |

The receipts for these commands have SHA-256 ff86e7d6001d9515acff44543d140bf4603cfde40046886540ecd266fcdbd377 and b246e86a8a8262372f3f6f4bef7478ff9ef6e0a12a14ca64ea54f753bd216623, respectively. Original Q02.03 still requires the actual spectral ratio, uniform floor on a containing interval, chart and input density for its realized law. ThirdBatch08 retains ownership of its arithmetic exceptional set and normalized probability consumer. The general manifold embedding theorem remains open.

## Default entry

The separate `lake build` ran 16:47:34–16:47:55 UTC on 2026-12-06, completed 2608 jobs and exited 0 with both production-source hashes unchanged. I read the complete log and receipt, recomputed log SHA-256 e12c026006c91c3821f23b5a992ee7e5dfafa004b8c2924e0109e6509f90390c (1909 bytes) and receipt SHA-256 9ea2d0ce5d667cef99f1366fd2f11d2529a1d741f503704a15d1bedfb124b4ad (786 bytes). The output identifies the old induced-metric dependency as Replayed, Foundations.Target as Built in 12s and the root module as Built in 2.3s. It includes legacy-module import hints. The root source and Foundations.Target were checked against their pinned Git blob IDs. The staging copies of lakefile.lean, lake-manifest.json and lean-toolchain each contained one additional trailing LF relative to the pinned tree during this round. Dropping it recovers the corresponding exact blob in each case. Their pins agree.

The default root imports the proposition-definition module. This command verifies that entry, while the explicit target and the separate three axiom queries verify TB10.N01. None of these commands supplies a proof of PrescribedMetricTarget from the paper's quantifiers.
