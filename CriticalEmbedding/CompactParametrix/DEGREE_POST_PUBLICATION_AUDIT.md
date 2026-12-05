# Rebuild of the published exterior degree and compact-tensor packet

Commit `221eb7596850b2416b6cf672b6581335b1846b23` was published to main with expected parent `34763f93c4340e6be3fc2671ea75a0f039c7e28b` and force disabled. The independent audit recomputed the SHA-256 and Git blob of each of the 44 full texts returned for that commit and compared every byte with the frozen packet. The branch comparison reported 42 changed paths. The other two are the existing, byte-identical `EXTERIOR_PLAN.md` and `TENSOR_PLAN.md`. All six returned Lean files were materialized in the build tree.

| Event on 2026-12-05 | UTC | Evidence |
| --- | --- | --- |
| Six downloaded sources materialized | 19:07:04.913715 | `READBACK_DEGREE.json`, SHA-256 `27d66ecf44b3d79974267925a8a977f270a80bdb22db5de18cc7a1f085d36ba7` |
| Local products removed | 19:07:45.238108 | `Logs/degree-postpublication-cache-reset.json`, SHA-256 `7d57461f30edf7c4e79e8cdd42ead5b22b750a3925f5fd800309b25ab1a2fba8` |
| Lake began rebuilding the downloaded sources | 19:10:22.160612 | `Logs/selected-lake-degree_post20.json`, SHA-256 `4fe4efb31f87fe704650654bb7316082b9fa5ba39393194801a008be364f2b03` |

The reset lists 96 distinct reproducible products under the project's build directory, exactly 16 for each of the six packet modules. Lake started 197.246897 seconds after source materialization. The raw output has a separate `Built` line for each producer and each consumer, covering exterior grades, Hilbert degree projections and compact tensor errors. All 17 tracked project source hashes matched before and after the command. Lake completed 2,920 jobs in 16.009469 seconds with exit zero. The seven warnings concern legacy imports in the unchanged induced-metric and target-proposition modules.

The independent check compared the 20 printed qualified declarations with every public declaration and each of the three consumers' queries. All 20 reported exactly `propext`, `Classical.choice` and `Quot.sound`. It also matched the six built modules, command, timestamps, number of jobs, duration, exit and axiom dictionary against `DEGREE_POST_PUBLICATION_VERIFICATION.json`, SHA-256 `9463e4486759c035f0645cbab4b8f9e50a729b3629018c4b2e91515a3759d116`. The raw Lake log `Logs/selected-lake-degree_post20.log` has SHA-256 `f04f89fc5b431e7f3caa77cfff90872855abb7e93cc46ffd0d3c10f7643faa13`.

The containing runner exited zero. Four later direct Lean commands checked separate parity and square-zero modules. The published 20-name count comes exclusively from the six degree-packet source files. The unchanged project target continues to state Theorem 1 as a proposition.
