# Joint differential of the moving physical pencil

The public theorem `exists_central_kernel_mixedStress_joint_schur_data` takes one surjective material row at the marked point and a smooth row family on its open material neighborhood. It calls AH30 once. The kernel chart and the pencil in the central kernel are consequently the same witnesses for every affine angular coordinate map and every reference angle. On the chart, the right kernel of the central-model pencil agrees with the right kernel of the physical mixed-stress row at each material and covector.

The pivot domain is the intersection of the open material chart times all angles with the preimage of the invertible upper-left block. Continuity on that product proves openness of the intersection. The identity self-block supplies membership of the central mark. The Schur residual is smooth on this whole domain. Its ordinary Fréchet derivative includes both the variation of the material pencil evaluated at the central covector and the evaluation of the central pencil on the affine angular tangent. The derivative is evaluated before passing to the kernel-to-normal block. In particular, the choice of angular chart leaves the full material derivative visible.

The claimed surjectivity concerns the original row at the marked material. Surjectivity of the angular component of the residual, existence of an ordinary signed root, and its physical continuation require additional geometric hypotheses. The paper's original P01, P04 and P05 allocations retain these tasks. The central operator can have a zero-dimensional block, and the identity self-block argument also covers that case.

## Independent verification

The source SHA-256 is `1e3f07bb09cc65ec41d0334a0919ffe4dff17f5a04d877cc776530c254965ec0`. The complete source prefix, including its imports, type classes, theorem premises and conclusion, matches the preimplementation DAG literally. The private output prefix contained all 52 verified project and pinned-package prerequisite objects and no target object. Its graph includes the independent AH30 result and the four transitive `Upgrade` modules. The latter have source Git blobs from pinned globalEmbedding revision `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Other libraries were supplied by the pinned Lean environment.

The independent build used the PC1 artifact of `Upgrade.RankQSchurDifferential`, whose SHA-256 begins `8ecab98e`. The author build used an artifact with SHA-256 beginning `d5af61d8` from the same source blob `7279736f1729b4392afb2bb94b540fcb339db6d4`. Each source checker independently produced the same AH32 object, `b775e09db05b3e4bf4445545655cb33eaf17670f61dd5ea983a8a61c1a930a67`. The author's successful attempt for AH32 is `author-01`.

Lean 4.35.0 compiled the fresh source in 11.521 seconds with warnings promoted to errors and produced an empty source log. The subsequent native query finished in 2.293 seconds. It printed the complete type and the three axioms `Classical.choice`, `Quot.sound` and `propext`. Both commands exited 0. The five original files are in `Logs/independent/`. Their receipt has SHA-256 `b7237e2f9f0cf840e51fab0233bf927bcee6ebe6e15e4d3200a48f09d9263696`. The expanded query output has SHA-256 `8bdec76d5ee360ccb3a4e245b57a5ed4531143a58c21ed9f705025047efa4e6a`.



## Aggregate verification

The explicit Lake build completed 2,681 jobs in 15.348 seconds,
and the default build completed 2,608 jobs in 1.853 seconds.
The standalone strict query completed in 2.717 seconds and its raw
output has SHA-256 `25f6c614947cf00cb35466ff7011aba73e1d013890c64a0692be889633e1e63d`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 35 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
