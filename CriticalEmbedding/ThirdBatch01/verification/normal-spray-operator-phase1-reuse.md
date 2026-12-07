# TB01.SR1.O — reuse for the actual whole operator field

This is a phase-one anonymous integration check under Issue 1 comment 7472356765. It supplies no new public producer and does not take over the original P01.01.e owner. The same reference spray already has joint smoothness for every fixed vector input. The missing consumer application is simply its promotion to a continuous-linear-map-valued field.

## The actual field and two-step dependency

Let z=((t,a),y) in the original product of real time, the ambient four-column parameter space, and the slow charted manifold. Use exactly
Ω(z)=LinearMap.toContinuousLinearMap(referenceNormalSphereSpray f π R χ A a t y).
The field still uses the given f, π, R, χ and A. The declared order z.1.2, z.1.1, z.2 is the parameter, time and mark order of the existing spray.

1. At the fixed z, apply GlobalEmbedding.Paper.manifold_finite_operator_smooth_iff in the evaluations-to-operator direction. Its source model is the complete product model J. Its finite-dimensional operator domain is EuclideanSpace ℝ (Fin 4), and its fixed target is EuclideanSpace ℝ (Fin N).
2. For every fixed u, continuous-linear-map conversion preserves evaluation by definition. Apply CriticalEmbedding.Stress.referenceNormalSphereSpray_joint with the original I and IY, the original data and hypotheses, and that u; then specialize its global ContMDiff conclusion to the very same z.

ContMDiff itself means ContMDiffAt at every source point. The composition therefore proves joint smoothness of the actual operator field, not an implication from separate smoothness. No time specialization, replacement parameter family, normal frame, rank bound or moving-target trivialization appears.

The original M keeps its finite-dimensional model, IsManifold at infinity, boundaryless structure, smooth reference map and injective derivative. The slow Y only keeps the displayed charted model structure; its model is not assumed finite-dimensional and Y is not assumed boundaryless. Smooth positive R, smooth cutoff and smooth initial ambient CLM field are exactly the upstream premises. No coefficient energy, normal-valued baseline, plateau or compression-surjectivity premise is needed for this ambient smoothness check.

## Exact reuse sources

Target sources were freshly read by root at 8b71041425718dd95b0fa25608e907258570cabb. The independent reviewer freshly read the same five target source blobs at a2b7aa56b711b71e2c646cbe60b3eec021f8c2e1. Between those commits only ThirdBatch10 documentation changed. The next 2f44fc9bef3c7d8a4bec8841baf65f022ee585ef changes only eight ThirdBatch07 paths. Both reviewers computed the same project closure from actual imports.

All 18 SR1 project modules, 69033 bytes, are reused. The only additional project module is GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness at globalEmbedding pin 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b: 1316 bytes, Git 01c3a87b653eb8071edc768bbc6fffb78ec2e4ad, SHA256 942335253f7128b417c63279e8288c851ce21acb8587e265f5696d952d8d5af9. It has no project imports.

The complete source table has 19 project modules, 70349 bytes, 20 internal project edges, and two consumer-to-entry edges. Its project files have 34 direct Mathlib import edges to 31 distinct roots. NormedSpace was already a Mathlib root of the old closure; ContDiff.FiniteDimension is the one new direct root. These counts stop at the direct Mathlib boundary. They do not certify a recursive Mathlib build closure, locally present artifacts or current compiler loads. No Lake configuration change is required.

At Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679, root also freshly read the complete NormedSpace (23375 bytes), ContDiff.FiniteDimension (3851 bytes), ContMDiff.Defs (47721 bytes) and Topology.Algebra.Module.FiniteDimension (40074 bytes). The latter definitions identify ContMDiff at lines 211–212 and the finite-domain conversion and its rfl evaluation at lines 307–325. The generic criterion is already implemented upstream using contMDiffAt_iff_source and contDiffWithinAt_clm_apply. Its implementation is reused, not copied into a new producer.

The original reuse role scanned 280 canonical sources and seven archived source texts, 1624634 bytes, at the stated fixed scope, and Issue 1 through 7472199739. It found no exact whole-operator consumer for this same Ω. Five generic criterion uses and the existing referenceNormalFourColumns_contMDiff concern other operator expressions. NormalSprayFamilyReuse.md already explained the time-one route; this check makes the full-time expression precise. The bounded scan is not a global absence proof.

## Freeze and acceptance

The frozen anonymous head is 1669 UTF-8 bytes, Git 18f1e5b6a8800f76cf07b63cadf13cca947823f2, SHA256 ed08d0515cd4e03c70f0f896502d386d8da28f74a47862e7ab8842be3baa7646. The two-step micrograph is 559 bytes. The original independent interface review is 1739 bytes and the reuse delta record is 3081 bytes. They predate implementation.

Only after this phase-one package reaches main and both actual full POST reviews finish may the original proof role append a body to the identical head. Future acceptance requires an actual strict consumer compilation, an independent fresh import, a reversible retained private same-body clone with the actual full type and standard-only axiom output, and the actual source/artifact identity checks. The anonymous source itself does not retain a public theorem name.

Current native invocations are zero. SR1, SR1.L and SR1.R remain archived uncompiled candidates. Original A1 dependency and controller terminal exits remain unknown; original lock release has not been observed. The current mount does not contain the original runtime. NB10's official compiler download registration is a data-recovery effort and does not by itself establish a runnable shared generation. No duplicate download, replacement shared lock or second controller is created here.

The full moving normal-bundle morphism, common raw-parameter election, all marked derivatives, rank neighborhood and actual compression are still the original owner's obligations. Exact Theorem 1 remains OPEN.
