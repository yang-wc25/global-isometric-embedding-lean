# T05-Z1T — The tangent image of the actual regular zero set

## Scope and prerequisites

One anonymous consumer of T05-Z1 uses its returned atlas and immersion to identify the tangent image of the actual inclusion with the kernel of the original derivative at each zero.

The planned paths are `CriticalEmbedding/ThirdBatch05/{Z1_TANGENT_BLUEPRINT.md,z1-tangent-declaration.txt,Z1TangentChecks.lean}` and receipts under the existing `verification/`. The coordinator adds T05-Z1T to the existing DAG. There are zero new public declarations. Implementation follows registration, plan publication and two complete fixed-commit readbacks. The actual incidence space, projection, bundle equation and normal bundle in TeX 1513–1531 belong to Stress/Incidence.

Z1's published plan is `66946b1e200430e6e62fca66f76831aebafd5aab`. Its preserved producer is 11,821 bytes, Git blob `de05e93d3839c8c6b4bff78d0e3469f62a44bab0`, and its existing level-shift reader is 2,527 bytes, blob `df97016cb8165a1130bec34d1dd08bb9144f4239`. Both await native verification. Session 2020 has UNKNOWN terminal status after transport failure. Reconcile it against its frozen inputs and existing K2/K3 evidence.

## Frozen anonymous declaration

Use `module`, namespace `CriticalEmbedding.ThirdBatch05`, universes `uE uF` and exactly two ordinary imports.

~~~lean
import CriticalEmbedding.ThirdBatch05.RegularZeroManifold
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
~~~

The second import exposes the vector-valued derivative. `Immersion.lean` privately imports it at line 12, so its source is already a Z1 build prerequisite. The frozen head has 744 UTF-8 bytes including its final LF, Git `580d0b2e92987835f8e966ca33d3f570678d2b62`, SHA-256 `b96af28e08d23895e7ccbfb28e65078d979cedb8addb3df9dd35e3fd7f583464`.

~~~lean
example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ x ∈ U, f x = 0 → Function.Surjective (fderiv ℝ f x)) :
    let Z := {x : E // x ∈ U ∧ f x = 0}
    let D := Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
    ∃ A : ChartedSpace D Z, letI : ChartedSpace D Z := A
      IsManifold 𝓘(ℝ, D) ∞ Z ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ (Subtype.val : Z → E) ∧
        ∀ z : Z, (mvfderiv 𝓘(ℝ, D) (Subtype.val : Z → E) z).range = (fderiv ℝ f z.val).ker
~~~

## Six obligations in the anonymous proof

1. Apply `CriticalEmbedding.ThirdBatch05.exists_regular_zero_set_smooth_embedding` once to `U,f,hf,hreg`. Install its `A` and manifold on `Z`, and return the same manifold and embedding. Write `i : Z → E` for `Subtype.val`.
2. Fix `z : Z` before using regularity. Set `x = i z`, `P = fderiv ℝ f x` and `L = mvfderiv 𝓘(ℝ,D) i z`. Openness and `hf` give differentiability of `f` at `x`. The smooth embedding gives differentiability of `i` at `z`. Each element's second property gives `f ∘ i = fun _ => 0` on all of `Z`. Apply `mvfderiv_const`.
3. Prove `L.range ≤ P.ker` pointwise. For a normed space `Y`, write `e_y = NormedSpace.fromTangentSpace y` for the canonical equivalence from its tangent at `y` to `Y`. In the vector-valued differential of the composite, the output identification is `e_(f x)` in `F`. For the outer differential, `mvfderiv_eq_fderiv` gives `P ∘L e_x` with `e_x` in `E`. For the inner map, the definition of `L` is `e_x ∘L mfderiv I_D I_E i z`. The actual chain rule `mvfderiv_comp z hf' hi'` uses the ordinary manifold derivative of the inner map. Apply this equality to a tangent vector to read off `P (L v) = 0`.
4. Apply `hemb.isImmersion.mfderiv_injective (by decide) z` and compose its injectivity with that of `NormedSpace.fromTangentSpace x`. This gives injectivity of the actual `L`. `LinearMap.finrank_range_of_inj` evaluates the dimension of its range on the source tangent space.
5. Let `T := (TangentSpace 𝓘(ℝ,D) : Z → Type _)`. Use `VectorBundle.continuousLinearEquivAt (R := ℝ) D T z` and `.toLinearEquiv.finrank_eq` for `finrank ℝ (T z) = finrank ℝ D`. The installed manifold supplies the tangent vector bundle. This equivalence uses its preferred trivialization at `z`. On the equation side `hreg x z.property.1 z.property.2` makes `P` onto. Apply `LinearMap.finrank_range_add_finrank_ker`, `LinearMap.range_eq_top`, `finrank_top` and `finrank_fin_fun` to obtain `finrank ℝ P.ker = finrank ℝ D`. No global base point or dimension inequality is required when `Z` is empty.
6. Apply `Submodule.eq_of_le_of_finrank_eq` in the actual ambient `E` to the inclusion and equal dimensions. Its finite-dimensionality requirement on `P.ker` follows from that of `E`. Zero-dimensional spaces and disconnected `U` are allowed.

## Fixed reuse evidence and ownership

Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean to `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The source check covered all 79 indexed manifold modules plus 18 implicit-function, inverse-function and tangent-cone modules. It found no direct regular-level image/kernel equality. Scope review covered 906 Issue #1 comments through 7465983491. Z1 supplies the atlas and inclusion. T1 compares the ambient tangent cone with the kernel, and Stress owns its geometric specialization.

| Pinned file under Mathlib | Reused declarations or instances | Git blob |
| --- | --- | --- |
| Geometry/Manifold/MFDeriv/NormedSpace.lean | `mvfderiv` (608), `mvfderiv_const` (706), `mvfderiv_eq_fderiv` (773), `mvfderiv_comp` (828) | `b1ec1dd904929e996fe376f7ebbfcdab40246e57` |
| Geometry/Manifold/Immersion.lean | `Manifold.IsImmersion.mfderiv_injective` (1013) | `535373e822f5049e9bce389afa334629c395d72a` |
| Geometry/Manifold/VectorBundle/Tangent.lean | `TangentSpace.fiberBundle`, `TangentSpace.vectorBundle` (186–190) | `08a2bb52fbe4ccf7d8e96ce3a185ef61d4ccc476` |
| Topology/VectorBundle/Basic.lean | `VectorBundle.continuousLinearEquivAt` (534–539) | `1d7abae47792f25c6c5902929043d0e78a8d9b14` |
| LinearAlgebra/Dimension/Finrank.lean | `LinearEquiv.finrank_eq`, `LinearMap.finrank_range_of_inj` | `fd96f2b223c7551d3618da2068b027bd7bc63520` |
| LinearAlgebra/FiniteDimensional/{Lemmas,Basic}.lean | rank–nullity (173), `Submodule.eq_of_le_of_finrank_eq` (258) | `df7fee03d9459669352f630d7631741e9f96314c`, `e6592f1d73e5a8375877ae5b0c6b53fd073d916a` |

[Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib) · [Z1 plan](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/66946b1e200430e6e62fca66f76831aebafd5aab/CriticalEmbedding/ThirdBatch05/Z1_BLUEPRINT.md)

The original closure has all 14 modern B01 prerequisites, 2,338 Mathlib modules and 280 other package modules. The second import is already in this closure. Z1T adds one project reader. This inventory is a source/object availability record.

## Four gates after Z1 acceptance

Reconcile session 2020 and require native Z1 acceptance first. Use the existing serialized queue and pins.

1. Strictly elaborate the canonical anonymous reader with a fresh output prefix and `-DwarningAsError=true`.
2. In a verification copy replace only `example` by a private theorem name. Compare exact body bytes, strictly elaborate the copy, and emit the full type with `#check @` and universes plus `#print axioms` on that private name. The canonical example is anonymous.
3. Run `lake --no-cache --wfail build CriticalEmbedding.ThirdBatch05.Z1TangentChecks` as the explicit project target.
4. Run and record default `lake build` separately, including its root coverage and existing warnings. Preserve actual commands, exit codes, source hashes and full type/axiom output. Report the explicit target's result independently of the default build.

## Registration and publication preparation snapshot

The coordinator registered this sole complementary consumer in [Issue #1 comment 7466339739](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7466339739) at 2026-12-06T22:40:26Z. The complete 4,019-byte posted body was fetched back and compared exactly, with Git blob `771924d28d7d8e1c88d175fc9499caba6054188b` and SHA-256 `ca59bf9f75fb1cfb9ae90c98c5494f4caa90e3ebc189f7f7cec3b13f6e90b9f0`. The latest intake reviewed before registration was main `f9255bceac22de75c95c90a981a76064402ed5c4`, root `35eef1a0fb79229fd72c081a41e922688680fb90`, and this window's tree `954a2bdb180394658be2216033b06ed505c21fae`. The additional Issue comments were read through 7466309971, including ThirdBatch06's R1.F claim. None overlaps this fixed-target tangent-image consumer. All three planned paths were absent. Root control files and the NewBatch01, Stress and Foundations subtrees were unchanged.

The preceding 7,923 bytes (69 LF) are preserved verbatim: Git `058daf0b672bcbc126eb53b2e584ea13e0ef3461`, SHA-256 `7d2d01b469f39111a887e671cdcbad4680bfa9a439d3056ba9e16ef30171f7fe`. The original audit independently reconstructed and checked that full text, its one 744-byte head, the six obligations, seven pinned API sources and the four future gates. A forwarding typo in the auditor's first received copy was explicitly corrected before that full hash check; the root's frozen original did not contain it. The full-scan 79+18 counts belong to the reuse role's source inventory; they are not a new root scan or a native result. The coordinator separately fetched and rehashed nine directly relevant pinned Mathlib sources. Their identities and the scope of this evidence are in `verification/z1-tangent-reuse.json`.

The original Z1 phase-one dual-read gate completed at 2026-12-06 22:04:02 UTC. Its 11,821-byte producer and 2,527-byte reader are complete source candidates archived at `ec22347ccca133f7ed8cb636f3c19d670a546fc5`. That archive's separate actual root and independent complete readbacks finished at 22:21:39 UTC; their original 12,088-byte and 3,962-byte records are included unchanged with this packet. These are cloud-side immutable-source checks, not Lean executions. No canonical Z1 Lean source was published by that archive.

At 2026-12-06 22:42:52 UTC, session 2020/fresh20-02 remains `UNKNOWN_AFTER_TRANSPORT_LOSS`; no Lean or wrapper terminal exit, final summary or released-lock observation has been obtained. The execution environment is offline. The DAG status refresh records this for K2/K3 and records Z1's archived candidate state without changing their mathematical heads or dependencies. Its other ten existing nodes remain unchanged. T05-Z1T is added as one child of T05-Z1 with zero new public names; no theorem body has been authorized or written. Its four gates and all Z1 native gates remain unrun. Accepted public objects remain 18, and the exact global Theorem 1 is OPEN.

Implementation authorization still requires the complete final phase-one packet to be published on current main using its actual sole parent as `expected_sha`, `force=false`, followed by root and original audit full readbacks at that final fixed commit. If main advances during review, preserve all other paths and repeat the final-parent and final-commit checks. After that gate, source-candidate work may proceed; native work must first reconcile the original environment, session, receipts, frozen inputs and shared lock, and then retain the original serial order through actual Z1 acceptance. No second native request, new environment, timer or automatic wake is authorized by this document.
