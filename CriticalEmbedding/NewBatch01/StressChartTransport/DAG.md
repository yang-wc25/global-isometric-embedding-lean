# AH39 — one fixed row family from a moving stress chart

## Stage and ownership

This is a phase-one contract, dependency graph and reuse review. No producer or consumer Lean file has been created for this node, and no elaboration, compilation or axiom query has been run for it. The public and anonymous heads below have been independently read and hashed by the existing proof, reuse and audit agents and by the lead. This document does not add an exported theorem or a proof of Theorem 1.

The intended exclusive paths are `CriticalEmbedding/NewBatch01/StressChartTransport/Fixed.lean` and `Consumer.lean`, together with this directory's entry points, checks and verification records. Only one public mathematical declaration is planned. Existing original-window and new-batch scopes remain untouched. The registration and immutable baseline will be recorded in `Logs/phase1.json` before implementation.

The manuscript is fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The proposed edge connects the local stress-coordinate input of the physical pencil and material derivative to the already published fixed-coordinate AH30/AH38 consumers. It is useful when a caller has chosen an independent moving stress frame. It is not asserted to be an unavoidable step for every geometric presentation.

## Literal construction and complete public head

The normed spaces and their existing norms are retained. Only S and V are finite-dimensional. No inner product, orientation, global frame, constant rank, surjectivity, or completeness of D or Y is assumed. The symmetric-square quotient is used algebraically; no topology on its space of linear equivalences is introduced. The regularity hypothesis on the moving identification j is stated only for the actual endomorphism field J on O; B has its own displayed smoothness hypothesis.

The source imports are exactly:

```lean
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.Foundations.Phase1.BundleKernel
```

The declaration context is `noncomputable section`, `open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set`, `open scoped ContDiff`, and namespace `CriticalEmbedding.NewBatch01`. The following head has four generic types and ten typeclass parameters. Its UTF-8 encoding, including exactly one final LF and excluding the code fences, is 1159 bytes with SHA-256 `a946528db98bcaa6200bdafc82b9c6f3dfd682c6d19a49ff12e29a237e57c8d7`.

```lean
theorem fixed_row_data_of_moving_stress_chart
    {D S V Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : D → S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y)
    (p₀ : D) {O : Set D} (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) :
    let E := fun p : D => ((j p).trans (j p₀).symm).toContinuousLinearEquiv
    let J := fun p : D => (E p).toContinuousLinearMap
    let R := fun p : D => (E p).symm.toContinuousLinearMap
    let Bfix := fun p : D => (B p).comp (R p)
    ContDiffOn ℝ ∞ J O →
      Bfix p₀ = B p₀ ∧ ContDiffOn ℝ ∞ Bfix O ∧
      (∀ (p : D) (q : S), Bfix p (J p q) = B p q) ∧
      (∀ (p : D) (ξ : StrongDual ℝ V),
        (normedMixedStressPencil (j p₀) (Bfix p) ξ).ker =
          (normedMixedStressPencil (j p) (B p) ξ).ker) ∧
      ∀ (v : D) (q : S), ((fderiv ℝ Bfix p₀) v) q =
        ((fderiv ℝ B p₀) v) q - B p₀ (((fderiv ℝ J p₀) v) q)
```

The lets are part of the conclusion's type. The smoothness of that same J is an input after the four lets. Bfix is the literal precomposition by the inverse relative chart; it is not an independently chosen row. The intertwining identity and the equality of right kernels hold for every p, including outside O. Only the smoothness and central derivative use O.

## Fine dependency graph

| Node | Exact obligation | Existing input | Planned verification |
| --- | --- | --- | --- |
| C0 | E(p) is the continuous linear version of j(p0) inverse composed with j(p); J(p0) and R(p0) are the identity | `LinearEquiv.toContinuousLinearEquiv`, equivalence inverse identities | Extensional equalities; no new definition |
| C1 | For every p and q, j(p0)(J(p)q)=j(p)q and Bfix(p)(J(p)q)=B(p)q | C0 and literal Bfix | Pointwise equalities on all D |
| C2 | The inverse field R and the same Bfix are smooth on O | C0, supplied hJ/hB, `contDiffAt_map_inverse`, `ContDiffOn.clm_comp` | S completeness derived locally from finite dimension |
| C3 | Original and fixed-coordinate row kernels correspond through E(p) | C1, existing `bundleRowKernelEquiv` | Reuse the actual kernel equivalence; no new kernel atlas |
| C4 | For every p and xi, the two physical right kernels are the same submodule of the same `StrongDual` V | C1/C3, `mem_normedMixedStressPencil_ker_iff` | Compare every original mixed covector reading, with both covectors unchanged |
| C5 | The center derivative is dB minus B0 composed with dJ | C1/C2, center identity C0, `HasFDerivAt.clm_apply`, derivative uniqueness | Differentiate the exact whole-domain identity; no separate inverse-derivative theorem |
| C6 | Assemble the one public result with the registered quantifiers | C0–C5 | Fresh full type and native `#print axioms`; preserve failed attempts |
| A0 | Obtain one central kernel chart and one smooth pencil for the literal Bfix | C6, original center onto hypothesis, existing AH30 | One real call to `exists_smooth_central_kernel_mixedStress_family` |
| A1 | Retain the same chart, operator family, center model, coordinate projection and operator formula; transport only the right-kernel equality back to j(p), B(p) | A0/C4 | The anonymous consumer frozen in `CONSUMER_PLAN.md` |

The order is C0 -> C1; C0 plus the supplied smoothness -> C2; C1 -> C3 -> C4; C0/C1/C2 -> C5; C0–C5 -> C6 -> A0 -> A1. C3 is existing infrastructure consumed by this leaf, not a second claimed producer.

For C5, fix q and differentiate `Bfix(p)(J(p)q)=B(p)q` at p0. The product rule gives `B(p0)(dJ[p0](v)q) + dBfix[p0](v)q = dB[p0](v)q`. The displayed subtraction follows in the additive group of Y. This uses neither q being in the row kernel nor B being onto.

## Mathematical and ownership boundaries

1. The source-coordinate correction cannot be dropped on the row kernel. In three coordinates take B(x,y,z)=x and J(t)(x,y,z)=(x+t*y,y,z). For q=(0,1,0), Bq=0 and dB=0, but dBfix at zero in direction 1, applied to q, is -1. This is a direct finite-dimensional calculation, not a counterexample to the manuscript.
2. Original P04 `kernel_row_change_derivative` concerns a target-side product H(p)B(p). Its discarded term is dH applied to Bq=0. That argument does not discard B applied to dJ q. The proposed leaf does not reprove the target-side theorem.
3. The right-kernel statement does not identify Riesz operators under a nonisometric change of stress coordinates. In Hilbert kernel coordinates the corresponding Riesz vector uses the adjoint of the inverse kernel map. Numeric frame, speed, Gram and eigenvalue estimates need their own metric transport or bounds. They remain with the original physical owners.
4. The tangent covector space is fixed in this leaf. If the tangent chart also changes, both covectors need their existing tangent-coordinate transport; this leaf alone does not supply it.
5. The canonical stress bundle is induced by applying the symmetric-square functor to tangent transitions. In a compatible induced chart one can choose a fixed tensor identification directly. This leaf serves independent moving stress charts and does not impose an unnecessary geometric assumption.
6. B08 already owns `relativeStressChart`, its contraction factorization and the corresponding cutoff jet estimates. Its published relative-chart declaration carries an inner-product hypothesis on the tangent model. The new generic source uses the algebraic linear equivalence on S directly, preserving the normed-only V contract. In the B08 Hilbert specialization the maps agree by their definitions; no duplicate public chart definition is planned.
7. Original Stress `markedAngularJet_hasDerivAt` accepts its actual row derivative as an input. It does not produce this inverse-coordinate row family. Original P04 physical election, normal lifts, signed opening, frame choice and nonzero speed remain original-window work. B06 receives supplied physical rows/frames and requires consistent material variables; its fixed-parameter derivative uses directions (0,v) when the ambient parameter is a product.
8. AH38's common host, native metric normalization and fixed-guard estimates may consume Bfix after the usual physical hypotheses have been supplied. This leaf neither chooses that physical high node nor supplies the same installed low-data class, probability law, independence, or the global theorem.

## Reuse and pinned sources

- [Normed mixed pencil and its actual-kernel characterization](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/dbf1eb249b6964fafdb6194036894d5431a42b02/CriticalEmbedding/Foundations/Phase1/WeightedPhysicalReading.lean), blob `4cc1b2894d95a495adfc2bb0dfd855fe1091189c`.
- [Actual source-chart kernel equivalence](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/dbf1eb249b6964fafdb6194036894d5431a42b02/CriticalEmbedding/Foundations/Phase1/BundleKernel.lean), blob `8121bd6efc93bd4792d780f1e83d896056bf4631`.
- [AH30 same central chart and full pencil](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/dbf1eb249b6964fafdb6194036894d5431a42b02/CriticalEmbedding/NewBatch01/MovingPencil/Family.lean), blob `c2d91bb78703993d043bb0a6fa49e3595757a9ca`.
- [B08 existing relative chart and cutoff jets](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/dbf1eb249b6964fafdb6194036894d5431a42b02/CriticalEmbedding/NewBatch08/ForcingSupportedCutoffJets.lean).
- [Original target-side frame derivative](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/dbf1eb249b6964fafdb6194036894d5431a42b02/CriticalEmbedding/SignedPencils/P04/PhysicalDerivative.lean), blob `7700a8f24aa1c2fea2845b52abe2543eb75fc692`.
- [Original marked angular derivative inputs](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/dbf1eb249b6964fafdb6194036894d5431a42b02/CriticalEmbedding/Stress/MarkedAngularJet.lean), blob `619a4f595cfdfaec30c3a93cf33625c7cbce589a`.
- [B06 actual material readings in a fixed stress chart](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/dbf1eb249b6964fafdb6194036894d5431a42b02/CriticalEmbedding/NewBatch06/MovingMaterialReadings.lean), blob `8c3c6170f2a6428609426477c5e605a0ac6f1933`.
- [Canonical symmetric-square stress bundle](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/dbf1eb249b6964fafdb6194036894d5431a42b02/CriticalEmbedding/Foundations/Phase1/StressBundleCore.lean), blob `99d1246f33a880fc60ba132815137b67f0d37ba5`.
- [Continuous linear upgrade for finite-dimensional linear equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/FiniteDimension.lean), blob `14ed5b52791ce6824bdd67e73021ccabdb947644`.
- [Literal inverse of an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Invertible.lean), blob `c5346acbf53448748c35fff04cc101787e475c71`.
- [Smooth inverse operation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean), blob `c36d516222b580b03d899cddcf972f6447575dc9`.
- [Operator application and composition product rules](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/CompCLM.lean), blob `6c8da1e83ab3c16724395d878ad1cfb8d1c2d2f0`.

The existing Lake package pins are unchanged: Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The already recorded local-critical/parallelization/globalEmbedding reuse inventory remains authoritative. This node adds no package or copied third-party implementation. The two production imports already expose the needed pinned Mathlib APIs; the consumer adds AH30.

## Implementation and verification gate

The execution environment became offline after the preceding AH38 publication had completed both readbacks. Four subsequent read-only shell requests failed to create a process because the exec-server transport was disconnected and recovery timed out after 45 seconds. No AH39 compiler was started. Remote source reads and static signatures are not local synchronization, local object availability, or compiled evidence.

On restoration, first inspect the existing environment and logs without restarting the team; synchronize only exact immutable foreign blobs and verify controls/pins. Then verify the new paths and Issue claim again. The existing three direct agents retain proof, reuse/consumer and independent audit roles. No descendants, extra team, schedule or wake-up is introduced.

Before the first compiler invocation, persist the complete source/pin intake, both registered heads and this graph. Each actual strict producer/query/consumer attempt must retain its source, command, start/end, exit status and raw output. The independent audit must use a fresh verified prefix. The lead must run the explicit All/Checks Lake target, default Lake build and a fresh full-type/native-axiom query under the existing shared lock, with every source/control input checked before and after. Do not suppress warnings or hide failed attempts. Only an actually accepted source with standard Lean axioms can be added to completed exports.

Publishing proof work must use a newly read main parent and `expected_sha` with `force=false`, then full immutable UTF-8, SHA and Git-blob readback plus exact path comparison and complete parent-tree conservation. The present phase-one documentation is not a substitute for any of these proof gates. Theorem 1 remains open.

## A2 supplemental native consumer

Registered in [Issue 1, comment 7449805655](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7449805655). The complete contract and fixed-context plan are in [NATIVE_CONSUMER_PLAN.md](NATIVE_CONSUMER_PLAN.md). This adds one anonymous check path and no public declaration; the original C0-C6/A0-A1 heads are unchanged.

NC0 freezes and deduplicates the native consumer; NC1 calls AH39 once; NC2 transports the center row/onto/corank/whole normal proposition; NC3 calls AH38 once; NC4 transports the full kernel family and dependent H predicate; NC5 retains all original native metric, readout, guard and Haar outputs; NC6 performs actual strict/independent/canonical validation after restoration. Edges are NC0->NC1->NC2->NC3, NC1+NC3->NC4->NC5->NC6. NC0 is registered; no A2 production file or Lean verification is asserted by this phase-one record.

## A3 supplemental same-chart material derivative check

Registered in [Issue 1, comment 7450803116](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7450803116). The complete contract is [SCHUR_CONSUMER_PLAN.md](SCHUR_CONSUMER_PLAN.md). One anonymous check path, `SchurConsumer.lean`, exercises AH39's fifth output through the actual existing coordinate-pencil derivative reading; no public declaration is added.

SC0 freezes/claims this check; SC1 calls AH39 once; SC2 calls AH32 once for the same c,L; SC3 transports true moving right kernels; SC4 differentiates the same local K-Riesz scalar identity on the open chart domain; SC5 applies the original actual row-derivative reading with S-Riesz; SC6 substitutes the full dB-B0*dJ term at the same direction/vector while keeping the complete joint Schur result; SC7 runs actual strict/independent/canonical gates after recovery. Edges: SC0->SC1->SC2, SC1+SC2->SC3, SC2->SC4, SC1+SC2+SC3->SC5, SC1+SC4+SC5->SC6->SC7.

SC0 is registered. No A3 proof body, production file, compilation or axiom query is asserted at this stage. Y's local finite-dimensional instance is paid by central surjectivity in the header. The derivative is obtained from neighborhood equality, not merely from the center value; dL and dBfix remain distinct. The two Riesz maps live on K and S respectively, and the final arbitrary-u reading concerns the unprojected material term.
