# C01.4.H6 · Actual homogeneous rank incidence on one rectangular pivot

This is a phase-one proposal only: no proof body and no native claim.
Proposed public name: gramHomogeneousRankBadProjectionNull.
Proposed source: CriticalEmbedding/ThirdBatch04/GramRegularity/HomogeneousIncidence.lean.
Namespace CriticalEmbedding.ThirdBatch04.GramRegularity.
Open CriticalEmbedding.Coefficients.Continuation Set MeasureTheory; scoped ContDiff Matrix.Norms.Elementwise.

```lean
theorem gramHomogeneousRankBadProjectionNull {p c m n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (Q : (Fin p → ℝ) × X → Matrix (Fin (c + n)) (Fin (c + n)) ℝ)
    (read : (Fin p → ℝ) × X → RectPivotData c m n × RectBlock m n)
    (hQ : ContDiffOn ℝ ∞ Q U) (hread : ContDiffOn ℝ ∞ read U) :
    let fullRows : (RectPivotData c m n × RectBlock m n) →
        Matrix (Fin c ⊕ Fin m) (Fin (c + n)) ℝ := fun w =>
      (Matrix.fromBlocks (Matrix.of w.1.1) (Matrix.of w.1.2.1)
        (Matrix.of w.1.2.2) (Matrix.of w.2)).submatrix
        id (finSumFinEquiv : Fin c ⊕ Fin n ≃ Fin (c + n)).symm
    (∀ z ∈ U, read z ∈ rectangularPivotOpen c m n →
      (Q z).IsSymm → (Q z).det ≠ 0 → (fullRows (read z)).rank = c →
      fullRows (read z) * Q z * (fullRows (read z)).transpose = 0 →
      ∀ W : RectPivotData c m n × RectBlock m n, ∃ δ : Fin p → ℝ,
        fderiv ℝ Q z (δ, 0) = 0 ∧ fderiv ℝ read z (δ, 0) = W) →
    Module.finrank ℝ X < m * n + c * (c + 1) / 2 →
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z ∈ U ∧
      read z ∈ rectangularPivotOpen c m n ∧ (Q z).IsSymm ∧
      (Q z).det ≠ 0 ∧ (fullRows (read z)).rank = c ∧
      fullRows (read z) * Q z * (fullRows (read z)).transpose = 0}) = 0
```

DAG:
1. Private equation E(Q,w)=(rectangularNormal w, T(w) Q T(w)^t), with exactly H3/H5 topRows.
2. Smoothness on univ × rectangularPivotOpen: original contDiffOn_rectangularNormal composed with snd plus polynomial Gram; existing open-pivot proof supplies the genuine open domain.
3. At any relevant point, fix Q. H3 identifies the actual derivative on w with range dimension k=m*n+c*(c+1)/2. Chain rule through w↦(Q,w) identifies its kernel with ker(dE) comapped along inr. Rank-nullity gives k+dim(vertical kernel)=dim(w-space).
4. H5 identifies the stated full matrix rank=c and full Gram zero with E=0 on that same pivot, preserving the original Fin(c+n) column order and Q.
5. Feed that E, domain, bad set and vertical kernel into original ancillaryIncidenceProjectionNull with the same δ for dQ=0 and dread=W. Its strict fee is dim X<k; no extra measurability premise.
6. Independent consumers must preserve variable Q and literal fullRows in the result; test c=0/nonempty complement and real indefinite isotropic example. The source must not assume the target nullity, a normal-rank certificate, E=0 equivalence, or arbitrary independent choices for the two lifts.

Dependencies: H3 and H5 (plans published, actual source validation pending), original AncillaryIncidenceNull f14064543b49acddf286bbadcc618947b8d1e773, original RectangularSchurNormal a96c618885316203c51db6f362157b9627b314db. G9 gives the analogous proven affine architecture but cannot be applied to zero Gram using det G≠0.

Existing RectangularRankIncidence 0a01094449bd7e91c2e6a38d3190d425922dd545 and ThirdBatch03 RectangularLossTwo ef9c6038307c5734a49997c9518f43359d863a0b treat rectangular rank alone and already own their covers; no replacement proposed. Existing ActualJetIncidence fe94ab80bf8f830af30fa3a2c4e9920914b9fe5e explains how a mark-only ancillary is fixed by parameter variations. This statement additionally allows Q to depend on parameters, but requires the genuine common lift preserving it.

Scope: a real smooth marked null projection on a supplied actual pivot readout into the already nondegenerate quotient. Not a quotient construction, all-pivot cover, complex codimension theorem, integer/numerical specialization producer, common election, or main Theorem 1. Those original owners retain their paths. The marked X includes every varying witness/plane/etc. that an application keeps; none of their dimensions can silently be dropped.

## Registration snapshot and original graph

Main 6463e385cfec563cb4ae0581fdaf0ec5fbe251ba, complete tree 9e990509c0a40cc3395091245dbf5d2df86c7bff, 12899 unique entries. The root and CriticalEmbedding trees were read completely. Every changed child tree was read recursively; unchanged child SHA values were checked against the previous complete snapshot. No AGENTS.md or claims directory is present. All 691 accumulated Issue 1 comments through 7461739345 were read and searched; the exact name and proposed source are absent. Shared COORDINATION/DEPENDENCY_GRAPH, root, dependency pins and all existing ThirdBatch04 files are unchanged. Only this descendant of the existing C01.4/C02.1 graph is proposed; this is not a separate ownership ledger.

The fixed manuscript is commit 60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab. Lines 946–958 provide the homogeneous rank/Gram count; lines 1199–1230 require actual marked incidence and ancillary-preserving directions. Here a=c+m and r=c+n, so the vertical fee is exactly(a−c)(r−c)+c(c+1)/2. Every dimension in X must be paid by the application.

H1/H2 and the original eight statements are genuinely published at 1cd68b060868be35f0c8db1619c878e752d39cab (building on 4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca). Their postpublication explicit Lake 2723 jobs, default Lake 2608 jobs and strict complete ten-type/ten-axiom gate ran on 2026-12-06T17:24:17–17:24:27 UTC and all exited 0 with inputs unchanged. Axioms were only propext, Classical.choice and Quot.sound. Default root remains a target proposition definition, not the proved main theorem.

H3 has a plan at 1cd68b060868be35f0c8db1619c878e752d39cab. H4/H5 have a plan at 4b104ddf41c74d879a4e4ae2419ff7d039dcfd2f. Both plans were fully read back before their source candidates were written. At this H6 registration, those three source statements have no accepted native validation yet. H6 cannot be accepted until its real H3/H5 imports pass; their future status must be reported from actual command receipts.

## Three-role phase-one review

The original reuse, proof and independent-audit agents reviewed the complete above header without body. H5's fullRows at read z is definitionally the same matrix after beta/zeta reduction; H3 and H5 use exactly the same topRows and original Fin(c+n) order. H5's conjunction of zero equalities is converted to the product equality with Prod.ext; these propositions are not asserted definitionally equal. H3.2 supplies the vertical rank even though the ambient full matrix codomain has larger dimension. Symmetry and nondegeneracy of Q are needed only on the bad set. The total fee may be zero; then its strict dimension premise is impossible, rather than a missing boundary case.

Independent nonempty consumers can use c=0,m=n=1,one real parameter,Q=[1] and its unique complementary entry: the bad set is that parameter zero. Another uses c=n=1,m=0,two real parameters,Q=diag(1,−1),row(a,b),with the actual nonzero isotropic point(1,1). These preserve the stated full matrix and genuine common lift.

A mathematical contract check shows why separate readout surjectivity is insufficient. For parameters(s,t) in(1,2)², take c=n=1,m=0, rowT=(s,t), and Q=[[0,t],[t,−2s]]. Then detQ=−t² and TQTᵀ=0 throughout the open square. The derivative of T alone is an isomorphism, while dQ(δs,δt)=[[0,δt],[δt,−2δs]] is injective, so a direction fixing Q cannot realize arbitrary readout changes. Removing the shared-direction requirement would wrongly predict that this open square is null. This is a review calculation, not a claimed native test, and is neither a counterexample to this header nor to the paper.

## Implementation and validation boundary

Publish and fully read back these two phase-one documents before adding HomogeneousIncidence.lean. It has exactly the one public theorem above. Any equation, fixed-row maps, smoothness and kernel adapters are private and reuse the original chart/avoidance APIs. Strict native source, literal complete type and actual #print axioms, independent rebuilt consumers, explicit aggregate Lake and default Lake are required before acceptance. Record every failed attempt. Final source and its imports must stay fixed during each gate.

Root alone publishes, restricted to CriticalEmbedding/ThirdBatch04/GramRegularity/, with newest main as sole parent and expected_sha,force=false. Read back every changed file in full and verify other leaves unchanged. No other path, package pin, public root or original claim is changed. Only the original three direct agents continue, with no descendants, new team, branch, scheduled report or automatic wake.
