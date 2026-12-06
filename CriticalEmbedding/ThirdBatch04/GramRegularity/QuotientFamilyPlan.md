# C01.4.H7 · Actual nondegenerate quotient family

Phase-one interface and dependency plan. No proof body or native result is asserted here.
Proposed sole source: CriticalEmbedding/ThirdBatch04/GramRegularity/QuotientFamily.lean.
Proposed public name: symmetricGramQuotientFamilyAtPivot.
Namespace CriticalEmbedding.ThirdBatch04.GramRegularity.
Use the same Elementwise matrix norm as H3/H6; this candidate is over real scalars.

```lean
theorem symmetricGramQuotientFamilyAtPivot {a v r : ℕ}
    (i : Fin r ↪ Fin v) :
    let window : Set (Matrix (Fin v) (Fin v) ℝ) :=
      {D | (D.submatrix i i).det ≠ 0}
    let family :
        (Matrix (Fin v) (Fin v) ℝ × Matrix (Fin a) (Fin v) ℝ) →
        (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin a) (Fin r) ℝ) := fun w =>
      ((w.1.submatrix i i)⁻¹, w.2 * w.1.submatrix id i)
    ContDiffOn ℝ ∞ family (window ×ˢ Set.univ) ∧
      ∀ D ∈ window, D.IsSymm → D.rank ≤ r →
        ((D.submatrix i i)⁻¹).IsSymm ∧ ((D.submatrix i i)⁻¹).det ≠ 0 ∧
        ∃ L : Matrix (Fin r) (Fin v) ℝ,
          L * D.submatrix id i = 1 ∧
          ∀ P : Matrix (Fin a) (Fin v) ℝ,
            P * D * P.transpose =
              (family (D, P)).2 * (family (D, P)).1 * (family (D, P)).2.transpose ∧
            ∀ Z : Matrix (Fin a) (Fin r) ℝ,
              fderiv ℝ family (D, P) (0, Z * L) = (0, Z)
```

Dependencies and new work:
1. Reuse existing registerRestrictionAtPivot D i i hpiv hRank in ThirdBatch01/MovingRegisterRestriction.lean, immutable blob573a8312ae4ce00840679d101b34030ea4ed12a8. It already returns D=U*(A⁻¹*D[i,:]) and a genuine L with L*U=1 for A=D[i,i],U=D[:,i]. Do not reprove general pivot reconstruction or left-inverse existence. Symmetry identifies D[i,:]=Uᵀ. Matrix.IsSymm.submatrix/.inv and det_nonsing_inv give the genuine symmetric nondegenerate inverse form Q=A⁻¹. Matrix associativity gives the displayed equality for every *same* P and D.
2. Reuse original contDiffOn_rectangularNormal r r r to produce inverse smoothness in exactly the real Elementwise/Pi norm. Let I : RectBlock r r := fun u v => (1 : Matrix (Fin r) (Fin r) ℝ) u v. The fixed insertion A↦((fun u v => A u v,I,I),0) lies in the original pivot chart iff detA≠0, and its rectangularNormal is −A⁻¹. Its negation therefore supplies inverse smoothness. Submatrix extraction is a continuous linear coordinate map; the sample P*D[:,i] is polynomial. Original isOpen_rectangularPivot pulled back along the same insertion makes window open. No Frobenius/Elementwise identification, adjugate proof, new inverse API or new package is needed.
3. The slice with D fixed is P↦(A⁻¹,P*U). Its derivative is (0,MulRight(U)); this is a continuous linear map plus a constant, built from finite-dimensional Matrix.mulRightLinearMap. Compose the actual joint derivative with P↦(D,P) to identify it on (0,ΔP). For ΔP=Z*L, associativity and L*U=1 give exactly(0,Z).
4. This is an actual varying-D family with one fixed principal pivot. The family is smooth on the entire pivot window without a rank or symmetry premise. The full Gram identity uses rankD≤r (which, together with the pivot, forces rankD=r) and symmetry. The requested lift is an equality of the actual joint fderiv at the original(D,P), not a separately postulated surjectivity statement.
5. Empty r,a,v are allowed whenever i exists; r=0 makes the family output zero-dimensional, and the Gram identity then uses rankD≤0. Negative/indefinite Q is allowed. All transposes are ordinary.

Independent real cases should include:
- v=2,r=1,D=diag(2,0),with first pivot. Then Q=[1/2], U=(2,0)ᵀ, selected quotient row is2P[:,0], and its Q-Gram agrees with the original 2P[:,0]P[:,0]ᵀ; no unjustified cancellation of the inverse form.
- A negative nonzero pivot to preserve ordinary indefinite/signed forms.
- r=0 and rankD=0.
These are proposed actual consumers, not yet compiled.

Connection: compose this family with an original raw(D,P) readout. A raw parameter direction fixing D and realizing the concrete ΔP=Z*L then maps under the *same* direction to dQ=0,dQuotientSample=Z. This supplies the nondegenerate quotient interface underlying the later selected sample pivot of H6. Regrouping the quotient rows into an actual rank-c pivot, a chart cover, costs for D/witnesses/planes and numerical specialization remain separate obligations.

Existing ThirdBatch01 R6 owns a different moving-register symmetric-form chart (A,Q)↦(A,rhoQ,C(A)ᵀQ C(A)), with its analytic inverse. This proposal reuses its already published R1 algebra where applicable, and neither replaces R6 nor copies its general chart. The original C01.4/C02.1 owners retain their paths. The full ledger/tree duplicate check and all three role reviews described below are complete; source implementation still waits for publication and full readback of this plan.

Coordinate boundary for a later sample-pivot chart: if a fixed permutation matrix Π reorders quotient columns as YΠ, the ancillary form must simultaneously become ΠᵀQΠ. Then (YΠ)(ΠᵀQΠ)(YΠ)ᵀ=YQYᵀ. H7 itself keeps the original Fin r order. Reordering only Y is not a valid adapter.

## Registration baseline and three-role review

Main f2a3f7770347903f61be5ca191c9b8105d02107d, complete tree43f78d29526cc9eea55c3830ac20551db2036b41,12915 unique entries. Complete root and CriticalEmbedding trees plus every changed child subtree were fetched; unchanged subtree hashes were checked against the previous complete snapshots. All710 accumulated Issue1 comments through7462012395 were read. No matching public name, QuotientFamily.lean path or same actual(D,P) family producer is present. No AGENTS.md or claims directory is present; shared controls, root, pins and all existing ThirdBatch04 leaf files are unchanged.

The existing graph is the same C01.4/C02.1 branch in ThirdBatch04/GramRegularity. Pinned manuscript commit60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blobc823daa54a9eac94ac2c2fc5926082c84ab415ab, lines946–958 and1199–1230. The source and these two documents are the only new paths; the original Coefficients/ThirdBatch01 owners retain their paths. A restored immutable upstream source is a dependency materialization, never a changed or republished owner file.

The original reuse/proof/audit agents independently checked the unchanged complete public header, original D and P, one L chosen before all P, exact real derivative, empty dimensions and ordinary signed forms. They specifically corrected a Lean representation issue in the proof graph: because RectBlock is a function type, a bare1 may mean the constant-one function. The insertion must use the explicitly typed matrix identity I shown above, so Matrix.of I is the genuine identity, including r≥2. The header itself did not change. No Frobenius matrix norm is silently identified with Elementwise.

A further discriminating consumer can use D=[[-2,-4],[-4,-8]], select the second pivot, take Q=[−1/8], U=(−4,−8)ᵀ and L=(0,−1/8). This tests the sign, a noninitial pivot, and dependence of the quotient sample on both original columns. These cases are review proposals until actual native logs exist.

ThirdBatch01 explicitly offered its published R1 certificate in Issue7461852543. H4 already directly consumes the original reconstructRectangularAtPivot ancestor and keeps its frozen source; H7 will consume R1's existing L and factor fields rather than implement a second left-inverse producer. R1 source is in published3228ff877023a81e4a83f22b55725fae5d70a810 and was read at immutable3ed65139fbd474a0bbea18df9b5b1f84639571b7 with the same Git573a8312ae4ce00840679d101b34030ea4ed12a8. The exact source, import closure, toolchain and pins must be checked and built locally before accepting this consumer. Merely reading its upstream success report is not a new local build.

H1/H2 plus the original eight declarations are genuinely published and passed all postpublication gates. H3–H6 have published phase-one plans (H3 at1cd68b060868be35f0c8db1619c878e752d39cab; H4/H5 at4b104ddf41c74d879a4e4ae2419ff7d039dcfd2f; H6 atc281e23db6acb0985268a3250a8a39ba2f5d9d44). They have static-reviewed source candidates, but still no accepted new native results at this H7 registration. H7 is a separate successor and is not required by their planned fourteen-declaration aggregate. The default root continues to define the target proposition only, so Theorem1 is open.

## Validation and publication

First publish and read back these two documents in full. Only then write the single QuotientFamily.lean proof, keeping the exact header. Internal inverse/slice/coordinate adapters are private. The source requires strict native Lean, an independently rebuilt consumer, complete type and actual #print axioms, the appropriately expanded explicit Lake target and default Lake. Preserve actual unsuccessful attempts as well as accepted logs and input hashes. Only standard Lean axioms are allowed.

Root alone publishes from newest main with sole parent=expected_sha,force=false; verify every changed file fully and all nonowned leaves preserved. No public root/package change or takeover of another claim is included. Use only the same original three direct agents, the original shared build lock, and no descendants, new team, branch, automation or scheduled wake.
