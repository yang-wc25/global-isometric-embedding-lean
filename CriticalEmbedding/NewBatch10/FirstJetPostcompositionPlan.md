# B10 T27: nonlinear first-jet postcomposition

## Phase-one boundary

This is a small calculus model leaf under the existing NewBatch10 ownership. It is not an assertion about an actual parameter family, a new jet-bundle definition, or a replacement for the original Reference geometry. Theorem 1 remains OPEN. Implementation starts only after this contract and DAG are registered, published on current main with an expected-parent non-force update, and actually read back by root and the independent reviewer.

Only these canonical paths are planned:

- `CriticalEmbedding/NewBatch10/FirstJetPostcomposition.lean`
- `CriticalEmbedding/NewBatch10/FirstJetPostcompositionChecks.lean`

This plan and all registration, reuse, draft and execution evidence stay under `CriticalEmbedding/NewBatch10/`. No existing foreign path, shared Lake configuration or old result is modified.

## Exact public contract

One intended public theorem, fully qualified as `CriticalEmbedding.NewBatch10.surjective_fderiv_firstJet_postcomp_of_rightInverse`:

```lean
theorem surjective_fderiv_firstJet_postcomp_of_rightInverse {X : Type*} {Y : Type*} {Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ρ : Y → Z) (y : Y) (D : X →L[ℝ] Y) (hρ : ContDiffAt ℝ 2 ρ y)
    (R : Z →L[ℝ] Y) (hR : (fderiv ℝ ρ y).comp R = ContinuousLinearMap.id ℝ Z) :
    Function.Surjective
      (fderiv ℝ (fun j : Y × (X →L[ℝ] Y) ↦
        (ρ j.1, (fderiv ℝ ρ j.1).comp j.2)) (y, D))
```

The frozen header is 534 UTF-8 bytes, nine lines, with no final LF. Git blob: `bcb7d3ff91eda9e232fdd75d084e03d4d6de25b5`; SHA-256: `bc11e941cd7460813857db29a5cafb67811b89d3152a8ce36d663e50ed415475`.

X, Y and Z have separate Type* binders. The caller provides six ordinary real normed-space instances, pointwise C2 regularity and the stated continuous linear right inverse. There is no finite-dimensionality, completeness, nontriviality, inner product, compactness, global smoothness, uniform bound, symmetry of a Hessian, or zero-value premise. All zero-dimensional specializations are allowed. R is a supplied continuous linear map; plain surjectivity of d(rho) is not silently substituted for a continuous splitting.

The conclusion uses the actual fderiv of the inline map
`(y',D') ↦ (rho y', (fderiv real rho y').comp D')`.
It does not replace the variable derivative of rho by its value at the base point.

## Reuse and integration

The existing common toolchain is Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. No dependency change is needed.

The producer uses one `public import Mathlib.Analysis.Calculus.ContDiff.Comp`. Its public import of FDeriv.CompCLM supplies the variable-operator composition rule. ContDiffAt.fderiv_right / fderiv_right_succ gives C1 regularity of the derivative field from the stated pointwise C2 hypothesis. HasFDerivAt.comp, clm_comp and prodMk identify the actual derivative.

The observer uses ordinary imports of this producer and the existing `CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal`. The foreign file already uses the modern module form and exposes its declarations. No compatibility wrapper or foreign edit is needed.

Nearby results have different contracts:

| Source | Reusable content | Remaining distinction |
| --- | --- | --- |
| Fixed JanetCartan ActualCarriers.incidenceFirstJet | The same formula specialized to incidenceCoefficient; continuity and compact-set error-radius control | Does not compute the derivative of this jet map or prove its surjectivity from a continuous splitting |
| Fixed Mathlib ContDiff.Comp and FDeriv.CompCLM | Derivative-field regularity and actual variable-operator product rule | Assemble the split triangular derivative and its surjectivity |
| Sphere Eversion OneJetBundle | Smoothness of first-jet composition | Does not supply this actual derivative-surjectivity conclusion |
| B10 T23 | Invertible linear fiber changes and first-jet span | Does not cover a nonlinear readout which can lower dimension and has a mixed Hessian term |
| B10 T25 | Almost-everywhere regular zeros from actual parameter-first-jet surjectivity | Consumes that rank premise; does not establish it through nonlinear target postcomposition |
| Existing rectangularNormal | C-infinity on the pivot-open chart and d(rho)_z(0,v)=v | Gives a direct anonymous application with R=inr, even when rho(z) is nonzero |
| B01 review-06 | Fixed normal-cylinder identities for its actual two-slot family | Remains a valid separately owned geometric route; this model does not take over that work |

The local same-formula definition is at fixed JanetCartan bfbed1e1b5b191c0932f05b597406dc6e9374db1, Geometry/IsometricEmbedding/Reference/ActualCarriers/ConstructedIncidence/FirstJet.lean (Git 7b189d8bc873f1fadc1bfa146102de31ddc96f88). Root read that entire 4,248-byte source. The definitions role also performed a bounded review of 41 local sources; this is not a full semantic scan of the 6,917 Lean files. Its separate source manifest records that scope.

The original project inventory for the local Janet-Cartan formalization, parallelizable exports and Sphere Eversion remains in force. This leaf reuses the existing compatible Mathlib interface. It does not vendor external code, import the old parallelizable endpoint, or add a parallelizability assumption to the target theorem. The source identities and bounded duplicate-search evidence are recorded separately; search is not a proof of all-library semantic absence.

## Frozen DAG

| Node | Dependencies | Checkable obligation |
| --- | --- | --- |
| JP0 | Exact header, fixed sources | Set A=d(rho)_y and B=d(d(rho))_y without a new public definition |
| JP1 | Pointwise C2, ContDiffAt.fderiv_right | Obtain the actual HasFDerivAt facts for rho and its derivative field at y |
| JP2 | JP1, fst/snd derivatives, clm_comp, prodMk | Compute D(Phi) at (y,D): (u,L) ↦ (A u, A.comp L + (B u).comp D) |
| JP3 | Supplied A.comp R=id | For target (v,K), choose u=R v and L=R.comp(K-(B u).comp D) |
| JP4 | JP2, JP3, extensional CLM identities | Show both output components equal (v,K), hence actual fderiv is surjective |
| JP5 | JP4 and existing foreign APIs | Check the four anonymous consumers, complete public type and actual axioms |
| JP6 | Successful native gates and exact source identities | Integrate only after strict and joint build evidence; no count increase from static review |

JP1-JP4 stay in one small producer with one public theorem. Local proof steps need no new named private or public declaration. JP5 is one observer with four anonymous examples. No separately exported right-inverse or bundle package is created.

## Frozen observer obligations

1. Repeat the full general contract as an anonymous application, with the same three independent type binders and exactly the same six caller instances. Print the fully elaborated public type and execute `#print axioms` for the public theorem.
2. For arbitrary r,m,n, real normed X, every z in the existing rectangularPivotOpen and every D from X to its full ambient rectangular block space, use rectangularNormal as rho. The existing open-chart smoothness yields pointwise C2. The actual vertical derivative identity gives `d(rho)_z.comp inr = id` by extensionality. Apply this public theorem. Do not assume rho(z)=0 or count the already published foreign declarations as new names.
3. Set X=Y=Z=(Fin 0 -> real), use zero rho,y,D,R and obtain the required identity by subsingleton reasoning. The actual public theorem must produce surjectivity; the example must not bypass it by proving the final target separately.
4. With X=Y=Z=real, rho(t)=t+t^2, y=0 and D=R=id, assert both surjectivity and the exact nonzero mixed term in one anonymous example: the actual derivative of Phi on direction (1,0), second component, applied to 1 equals 2. Checking surjectivity alone would not detect an omitted Hessian term.

## What a downstream family must still provide

This model acts on independently varying (value, material derivative) data. To use it for an actual parameter family H(a,x), a caller must separately identify the true first-jet family of rho composed with H with the postcomposition of the true first-jet family of H on the relevant parameter germ. It must also establish the ambient parameter-first-jet derivative's surjectivity and the smoothness and domain conditions demanded by T25. B01's existing joint smoothness and geometric constructions are not supplied by this model.

A useful static warning is H(a,x)=(a*x,a*abs(x)) and rho the first projection. At (0,0), H is jointly differentiable and the a=0 material slice is constant. For a nonzero, the ambient material slice is not differentiable at x=0, so Lean's fderiv is zero. Its formal jet followed by Phi is constant zero, whereas the actual projected material jet is (0,a). Equality at one point does not identify their parameter derivatives. This example constrains an unproved germ shortcut, not the original paper.

Likewise a merely C1 rho can have a nondifferentiable derivative field, so the C2 input is not silently reduced. No paper error or fatal counterexample is claimed by these model boundary observations.

## Native verification after recovery

The selected execution entry was unavailable at preparation. No Lean, Lake, cache or axiom command is asserted to have run for T27.

Root remains the only native worker and Git writer. Recover and inspect the existing R3/R4 records and shared lock before a new run; preserve old labels and all unknown results. Verify the pinned executable, manifests, package commits and current source bytes. Use a unique new output directory and the existing `/workspace/shared/critical-lean-build.lock`.

Build the ordinary dependencies, then actually compile producer and observer separately with `lean -j 1 -DwarningAsError=true`, writing their olean files to the expected package output paths. Capture complete stdout/stderr, argv, timestamps, exit codes and source identities. Review the complete public type for its six instances, independent universes, C2 hypothesis, right-inverse direction and actual conclusion. Query the exact public name with `#print axioms`; only standard Lean axioms are permitted.

Then build the explicit current published B10 module scope plus this producer, this observer and CriticalEmbedding, run the fresh union of accepted-name axiom queries, and execute the required ordinary Lake gate. At this preparation the old explicit scope has 43 targets and 98 published names; adding this leaf alone would mean 45 targets and 99 names, but any intervening accepted leaf requires a refreshed exact plan. The last completed old joint axiom audit covers 96 names. No intended count is an executed result.

A passing model leaf is not Theorem 1. The final release still requires the exact original manifold/metric statement, actual embedding and prescribed-metric witness, all dependencies, full lake build and actual axiom inspection with no sorry, admit or custom axiom.
