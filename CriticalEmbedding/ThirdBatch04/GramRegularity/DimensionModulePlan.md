# G4 module-system export compatibility

## Status and scope

This is a proposed compatibility maintenance step for the already accepted
`CriticalEmbedding.ThirdBatch04.GramRegularity.symmetricMatrix_finrank`.
It adds no mathematical statement, hypothesis, public helper, axiom or new
claimed node. The owned canonical path remains
`CriticalEmbedding/ThirdBatch04/GramRegularity/Dimension.lean`.

The accepted legacy source is Git blob
`d1a84e6596b530958cc61c1f2a21cfec1d733604`, SHA256
`fe5a1a8072da48a2e015a3e88a705b468fdde689b14926cfd16dccc59a083c7e`.
The request comes from ThirdBatch01's actual R5 module consumer:
[Issue comment 7462123496](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462123496).
Its legacy consumer remains usable. No other owner's source is part of this edit.

This plan is prepared while the H3–H6 fourteen-declaration gates are frozen.
Their source and object inputs must remain unchanged. Publish and fully read
back this plan before implementing the migration, after those gates and their
publication have completed. A successful historical legacy run is not evidence
for the new module version.

## Exact preserved declaration

```lean
theorem symmetricMatrix_finrank {K : Type*} [Field K] {a : ℕ} :
    Module.finrank K (selfAdjointMatricesSubmodule
      (1 : Matrix (Fin a) (Fin a) K)) = a * (a + 1) / 2
```

The namespace, complete declaration header, theorem body, two explicitly
private helpers and every ordinary comment stay byte-for-byte unchanged.
The field remains arbitrary, including characteristic two. Empty dimensions
remain included. The target remains Mathlib's identity-form self-adjoint
matrix submodule with ordinary transpose.

## Direct reuse and minimal edit

Fixed Lean is 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; fixed Mathlib is
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The independent reviewer checked
the actual local Lean sources:

- `Lean/Environment.lean`, the import compatibility check: a module-system
  file cannot directly import a legacy module. A wrapper with only
  `public import Dimension` cannot fix a legacy Dimension.
- `Lean/Elab/DeclModifiers.lean`, declaration visibility: a public section
  exports the intended theorem; explicitly private helpers remain private.
- `Lean/Util/CollectAxioms.lean`, axiom collection: exported theorem metadata
  retains the dependency information needed by a later `#print axioms`.

The three existing direct Mathlib imports are already module-system files.
Their public import closure contains the original Sym2/cardinality,
finite-dimensional and self-adjoint matrix APIs; no new package is needed.
The migration therefore performs only these operations:

1. Add `module` as the first line, followed by a blank line.
2. Change the same three imports to `public import`.
3. Add `public section` before the existing namespace.

Do not expose or rename private helpers. Do not duplicate the Sym2 proof in a
wrapper, introduce a second public theorem, disable linting, or alter any
package pin. The inverse textual transformation must recover the exact old
2084-byte source and its accepted Git blob.

## Dependency and verification order

| Step | Inputs | Required output |
|---|---|---|
| M1 | This published plan; accepted old source | Frozen old/new source snapshots, exact inverse-transform equality, unchanged public header and proof bodies. |
| M2 | M1; the same fixed Mathlib closure | Strict native compilation of the new Dimension in a fresh project object prefix. |
| M3 | M2 | A new module-system consumer publicly imports Dimension and applies the original name with the full arbitrary-field type, including Fin 0 over an arbitrary field (dimension zero) and Fin 2 over ZMod 2 (dimension three). |
| M4 | M3 | A second module-system consumer imports only the first consumer, checks the complete exported type, and prints the original theorem's actual axioms. |
| M5 | M2; the existing accepted source chain | Rebuild legacy Differential and HomogeneousFrame, then the then-current accepted All/Checks, using this new Dimension object. Print every complete public type and per-theorem axiom list. |
| M6 | M2–M5 | Actual explicit Lake and default Lake on unchanged root configuration; exact input hashes and zero exits. |
| M7 | M6; latest main and Issue ownership | Non-forced main publication with expected_sha, full changed-file readback and preservation of other leaves. Notify ThirdBatch01 of the exact source blob and native receipts. |

M3 and M5 are independent consumers after M2; M4 depends on M3.
All native work uses the original shared lock and one thread. No module
consumer may reuse the old legacy Dimension object under the same module name.
The separate independent verifier excludes the canonical project object
directory, including all old same-name olean companion artifacts. Each module
consumer records the actual resolved fresh object path and hash. Failed
attempts and their original source hashes remain recorded.

The explicit test consumers introduce no public API. They check the actual
original theorem rather than assuming a result of the desired type. A zero
exit and actual kernel query are required; a source-level visibility review
alone does not establish success. Accepted axiom lists may contain only
standard Lean axioms, and no accepted source may contain sorry, admit or a
custom axiom. The default root remains a target proposition until the
separate global proof is genuinely assembled.
