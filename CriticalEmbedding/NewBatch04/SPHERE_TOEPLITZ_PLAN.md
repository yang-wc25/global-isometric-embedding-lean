# M5: actual continuous-symbol sphere Toeplitz operators

This graph and its ten public targets are fixed before implementation.
The latest main inspected is 120685f9871f2ea2749b47fc8d7c8286dee0f8dc;
953 foreign source/configuration blobs match their published Git blobs.
The original P02 and B03's 73 published Lean sources were compared with
that immutable tree, and the Issue inventory was read through 7443752243
(303 comments). No actual sphere continuous-symbol multiplication or
compression endpoint with M2's measure and M4's closure was found.
M5_REUSE_DRAFT.md records the exact pinned Mathlib inventory.

Fix `hm : 0 < m`, `S := ComplexUnitSphere m`,
`σ := complexSphereProbability hm`, `A := MeasureTheory.Lp ℂ 2 σ`,
`K := sphereHardySubmodule hm`, `H := SphereHardySpace hm`, and
`U := sphereHardyCoefficientUnitary hm`. These are exactly the prior
objects. `C(S,ℂ)` has its actual compact-sphere supremum norm.

## Independent files and target signatures

1. The original reuse agent owns only `SphereMultipliers.lean` (M5a),
   three public names:

   ```lean
   sphereSymbolMultiplier (hm : 0 < m) : C(S, ℂ) →L[ℂ] (A →L[ℂ] A)
   sphereSymbolMultiplier_coeFn (hm : 0 < m) (f : C(S, ℂ)) (v : A) :
     ⇑(sphereSymbolMultiplier hm f v) =ᵐ[σ] fun u => f u * v u
   sphereSymbolMultiplier_norm_le (hm : 0 < m) (f : C(S, ℂ)) :
     ‖sphereSymbolMultiplier hm f‖ ≤ ‖f‖
   ```

   Compose actual complex multiplication's `holderL σ ∞ 2 2` with
   `ContinuousMap.toLp ∞ σ ℂ`. Its native representative equality and
   `Lp.norm_le_mul_norm_of_ae_le_mul` prove the bound with constant one.
   The result is continuous linear in the actual symbol, retaining its
   subtraction and norm continuity for the later approximation step.

2. Root owns only `SphereToeplitz.lean` (M5b), four public names:

   ```lean
   sphereHardyProjection (hm : 0 < m) : A →L[ℂ] A
   sphereToeplitz (hm : 0 < m) : C(S, ℂ) →L[ℂ] (H →L[ℂ] H)
   sphereToeplitz_apply (hm : 0 < m) (f : C(S, ℂ)) (v : H) :
     (sphereToeplitz hm f v : A) =
       sphereHardyProjection hm (sphereSymbolMultiplier hm f v.val)
   sphereToeplitz_norm_le (hm : 0 < m) (f : C(S, ℂ)) :
     ‖sphereToeplitz hm f‖ ≤ ‖f‖
   ```

   The declared ambient projection is literally `K.starProjection`.
   With `ι := K.subtypeL` and `π := K.orthogonalProjectionOnto`, set
   `T_f := π.comp ((M_f).comp ι)`, bundled by actual composition CLMs.
   Completeness is the existing closed-submodule completeness instance;
   no new projection, invariant-range or norm-bound premise is permitted.

3. The original proof agent owns only `SphereCoordinateShift.lean`
   (M5c), three public names:

   ```lean
   sphereSymbolMultiplier_coordinate_polynomial
       (hm : 0 < m) (j : Fin m) (p : KoszulPolynomial m) :
     sphereSymbolMultiplier hm (sphereCoordinate m j) (spherePolynomialLp hm p) =
       spherePolynomialLp hm (MvPolynomial.X j * p)
   sphereCoordinateMultiplier_mem (hm : 0 < m) (j : Fin m) (v : H) :
     sphereSymbolMultiplier hm (sphereCoordinate m j) v.val ∈ K
   sphereToeplitz_coordinate_intertwines (hm : 0 < m) (j : Fin m) (v : H) :
     U (sphereToeplitz hm (sphereCoordinate m j) v) = hardyShift j (U v)
   ```

   First prove the actual `Lp` equality via its a.e. representatives.
   On M4's dense polynomial image, N2 and M4 identify
   `M_(z_j).comp ι = ι.comp (U.symm ∘ S_j ∘ U)`. Continuity extends
   this same equality to every vector of H. Invariance follows from that
   explicit same-vector identity. Applying the genuine projection gives
   the displayed conjugacy with the already constructed weighted shift.

The original independent reviewer checks exact objects, all ten native
axiom closures, actual source hashes, and constants/one-variable boundaries.
No new agents or descendant agents are used. M5a needs the verified actual
sphere evaluation inputs; M5b adds M4c; M5c adds M5b. M4 and K6 implementation
remain separate from the already frozen fourth M2/M3/K5 package.

## Mathematical and ownership boundaries

The approximation of arbitrary continuous symbols by coordinate/conjugate
polynomials, identification of normally ordered compression, and compact
semicommutators for general continuous symbols are subsequent nodes.
This graph does not assert those as hypotheses or conclusions. Original
window 6's compact calculus/Fredholm/index and B03's finite Hilbert tensor,
compactness and exterior projection leaves keep their original ownership.
Sphere normalization, its monomial Gram and M4's actual closure determine
the operator; no arbitrary unitary is chosen. The main theorem remains open.
