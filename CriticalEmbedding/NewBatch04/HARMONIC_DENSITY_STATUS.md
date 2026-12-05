# Actual harmonic kernel and sphere-coordinate approximation

This sixth packet has seven production modules and exactly twenty public
declarations. Every source has a successful strict warning-as-error receipt;
all individual native queries and the combined twenty-name query return
only `propext`, `Classical.choice`, and `Quot.sound`. The exact source hashes,
target lists and command receipts are in HARMONIC_DENSITY_MANIFEST.json.
The two subsequent coordinate-word and exterior-parity implementations are
outside this packet.

## Exact kernel statement

For every natural dimension, including zero, HilbertHarmonicKernel proves

```lean
theorem hilbertKoszulDirac_ker_eq_span_vacuum (m : ℕ) :
    (hilbertKoszulDirac m).ker =
      Submodule.span ℂ ({hardyKoszulVacuum m} : Set (HardyKoszulSpace m))
```

Here all objects are the previously constructed bounded operators on the
same complete Hardy coefficient Hilbert space tensored with B03's actual
finite exterior Hilbert coordinates. The vacuum is the constant coefficient
single tensored with the image of the exterior unit. Its norm is one.
The public kernel theorem takes no positive-dimension, coefficient-vanishing,
compactness, closed-range or homotopy premise.

The proof has three substantive inputs. First, for positive m, the proved
energy identity on a coefficient single of degree k and an actual q-form is
`(k+m) D² y = (k+q) y + δ δ† y`. It uses the existing negative compact-error
formula and the actual exterior number/CAR identity. The index q is arbitrary;
actual membership in the qth exterior power is explicit. Second, immutable
B03 CP20 identifies the kernel of the square-zero differential plus its
adjoint with the intersection of their kernels. Pairing the energy identity
with a harmonic vector kills both operator terms, so every positive-total-
degree test inner product vanishes. Third, the actual CP15 tensor-coordinate
isometry turns these first-slot inner products into the vector's complex
coefficients. Only the constant empty-blade coefficient remains. The zero-
dimensional case is proved directly because no positive-degree test exists.
The reverse inclusion uses the actual vacuum-annihilation theorems.

K7a and K7b are independently useful scalar/derivative leaves. K7a bounds
the totalized scalar `(k+m-1)/(k+q)` between zero and m for positive m and
constructs the corresponding bounded Hardy diagonal. K7b proves the true
polynomial derivative formula on each monomial, including a zero coordinate
exponent and arbitrary complex coefficient. The kernel proof above does not
assert or require an additional bounded tensor homotopy.

## Actual continuous-symbol approximation input

SphereCoordinateDensity proves, for every m,

```lean
(StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))).topologicalClosure = ⊤
```

The ambient algebra is exactly the continuous complex functions on the same
unit sphere, with its supremum norm. Literal coordinates separate distinct
sphere points; the existing Mathlib star Stone-Weierstrass theorem applies
directly. The star algebra includes conjugates and constants. This does not
assert density of holomorphic polynomials in the entire ambient L² space.
The empty sphere at m=0 is included without a nonempty-space hypothesis.

## Actual command evidence

The seven individual groups contain 8, 1, 6, 1, 2, 1 and 1 public names.
Their source-order lists agree with the aggregate query. On 2026-12-05:

| Command group | Actual result |
|---|---|
| K7f strict source, `k7f-kernel-03` | Exit 0, 5.660305 seconds, 24 unchanged project inputs |
| `lake build CriticalEmbedding.NewBatch04.HarmonicDensityAll CriticalEmbedding` | Exit 0, 3239 jobs, 7.366505 seconds, 37 unchanged project inputs |
| K7f fresh native query | Exit 0, exactly 1 name, 2.474212 seconds, 25 unchanged project inputs |
| Aggregate fresh native query | Exit 0, exactly 20 names, 2.428271 seconds, 36 unchanged project inputs |

The aggregate build and native query ended at 20:38:24 and 20:38:29 UTC.
Their raw SHA-256 values are respectively
`c918090bf16eec280a39a5be4f6079966d19c4563fdab9936ef9bf0e022bdeeb` and
`3dc3368e8debb30be3fa1d2c123753541b9b61fb5c44f831239cf1abb2dc4ed7`.
K7F_INDEPENDENT_AUDIT.md and HARMONIC_DENSITY_INDEPENDENT_AUDIT.md record
the separate signature, mathematics, source, receipt and native-output checks.

Earlier failed attempts remain in the logs. K7f's first attempt stopped at
a missing local CP20 object file. The actual prerequisite build then passed
2498 jobs. Its second source attempt failed to infer the complex inner-product
rewrite arguments; the final source supplies those arguments explicitly.
The prior source bytes are retained as k7f-kernel-02-source.lean.txt. K7d uses
`maxRecDepth 2048` locally on its one public theorem; this is an elaboration
resource setting and adds no mathematical premise. Earlier K7b/K7d/K7e
elaboration or unused-simp failures are retained and not counted as success.

## Previous immutable publication

The fifth commit, 50c28530118568bcde126f9ff333e96c4bf8db12, was read back in
full. All 1503 fixed files (1065 foreign and 438 owned) match their SHA-256
and Git blobs. Its initially empty local build completed 3260 jobs with exit
0 in 125.527633 seconds. A fresh plain-import query checked all 269 cumulative
public declarations, exit 0 in 3.023210 seconds, with standard axioms only.
See READBACK_TOEPLITZ_KOSZUL.json and POST_TOEPLITZ_KOSZUL_INDEPENDENT_AUDIT.md.
The fifth publication's actual final-parent Lake exit 0 and its foreground
controller decision-timeout exit 124 remain explicitly distinct in those
records; no successful controller release is fabricated.

## Remaining project obligations

These twenty checked declarations extend the preceding 269-name scope to
289. The final main publication and its full readback are recorded separately.
The root entry still defines the global target proposition. General
continuous-symbol Toeplitz compact errors, parity and the equivariant index,
the projective obstruction and real-pencil argument, and the global
geometric construction retain their own proof obligations. The exact global
Theorem 1 has not been proved; no fatal mathematical counterexample has been
established. The original three direct agents continue on separately
registered complementary nodes.
