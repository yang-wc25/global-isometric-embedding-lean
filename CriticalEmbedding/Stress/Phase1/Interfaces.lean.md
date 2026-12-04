# Stress interface proposal

Phase 1, S01–S04. The displayed Lean expressions are **uncompiled design signatures**. No public constant or theorem is introduced by this document. `FiberInterface.lean` implements the pointwise algebra in a Phase1 namespace. Its `slow` projects a complete mark to its slow base. Its `angle z i` is instantiated by the character `angle i z.2` below. The check-only companion `DeclarationsProbe.lean` names Mathlib declarations required by the available algebra and bundle interfaces. See `Reuse.md` for the additional candidate modules.

## Data from the preceding sections

Use the manifold, given metric, stress and Euclidean bundle conventions of F02–F04 and R04. A stress at x is a symmetric bilinear form on the cotangent space at x (a contravariant symmetric tensor). It acts on covariant metric variations by contraction. In particular the symbol `V x` below means the whole real stress fiber, with the chosen auxiliary fiber metric. Write `Y := M × unitInterval`, `AngleSpace := Fin p → Real.Angle`, `Z := Y × AngleSpace`, `I := Fin (4*n)`, and `D := EuclideanSpace ℝ (Fin 4)`. Thus `z.1.1` is the material point, `z.1` the slow variable, and `z.2` the full terminal angle. Use the half-space model or a smooth collar restriction for `unitInterval`, including 0 and 1. The receipt for either model must justify smoothness up to the two ends. In the algebraic file, instantiate its Y-indexed families V and E by pulling both geometric fibers back from M. The abstract E needs only a real normed-space structure for the column sum. Its Euclidean fiber inner product together with the orthonormal energy basis identifies this sum with squared Frobenius norm. The actual-character, two-harmonic and masked-square identities below are provenance obligations on the arguments to the fiber formula.

| Data schematically typed over the stated bases | Geometric identification and required upstream evidence |
|---|---|
| `held : (z : Z) → V z.1.1 →ₗ[ℝ] (Fin q → ℝ)` | The zero-coupling actual named held measurements, smooth as a bundle map and onto at every mark. R04 names the slots; the raw Coefficients tests precede G04's construction of the same full-rank held row family. C05(0) proves masked-row conclusions on this actual kernel. Stress and the subsequent Pencil elections precede transfer to small positive coupling, with the final elected `A₀` held fixed. Their count is `q = (n-1)*(n-2)/2` on the absolute tail. |
| `W z := LinearMap.ker (held z)` | This is the moving fiber of rank `w = 2*n - 1`. A smooth subbundle structure with smooth inclusion and projection follows only after a local constant-rank proof. F04 must identify the model metric and transition maps. |
| `E : M → Type _`, `Module.finrank ℝ (E x) = n-1` | R04's remaining Euclidean bundle is pulled back along both projections. All formulas are fiberwise, including through nontrivial transitions. Set `h := n - 1`. |
| `row : (z : Z) → I → V z.1.1 →ₗ[ℝ] ℝ`; `t z i := (row z i).domRestrict (held z).ker` | C05(0)'s actual masked squares with smooth dependence on all of `z`. For every `z` and `s : Finset I` of card `k = (31*n + 9)/10`, require `Submodule.span ℝ ((t z) '' (s : Set I)) = ⊤`. An individual zero mask gives a zero row. The later coupled rows are restricted to their own actual coupled held kernel. |
| `b : I → Fin p → ℤ`; `angle i θ := ∑ a, (b i a) • θ a` | C03/C05 give `p = n / 20`, at least `k` nonzero row evaluations on each nonzero real tangent, and at least `ℓ` distinct readings between two distinct torus points. At a second mark the relevant `t` rows live on that mark's own `W`. |
| `R : Y → I → ℝ`; `r : I → Real.Angle → D` | Positive smooth radii in orthonormal energy coordinates. The geometric inputs give a fixed invertible real change of the four first/second harmonic evaluations, applied also to their derivatives. The physical radii inherit their prescribed energies from lines 1971–1989. |

An absolute threshold precedes M, its independent smooth metric, and all compactness margins. Section 5's output is used by SignedPencils at lines 1567–1579 and by Installation at 1971ff. The threshold and these common data must remain compatible with Theorem 1 at lines 21–23 and 3719–3720.

The initial section `A_pre` need not equal the final Pencil-elected `A₀`.
Both belong to the same prescribed-energy slow-field family. After the final
election, the persistence quantifier is `∃ A₀, ∃ δ > 0, ∀ ε ∈ (0, δ), ...`
with that same `A₀`; it is not an election of a new coefficient field for each
coupling. The isolated continuation files prove the actual-kernel persistence
and pointwise sphere-variation steps listed in `../Continuation.md`. They do
not supply the missing initial global section.

The precise alignment with the subsequently published Incidence and Coefficients
packages is in [UpstreamAlignment.md](UpstreamAlignment.md). The relation kernel
of a row-synthesis map in Incidence is not the stress kernel above. Its
`AllRowsIndependent` and Coefficients' `FixedListGramFloor` are candidate
propositions, not supplied witnesses. `Real.Angle` unfolds to the same
`AddCircle (2 * Real.pi)` used in the C03 proposal; retain the actual integer
array, mark projection and named indices when identifying these conventions.

## S01 output and formulas

For clarity the following schematic expressions assume finite-dimensional real inner product structures on the fibers and the data above. They deliberately type the coefficient field over `Y`.

```lean
abbrev SlowCoeff := (y : Y) → I → D →ₗ[ℝ] E y.1

def energySq (A : SlowCoeff) (y : Y) (i : I) : ℝ :=
  ∑ a : Fin 4, ‖A y i (EuclideanSpace.single a (1 : ℝ))‖ ^ 2

def compression (A : SlowCoeff) (z : Z) : W z →ₗ[ℝ] E z.1.1 :=
  ∑ i : I, (t z i).smulRight (A z.1 i (r i (angle i z.2)))

def signedKernel (A : SlowCoeff) (z : Z) : Submodule ℝ (W z) :=
  (compression A z).ker
```

Proposed conclusion, under exactly the geometric input and absolute integer tail just specified:

```lean
∃ A : SlowCoeff,
  SmoothColumns A ∧
  (∀ y i, energySq A y i = (R y i) ^ 2) ∧
  (∀ y i, 3 ≤ Module.finrank ℝ (A y i).range) ∧
  (∀ z, Function.Surjective (compression A z)) ∧
  ∃ δ : ℝ, 0 < δ ∧
    (∀ y i, δ ≤ (A y i).singularValues 2) ∧
    (∀ z, δ ≤ (compression A z).singularValues (h - 1))
```

`SmoothColumns A` abbreviates one explicit condition for each index `i` and each `a : Fin 4`: smoothness of the map `fun y ↦ Bundle.TotalSpace.mk' EModel y.1 (A y i (EuclideanSpace.single a (1 : ℝ)))` from `Y` to the total space of `E` over `M`. Here `EModel` denotes the rank-`h` model fiber, and the total-space manifold structure is the one supplied by R04. Finite dimensionality and compatibility under changes of local trivialization identify the column criterion with a smooth bundle Hom section. Squared Frobenius norm uses every column. The surjectivity floor uses singular value `h-1` with `0 < h` on the tail. Quantifying over an empty base leaves both uniform inequalities vacuous. For nonempty bases compactness and the common strict inequalities yield one positive lower bound after election. No universal numeric lower bound on `δ` is expected.

`LinearMap.finrank_range_add_finrank_ker` then reduces the dimension of `signedKernel A z` to the arithmetic identity `w-h=n`. When subsequent chapters regard this kernel inside `V x`, use its image under `(held z).ker.subtype`.

## Internal statements needed to inhabit S01

The initial S01 statement (lines 1489–1494) describes the preliminary field delivered by Stress. Its proof uses S02–S04. To avoid a circular import, split off only the fiber formulas/hypotheses of S01 before S02 and expose the existence conclusion after S04.

| Node and TeX | Typed statement proposed for the proof files | Unresolved construction |
|---|---|---|
| S02, 1496–1522 | At each fixed `y` and finite trigonometric coefficient space `U`, run the small and enlarged incidences. Produce `IsClosed T` in both ambient parameter manifolds, countable smooth image covers of `T` of dimension at most `dim H − e` and of its full inverse image in `J` of dimension at most `dim J − min b₀ (e−c)`. | Use the ranked two-mark and tangent equations on the actual bundle. A cover means that each exceptional point lies in at least one smooth image of the stated domain dimension. Covers are needed before projecting and with the first root retained. Measure zero alone does not supply these objects. |
| S03, 1524–1535 | For `H' := H ∖ T`, obtain a transverse small-slice inclusion into the large pair; the normal identification at the unique root is the identity on `D_z / range (d_z s)`. The natural relative homology map is an isomorphism through `n+2`. For `incl : C(Gs, Gl)` and each `e : Gl`, the space `{q : Gs × C(unitInterval, Gl) // q.2 0 = incl q.1 ∧ q.2 1 = e}` with the subspace topology is nonempty and n-connected. | Use the local system of orientations of `det D ⊗ (det TB)ᵛ`; compare relative Thom maps integrally, delete via general position with local coefficients, then prove the relative Hurewicz and mapping-path implications. |
| S04, 1537–1559 | Construct one finite Fourier degree for the entire compact base and a smooth enlarged good endpoint section. For the open good-path lift space `O ⊆ Y × X`, obtain `∃ f : C(Y, X), ∀ y, (y, f y) ∈ O`. Extract the true `u(0)=0` coefficients and prove the S01 conclusion, with both floors retained after smoothing and energy normalization. | Cancel the common trivial summands over the whole marked base, produce an epimorphism, approximate it on the angle torus, select paths with moving equations over `Y`, and smooth in `E` through the boundary. A collection of pointwise path choices does not have the required section type. |
| S04 variation → P01, 1561, 1577–1579 | For each fixed `z`, the vertical linearization `dA ↦ ∑ i, (t z i).smulRight (dA i (r i (angle i z.2)))` is onto `W z →ₗ[ℝ] E z.1.1` on the product of Hilbert–Schmidt tangent hyperplanes. The map on `ker C` is `−(C restricted to (ker C)ᗮ)⁻¹ ∘ dC restricted to ker C`. | Realize tangent variations by local supported skew rotations depending on the slow variable. P01 additionally uses simultaneous value and angular-derivative readings at a **single** mark, supplied by the rank-three two-column argument. One common finite smooth perturbation family must realize pointwise submersivity everywhere. |

For the homotopy target, n-connected means nonempty and every continuous map of the unit j-sphere extends over its unit (j+1)-ball for 0 ≤ j ≤ n. This spelling includes path connectivity at j = 0. Fejér approximation is fiberwise in the fixed vector space `Hom(V x,E x)` at each slow point. Pencil receives this preliminary `A_pre`, actual measured `W`, bundle `E`, and original integer characters. Its permitted perturbation elects `A₀` within that same slow-variable fixed-energy family, retaining the Stress open conditions. Subsequent coupling holds `A₀` fixed.

## Minimal declaration check

With the pinned dependencies available, run the following from the target repository and preserve the exact command, revision, output and exit code:

```sh
lake env lean CriticalEmbedding/Stress/Phase1/DeclarationsProbe.lean
```

The probe covers 14 Mathlib declaration lookups. To audit the full candidate inventory, separately import `Mathlib.Analysis.InnerProductSpace.SingularValues`, `GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness`, and `GlobalEmbedding.Targets.FiniteParameterAvoidance` and check the respective exact declarations in `Reuse.md` after the dependency modules have been built. The JanetCartan candidate is not a declared Lake dependency. A proof of S01–S04 requires further Lean modules and independent checks after interface review.

The serialized Lean 4.35.0 file checks against source base `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` both exited 0. The fiber file elaborated the pointwise definitions and the three identities for row restriction, compression evaluation, and signed-kernel membership. Each identity reported `propext`, `Classical.choice`, and `Quot.sound`. The declaration file resolved all 14 Mathlib lookups. The smooth election, local-coefficient comparison and endpoint selection described above remain unelaborated. [Fiber receipt](Verification/FiberInterface.json) · [Declaration receipt](Verification/DeclarationsProbe.json)
