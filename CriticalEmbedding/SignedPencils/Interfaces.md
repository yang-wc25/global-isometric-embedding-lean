# Signed pencils · interfaces for coordinator review

The expressions below are proposed Lean types for the fixed manuscript, lines 1564–1967. The pointwise import probe initially failed to locate Batteries (Lean exit 1). A retry was interrupted during resource contention (exit 130). A third run with Lean 4.35.0, `-j1` and the complete dependency overlay exited 0 without diagnostics, checking the five pointwise definitions below, their two evaluation equations and radial vanishing. The P01 election and the embedding theorem remain unproved. [Pointwise compilation receipt](logs/pointwise-probe-overlay.log) Public declarations and imports belong to the frozen cross-window interface once agreed. The core parameters refer to exactly the operators of lines 25, 29–35, 1567–1575 and 1927–1939.

## P01 · evaluation, both kernels, angular normal

Work over a field `𝕜` with vector spaces `X` (covectors at the mark) and `E` (residual measurements). For the pointwise finite-dimensional statements require `[FiniteDimensional 𝕜 X]`, `[FiniteDimensional 𝕜 E]`. The held space supplied by F04/C04/S04 is a submodule of forms, each symmetric. If F04 uses a tensor carrier, supply its evaluation isomorphism with forms and retain the same held and residual kernels under that isomorphism. No positive definiteness is required of the stress itself.

```lean
variable {𝕜 X E : Type*} [Field 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [AddCommGroup E] [Module 𝕜 E]
variable (W : Submodule 𝕜 (LinearMap.BilinForm 𝕜 X)) (C : W →ₗ[𝕜] E)

-- F04/S04 exports also give ∀ q : W, (q : LinearMap.BilinForm 𝕜 X).IsSymm
-- Paper's K is precisely C.ker. Its inclusion in forms is a composition.
def kernelForm : C.ker →ₗ[𝕜] LinearMap.BilinForm 𝕜 X :=
  W.subtype.comp C.ker.subtype

def pencilAt (u : X) : X →ₗ[𝕜] Module.Dual 𝕜 C.ker :=
  ((kernelForm W C).flip u).flip

def leftAt (u : X) : Submodule 𝕜 C.ker :=
  ((kernelForm W C).flip u).ker

def rightAt (u : X) : Submodule 𝕜 X :=
  (pencilAt W C u).ker

def schurAt (u η : X) : leftAt W C u →ₗ[𝕜] Module.Dual 𝕜 (rightAt W C u) :=
  ((kernelForm W C).flip η).domRestrict₁₂ (leftAt W C u) (rightAt W C u)
```

Here `W` in `C : W →ₗ[𝕜] E` denotes its carrier type with its induced vector-space structure. The evaluation equations are

```lean
pencilAt W C u b q = kernelForm W C q u b
schurAt W C u η q b = kernelForm W C q.1 η b.1
```

The restricted transversality condition at `u` for a tested subspace `D : Submodule 𝕜 X` is `Function.Surjective (fun η : D ↦ schurAt W C u (η : X))`. Use `D = ⊤` for the full angular test, the *actual span* of the terminal covectors for the extra P-test, and a signed slice in P03. At `η=u` the map is zero by the definition of the left kernel. For a projective slice through `u` this permits passage to its tangent modulo the radial line. In the separate P-test the actual terminal span need not contain `u`. In any pivot chart the kernel-cokernel identification must match this derivative up to invertible row/column maps. A source linear map `X →ₗ[𝕜] (X →ₗ[𝕜] Module.Dual 𝕜 C.ker)` is obtained by composing the first flip with `LinearMap.lflip.toLinearMap` at the inferred types.

**Dimension and scalar extension.** From `n ≥ 1`, `finrank X = n`, `finrank W = 2*n-1`, `finrank E = n-1` and `Function.Surjective C`, rank-nullity yields `Module.finrank 𝕜 C.ker = n`. It also identifies the two kernel dimensions at a fixed covector by duality. Use this size in real and complex pointwise statements. From a single real datum build `Xℂ = ℂ ⊗[ℝ] X`, tensor the measurement and extend its forms *bilinearly*. The diagram identifying its kernel with the base change of the real kernel, and agreement of the real values and all minors, are prerequisites. In particular a complex stress of high rank does not furnish real inertia bounds. The real index bounds are separately required for the signed planes.

**Constructible subsets and the order of election, 1577–1617.** Input is a smooth family of the actual measurement, its four-slot sphere coefficients, masks and covectors over the compact material × pulse × torus mark space. All `4*n` covectors are read from the integral characters of the same torus map. The bound on vanished masks, every `p` spanning `P`, the erasure test on active squared scores, independent value/angle Riesz vectors, rank ≥3 on each positively weighted sphere, the two kernel intersection estimates, high complex rank, real inertia floors and absolute `J ≤ const*sqrt n` must come from the preceding sections. The map from the **common** slow rotation parameter to the Grassmannian of the actual kernel must be shown submersive at each mark, with an open parameter ball shared by the compact cover.

The quantifiers needed by the next nodes are
`∀ allowed parameter neighborhood of 0, ∃ θ in that neighborhood, ∀ mark, ∃ A B in ℙ(Xℂ), ...`.
Here `A,B` are projective algebraic exceptional sets with dimension ≤ `n-d-2`, ≤ `n-r²-2`, respectively, in the elected fiber. A possible formal dimension model uses affine projective charts, their vanishing ideals and `ringKrullDim` of the reduced coordinate rings; this needs a checked dictionary with the manuscript's fiber dimensions and the empty set. The output includes global injectivity of the linear pencil parametrization, existence of an invertible value, the bounds on coranks, on nonzero kernels `u ∉ rightAt W C u`, surjectivity of `W → X*` on evaluation, and the two angular surjections outside `A`. Outside `A ∪ B` every exact-corank-96 point admits a two-frame with full discrete cubic rank. Complex directions and witnesses are projected **before** comparing the dimensions of real parameter loci. Choosing one allowable kernel per torus angle would change this quantifier order.

## P02 · arbitrary real pencil in every chosen plane

This arithmetic/type interface has no manifold parameters. For positive `c ≤ n` put
`d = ⌈8*(c:ℝ)^3*Real.logb 2 (3*(n:ℝ)) + 8*(c:ℝ)^2*Real.logb 2 ((c:ℝ)+1)⌉₊ + 20`.
In a matrix frame the target statement is the following type; `pencilTestDim c n` denotes exactly this value. It suffices that the selected plane is finite-dimensional. Since its stated finrank is positive, this also follows from the finrank equality. The ambient space need not be finite-dimensional.

```lean
∀ {n c : ℕ}, 1 ≤ c → c ≤ n →
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V],
  ∀ (A : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (D : Submodule ℝ V), Module.finrank ℝ D = pencilTestDim c n + 1 →
  ∃ u : D, u ≠ 0 ∧ (A (u : V)).rank + c ≤ n
```

This states corank at least `c`; it includes singular and noninjective pencils. Choosing any basis of the actual `X` and `(ker C)*` realizes the square pencil as `A`. Applying at `c=96` requires independently that the definite slice has dimension `⌊n/9⌋ ≥ d+1` eventually on an absolute tail. The general high-corank assertion is proved in the manuscript using (i) stable bundle divisibility on real projective space, (ii) spectral-gap bundle data on patches, (iii) an exterior-power calculation and patching, and (iv) the final integral bound. Its proof needs no P01 election. The use of the resulting direction on a transverse signed slice needs P01. [TeX 1622–1634, 1636–1907](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1622-L1907)

The complete universe-polymorphic statement and exact real-logarithm/natural-ceiling definition now elaborate in [Checks/PencilSignature.lean](Checks/PencilSignature.lean), as `RealPencilHighCorankClaim : Prop`. This is a checked statement, not a proved claim. The file separately proves `finiteDimensional_testPlane_of_finrank`, deriving finite dimensionality of `D` from its positive finrank equality; it adds no finite-dimensionality requirement on the ambient `V`. Only this auxiliary proof is axiom-audited. For the numerical room at `c=96`, the independently checked Endpoint pure-number module supplies `pencilTestDimension_fits` on the `2^40` tail, with the actual ceiling. Its relocation to a shared numerical namespace remains a coordinator decision.

## P03 · signed slices, simultaneous groups and weak readings

The fiberwise algebraic factorization giving the physical weak reading (1923) has the following target type with the declarations above:

```lean
∀ (hC : Function.Surjective C) (u : X) (b : rightAt W C u),
  ∃! ell : Module.Dual 𝕜 E, ∀ q : W,
    ell (C q) = (q : LinearMap.BilinForm 𝕜 X) u (b : X)
```

The unique functional plus extensionality constructs its linear dependence on `b`, giving `weakReading : rightAt W C u →ₗ[𝕜] Module.Dual 𝕜 E`. For the finite-dimensional subspace `S₀ ≤ E*` spanned by the finitely many earlier readings, pull back its annihilator by `C` to form `W'`; membership of `weakReading b` in `S₀` is equivalent to `∀ q ∈ W', q(u,b)=0`. This identity drives the induction. It depends on the actual measurement and duality pairing. The double-annihilator bridge uses this finite-dimensionality, which follows from the construction of `S₀`; it is not asserted for arbitrary infinite-dimensional subspaces of an algebraic dual. The linear map, evaluation, membership equivalence and quotient-kernel membership equivalence have now been checked in [Checks/WeakReadingLinear.lean](Checks/WeakReadingLinear.lean), with an independent recompilation. The quotient-kernel statement quantifies `b : rightAt W C u`; transport to an equality of submodules of the entire `X` requires the additional elementary inclusion and subtype bridge, not contained in that statement.

The signed quantifiers are `∀ mark z, ∀ τ ∈ unitSphere(K_z), ∀ ε ∈ {−1,+1}, ∃ D ≤ X_z` with `finrank ℝ D = ⌊n/9⌋` and `∀ v ∈ D, v ≠ 0 → ε * τ(v,v) > 0`. There must then exist one selected real smooth exact-corank-96 signed sheet `S ⊆ ℙ(D)` and `nodes : Fin G → S`, where `G = ⌊n/(17*96)⌋`. All ordered groups for this mark, stress and sign belong to that same sheet; membership in the same definite plane alone is insufficient. The unit sphere uses the actual stress-fiber norm (1916, 1948, 2386–2390). Each group gives a real nonzero covector, exact corank 96, an unrestricted transverse angular Schur chart and a submersive restriction to the signed slice, its actual left plane, and a pair in its actual right plane. Require directness of the left planes across groups and linear independence of the `2*G` physical weak readings in the very same `E*`. Strict sign concerns the nominated stress evaluated twice at the selected covector. The induced Euclidean Gram normalizes the pair after selection. Each group retains the active-column rank from P01. Given a left basis `Q : Fin r → leftAt W C u` and `b : Fin 2 → rightAt W C u`, the unmasked column in coordinates indexed by `Fin r × Fin r × Fin 2` has entry
`Q_a(β_i,β_i) * Q_c(b_ν,β_i)`.
The span of all columns multiplied by their actual `m_i` equals `⊤`. A nonzero mask changes a column by a nonzero scalar. Groupwise rank alone does not give independence of the weak readings across groups. [TeX 1914–1923](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1914-L1923)

## P04 · what Installation and Correction consume

At each mark `B̂` is the full divided shape measurement with the actual stress kernel. The `e_b` used for a right kernel vector must be the unique coefficient of `B̂ᵗ e_b = ξ ⊙ b` from the same held and residual rows. A smooth continuation of a left stress gives the equality `f_Q(k) = -(D_k Q)(ξ,b) = ⟨e_b,(D_k B̂)Q⟩`. A chart change transports the phase Hessian by `H' = Lᵗ H L + ξ D²φ`. Defining `f_Q` solely by its terminal residual summands omits the held contribution and loses this transformation law (1927–1939).

Given the actual values `G_i`, the derivative from legal sphere tangents with all `δG_i=0` to the list of complex variations `(δf_a(X_c), δf_a(conj X_c))` must be onto across all elected groups. The value formula at the mark is affine in the angular derivatives of the coefficients. Its linear part uses the physical readings of P03 and the masked columns. Derivative surjectivity gives local variation in an open neighborhood; it does not assert that a compact coefficient sphere realizes every absolute value of `f`. The real Gram solves in 1941 apply only after those ranks are proved. In every sufficiently small allowed parameter neighborhood, the simultaneous exclusions must provide one final parameter passing the cubic and earlier kernel elections. Finite strict tests persist near the elected data; exclusion of a null set by itself gives no openness of the full good parameter set.

A public result for an **ordinary host** must carry together the final parameter, marked point and stress, sign, original high node, two-dimensional left/right kernels of the opened actual pencil, compatible simple complex root, and the phase Hessian solving `H X_a = f_a` for both rows. Include symmetry `Hᵗ=H`, strict positivity of its imaginary part, two physical speed floors, a smooth choice on pivot patches and a transverse angular eigenvalue ratio. After shrinking compact patches there must be a positive margin at both endpoints bracketing the chosen interior quadratic irrational; these data feed 1988–1994 and 2548–2568. The actual Hessian of the determinant at an ordinary point is a nonzero quadratic, as witnessed by the determinant of its onto two-by-two Schur derivative. Every nonzero real homogeneous quadratic restricts nontrivially to each open part of the connected ordinary host issued from this high node. This last assertion uses the P04 opening and positivity from 1952–1959 in addition to the P03 signed sheet.

On compactly smaller patches, for *all* unit real quadratics there must be a finite derivative order and positive uniform floor, yielding a measurable sublevel estimate `volume {label | |q(direction label)| ≤ t} ≤ C*t^α` for sufficiently small positive `t` in chart coordinates. The constants `C,α>0` and the derivative cut-off may depend on the attained compact source and its elected finite cover. Persist these inequalities under the specified low-jet perturbation of the **physical** data, tracking the continuation of the same branch of the final high node and its openings. Its numerical coordinates may move with the data. This is needed for the two independently drawn labels of the mixed determinant. The input to a future proof should be the actual complete family from S04, so that none of the election, sublevel or transport conclusions becomes an unchecked assumption in Theorem 1. [TeX 1941–1965](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1941-L1965)

## Checked weak-reading leaf

The exact pointwise proof for TeX 1923 compiled with Lean 4.35.0, `-j1`, and the pinned Mathlib, exit 0. It uses the actual right kernel and the surjectivity of `C`; `Module.addCommMonoidToAddCommGroup 𝕜` derives the additive-group structure of the held module. The proof introduces no additional mathematical assumption. The axiom audit gives only `propext`, `Classical.choice`, and `Quot.sound`. See [exact sources](CHECKED_LEAVES.md) and [actual successful output](logs/weak-reading-success.log). This does not prove the subsequent dimension estimate or signed group induction.

The subsequent standalone extension proves the linear and finite-dimensional annihilator interfaces stated above. Its four additional audited declarations again use only the standard three axioms. Neither the field, ambient `X` nor ambient `E` is assumed finite dimensional. Only the earlier-reading subspace is finite dimensional, obtained in the intended application by finite span. See [first successful build](logs/weak-reading-linear.log) and [independent successful build](logs/weak-reading-linear-independent.log).


## Continuing checked interfaces (2026-12-05)

Exact implemented declarations and signatures live in `P02/`, `P03/`, and `P04/` and are enumerated by `continuation-batch-1.json`. The scope and still-required geometric producers are stated in `CONTINUATION.md`; exact import edges are in `continuation-import-edges.json`. These are owned-path independent proof interfaces, not new hypotheses on the public theorem. Main entry, root Lake and root DAG remain unchanged.
