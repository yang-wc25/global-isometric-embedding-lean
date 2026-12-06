# Product first jets: geometric inputs and remaining assembly

## Status and exact boundary

T19 is a phase-one proposal. It has not been registered as a new proof node, neither proposed Lean file has been created, and it has no compiler result. Before the executor interruption, the original three direct agents and root reviewed the same 14,825-byte plan, Git blob `0cf3758d19c43ddeacc748b58033a9fd10ce5393`. Its original 12,529-byte proposal and both complete Lean headers were preserved. The corrected 41,685-byte reuse inventory has Git blob `a485b1a08176a3f917714ec44ed0186a1c166f8c`; two previously truncated source-header excerpts were repaired, with the initial inventory retained.

Project interfaces below are read at published commit `2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6`; Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

This handoff records how the existing scalar families and actual bundle sections could supply the proposed hypotheses. It does not claim Reference L15/L16 or prove their global transversality. The exact pointwise statements under review are:

```lean
theorem span_firstJets_of_smul {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Finite κ] (s : ι → X → ℝ) (t : κ → X → F) (x : X)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x)
    (hscalar : Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun j ↦ t j x) = ⊤) :
    Submodule.span ℝ (Set.range fun p : ι × κ ↦
      (s p.1 x • t p.2 x, fderiv ℝ (fun y ↦ s p.1 y • t p.2 y) x)) = ⊤
```

With the BigOperators notation scope, the one proposed anonymous application is:

```lean
example {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] [Fintype κ] (s : ι → X → ℝ) (t : κ → X → F) (x : X)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x)
    (hscalar : Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun j ↦ t j x) = ⊤) :
    ∀ (v : F) (D : X →L[ℝ] F), ∃ c : ι × κ → ℝ,
      let u : X → F := fun y ↦ ∑ p : ι × κ, c p • (s p.1 y • t p.2 y)
      u x = v ∧ fderiv ℝ u x = D
```

These are proposed headers, not declarations backed by proofs in this document. The producer has an arbitrary scalar index and a finite vector index. Finite vector-value spanning implies that F is finite dimensional; the statement itself requires no finite dimensionality of X, no inner product, no completeness premise and no global frame. The observer chooses one coefficient array for the value and derivative of the same actual function.

## Why the moving term is required

At the marked point write v_j = t_j(x) and T_j = Dt_j(x). The actual product rule is

D(s_i t_j)(x) = s_i(x) T_j + Ds_i(x).smulRight(v_j).

For a scalar value–covector pair (a,ℓ), the corresponding linear map is Φ_j(a,ℓ) = (a v_j, a T_j + ℓ.smulRight(v_j)). The scalar joint-spanning hypothesis places every value of Φ_j in the span of the product jets.

Let T synthesize the finite vector values, T(a) = Σ_j a_j v_j. It is onto, and finite dimensionality supplies a continuous linear right inverse R. To realize (v,D), take a = R(v), subtract the motion already contributed by that value choice, and set

D₀ = D − Σ_j a_j T_j,    ℓ_j = pr_j ∘ R ∘ D₀.

Then Σ_j Φ_j(a_j,ℓ_j) = (v,D). This is the reviewed proof plan; actual Lean checking is still required. For s₀(y)=1, s₁(y)=y and t(y)=1+y at zero, the coefficients for value v and derivative d are (v,d−v), demonstrating the correction. Separate spanning of scalar values and scalar derivatives does not replace their joint-spanning hypothesis. Removing all finiteness controls also fails for an infinite-dimensional target: finite sums of constant vectors times affine scalar functions have finite-rank derivatives.

## Fix the global finite families before choosing the material point

The published `Stress.exists_finite_supported_spanning_sections` supplies one finite family of actual smooth sections v_j whose values span every fiber. At a mark z, choose a source chart χ and a bundle chart τ, set x = χ(z), q = χ.symm, and take

t_j(y) = (τ applied to the total-space point (q(y),v_j(q(y)))).2.

Use the same q for the scalar fields. On a neighborhood contained in χ.target and q⁻¹(τ.baseSet), the bundle chart's continuous linear equivalence transports the original fiberwise span to the model-space span. `τ.contMDiffAt_section_iff` supplies regularity of these actual coordinate representatives. This does not identify the bundle with a single global trivial bundle.

On the scalar side, `existsGlobalSubmersiveJetAtlas` supplies a fixed finite atlas A under its compact, Hausdorff, finite-dimensional boundaryless smooth-manifold assumptions. Take one scalar output, choose a global basis β_i of `FiniteJetParameters A Unit`, and set ψ_i = finiteJetField A β_i (), s_i = ψ_i ∘ q. The original atlas-parameter instances and `finiteJetParameters_finite` supply the finite-dimensional parameter space.

The published linear chart readout and the proof of `surjective_fderiv_globalAtlasChartJets` identify the actual value–derivative map as an onto linear map. Its images of β_i therefore jointly span the scalar first-jet space. The theorem's local helper `hlookup` is not a public API; use the actual public linear-readout and chart-derivative declarations shown in its proof.

Alternatively, when a given smooth Euclidean map b has injective differential at the mark, `surjectiveNamedAffineScalarJets` supplies the affine scalar family c + λ ∘ b. A basis of its finite-dimensional parameter space gives another scalar dictionary. These are alternative input sources; neither requires reproducing their existing scalar-jet proofs.

The fixed β_i, the sections v_j and the product parameter space can be chosen before z. The charts, the resulting readout map and the coefficients realizing a particular jet may depend on z. No connectedness or orientability hypothesis is added.

## From product spanning to the actual parameter derivative

For the same coefficient array c, let g_c = Σ_ij c_ij s_i t_j. At a fixed x, the finite-sum and constant-scalar derivative rules give

J_x(c) = (g_c(x),Dg_c(x)) = Σ_ij c_ij (s_i(x)t_j(x),D(s_i t_j)(x)).

Thus J_x is the actual finite linear synthesis map, with all moving terms present. If T19 is proved, `span_range_eq_top_iff_surjective_fintypeLinearCombination` makes this map onto. Its finite-dimensional parameter domain makes it continuous, and its parameter derivative at every c is the same map. Adding a fixed smooth background changes only the constant term in J_x.

For a joint material-and-parameter submersion claim, one must additionally establish joint differentiability of (c,y) ↦ J_y(c), using the actual smooth fields on an open set. The pointwise DifferentiableAt hypotheses of the proposed T19 theorem alone do not imply joint C¹ regularity. Once joint differentiability is known, restriction to parameter directions (k,0) supplies surjectivity of the joint derivative. If a chosen submersion interface asks for a continuous splitting, finite dimensionality of the geometric jet target supplies it.

## Ordinary derivatives, transitions, and the relative time direction

The intended application is on a boundaryless manifold. Its coordinate target contains an open neighborhood of x, so the total chart inverse and total bundle chart can be used as functions; their behavior outside that neighborhood does not affect the ordinary Fréchet derivative at x. If only a boundary `fderivWithin` statement is available, an ambient extension and identification of its derivative would be an additional obligation.

Changing bundle coordinates in fixed base coordinates sends the first jet to

(v,D) ↦ (T v, T ∘ D + (h ↦ dT(h)v)).

The moving dT term is essential at nonzero v. An invertible change of source coordinates then precomposes the derivative by the inverse coordinate derivative. The full first-jet change is invertible; a frozen multiplication of D by T alone does not describe it.

For L16, the material space also contains time. Pulling scalar functions only from M gives zero time derivatives. On an open time interval, the fixed family {ψ_i(z), t ψ_i(z)} supplies the missing direction: at (t₀,z), a combination (t−t₀)ψ has zero value and spatial differential but time derivative ψ(z). The original scalar value span permits any desired time derivative. The generating family is independent of t₀ even though the coefficients may depend on it.

A fixed smooth mask η(t) can keep end collars unchanged. Where η > 0, multiplication transforms jets by (v,D) ↦ (ηv,ηD + dη.smulRight(v)), an invertible triangular map. Where the mask vanishes, transversality must come from the given endpoint collars and a sufficiently small perturbation on a buffer. The owner's regular-parameter election and these relative controls remain to be proved.

In the intersection-parity homotopy, the original obligation permits perturbing the entire difference map on the product. Restricting perturbations to the second immersion alone would require a separate quotient-rank argument; this handoff does not make that restriction.

## Sources and formal work still owed

All project links below use the actual published commit `2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6`; all Mathlib links use the pinned revision above.

- [Finite supported spanning sections](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Stress/BundleSupportedVariations.lean).
- [Global atlas and finite parameters](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasParameter.lean).
- [Actual chart first-jet rank](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasChartRank.lean).
- [Joint chart-readout regularity](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasCharts.lean).
- [Affine scalar jets](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Coefficients/Continuation/ScalarJetSpray.lean).
- [Chart derivative identification](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Incidence/FiniteJetFamily.lean).
- [Finite linear synthesis](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean).
- [Bundle-chart regularity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean).
- [Reference L15/L16 ownership](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md).

The original owners retain the actual global bundles and sections, scalar-family constructions, bad-rank strata, one parameter working at all material points, relative end collars and Sard application. T19 is only the proposed pointwise product-jet leaf. Its registration and all actual compilation await recovery and synchronization of the existing execution environment. The unconditional Theorem 1 remains open.
