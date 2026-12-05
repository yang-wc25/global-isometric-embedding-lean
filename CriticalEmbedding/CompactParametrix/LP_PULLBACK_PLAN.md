# CP23 candidate for Hölder products under measure-preserving pullback

Phase 1 freezes the proposed interface at project `5806c1e8f4349fe4f8ccd2213a8f277131dedc2d`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and Lean 4.35.0. The latest Issue 1 review covered 393 comments through `7445247776`, including B04's M6e and K9 registration. At this snapshot CP23 has no Issue registration, Lean source, compiler result or public declaration. [Pinned Mathlib API inventory](LP_PULLBACK_REUSE.md) · [B04 scope](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445246773)

## One proposed public declaration

The planned producer is `CriticalEmbedding/CompactParametrix/LpPullback.lean`. In namespace `CriticalEmbedding.CompactParametrix`, with `open MeasureTheory` and `open scoped ENNReal`, its complete interface is

```lean
theorem compMeasurePreserving_holder
    {α β 𝕜 E F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    {μ : Measure α} {ν : Measure β} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (φ : α → β) (hφ : MeasurePreserving φ μ ν)
    (B : E →L[𝕜] F →L[𝕜] G) (u : Lp E p ν) (v : Lp F q ν) :
    Lp.compMeasurePreserving φ hφ (B.holder r u v) =
      B.holder r (Lp.compMeasurePreserving φ hφ u) (Lp.compMeasurePreserving φ hφ v)
```

The statement uses Mathlib's two existing operations and introduces zero definitions. The exponents have the sole condition $p^{-1}+q^{-1}=r^{-1}$ in the extended nonnegative reals. Each measure is arbitrary. The map goes from $(\alpha,\mu)$ to $(\beta,\nu)$ and pulls functions from $\nu$ back to $\mu$. A nontrivially normed scalar field and three possibly different normed coefficient spaces suffice. The `holder` interface allows exponents below one. For exponents at least one the same value is the evaluation of `holderL`.

## Proof dependencies

1. Use `B.coeFn_holder (r := r) u v` on the target measure $\nu$. Pull that almost-everywhere equality back using `hφ.quasiMeasurePreserving.ae_eq_comp`. Its result lives over $\mu$, where both sides of the theorem take their values.
2. Apply `Lp.coeFn_compMeasurePreserving` to the output `B.holder r u v` and separately to the two inputs `u` and `v`. The three identities describe the actual representatives selected by their respective pullbacks.
3. Apply `B.coeFn_holder` to the two pulled-back inputs over $\mu$. On the common full-measure set, the left and right representatives both equal `fun a => B (u (φ a)) (v (φ a))`.
4. Use `Lp.ext` to convert the resulting almost-everywhere equality to the required equality of equivalence classes.

The planned production import is `Mathlib.MeasureTheory.Function.Holder`. The scalar multiplication, finite probability measure and other examples below are dependencies of the consumer file only.

## Independent verification cases

The proposed `LpPullbackChecks.lean` has four anonymous examples and one `#print axioms CriticalEmbedding.CompactParametrix.compMeasurePreserving_holder`.

| Example | Concrete test and expected equality |
| --- | --- |
| Bounded operators on complex $L^2$ | For arbitrary `φ,hφ` and `f : Lp ℂ ∞ ν`, let `U₂ = (Lp.compMeasurePreservingₗᵢ ℂ φ hφ).toContinuousLinearMap` on $L^2$ and use the actual `(ContinuousLinearMap.mul ℂ ℂ).holderL` at $(∞,2,2)$. Prove $U_2\circ M_f^\nu=M_{\phi^*f}^\mu\circ U_2$ as continuous linear maps by extensionality and the producer. |
| Noninvertible probability-preserving pullback | Take the fair measure $\rho$ on `Bool` giving each point mass one half, and `Prod.fst : Bool × Bool → Bool` with source $\rho\times\rho$ and target $\rho$. Use `measurePreserving_fst` and the actual Hölder product with $(2,2,1)$. The example checks both the equality for arbitrary scalar inputs and failure of injectivity, witnessed by `(false,false)` and `(false,true)`. Each discarded branch has positive mass. |
| Vector-valued output with $r<1$ | Take `B = ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` and $(p,q,r)=(∞,1/2,1/2)$. For arbitrary measures and pullback as above, check equality in `Lp (ℝ × ℝ) (1 / 2) μ` for arbitrary inputs. This uses the Hölder triple supplied by the infinity instance and symmetry. |
| Zero measures | Take zero source and target measures and a constant measurable map between finite discrete types. Use `Measure.map_zero` for its measure-preserving proof, then specialize the producer at $(∞,2,2)$ with the actual scalar product map. This exercises the measure boundary independently of the exponent and operator tests. |

For the fair measure the pinned API is `ProbabilityTheory.bernoulliMeasure false true` at the point $1/2$ of `unitInterval`, which has an `IsProbabilityMeasure` instance. One may expose the two probability spaces locally in the check file. The only intended public theorem belongs to the producer. Registration, source ownership confirmation and serialized verification are subsequent gates.

## Consumers and ownership

B04 K9 owns the coefficient-sign and joint involution operators. The prospective sphere application takes B04's actual invariant sphere measure and rotation, and chooses the constant phase $-1$ to obtain the antipodal pullback. Identifying its restriction to the sphere Hardy subspace with the existing coefficient action, then deriving concrete Toeplitz covariance, remain B04 tasks. Once the Hardy subspace is preserved onto itself, Mathlib's `LinearIsometry.map_starProjection` already supplies the projection commutation. Original window 6 retains the equivariant Fredholm and index assembly. The proposed theorem concerns pullback and Hölder evaluation before projection.
