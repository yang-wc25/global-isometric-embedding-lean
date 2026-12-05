# T14: the intrinsic derivative of a section at a zero

At a zero of a differentiable vector-bundle section, its derivative takes values in the original fiber and is independent of the chosen fiber trivialization. This identity is needed before Reference can use nondegenerate zeros and their local indices on a possibly nonorientable bundle. T14 supplies only that identity. Original Reference L15–L21 retains the actual transverse section, finite zero set, relative orientation, homotopy and intersection-count arguments. [Original leaf boundaries](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/7feced08c68e50c63f8d924df8c46480442fe0b4/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md) · [Fixed manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L95-L125)

## Complete proposed public signature

The single source is `SectionZeroDerivative.lean`, in namespace `CriticalEmbedding.NewBatch10`, with the single direct import `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`. This plan precedes both Lean source files and the Issue claim. The complete header is:

~~~lean
open Bundle Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*}
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle 1 F E I]

theorem sectionVerticalDerivativeAtZero_eq
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (s : (b : B) → E b) {x : B}
    (he : x ∈ e.baseSet) (he' : x ∈ e'.baseSet)
    (h0 : s x = 0)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun b ↦ TotalSpace.mk' F b (s b)) x) :
    (e.symmL 𝕜 x).comp
        (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x) =
      (e'.symmL 𝕜 x).comp
        (mvfderiv I (fun b ↦ (e' (TotalSpace.mk' F b (s b))).2) x)
~~~

Both sides are the same kind of continuous linear map, `TangentSpace I x →L[𝕜] E x`. Only the base model and model fiber are normed. The actual fibers are topological modules. There is no chosen connection, metric, frame, orientation, compactness, finite dimension, completeness, independent `IsManifold` instance or global smoothness assumption on the section. The bundle has its given C¹ atlas; the section is differentiable only at the given zero. This is a sufficient natural hypothesis, not a claim of optimal regularity: continuity of an abstract operator-valued coordinate change can already suffice at a zero, but that separate weakening is outside this node.

## Dependencies and proof steps

Let `p(b)` be the fiber coordinate of the same section in `e`, and let `A(b) = e.coordChangeL 𝕜 e' b`. On the open overlap, the other coordinate is exactly `A(b) (p(b))`, and `p(x)=0`.

| Step | Existing pinned input | Required consequence |
| --- | --- | --- |
| Differentiate the same section in either chart | `Bundle.Trivialization.mdifferentiableAt_section_iff` | `hs` gives differentiability at `x` of each actual coordinate map. |
| Use the given atlas transition | `mdifferentiableAt_coordChangeL` | `A` is differentiable at `x`, with values in the normed space of continuous linear endomorphisms of `F`. |
| Identify the coordinate germ | `Bundle.Trivialization.coordChangeL_apply`, `symm_apply`, and the open overlap | `p' =ᶠ[𝓝 x] fun b ↦ A(b)(p(b))`. Both point memberships are retained. |
| Differentiate evaluation at a zero | `HasFDerivAt.clm_apply` and `mvfderiv_comp`; alternatively `MDifferentiableAt.mvfderiv` and `fderivWithin_clm_apply` | The term containing the derivative of `A` vanishes because `p(x)=0`. Thus `D p' = A(x) ∘ D p`. |
| Return to the original fiber | `coordChangeL_apply`, `symmL_apply`, `symmL_continuousLinearMapAt` | `e'.symmL(x) ∘ A(x) = e.symmL(x)`. Compose the preceding equality to obtain the stated result. |

One proof route differentiates `ev(L,v)=L(v)` and the fixed continuous linear map `(L,v) ↦ A(x)(v)` at `(A(x),0)`, then composes both with the same map `b ↦ (A(b),p(b))`. Their ordinary Fréchet derivatives coincide. This uses the normed target tangent identification, rather than equating unrelated tangent fibers. Another valid route works in the fixed source extended chart, using `I.uniqueDiffOn` on its range. Neither route assumes the source model has no boundary. Any internal derivative helper remains private; the publication has exactly one new public theorem and no definition.

## Reuse and ownership review

The fixed environment uses Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and GlobalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The initial reuse inventory also covered the local Janet–Cartan, parallelization and SphereEversion sources. This review checked their relevant transversality, one-jet, tangent-trivialization and regular-level APIs without finding this actual-fiber identity. No dependency or Lake configuration change is proposed.

The root and the same three direct workers inspected the pinned Mathlib vector-bundle differentiability, continuous linear trivializations, normed-space manifold derivatives and covariant-derivative APIs. `IsCovariantDerivativeOn.difference_apply` concerns two already supplied connections and, in its present construction, requires a complete scalar field and finite-dimensional model fiber. It does not construct the two local derivatives in this header. The existing section-chart criterion proves equivalence of differentiability, not equality of the derivatives after return to the fiber. The tangent-bundle zero-section theorem differentiates the identically zero section of that specific bundle; it does not handle an arbitrary section at one zero. [Section criteria and transitions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/MDifferentiable.lean) · [Continuous linear fiber coordinates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean) · [Covariant derivative difference](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean)

At the root's last complete review there were 454 Issue #1 comments through `7446589011`, with the first 400 unchanged; the workers additionally read 456 comments through `7446632194`. No claim named this generic identity. Original #3's nonnegative scalar cutoff derivative, the original Reference L24 sphere-pole calculation reviewed by B02 (comments `7441494349` and `7441525700`), B01's parameter derivatives, and B06's physical row derivatives are different statements. The actual Reference L15 section and index constructions stay with their original owner. The complete current root tree had no `AGENTS.md` or `claims/` directory; `COORDINATION.md`, `DEPENDENCY_GRAPH.md` and Issue #1 govern this owned prefix. A fresh root review will precede registration.

## Scope checks and planned verification

The intended anonymous consumer uses the same two arbitrary atlas charts and the same section at its zero. It derives an equivalence between bijectivity of the two actual coordinate derivatives by composing with their inverse fiber equivalences. This is the coordinate independence required for the nondegenerate-zero predicate; it does not prove any zero exists or construct a degree or index. It adds no named declaration.

The zero assumption is essential. For real coordinate functions, a constant section with value 1 has derivative zero in a fixed frame. Choose the fiber-coordinate change `A(y)(v) = exp(y) * v`. The new coordinate function has derivative 1 at zero, and the inverse fiber-coordinate map there is the identity. To realize that example as a literal bundle test, both charts must be placed in the same chosen atlas; the canonical `Trivial` atlas must not be assumed to contain an arbitrary second chart. This mathematical boundary check is not an additional Lean test claim.

All paths are below `CriticalEmbedding/NewBatch10/`: producer `SectionZeroDerivative.lean`, observer `SectionZeroDerivativeChecks.lean`, this plan, `verify_section_zero_derivative.py`, independent audit files, and `verification/section-zero-derivative-2026-12-05/round-N/`. The root alone will use the existing shared compiler lock, `LEAN_NUM_THREADS=1`, and a single queue. The workers will not compile.

1. Build the pinned `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable` prerequisite.
2. Strictly elaborate the producer with `lake env lean -j 1 -DwarningAsError=true`.
3. Strictly elaborate the observer with the same flags. Print the fully qualified theorem's complete type and native axiom closure; check the one anonymous consumer. Only the standard Lean axioms are allowed.
4. Build `CriticalEmbedding.NewBatch10.SectionZeroDerivativeChecks` together with the unchanged public root `CriticalEmbedding`.

Preserve every real attempt, its source snapshots, runner snapshot, exact command/output/exit status and pre/post input hashes. The registered signature remains fixed. A successful module check is distinct from the unrestricted prescribed-metric theorem, which remains open. The current published B10 inventory is 93 declarations, and the historical I1 joint-import gate remains scoped to its 91 names. This proposal has no compilation result and changes neither count.

## T14 registration

Issue #1 comment `7446739119` registered the single theorem after all three direct workers and the root had reviewed the complete header, ownership and absent source files. The fresh main was `228db5b7bac1a11cc653fa677eb3756f5f41fd6e`, tree `977a6eece0a4f8b96a44c200a8d716a677e74ae5`. The root had read 458 comments through `7446700752`, checked the full 50-file foreign delta from `7feced08`, and synchronized 1886 published external source, documentation and control files by exact Git blob. The registered 9960-byte plan prefix has Git blob `083966bb2fd84bc4591e0c0b60cb0cb9851b6549` and SHA256 `f2f376344a6f04facc39ef0b1507b946558c384708da92a804ec7ec1a778b912`. No compilation had run at registration. [Registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7446739119)
