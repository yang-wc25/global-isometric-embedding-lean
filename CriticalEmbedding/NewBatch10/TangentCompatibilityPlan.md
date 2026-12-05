# Restricting the cancelled bundle trivialization to its tangent summand

T7g connects the full trivialization from manuscript line 173 to the tangent injection in line 174. It identifies the restriction as the existing B02 `TwoColumnCoordinates.tangentAnalysis` in the chosen coordinates. It also characterizes which target vectors belong to that restriction's image. This document fixes the interfaces before implementation in `NewBatch10/TangentStableCompatibility.lean`.

## Shared data

Write `I = 𝓘(ℝ, E n)`, `T x = TangentSpace I x` and `P = ℝ × ℝ`. Fix the following data once.

- A family of real modules `U x`, the original maps `e x : ((T x × U x) × P) ≃ₗ[ℝ] E N`, and two fields `a b : M → E N`.
- One `c : NewBatch02.TwoColumnCoordinates (n := n) r a b`. At each point, both columns have norm one, their inner product is zero, and their span equals the span of `e x (0,(1,0))` and `e x (0,(0,1))`. Orient the span equality from the original columns to `a x, b x`, as in `cancelledStableLinearEquiv`.

The following names abbreviate existing expressions in the signatures. They do not introduce new choices or require new public definitions.

| Symbol | Existing expression |
| --- | --- |
| `H x` | `cancelledStableLinearEquiv (e x) c x ha hb hab hspan : (T x × U x) ≃ₗ[ℝ] E r`, with the pointwise witnesses at `x`. |
| `Q x` | `twoNormalProjection (a x) (b x)`. |
| `A' x` | `(Q x).comp (stableTangentPart (e x)).toContinuousLinearMap`. Its value at `v` is `Q x (e x ((v,0),0))`. Finite dimensionality of the tangent model supplies continuous linearity. |
| `G x` | `c.tangentAnalysis A' x : T x →L[ℝ] E r`. This is B02's actual analyzed tangent family. |
| `i x` | `LinearMap.inl ℝ (T x) (U x)`, the tangent inclusion into the original left summand. |

For these fiber identities, `n,N,r` can be arbitrary indices of the supplied data. The existence theorem chooses `N = 2*n+1` and `r = 2*n-1` under `2 ≤ n` and compactness. Those assumptions are needed to produce coordinates on every manifold. The identities below use coordinates that are already given. They require no nonemptiness, connectedness, orientation, or inequality on the indices.

## Proof dependencies and outputs

| Leaf | Inputs and direct dependencies | Exact output |
| --- | --- | --- |
| T7g1, restriction of the fiber map | Fixed `e,a,b,c` and their fiber hypotheses. Use `cancelledStableLinearEquiv_apply`, `stableTangentPart` and `TwoColumnCoordinates.tangentAnalysis`. | For every `x`, `(G x).toLinearMap = (H x).toLinearMap.comp (i x)`. Evaluation at `v` gives the common value `(c.synthesis x).adjoint (Q x (e x ((v,0),0)))`. |
| T7g2, inverse and tangent image | T7g1, the inverse laws of the same `H x`, and `cancelledStableLinearEquiv_symm_apply`. | For every `x,v`, `(H x).symm (G x v) = (v,0)`. For every `x,y`, `y ∈ (G x).range ↔ ((e x).symm (c.synthesis x y)).1.2 = 0`. |
| T7g3, restriction of the total-space diffeomorphism | T7g1 and the forward formula for a supplied `d` in the same `e,a,b,c`. In the critical dimensions, `exists_critical_stable_bundle_trivialization` returns precisely such a witness and formula. | For every `x,v`, `d (TotalSpace.mk' (E n × F) x (v,0)) = (x,G x v)`. Both coordinates are part of the equality. |

For T7g1, extensionality on `v` reduces both sides to the displayed common value. For T7g2, the forward direction evaluates `(H x).symm` on a tangent image. Conversely, write `(H x).symm y = (v,u)`. The explicit inverse formula identifies `u` with the tested auxiliary component. If it vanishes, `(H x) (v,0) = y` by the right inverse law, so `v` is a preimage under the original `G x`. These inverse and range arguments work for any product of real modules. Their application here identifies the concrete tangent image through T7g1. No topology or norm on the individual `U x` is needed for T7g1 or T7g2.

For T7g3, equip `U` with its actual vector-bundle structure and model `F`. The source of `d` is `TotalSpace (E n × F) ((TangentSpace I : M → Type _) ×ᵇ U)` and its target is `M × E r`. Its forward formula sends `z` to `(z.proj, (c.synthesis z.proj).adjoint (Q z.proj (e z.proj (z.2,0))))`. Evaluate that formula at `(x,(v,0))`. The full smoothness witness `he`, compactness, the rank bound, and finite dimensionality of `F` are inherited when obtaining `d` from T7f. The restriction lemma with a given `d` uses its forward formula. To expose an existential critical-dimension corollary, unpack the T7f witnesses once and use its own `c,d` throughout.

## Coordination

The B02 HB7 consumer takes a stable input to an immersion or strict seed. B05 UT7 supplies a single-line cancellation from selected bundle data. T7g proves a restriction identity for the two-column trivialization and detects its tangent image by an explicit original auxiliary coordinate. Separate applications of existence theorems may choose different orthonormal columns or coordinates. An independently supplied tangent witness can enter these statements only with an equality to the displayed `c.tangentAnalysis A'`. [B02 HB7](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442018865) · [B05 UT7](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442090430)

## Actual verification

The third serial round on 2026-12-05 checked source Git blob
`bc88967bd870a6dae05c57a54e0a2eaf85d99c9f`. Strict source elaboration and
`lake build CriticalEmbedding.NewBatch10.TangentStableCompatibility CriticalEmbedding`
both exited zero; Lake reported 3218 jobs. All five public declarations were
queried and have exactly `propext`, `Classical.choice`, and `Quot.sound` as axioms.
The 29 project sources and three configuration inputs remained byte-identical.
Full commands, raw output and hashes are in
`verification/restriction-2026-12-05/round-3`.

The first two rounds failed during elaboration and remain in their own log
directories. The fixes removed captured local notation, made dimension/model
parameters explicit, used the already proved forward/inverse formulas, and
supplied the order-one manifold instance only where the actual tangent total
space is constructed. The final existence theorem already assumes smoothness.
There was no heartbeat increase, disabled linter, new mathematical premise,
custom axiom, admission, or successful result inferred from error recovery.
