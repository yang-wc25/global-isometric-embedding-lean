# Independent mathematical audit of B02

The reference is the fixed manuscript at commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, lines 167–174. Those lines cancel the last trivial line of a stabilized real bundle in an *isometric* ambient trivialization. Write the ambient dimension as `r + 1` and the base dimension as `n`. The public claim is Issue 1, comment 7440967770.

## Publication review for Reference L29

**Proved implication.** For each compact smooth base of dimension `n`, every smooth unit column in a fixed Euclidean ambient space of dimension `r+1`, with `n<r`, has a smoothly trivial orthogonal complement. In the manuscript apply this at `r=2n` and then `r=2n−1`. Two given smooth orthonormal columns in `ℝ^(2n+1)` then give smooth coordinates on their common complement. When they are normal columns of the given immersion `b`, applying these coordinates to the actual `db` produces the formal tangent monomorphism of lines 167–174. Its recovered derivative and its Gram pairing refer to that same `b`. The argument applies componentwise and jointly, including the empty base.

**First missing upstream input.** Fix `n≥3`, a closed smooth `M`, and the smooth self-transverse immersion `i : M → ℝ^(2n)` selected in original Reference R02.a. Put `b(x)=(i(x),0)` in `ℝ^(2n+1)`. Produce two smooth maps `k₁,k₂ : M → ℝ^(2n+1)` such that for every `x` both belong to `normalSpace b x`, both have norm one and their inner product is zero. Here the fields are existential outputs. Original Reference R02.b–d, especially L25–L28, supplies their intended construction from the signed-index and cancellation argument. The independent height embedding used later is a separate map.

**Downstream dependency.** Original Reference L30–L35 constructs an actual smooth immersion `u : M → ℝ^(2n−1)` by corrugation of the formal data. It changes the formal monomorphism at intermediate steps; the endpoint asks for injectivity of `du` and does not prescribe `du=G` for the initial formal field. `horizontalStart` and the prescribed-metric endpoint need further construction. The bridge for a supplied nonisometric trivialization and its smooth Gram–Schmidt conversion belongs to new batch B10. B02 uses the manuscript’s isometric trivialization or its two actual orthonormal columns.

## Quantifiers and boundary cases

| Case | Verification |
| --- | --- |
| Omitting a point and its antipode | Apply linear parameter avoidance to the entire smooth family of nonzero vectors `k(x)` and a linear map `T : ℝ^(r+1) → ℝ^r`. Rank-nullity supplies a nonzero `u ∈ ker T`. Both `p = u / ‖u‖` and its negative lie in the same kernel. Since every `T(k(x))` is nonzero, one pair of directions works simultaneously on the entire base. |
| Compactness | On a nonempty compact base, the continuous function `x ↦ 1 + ⟪p, k(x)⟫` attains its minimum. The unit-vector identity `‖p+k(x)‖² = 2(1+⟪p,k(x)⟫)` makes that minimum strictly positive. The empty base admits any positive constant, for example 1. |
| Dimension zero | The construction permits `n=0` and every `r>0`, including `r=1`. It uses no paths between base points. Compact, disconnected zero-dimensional manifolds present the same finite-family avoidance problem. |
| Strict dimension bound | For `n=r`, the identity unit field `x ↦ x` on the whole sphere `S^r` meets every point. Already on a one-point zero-dimensional manifold, the constant real unit `1` meets one member of every pair of unit real numbers. The strict bound is necessary in the general claim which asks for both signs. |
| Order of the numerical bound | The positive lower bound is chosen for the attained field. For `n=0, r=1`, let the finite zero-dimensional base map onto a `δ`-net in the unit circle. For any unit `p`, a field value within `δ` of `−p` has denominator at most `δ²/2`. Allowing finer nets rules out any positive bound uniform over all such fields and bases. |
| Orientation and connectedness | All signs, rotations and orthogonality are defined in the fixed Euclidean target. The argument makes no choice of a base orientation or of one point in each component. |

## Fiber identification

At each base point let `Q` be the original two-reflection rotation from `p` to `k(x)`. Pairing with the unit columns gives `⟪Qv,k(x)⟫ = ⟪v,p⟫`. Restricting this very same isometry gives a surjective equivalence of the two actual orthogonal submodules. Its ambient inverse is the rotation with swapped arguments. Indeed `D = k pᵀ − p kᵀ` is skew-adjoint and the real denominator is symmetric, so swapping the arguments transposes `I + D + D²/(1+⟪p,k⟫)`. Orthogonality identifies this transpose with the inverse. The Lean statement identifies the inverse with this original operator’s adjoint. The swapped-argument formula is an independent algebraic check on its direction. Their manifold smoothness must concern these same operators, so applying either to a fixed vector gives a smooth section in the ambient trivialization.

In an isometric trivialization of `H ⊕ ℝ`, the image of `H ⊕ {0}` is exactly the orthogonal complement of the last unit column. Surjectivity of the trivialization proves equality in both directions. Pulling the fixed orthonormal basis forward to the moving hyperplane and then back to the original fiber supplies the frame. An arbitrary linear trivialization requires a metric adjustment or a separate projection argument. For the shear `T(a,b) = (a+b,b)` of the Euclidean plane the images of the two summands have inner product 1. The manuscript explicitly chooses an isometric trivialization.

The result is local to the cancellation in this proof. It presupposes the already stabilized isometric trivialization and the smooth unit column it provides. Earlier normal-bundle and immersion constructions are separate dependencies.

## Two columns and the tangent map

The first synthesis `A(x)` maps onto the complement of the first unit column. The second column has coordinates `w(x) = A(x)† k₂(x)`. Its membership in that first complement gives `A(x)w(x) = k₂(x)`, hence `‖w(x)‖=1`. The second synthesis lands in `w(x)⊥`. Adjointness proves that the range of the composite is the intersection of the two original complements, in the original ambient target. The two rotations may use different poles because the second transport takes place in a different Euclidean space. For the manuscript's dimensions, `2 ≤ n` gives `n < 2n−1` at the second cancellation; the original geometric construction uses `n ≥ 3`.

The tangent consumer chooses these coordinates before quantifying over smooth tangent monomorphisms whose images are perpendicular to both named columns. For any such `F` the analyzed fiber map is literally `C(x)† F(x)`. The projection identity reconstructs `F(x)` exactly, and this preserves injectivity and every Gram pairing. Smoothness concerns the actual evaluation on the tangent-bundle total space. Thus one choice handles all eligible input maps. Existence of the higher-dimensional monomorphism and of its orthonormal normal columns belongs to the preceding reference construction.

## Lean verification

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled all six producer modules and both independent check modules using their full declared imports. The build used `-j1 -DwarningAsError=true` for every B02 source. Each current source’s SHA-256 matches its successful receipt. The earlier attempted build of `HyperplaneFrame` failed to rewrite a coerced linear-map application; its two corrected range proofs and all downstream sources passed on the next run.

| Independent check on the final sources | Result |
| --- | --- |
| `Checks/Boundary.lean` | Exit 0. Actual empty manifold, smallest admissible dimension pair, excluded dimension pair, forward/inverse identity, and reconstruction of an arbitrary smooth section of the moving hyperplanes. |
| `Checks/Axioms.lean` | Exit 0. The 35 queried declarations include both critical-dimension tangent consumers, the normal-immersion consumer with its actual `mfderiv`, and the five boundary and section checks. The union of transitive axioms is exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Independently parsed compiler receipts | The current eight source hashes match successful entries in `Logs/1796487390027732918-manifest.json` and `Logs/1796487573614745515-manifest.json`. The complete per-declaration output is in `Logs/1796487573614745515-CriticalEmbedding_NewBatch02_Checks_Axioms.log`. |

These checks end at the constructed lower-dimensional formal monomorphism of the specified higher-dimensional immersion with two supplied normal fields. The original construction must still supply the normal fields and the subsequent deformation to a holonomic differential.

## First publication and verification after readback

At commit `39fa74c5c73065ee001b42b4e853d0925110895f`, the readback supplied the complete bytes of all 64 text files and the compressed log. Independent comparison matched each of the 65 Git blobs and the local bytes, including the decoded binary archive. The original `validation.json` records the checks performed before publication.

The separate manifest in `Logs/post-publication-39fa74c5/manifest.json` records two Lake builds and strict direct compilation of the eight published Lean files. All ten raw logs end in exit zero and all ten recomputed SHA-256 values match the manifest. Each of the eight checked sources matches its published Git blob, exact bytes and recorded SHA-256. Parsing `09.log` reproduced all 35 declaration names in their specified order and the corresponding per-declaration axiom lists. Their union remains `propext`, `Classical.choice`, and `Quot.sound`. These receipts cover the first publication only.
