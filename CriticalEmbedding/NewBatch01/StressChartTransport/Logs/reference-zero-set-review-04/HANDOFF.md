# Actual normal jets, compact zero curves, and the Reference index/parity bridge

**Mathematical and fixed-source handoff only. No new Lean theorem, candidate, claim, axiom query, or successful build is asserted.** The original Reference owner, Issue 7415607827, retains L14–L21 and the actual geometric assemblers. This document refines those existing obligations; its internal step labels are explanatory subgoals, not newly reserved nodes. B01 AH39's four candidates stay frozen and uncompiled. Theorem 1 remains OPEN.

Source checkpoints: manuscript 60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab; globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; project b02fa7c2046136c67374f41b11af461aefca437b. Full selected source identities are recorded separately. This is not a transitive import inventory.

## 1. Existing contracts and the precise remaining chain

The target uses the full Euclidean source model, arbitrary compact Hausdorff smooth M, and the independently prescribed metric. It assumes neither connectedness nor orientability. This handoff works in the paper's horizontal-start range n≥3, in particular n>0; that range is already available in its eventual-dimension argument. In this part of the paper, i:M→A=R^(2n) is the already chosen smooth immersion with transverse off-diagonal ordered double points; its existence and finite-double-point result remain L12–L13 inputs. Write ν_x=(Di_x T_xM)^⊥, and P_x:A→A for its actual orthogonal projection. Neither a new subbundle nor an independently selected projector is substituted for these objects. [Exact target][target] · [L14–L21][leaves] · [Paper 95–125][paper-index]

The existing B10 FirstJetGeometryHandoff already explains supported sections, finite scalar jets, shared coefficients, relative collars, and why a perturbation of only the second sheet requires an additional quotient-rank argument. Its uncompiled T19–T24 model candidates are not needed for the direct scalar-atlas specialization below. The existing LocalNormalChordReuse and NormalZeroInverseReuse already contain the local push-off route; they are reused in Section 8 rather than re-created as generic producers. [First-jet handoff][b10-jets] · [Normal-chord handoff][b10-chord] · [Diagonal inverse handoff][b10-inverse]

The refined chain is:

| Existing obligation | Concrete inputs | Remaining actual assembly |
|---|---|---|
| L15 | Published scalar finite atlas; same smooth P and ν | Project one fixed ambient family, compute its full normal first jet, exclude zero-plus-singular-rank strata, prove finite zeros |
| L16, section homotopy | Same atlas with two independent ambient slots; stationary endpoints | One relative family spanning time, value and spatial jets; choose one parameter avoiding all bad strata |
| L16, intersection homotopy | Fixed immersive first sheet i; same two-slot family on second sheet | Quotient by Di_xT_xM, retain all 2n value equations, exclude rectangular rank defects |
| L17 | Same selected normal homotopy; actual zero charts | Define relative zero signs and a compatible orientation of the actual zero curve; identify its two end signs |
| L19–L20 | Existing normal-chord estimate and normal-range identity; actual endpoint zero derivative; finite original double pairs | Continue every off-diagonal root in fixed windows, exclude the compact remainder with one ε threshold |
| L21 | Same compact zero set and actual time-end subset | Finite closed coordinate arcs, half-edge counting, and transfer of the original pair involution |

The following arguments verify these implications mathematically and identify exact existing interfaces. They do not report that the original owner has implemented or compiled the assemblies.

## 2. L15: project the existing ambient scalar atlas, retaining the derivative of P

FiniteJetAtlas supplies one finite parameter array. Take its name index to be Fin(2n), turn the scalar outputs into an A-valued ambient field U_p, and use the fixed finite-dimensional continuous linear identification between the scalar-coordinate product and Euclidean A. These normed types need not be definitionally equal. GlobalJetAtlasParameter and AffineGlobalJetFamily already identify the actual value and material derivative and prove parameter-derivative surjectivity at every marked point and parameter. All components are independently named entries of the same array. There is no pointwise choice of new global generators. [Finite atlas][atlas] · [Global parameter derivative][global-jets] · [Actual affine chart jets][affine-jets]

Use the actual section
\[
s_p(y)=P_yU_p(y)\in\nu_y.
\]
A fixed background normal section may be added without changing parameter surjectivity. In a fixed normal trivialization e_y:ν_y≃K over a source chart, set A(y)=e_yP_y. Its actual local first jet is
\[
(u,L)\longmapsto\bigl(A(y)u,\ h\mapsto DA(y)[h]u+A(y)Lh\bigr).                 \tag{2.1}
\]
In particular DA includes both the moving normal projection and the moving fiber coordinates. Dropping this term would describe another jet.

At the marked y let R_y:K→A be the inclusion of ν_y composed with e_y^{-1}; then A(y)R_y=id. For a prescribed normal value v and derivative B, choose
\[
u=R_yv,\qquad Lh=R_y\bigl(Bh-DA(y)[h]u\bigr).                              \tag{2.2}
\]
Equation (2.1) is therefore onto. Only a pointwise right inverse is used to certify parameter surjectivity; a globally smooth normal frame or a uniform bound for R_y is unnecessary.

Joint smoothness is a separate, actual input. The upstream smooth_immersion_normal_projection proves smoothness of this starProjection field. Phase1.immersionNormalPrebundle is the same normal bundle, and bundleKernelCodRestrict_contMDiff plus immersionNormalPrebundle_induction can lift the ambient projected field into that actual bundle. NormalGeometry contains an existing use of this kernel-lift transport. Merely installing a bundle structure does not itself prove the literal P-field smooth. [Smooth projection][smooth-P] · [Same normal bundle][normal-bundle] · [Kernel lift][kernel-lift] · [Existing transport use][normal-geometry]

In normal source coordinates the bad condition is value zero and an n×n derivative of rank k<n. On an invertible k×k pivot chart, the normal equations consist of the n value entries and the (n−k)×(n−k) Schur complement. Their independent codimension is
\[
n+(n-k)^2\ge n+1>n.
\]
At k=0 the pivot is empty and the entire derivative matrix is the Schur block. Independent variations of the value and the free lower-right block prove the vertical rank. The actual NormalJetChart data still must include the open host/window, joint smoothness, incidence relevance, the derivative-kernel identification, vertical codimension, and host dimension. RectangularSchurNormal supplies the matrix equation and its free-block differential; fixedMarkJetIncidenceProjectionNull or affineAtlasIncidenceProjectionNull then applies after those actual inputs are supplied. A rank-only bad-projection result would omit the value equations and is not this argument. [Schur normal equation][schur] · [Actual incidence contract][actual-incidence]

Take the finite or countable union of these bad projections, and select one parameter in the same positive-volume parameter ball by existsAvoidingCountableNull. This is one shared parameter for all points, chart overlaps and rank strata. [Common election][election]

### Finite zeros uses two different representations for two different purposes

For closedness, the ambient representative y↦(s_p(y):A) is continuous, and equals zero exactly when the section does. Thus its zero set is closed and compact. For isolation, use the normal fiber-coordinate function R^n→R^n, whose derivative is onto at a zero. Applying regular_level_local_graph_euclidean with m=k=n leaves a parameter space Fin(0)→R; it is a singleton, and its open W containing zero has singleton image. The actual zero is in that image, so this proves local isolation without assuming an extra injectivity or g(0)=x premise.

Pull the open neighborhood back to M. The resulting relative discreteness and compactness give finiteness through isDiscrete_iff_forall_mem_exists_isOpen and IsCompact.finite. The ambient-M finite_of_discrete theorem would require M itself discrete and is not applicable. Empty zero sets cause no difficulty. [Regular zero graph][regular-graph] · [Discrete-subset criterion][discrete] · [Compact discrete subset][compact-finite]

## 3. One relative family spans actual space-time jets

Let 0<a<b<1, let the starting homotopy be stationary on T=[0,a]∪[b,1], and choose smooth η which is zero on T and positive on (a,b). Smoothness and genuine plateaus, rather than endpoint equalities alone, are required. One can first smoothly reparametrize an ordinary homotopy to make these plateaus, then keep the perturbation identically zero on T, including its interfaces a,b. Its closed support is contained in [a,b], away from the actual time endpoints 0,1; it may meet T at a,b.

Apply the same scalar atlas on M with name index Fin(2)×Fin(2n), producing independent ambient U_p,V_p from a single product parameter. Never identify their coefficients. Put
\[
W_p(t,y)=\eta(t)\bigl(U_p(y)+tV_p(y)\bigr).                                 \tag{3.1}
\]
At a fixed free point (t,y), prescribe an ambient value u, time derivative v, and spatial derivative B. The required jets of U,V can be chosen as
\[
V(y)=v/\eta-\eta' u/\eta^2,\quad U(y)=u/\eta-tV(y),\qquad
D_yV=0,\quad D_yU=B/\eta.                                                   \tag{3.2}
\]
These give W=u, ∂_tW=v and D_yW=B simultaneously. This uses the already published atlas only on the boundaryless manifold M; it does not pretend that [0,1]×M is a boundaryless source for that theorem. The displayed inverses are evaluated at a fixed free point. No lower bound for η over the entire free interval is needed.

For a normal-section homotopy set
\[
S_p(t,y)=S_0(t,y)+P_yW_p(t,y).
\]
After the actual normal trivialization A(y), a prescribed normal space-time jet (v,v_t,B) first lifts to ambient data
\[
u=R_yv,\quad u_t=R_yv_t,\quad Lh=R_y(Bh-DA(y)[h]u);
\]
then (3.2) realizes those data. The bad zero-plus-rank-k strata now have codimension
\[
n+(n-k)(n+1-k)\ge n+2>n+1.
\]
The same incidence/election mechanism produces an actual transverse homotopy on the free interval, while its endpoint collars are unchanged. Affine translation by S_0 does not affect the parameter derivative.

If a uniform neighborhood of the stationary collars is desired, one can choose that neighborhood and a small coefficient ball together. The open good-jet set consists of points where the section is nonzero or its spatial derivative is onto. It contains {0}×T×M for transverse stationary endpoints. Generalized tube lemmas give an open parameter neighborhood U and a time neighborhood V of T with U×V×M good; choose any additional collar buffer inside this V and select the common parameter from a ball contained in U. For a prescribed larger compact time buffer B, the same argument applies only after proving {0}×B×M is good. This optional buffer argument does not create a uniform η^{-1} hypothesis. Exact unchanged collars themselves need no such bound. [Tube lemma][tube]

## 4. Perturbing only the second sheet: the additional quotient calculation

For intersection parity retain the first immersion i and take
\[
F_p(t,y)=F_0(t,y)+W_p(t,y),\qquad
\Delta_p(t,x,y)=i(x)-F_p(t,y).
\]
The intermediate second maps need not be immersions. With q=(t,y), the full material derivative of Δ is onto A exactly when
\[
P_xD_qF_p:\mathbb R\oplus T_yM\longrightarrow\nu_x
\]
is onto. Indeed Di_xT_xM already supplies the complementary tangent summand. The sign on the second summand of DΔ does not affect surjectivity.

Fix a normal coordinate e_x at the first point and read the actual marked jet
\[
J_p(t,x,y)=\bigl(\Delta_p(t,x,y),\, e_xP_xD_qF_p(t,y)\bigr).                 \tag{4.1}
\]
At fixed (t,x,y), the maps P_x,e_x are fixed with respect to the parameter. To prescribe a variation (v,C) of (4.1), ask for
\[
\delta F=-v,\qquad \delta D_qF=\operatorname{incl}_{\nu_x}\,e_x^{-1}C.
\]
Section 3 gives these independent ambient jets from the same finite global family. This remains valid at x=y. In the joint material smoothness proof, however, P_x, e_x and the actual i all continue to vary with x; they cannot be frozen there.

For rank k<n the bad incidence retains all 2n equations Δ=0, together with the rectangular Schur equations of an n×(n+1) matrix:
\[
\operatorname{codim}=2n+(n-k)(n+1-k)\ge2n+2>2n+1.                          \tag{4.2}
\]
The vertical derivative is independently onto the value and free Schur block. Thus the actual contracts cited in Section 2 apply. Applying a rank-defect estimate alone would leave minimum codimension 2 and would not suffice. This quotient-rank calculation supplies the extra argument explicitly identified as missing from the second-sheet-only option of the existing L16 handoff.

The endpoints require transverse spatial intersections in M×M, or no intersections. Full space-time transversality alone is insufficient: i(x)=(x,0), F(t,y)=(y,t) gives Δ=(x−y,−t) with full rank two, but the t=0 spatial slice has rank one. L19–L20 provide the pushed endpoint's true spatial condition; a sufficiently far translate has no zeros. The chosen F_0 is stationary on both end collars, and η vanishes there. One common chosen parameter therefore preserves the required endpoint data.

## 5. Build charts of the actual zero set, retaining a continuous inverse

For either homotopy let Z be its actual zero set inside the compact time cylinder. For normal sections use the continuous ambient representative only to prove that Z is closed; use the rank-n fiber coordinate equation for its interior regular-level analysis. For intersections use Δ itself, of rank 2n. In both cases the material dimension is target rank plus one.

The existing regular_level_local_graph exports only a smooth parametrization and an image equality. In positive dimension those outputs alone do not justify an inverse, a manifold chart, or an embedded closed arc. Its proof does construct the needed open partial homeomorphism. Alternatively instantiate Mathlib's already exported HasStrictFDerivAt.implicitToOpenPartialHomeomorph directly. [Public graph and its actual proof][regular-graph] · [Implicit partial homeomorphism][implicit]

Concretely, in an interior material chart write f(z)=0 and d=Df(z) onto. The actual partial homeomorphism e has first coordinate f and sends z to (0,0). Restrict e to the original open host and to 0<t<1, obtaining er. For K=ker d define
\[
W=\{k:(0,k)\in er.\mathrm{target}\},\qquad
V_Z=\{w\in er.\mathrm{source}:f(w)=0\}.
\]
The maps
\[
V_Z\longrightarrow W,\quad w\mapsto(er(w))_2,\qquad
W\longrightarrow V_Z,\quad k\mapsto er^{-1}(0,k)                           \tag{5.1}
\]
are continuous inverse maps on the stated subtypes. At a zero, (0,(er(w))_2)=er(w), so er.left_inv and er.right_inv give both identities. W is open and contains zero. Rank-nullity gives dim K=1; a continuous linear identification with R and a smaller interval give a genuine interval chart of Z.

For parity, topological inverse continuity suffices. For the oriented argument in Section 7, also retain smoothness and a nonzero chart derivative: the upstream proof shrinks to where the derivative of its product map is invertible and applies er.contDiffAt_symm. Do not infer this whole-domain smooth inverse merely from ContDiffAt at the central point.

At an endpoint the spatial zero is isolated and the homotopy is genuinely stationary on a time collar. In a small spatial U around an endpoint zero z this gives an actual equality
\[
Z\cap([0,\delta)\times U)=[0,\delta)\times\{z\};
\]
at the other end use 1−t. Time projection and its inverse are the required half-interval homeomorphism. The specified endpoint subset
\[
B=Z\cap\{t=0\text{ or }t=1\}
\]
corresponds exactly to coordinate zero in these half charts, and to the empty set in the interior charts.

Consequently L21 can use these actual charts of the pair (Z,B) without first installing a general ChartedSpace/Manifold instance or proving a separate abstract boundary-invariance theorem. It still needs actual homeomorphisms of this same Z, not image-only parametrizations. Artificial pivot-window, atlas, or diagonal boundaries do not enter B. Empty and disconnected Z are allowed.

## 6. Finite closed arcs prove evenness of the actual endpoint set

This argument applies to the compact Hausdorff pair (Z,B) with the interval and half-interval charts just constructed.

1. For each point of Z choose a chart and a nondegenerate closed coordinate arc with that point in its **interior in Z**: use a compact interval inside an interior chart, or [0,r] inside a half-interval chart at an endpoint. These interiors cover Z by this pointwise choice. In particular zero belongs to the Z-interior of a half-chart [0,r]; using only the image of (0,r) would miss it. Select a finite subcover by compactness. Let E be the finite set of all selected arc endpoints. Since the chosen charts meet B exactly as specified in Section 5, every point of B is an endpoint in any selected arc that covers it; hence B⊆E.
2. Pull E back along each embedded closed arc and cut at consecutive elements. The endpoints of the original arc belong to this finite ordered set. Each resulting open segment C is nonempty and connected, is open in Z, and has closure equal to its actual closed subarc. This follows from closure_Ioo and image_closure_of_isCompact, which only needs continuity on that compact closed interval. No global continuity of an arbitrary chart-inverse extension is assumed.
3. The two closure endpoints are distinct and in E. Therefore C is closed as well as open in Z\E. Two such connected clopen segments that intersect are equal. Deduplicate by their **open subsets**, obtaining a finite edge set ℰ covering Z\E. Deduplicating by unordered endpoint pair would wrongly merge, for example, the two semicircles of a circle.
4. For v∈E choose one covering closed arc K_i with v∈Int_Z K_i. In that one arc's cut list there is one adjacent segment if v∈B and two if v∉B. Take a connected coordinate small interval or half-interval N around v, within Int_Z K_i and before the next cut points. Then N\E lies in precisely these adjacent segments. Any global edge with v in its closure meets N, so intersects and equals one of those segments. Conversely each adjacent segment has endpoint v. The two interior segments are nonempty and disjoint, hence distinct after deduplication. Merely choosing an arbitrary open N with N∩E={v} would not rule out extra far-away components; the connected coordinate choice does.
5. Choose a representative parametrization for each edge and label its two ends by H=ℰ×Fin(2). Its endpoints are distinct, so this construction has no loop edge; different edges may have the same endpoint pair. Count H first by edges, then by endpoint fibers:
\[
2|\mathcal E|=2|E\setminus B|+|B|.                                        \tag{6.1}
\]
Thus |B| is even, including the empty case.

The exact finite and topological interfaces are already available:

| Task | Fixed Mathlib declaration |
|---|---|
| Finite cover | IsCompact.elim_finite_subcover |
| Cut points and neighboring cuts | Finset.preimage; Finset.exists_next_left/right; optionally Finset.orderIsoOfFin/orderEmbOfFin |
| Closure and connectedness | closure_Ioo; image_closure_of_isCompact; isConnected_Ioo |
| Intersecting pieces coincide | IsPreconnected.subset_isClopen, applied in both directions |
| Optional component indexing | ConnectedComponents.equivOfIsClopenOfIsConnected |
| Preserve both ends and parallel edges | Fintype.card_prod; Finset.card_eq_sum_card_fiberwise |

No classification of one-manifolds, orientation assumption, or simple-graph abstraction is required. The geometric local-side-to-endpoint identification is Step 4; a finite counting lemma alone does not prove it. [Compact cover][compact-cover] · [Finite preimage][fin-preimage] · [Adjacent cuts][fin-cuts] · [Interval closure][interval-closure] · [Connected intervals][interval-connected] · [Clopen comparison][clopen] · [Compact image closure][image-closure] · [Fiber counting][fiber-count]

## 7. L17–L18: actual relative signs without orienting M

At a simple zero x of a section s, let d^v s_x:T_xM→ν_x be the genuine vertical derivative. B10 sectionVerticalDerivativeAtZero_eq proves independence from the normal trivialization, and mvfderiv_bundleMap_apply_at_section_zero identifies the ambient derivative with the inclusion of d^v s_x. The latter's smooth-evaluation premise is supplied by the existing normal total inclusion; it cannot be omitted. [Zero derivative independence][zero-derivative] · [Ambient naturality][zero-naturality] · [Normal total inclusion][normal-inclusion]

Fix the standard orientation of A and any ordered basis b of T_xM. Form the actual 2n-column matrix
\[
Q_x=\bigl[Di_xb_1,\ldots,Di_xb_n,\ 
          \operatorname{incl}(d^vs_xb_1),\ldots,
          \operatorname{incl}(d^vs_xb_n)\bigr].
\]
It is invertible by the tangent-normal direct sum and the simple-zero condition. Define ε_x(s)=sgn(det Q_x), as an integer ±1. The ordering is tangent block first, normal-derivative block second; a fixed sum-index/Fin(2n) identification preserves that convention.

Changing b to bC multiplies Q_x on the right by diag(C,C), so its determinant changes by (det C)^2>0. The sign is therefore independent of b, even on a nonorientable M. If a normal basis f is oriented so that (Di_xb,f) is ambient-positive, this same sign is exactly sgn(det_{b,f} d^vs_x), the paper's relative index. LinearMap.det accepts an endomorphism; an expression det(d^vs_x:T_xM→ν_x) without chosen identifications would not be that API. Existing basis/product and block determinant lemmas supply the pointwise algebra. [Orientation and basis signs][orientation] · [Product basis][basis-prod] · [Product determinant][det-prod] · [Block determinant][det-block]

### A concrete orientation of the actual homotopy zero curve

Let S be the same transverse normal homotopy selected above, and let S̃(t,x) be its ambient representation. At z=(t,x)∈Z,
\[
DS̃_z(\tau,v)=P_xDS̃_z(\tau,v),
\]
since differentiating S̃=P S̃ gives an extra DP_x[v]S̃(z), which is zero here. Equivalently the zero-derivative naturality formula gives DS̃_z=j_xDa_z in an actual normal chart. Therefore im DS̃_z=ν_x and T_zZ=ker DS̃_z. The regular-level theorem is applied to the rank-n normal-coordinate equation, not to a falsely surjective map to A of dimension 2n.

Consider the actual auxiliary map
\[
L_z:\mathbb R\oplus T_xM\oplus T_xM\to A,\qquad
L_z(\tau,u,v)=Di_xu+DS̃_z(\tau,v).                                         \tag{7.1}
\]
It is onto, and
\[
\ker L_z=\{(\tau,0,v):(\tau,v)\in T_zZ\}.
\]
Both tangent copies use the same point x and the same local basis b. The source order is (∂_t,b,b); its change of basis has determinant (det C)^2>0. Thus that source has a canonical continuous orientation, with no orientation of M chosen. Orient its kernel by the convention “kernel vector first, then lifts of a fixed positive ambient basis.”

This orientation is locally continuous with explicit pivot data. Choose 2n source columns H on which L is invertible and use their inverse as a continuous right inverse R into H. For the remaining source basis vector w, k=w−RLw is a nonzero continuous kernel vector. The determinant of (k,Ra_1,…,Ra_(2n)) is continuous and nonzero; its sign selects the positive kernel ray. Replacing the right inverse changes each lift by a multiple of k, so it does not change this orientation. Overlap changes of the local tangent basis have positive squared determinant, so the orientations agree. Only on the actual zero set is ker L identified with the tangent of Z.

On a stationary endpoint collar, the spatial columns of L in their fixed order are precisely Q_x. Hence the positive tangent of the zero curve is ε_x(s_i)∂_t. With outward-first boundary convention, the left endpoint contributes −ε_x(s_0) and the right endpoint +ε_x(s_1); no extra (−1)^n appears.

Use the smooth version of the arcs in Section 6 and orient each edge by this continuous kernel orientation. Its initial end contributes −1, its final end +1. At an interior vertex the two sides have opposite incoming/outgoing signs in the same oriented chart, so they cancel. Summing the two ends of each finite edge gives zero, and therefore
\[
\sum_{s_1(x)=0}\epsilon_x(s_1)=\sum_{s_0(x)=0}\epsilon_x(s_0).               \tag{7.2}
\]
Continuous.matrix_det and IsPreconnected.mapsTo_Ioi_or_Iio provide the existing continuity/constant-sign ingredients. Finset.sum_fiberwise_of_maps_to performs the finite rearrangement over integers. These tools still need the actual smooth arc derivatives and kernel orientation just described; unsigned parity alone does not prove (7.2). [Determinant continuity][det-cont] · [Sign on a connected segment][constant-sign] · [Fiberwise sum][fiber-sum]

Negating s negates exactly the n columns of the second block, so ε_x(−s)=(−1)^n ε_x(s). Homotopy invariance gives e=−e when n is odd, and hence e=0 in Z. All signed counts and subsequent parity arguments must be applied on each connected component; an even total over several components would not imply evenness on each one.

## 8. L19–L20: direct reuse and one common push-off parameter

Let
\[
\Phi(\varepsilon,x,y)=i(x)-i(y)-\varepsilon\widetilde s(y),\qquad
P_0=\{(x,y):x\ne y,\ i(x)=i(y)\}.
\]
Here P_0 is the original finite ordered double-point set from L13.

### Reuse the existing normal-chord result

B10 exists_local_chord_tangent_coercivity gives, for the fixed-coordinate representative f near an immersive center,
\[
c\|u-v\|^2\le\langle f(u)-f(v),Df(v)(u-v)\rangle,\qquad c>0.
\]
Its supplied W is a neighborhood, not necessarily open. Choose an actual open V inside W and the source-chart target. The upstream normalSpace_eq_fixed_chart_range_orthogonal identifies the actual normal space at **every** v of that fixed chart with range(Df(v))^⊥. At a pushed intersection the chord is normal at v, so the right side is zero and u=v. Pull back to an open U_a in M and put D=⋃_a U_a×U_a. For every ε≠0,
\[
\Phi_\varepsilon^{-1}(0)\cap D=\{(x,x):s(x)=0\}.
\]
D depends only on the original i. This diagonal exclusion needs neither a bound on ε nor a new global tubular-neighborhood theorem. [Coercivity producer][coercivity] · [Actual fixed-chart normal range][normal-range] · [Existing manifold handoff][b10-chord]

At such a zero,
\[
D_{x,y}\Phi_\varepsilon(u,v)
 =Di_x(u-v)-\varepsilon\,\operatorname{incl}(d^vs_xv).
\]
This is invertible for ε≠0 because d^vs_x is bijective and the tangent and normal summands are complementary. NormalZeroInverseReuse already gives the explicit composition of existing continuous linear equivalences; retain its negative scalar and the swap order. It is a source-level consumer plan, not a new compiled L19 result. [Existing inverse][b10-inverse]

### Continue each original off-diagonal zero in a fixed spatial window

The diagonal Δ_M is closed in the Hausdorff product. By Set.Finite.t2_separation choose pairwise disjoint open neighborhoods N_q of the finite q∈P_0, inside M²\Δ_M and suitable material charts. In those charts, ContDiffAt.implicitFunction applied with parameter ε and variable (x,y) gives ψ_q(0)=q and the local iff
\[
\Phi(\varepsilon,z)=0\ \Longleftrightarrow\ \psi_q(\varepsilon)=z.
\]
This theorem's eventual statement is on the joint neighborhood of (0,q). First take a product box within that neighborhood; intersect its spatial side with the previously separated N_q, and rename this smaller open intersection N_q here and in the definition of K below. Then shrink the parameter interval again, using ψ_q's continuity and ψ_q(0)=q, so that the branch actually remains in this same fixed N_q. Continuous dependence of the spatial derivative and the openness of continuous-linear invertibility allow the same shrink to retain transverse intersections. Take the finite intersection of these parameter intervals. [Finite separated neighborhoods][finite-separate] · [Parameter implicit function and iff][implicit-param] · [Invertibility open][invertible-open]

There is no need to demand N_q∩D=∅, or N_q disjoint from closure D. A double point can lie at the boundary of the chosen D. The windows N_q are off the closed diagonal; all roots in D are on it, so their **root sets** do not overlap even if the open windows overlap. A stronger closure-separation claim would require a separately buffered D and is not used here.

Let K=M²\(D∪⋃_qN_q). It is compact, and Φ(0,·) has no zero there because its entire zero set is the diagonal together with P_0. The open set {Φ≠0} contains {0}×K, so generalized_tube_lemma yields a common ε-neighborhood excluding all roots on K. If K or P_0 is empty the corresponding condition is vacuous. Combining these finitely many windows gives ε_*>0 such that for every 0<|ε|<ε_*,
\[
\{(x,y):\Phi(\varepsilon,x,y)=0\}\ \simeq\ Z(s)\sqcup P_0,                 \tag{8.1}
\]
with every zero transverse. The zero solutions at ε=0 along the entire diagonal were removed before using compact exclusion; a positive lower bound on all of M² at ε=0 would be false.

The swap (x,y)↦(y,x) is a fixed-point-free involution on the **original** P_0. It gives even cardinality there, for example through Equiv.Perm.two_dvd_card_support and mem_support. The perturbed equation is generally not invariant under swapping, so only the cardinality is transferred through the branch bijection (8.1). [Finite involution count][involution] · [Permutation support][perm-support]

## 9. Complete mathematical parity implication and its component scope

Fix one component C of M. Its compact open-and-closed manifold structure is supplied by the existing component obligation; use i and s restricted to C and count pairs in C×C. Cross-component intersections are irrelevant to this component's index.

Choose one small positive ε from Section 8. Its pushed endpoint has finitely many transverse spatial intersections. Translate the second map far enough so its compact image is disjoint from i(C); connect them by a smooth stationary-end homotopy. Section 4 supplies a finite relative perturbation and one parameter for which the entire difference is transverse. The compact actual zero set has the charts of Section 5. Its terminal boundary is empty, and its initial boundary is exactly the solution set of (8.1). Section 6 makes that cardinality even.

Since |P_0| is even, |Z(s)| is even. Finally, if p and m are the numbers of positive and negative section zeros, e=p−m and |Z(s)|=p+m differ by 2m. Thus e is even. This is the paper's L21 parity conclusion without orientability; it uses the same s, ε, homotopy and zero set throughout. The signed homotopy argument of Section 7 supplies independence of e and the odd-dimensional conclusion separately.

## 10. What this handoff resolves, and what it does not certify

The source and mathematics review supplies a direct actual-family path through the existing APIs: normal projection jets with their derivative term; a time-dependent two-slot family; the second-sheet quotient codimension; actual inverse zero coordinates; finite arcs for unsigned boundary parity; an explicit squared-basis relative index and oriented kernel; existing chord/implicit-function tools for exact push-off counting.

Original Reference still must implement the actual bundles/charts, the specified NormalJetChart instances and common election, the same selected family and end collars, the finite zero-set topology and arc counting, relative signs and their smooth curve compatibility, and the final componentwise assembly. L22–L29's degree modification, cancellation and stable trivialization are not discharged by this review. Neither the input immersion nor the metric embedding endpoint has been proved here.

No extra axiom, global frame, parallelizability, orientation, connectedness, or weakened metric conclusion is proposed. No fatal counterexample to Theorem 1 has been established. All native verification remains pending in the original execution environment; source retrieval, static review, and publication cannot replace lake build or an actual #print axioms run.

[target]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Foundations/Target.lean
[leaves]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md
[paper-index]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L95-L125
[b10-jets]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/NewBatch10/FirstJetGeometryHandoff.md
[b10-chord]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/NewBatch10/LocalNormalChordReuse.md
[b10-inverse]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/NewBatch10/NormalZeroInverseReuse.md
[atlas]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Incidence/FiniteJetFamily.lean
[global-jets]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasParameter.lean
[affine-jets]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Coefficients/Continuation/AffineGlobalJetFamily.lean
[smooth-P]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/SmoothImmersionNormalProjection.lean
[normal-bundle]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Foundations/Phase1/NormalBundle.lean
[kernel-lift]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Foundations/Phase1/KernelLift.lean
[normal-geometry]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Foundations/Phase1/NormalGeometry.lean
[schur]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Coefficients/Continuation/RectangularSchurNormal.lean
[actual-incidence]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Coefficients/Continuation/ActualJetIncidence.lean
[election]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/Coefficients/Continuation/CommonElection.lean
[regular-graph]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/RegularLevelLocalGraph.lean
[discrete]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/DiscreteSubset.lean#L70
[compact-finite]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean#L1054
[tube]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean#L746
[implicit]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/Implicit.lean#L458
[compact-cover]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean#L208
[fin-preimage]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Finset/Preimage.lean#L33
[fin-cuts]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Finset/Max.lean#L275
[interval-closure]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Order/DenselyOrdered.lean#L60
[interval-connected]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Order/IntermediateValue.lean#L523
[clopen]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Connected/Clopen.lean#L39
[image-closure]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Separation/Hausdorff.lean#L639
[fiber-count]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1017
[zero-derivative]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/NewBatch10/SectionZeroDerivative.lean
[zero-naturality]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/NewBatch10/SectionZeroNaturality.lean
[normal-inclusion]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/NewBatch10/StabilizedNormalColumns.lean
[orientation]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Orientation.lean
[basis-prod]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Basis/Prod.lean
[det-prod]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Determinant.lean#L375
[det-block]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L677
[det-cont]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Instances/Matrix.lean#L212
[constant-sign]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Connected/Basic.lean#L402
[fiber-sum]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L263
[coercivity]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b02fa7c2046136c67374f41b11af461aefca437b/CriticalEmbedding/NewBatch10/LocalImmersionCoercivity.lean
[normal-range]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/FixedChartNormalRange.lean
[finite-separate]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Separation/Hausdorff.lean#L110
[implicit-param]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L55
[invertible-open]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean#L563
[involution]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/Perm/Cycle/Type.lean#L194
[perm-support]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/Perm/Support.lean#L256
