# Proof analysis and reproducible arithmetic check

Window 2 reads lines 42–346 of `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d` and follows the relevant uses in the rest of that file. The Lean interface baseline is `349ac48fa159f454cdab696d10c332cbfcc2e09e`. The companion `BLUEPRINT.md` lists node IDs, types, direct inputs and downstream consumers. This document contains a checked arithmetic leaf, three checked conditional estimates, and mathematical derivations for the remaining proposed geometric leaves. The construction of the geometric witnesses and the project theorem require their own Lean proofs.

## Checked numerical leaf, lines 44–52

At `n=6` the vertical inventory fails (`q=10 < 13`). For `n≥7` the two decompositions of the ambient dimension and both inventory bounds hold. This is an absolute threshold for this packet alone. The proof works with natural products, truncating subtraction and natural division. The inclusion of `2*n+1` fixed vertical coordinates needs no new target dimension.

In the scratch workspace, from its root, run `runtime/lean-4.35.0-linux/bin/lean --stdin` and supply exactly this source. In a checkout using the specified toolchain, `lean --stdin` with the same input reproduces the check.

```lean
import Lean
namespace ReferenceArithmeticCheck
theorem reference_inventory (n : Nat) (hn : 7 ≤ n) :
    let m := 2*n-1
    let q := (n-2)*(n-1)/2
    let h := n-1
    let N := n*(n+1)/2
    m+q=N ∧ n+q+h=N ∧ 2*n+1≤q ∧ 2≤h := by
  dsimp only
  let k := n-7
  have hk : n=k+7 := by dsimp [k]; omega
  have h5 : n-2=k+5 := by omega
  have h6 : n-1=k+6 := by omega
  have hm : 2*n-1=2*k+13 := by omega
  have hN : n*(n+1)=(k+5)*(k+6)+2*(2*k+13) := by
    rw [hk]
    grind
  have hq : (k+5)*(k+6)=2*(2*(k+7)+1)+k*(k+7) := by grind
  rw [h5, h6, hm, hN]
  omega
#print axioms reference_inventory
end ReferenceArithmeticCheck
```

Observed exit code `0`. Output:

```text
'ReferenceArithmeticCheck.reference_inventory' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The executable was Lean 4.35.0. This is a standalone kernel-checked result using the toolchain core. The check generated no integrated project module and made no use of project or dependency axioms.

## First unresolved implications

| Location | Status | Local evidence and repair | Affected path |
|---|---|---|---|
| 81–89, generic immersion/height | First specialization not yet implemented in this packet. The manuscript's strict-dimension argument is mathematically valid. | Apply the pinned `GlobalEmbedding.Paper.finite_parameter_avoidance` on normalized chart directions and distinct point pairs. The nonzero column and strict rank test are explicit in `BLUEPRINT.md`. Arbitrary-dimensional chart-block embedding already has a reuse candidate. | R02.a and R03.b. |
| 89–93, transverse self-intersections in dimension `2n` | First equal-dimensional projection; the strict-dimension avoidance theorem no longer implies this assertion. | Eliminate one nonzero secant coordinate. In a chart with free columns `Q` and material pair `z=b₀(x)−b₀(y)`, the projection to complete matrices has identity first block and last material derivative `−P Dz/zⱼ`. Apply fixed-dimensional singular-image nullity to its critical points, take the countable union, then intersect with the full-measure immersion parameter set. | R02.b–g, hence the horizontal start. |
| 95–174, normal Euler count, local degree, line cancellation | Mathematical reduction below. Every topological transport/count needs a checked adapter; the reduction does not itself supply a Lean proof. | Work in the identified orientation *systems* on each component. Use the parity argument before the even-dimensional local disk modification, relative extension and finally the two strict-rank cancellations. | R02.g, both approximations, and the normal bundle used later. |
| 295–302, H2 input | First substantive premise omission if H2 is read from its displayed numerical hypothesis alone. The actual global application supplies the missing regularity. | A norm bound alone allows a jump tensor. For fixed small `A>0`, choose `H_A = A² g' 1_U` for an open chart half-ball with two-sided boundary. For `η<A²`, evaluating on a continuous local unit field would put the continuous function `γ(u)(v,v)` on one side in `(1−η,1)` and on the other in `(1−A²−η,1−A²)`. The closures are disjoint. Use an explicitly smooth symmetric debit in H2. H5 is a finite sum of such slow tensors and its smoothness/bound are stated at 2080–2095 and 2278–2280. | H2 as a standalone lemma, I02, R04.b. This adds no hypothesis on the arbitrary prescribed metric. |
| 311–315, “strict inequalities throughout” | If this includes the upper bound by `ηg'`, the statement already fails at the contracted starting map. | Initially `D ≥ c₁ A²g'`; `η` is arbitrarily small. Require every intermediate map to be immersed and have positive deficit. Prove the upper accuracy bound after the final primitive using the explicit reserve estimate below. | The H2 proof invariant. Installation at 2278–2287 uses only the final accuracy and the uniform C¹ bound. |

Lines 50–51 have the implicit large-dimension and nonempty branches. Use the arithmetic lemma for the former. Positive minima on an empty pair family should always be represented by a positive constant satisfying a universal inequality. At 333 the phrase about a positive cross-component minimum is meaningful literally when there are at least two components; this is qualified at 3700–3702. For fewer components choose any positive `db`. Neither convention changes the theorem.

## Topology of the horizontal start, lines 72–215

For a buffered finite atlas the blocks `(χᵢ,χᵢψᵢ)` extend smoothly by zero. At `x` choose `i` with `χᵢ(x)>0`. Equality of tuples forces the second point into that same chart with the same positive weight, and division gives the same coordinates. If the block differential kills `v`, then `dχᵢ(v)=0` and the second component gives `χᵢ dψᵢ(v)=0`. This proves injectivity of the derivative. A continuous injection from the compact source into a Hausdorff Euclidean space is a topological embedding. The generic height and generic `2n` immersion use two matrix choices on the same compact source. For the latter the double points are isolated by transversality in equal dimensions. A finite cover by neighborhoods of injectivity removes an open neighborhood of the diagonal. The survivor is a closed subset of a compact set, and its discreteness gives finiteness of *ordered parameter pairs*.

On a nonempty connected component, `TM ⊕ ν ≃ triv (2n)` identifies the orientation local systems of `TM` and `ν` using the fixed Euclidean orientation. For a transverse section orient source tangent and target fiber compatibly at each zero and use the sign of the derivative. Reversing both local orientations leaves the sign unchanged. A transverse homotopy relative to both end collars gives an oriented compact one-manifold whose signed boundary count is the difference of the two indices. In odd dimension negating the section flips each sign, so `e=−e` and `e=0` in the integers. Relative transversality is a separate construction. One possible route is a finite bump-and-coordinate family generating value and all first derivatives on the interior, kept fixed on already-transverse collars. For source dimension `d≥r` and rank-`r` bundle, the jet condition “zero value and non-surjective derivative” has codimension at least `r+(d−r+1)=d+1`; each rank stratum can then be treated by strict parameter avoidance. The zero-manifold, orientation and boundary-count adapters are still required.

For parity, consider the difference between `i(x)` and `i(y)+εs(y)` on the compact product. In a tubular neighborhood of an embedded sheet its zeros near the diagonal are precisely the nondegenerate zeros of `s`, at identical parameters. Each ordered transverse double pair persists uniquely by the inverse function theorem. To exclude other solutions, isolate the original finite pairs, use a finite open diagonal neighborhood and take a minimum on the remaining compact set. The ordered pairs cancel modulo two under `(x,y)↦(y,x)`. Translate the pushed-off map far away, perturb this homotopy transverse to zero relative to both ends, and count the boundary of its compact one-manifold modulo two. This gives the parity of the number of zeros of `s`, hence of its signed count.

In even dimension, choose a coordinate disk avoiding the finite zero set. Make the old normalized section equal to `a` on a smaller disk by a deformation through a ball of nonzero values, with a fixed collar. Replace the stabilized last normal `N` by a smooth relative map of degree `k` to the fiber sphere, constant near the boundary and regular at `±a`. The projected field `a−⟨a,N'⟩N'` vanishes precisely at the preimages of `±a`. Its derivative as a field on the sphere at the two values is `−id` and `id`, respectively. Local degree counts change the signed sum by `±k(1+(−1)^n)`; choose `k` to cancel the even count. In odd dimension the stabilized modification is unnecessary. In either case there are equally many positive and negative zeros. Join an opposite pair by an embedded arc in its component avoiding the other zeros; choose a disk neighborhood containing just the pair. The section on its boundary has degree zero, so the normalized map extends through the disk; smooth relative to the nonzero collar, and repeat finitely. The geometry only produces two named trivial lines in `ν⊕1`. Their perpendicular may be nontrivial. If `H⊕1` is trivial and the rank `r` of `H` exceeds `n`, use an isometric trivialization, omit a point from the smooth unit-section image in `S^r`, and pull back a tangent frame on the punctured sphere. Apply at ranks `2n` and `2n−1`. Restrict the resulting trivialization of `TM⊕E₀` to `TM` to get the formal injection.

Write `F−df=Σ ηᵢBᵢ dφᵢ` with compact supports in contractible coordinate patches. Over one support choose two normal unit vectors to the *current formal* `F`. With `A=ηB, R=Cη`, for `η>0` and `dφ(v)≠0` the new normal component has norm at least `(R−|A|)|dφ(v)|>0`. When `η=0` or `dφ(v)=0`, injectivity is inherited. This is a continuous positive lower bound on the compact unit-tangent/angle family after pointwise injectivity has been proved there. The first derivative of the stated corrugation is the trial rotating normal term plus an error bounded by `C'/λ`; its constants are for the already fixed frame and amplitude. Choose `λ` after that lower bound. The new exact formal map is `df'+Σ_rest Aᵢ dφᵢ`; induction stops with a genuine smooth immersion. A fixed smooth comparison norm suffices and all cutoff corrections extend by zero through the buffer. This construction locally frames a rank at least two quotient and imposes no parallelizability.

## Positive squares, exact H1, and the two order-of-choice arguments

At the identity, each diagonal gets `1/2` from `eᵢ²` and `(n−1)·2/[4(n−1)] = 1/2` from the paired squares. The off-diagonal coefficients cancel. Subtraction of the two squares for a pair spans its mixed component and the single-coordinate squares span the diagonal. Transport the list by a positive square root of a center and use a right inverse for its span map to keep all coefficients positive on an open neighborhood. Cover the compact normalized matrix class by finitely many such neighborhoods. To obtain smooth unsquared masks choose smooth subordinate functions `ρᵢ` with no common zero and normalize `ρᵢ/(Σρⱼ²)^{1/2}`. Do this also for the source cutoffs. Each product times a positive coefficient square root extends by zero where that formula is unused. The finitely many phases have uniformly bounded first derivatives and each fixed buffered scalar phase is linear on its own amplitude-support neighborhood. The construction controls amplitude suprema on the class. Derivatives of amplitudes can depend on the individual tensor.

With `T,U,B` as in 257–269 write `L=dP+aT dφ`. Orthogonality to the current immersion and `|T|=1` give `LᵗL=dPᵗdP+a²dφ²`. Since `d(P+Z)=L+B/λ`, bilinear expansion gives exactly
`(LᵗB+BᵗL)/λ+BᵗB/λ²`. A single uniform `B` bound follows after fixing the amplitude and the current normal pair: differentiate their slow factors and bound the two trigonometric multipliers by one. Increase `λ` to meet simultaneously a prescribed tensor error and independent extra C¹/position tolerances. Updating the normal pair at the next primitive changes its constants; it does not change any payment already made.

For the C¹ limit put `D_j = g'−Gram P_j = d_j(D₀+E_j)` with `|E_j|≤c/8` and `D₀≥cg'`. After reserving `d_j D₀/4`, the normalized amount to install is `3D₀/4+E_j ≥ (5c/8)g'`, with a fixed upper bound because `D₀≤g'`. R02.h gives the same number of primitives at all stages and bounds each amplitude by `C√d_j`. The partial deficit equals the reserve plus unpaid positive squares minus the accumulated signed error. The error budget `c d_{j+1}/8` protects strict shortness. The separate bound below one quarter of the smallest eigenvalue of the stage-start Gram protects immersivity while performing the stage. The final normalized error is bounded by `c/8`, recovering the invariant. Choose the sum of the additional C¹ tolerances at stage `j` at most `√d_j`; `Σ√d_j=Σ2^{-j}` is finite. Completeness in a fixed finite atlas gives one C¹ limit, and continuity of its derivative pairing gives `Gram f=g'`. Positive definiteness yields `InjD f`. Choose and fix one smooth C¹ approximation defining `Eref`.

For H2 use a smooth approximation `f̂` to that fixed `f` with error at most `A²`. The Gram difference is bounded by `C₀A²` from uniform first-derivative bounds, independent of the demanded accuracy `η`. Choose `K` large compared to `L₀+C₀`, then choose `A` small with `1−KA²>0`. The exact identity at 304–308 yields `c₁ A²g' ≤ D ≤ c₂ A²g'` with fixed positive `c₁≤c₂`. For `σ=min(1/4,η/(4c₂ A²))` install the fixed normalized class `(1−σ)D/A²`; `1−σ≥3/4`, so its bounds are uniform in both `η` and `A`. The total error `E` satisfies `|E|≤σ c₁ A²/4`. At each partial stage the positive reserve and unpaid squares give a strictly positive remaining deficit. Immersivity follows from a uniform lower bound for the contracted starting Gram and the small total error, or by decreasing slot budgets. At the endpoint the deficit is exactly `σD−E`, hence
`(3/4)σ c₁ A²g' ≤ σD−E ≤ (5/4)σ c₂ A²g' ≤ (5/16)η g'`.
The sum of the principal C¹ increments is `O(A)`, because the finite phase list and its cardinality are fixed; choose total extra C¹ tolerance at most `A`. The contraction and smoothing contribute `O(A²)`. This proves the required independence from `η`. No assertion of a high-order bound uniform in `η` is used at 2280–2287.

## Gram graph, fixed normal bundle, pulse and separation

In the *orthogonal* splitting of the target, the tangent of the graph of `(u,bδ)` lies over `V = range Du` and has the form `(y,Ty)`, `T = D bδ ∘ (Du|_V)⁻¹`, with `Du|_V` here meaning the derivative corestricted to its range. Let `Jv` be the orthogonal projection of `(0,v)` into that graph's normal. Its squared norm is the minimum of `‖y‖²+‖v−Ty‖²` over `y∈V`. Set `a=‖v−Ty‖, b=‖y‖, L=‖T‖`. The triangle inequality gives `‖v‖≤a+Lb` and the identity `(1+L²)(a²+b²)−(a+Lb)²=(La−b)²` gives the lower singular bound (319–322), on every vertical vector simultaneously. Consequently `J*J` is positive definite, and `J(J*J)^(−1/2)` is an isometry with exactly `range J` as its image. The normal vectors orthogonal to all `Jv` are precisely `(z,0)` with `z⊥V`: since such a vector is already normal, its inner product with `Jv` equals its inner product with `(0,v)`. This identifies the missing summand and proves its rank `m−n=n−1` even when it has no global frame.

In coordinates the horizontal tangent projector can be written `D(D*D)⁻¹D*` on injective first jets, using the fixed source metric; the horizontal normal projector is its complement. Uniform injectivity at the fixed limiting C¹ map gives a common neighborhood on which the projectors vary continuously. Choose the smooth reference approximation first, and `A` small at the H2 application, so that the two horizontal normal projectors differ by operator norm less than one. Restrict the actual projector to `Eref`: for `z∈Eref` its difference from `z` has norm at most that same strict fraction of `‖z‖`. Equal fiber dimension gives an isomorphism. Its isometric polar is smooth in the base and identifies the fixed bundle with the actual horizontal normal. Smooth dependence of positive inverse square root on the positive cone is an explicit analytic obligation. For example, smoothness locally follows from the inverse function theorem for `S↦S²` on real symmetric matrices: in an eigenbasis of positive `S`, the derivative `X↦SX+XS` multiplies entry `ij` by `sᵢ+sⱼ>0`. Patching the unique positive roots gives smooth local formulas compatible with orthogonal frame changes.

Before choosing those actual normals, use `triv 1 ⊕ᵇ Eref` for the pulse at 339 and 2043–2056. A finite cover with local unit `v_j` and a subordinate nonnegative smooth partition gives `Σ ω_j=1`. Choose finitely many nonzero smooth mean-zero `a_j` supported in disjoint arcs of the phase circle (for example derivatives of nonconstant bump functions in the arcs). At a phase with a single active index, the transverse term is the scalar `ω_j a_j` times `v_j`. Its vanishing forces that same scalar to vanish, hence the corresponding longitudinal correction `ω_j a_j²/mean(a_j²)` vanishes as well. At an inactive phase all such terms vanish. Therefore at any zero of the transverse component the whole vector equals the unit `p`. The mean is zero since each transverse mean vanishes and the longitudinal corrections have total mean `−Σω_j p`. Compactness for nonempty `M×S¹` gives a positive lower and a finite upper bound for `‖K‖`, and a positive lower bound for `1+⟨p,K/‖K‖⟩`. The scalar `(‖K‖−dLo)/(dHi−dLo)` is a smooth reading on the chosen interval. A common fiber isometry at fixed earlier frame preserves the norm and all inner products in the later phase averages; its dependence on the earlier angle must be retained separately.

For the height on one chart centered at `x₀`, choose a fixed linear left inverse `L` to `D bδ(x₀)` in coordinates. Shrink to a convex coordinate ball where `‖L D bδ−id‖<1/2`. Integrating the derivative error along the straight segment gives `‖L(bδ(x)−bδ(y))‖ ≥ |x−y|/2`. The smooth auxiliary source metric is uniformly bounded above on a smaller buffered chart, so the *length of this segment* bounds `d(x,y)` above by a constant times `|x−y|`. A finite cover by those smaller balls yields a single lower chord constant on a diagonal neighborhood. Off that neighborhood, the set of same-component pairs is compact (finite closed components), the chord is nonzero there, and the intrinsic distance is continuous and bounded on each component. Take the minimum over the nonempty pair sets. Distinct components have disjoint compact images, whose pairwise distances have a positive lower bound; if the pair set is empty choose any positive bound. Scaling by `δ_b>0` and inclusion of the vertical coordinates preserve these bounds with the expected factor.

For two distinct points in one component, a perturbation with componentwise Lipschitz bound `cb/2` leaves a chord at least `cb d(x,y)/2>0`. For distinct components, value bound `B<db/3` leaves at least `db−2B>0`. An infinitesimal derivative bound in the auxiliary metric implies the Lipschitz bound by integration along piecewise smooth curves with lengths tending to the componentwise intrinsic distance. No assumption of geodesic convexity for the whole component is needed. This is the argument consumed at 3688–3715 once all height budgets apply to the *same* physical limit whose Gram was shown at 3662–3676. It uses neither orientability nor connectedness nor a separate ambient target.

## Verification boundaries

The above numerical stdin invocation and the four serial project checks below concern elementary consequences. The separate build of `CriticalEmbedding.Reference.InterfaceDraft` completed in 14.2 seconds with exit 0; it elaborates contract types. Mathematical obligations include the Jacobian-pivot chart comparison, relative oriented 1-manifold/degree arguments, quantitative primitive construction, C¹ completion and polar smoothness. The named prior results in `REUSE_AUDIT.md` can discharge substeps only after matching their hypotheses and imports. The proof of the project theorem would additionally require the other windows, the whole-package build, independent public-theorem entry-point elaboration and the corresponding axiom audit.

## Independent height and reserve check source

The first parallel attempts for the next height and estimate checks, and a redundant repeat of the already successful numerical check, were interrupted to reduce contention with the coordinator's dependency build. All three interrupted invocations returned exit `130`, without a Lean diagnostic. The initial numerical exit `0` above is independent of those cancellations. The coordinator subsequently ran the same proof bodies serially in [Estimates.lean](Checks/Estimates.lean) under the project namespace, using the commands and outputs below. The following combined stdin variant also records the original temporary namespace.

```lean
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

namespace ReferenceLeafCheck

theorem stable_height {X V : Type*} [NormedAddCommGroup V]
    (b e : X → V) (same : X → X → Prop) (d : X → X → ℝ) {cb db : ℝ}
    (hcb : 0 < cb) (hdb : 0 < db)
    (hd : ∀ x y, same x y → x ≠ y → 0 < d x y)
    (hchord : ∀ x y, same x y → cb * d x y ≤ ‖b x - b y‖)
    (hsep : ∀ x y, ¬ same x y → db ≤ ‖b x - b y‖)
    (hLip : ∀ x y, same x y → ‖e x - e y‖ ≤ cb / 2 * d x y)
    (hval : ∀ x, ‖e x‖ < db / 3) :
    Function.Injective (fun x => b x + e x) := by
  intro x y h
  change b x + e x = b y + e y at h
  by_contra hxy
  have hdiff : b x - b y = e y - e x := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm (e y) (b y)] using h
  by_cases hs : same x y
  · have hb := hchord x y hs
    rw [hdiff, norm_sub_rev] at hb
    nlinarith [hLip x y hs, mul_pos hcb (hd x y hs hxy)]
  · have hb := hsep x y hs
    rw [hdiff] at hb
    linarith [norm_sub_le (e y) (e x), hval x, hval y]

theorem endpoint_reserve {l u D e σ η : ℝ}
    (hl : 0 < l) (hD₁ : l ≤ D) (hD₂ : D ≤ u) (hs : 0 < σ)
    (he : |e| ≤ σ * l / 4) (hcap : σ * u ≤ η / 4) (hη : 0 < η) :
    0 < σ * D - e ∧ σ * D - e < η := by
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  have h₁ := mul_le_mul_of_nonneg_left hD₁ hs.le
  have h₂ := mul_le_mul_of_nonneg_left hD₂ hs.le
  constructor
  · linarith [mul_pos hs hl]
  · linarith

theorem graph_bound {v a b L : ℝ}
    (hv : 0 ≤ v) (h : v ≤ a + L*b) :
    v^2 ≤ (1+L^2)*(a^2+b^2) := by
  have hs := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hv.trans h) hv)
  nlinarith only [hs, sq_nonneg (L*a-b)]

#print axioms stable_height
#print axioms endpoint_reserve
#print axioms graph_bound
end ReferenceLeafCheck
```

For `stable_height`, substitute the same-component relation and its intrinsic distance in the source and the retained Euclidean height in the target. Positivity of `d` on distinct same-component points is essential. For `endpoint_reserve`, evaluate all tensors at any fixed nonzero vector and take `l=c₁A²g'(v,v)`, `u=c₂A²g'(v,v)`, `η` equal to the requested accuracy times `g'(v,v)`. For `graph_bound`, take the four scalars from the graph proof above. None of the three conditional lemmas asserts existence of the geometric data used as hypotheses.

### Serial project receipts

Both commands ran with `LEAN_NUM_THREADS=1` at the pinned checkout, using Lean 4.35.0. From its root run `lake env lean -j 1 CriticalEmbedding/Reference/Checks/Inventory.lean`. The run exited 0 in 3.94 seconds and printed:

```text
'CriticalEmbedding.Reference.Phase1Check.reference_inventory' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Run `lake env lean -j 1 CriticalEmbedding/Reference/Checks/Estimates.lean`. The run exited 0 in 3.59 seconds and printed:

```text
'CriticalEmbedding.Reference.Phase1Check.stable_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.Reference.Phase1Check.endpoint_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.Reference.Phase1Check.graph_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These four results establish the inventory, the final injectivity implication for a height with certified margins, the last scalar H2 reserve inequality, and the square-norm bound given the triangle-inequality premise. Each geometric hypothesis still has its separate producer in the leaf table.
