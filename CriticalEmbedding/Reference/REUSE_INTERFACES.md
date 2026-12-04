# Interface proposals for reference data

Phase 1 for `CriticalEmbedding/Reference/`. Coordinates, embeddings, parameter spaces and bilinear forms below specify proposed types; there are no new exported declarations. [Source lines 42–346](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L42-L346). The [node blueprint](BLUEPRINT.md) records the full construction; this note fixes the conversions at module boundaries and the obligations remaining after applying each source theorem.

## Common data from Foundations

Reuse `E d := CriticalEmbedding.E d` and `criticalDim`. Use a universe-polymorphic `M : Type u` with the instances of `PrescribedMetricAt`. Write `I = 𝓘(ℝ, E n)`, `T x = TangentSpace I x` and `D F x = mfderiv I 𝓘(ℝ, E d) F x` for `F : M → E d`. The pointwise form `G F` is the already imported `GlobalEmbedding.Paper.inducedMetric (I := I) F`. For a metric bundle `g`, `gB x = (g.inner x).toLinearMap₁₂`. Bundle-valued smooth symmetric fields below have the same local tensor coordinates as `g.inner`; before subtraction with `G F` forget the continuity structure with `.toLinearMap₁₂`. Positivity and order are on diagonal vectors of symmetric forms, with strict tests only for nonzero vectors. No global tangent frame enters these conversions.

For `dg x y : ℝ≥0∞`, install the **given** tangent metric using `letI : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩`, with `open scoped Bundle`, and take `Manifold.riemannianEDist I x y`. Confirm the induced fiber norm is `sqrt (g.inner x v v)` for the chosen local instances. For same-component finiteness, install the intrinsic extended metric. The ball of radius top centered at x is open by `Metric.isOpen_eball` and closed by `Metric.isClosed_eball_top`. Apply `IsClopen.connectedComponent_subset` to its center to prove `dg x y < ⊤` on the whole component. Keep the extended distance until this step. Replacing infinite distance by `.toReal` beforehand loses the necessary positivity test. An auxiliary fixed smooth metric is also permitted for the convergence estimates at 3688–3715, with explicit comparison on the compact source.

## R01 and R03, one height and its margins

TeX 51–52, 72–93, 217–231, 327–336. For `b : M → E d`, use the following types as actual theorem conclusions in a future implementation.

```lean
ContMDiff I 𝓘(ℝ, E d) ∞ b ∧ Topology.IsEmbedding b ∧
  ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, E d) b x)
```

First build `b₀` at an existential dimension using Mathlib. Then produce the same three conclusions at `d = 2*n+1` by a single matrix `P` good for all tangents and all distinct pairs. Use `finite_parameter_avoidance` with parameter dimension `p = d*L`; in coordinates the free linear map `ΔP ↦ ΔP w` is onto when `w ≠ 0`. For tangencies take unit tangent directions, chartwise parameterized by a local unit sphere (or nonzero projective directions using one coordinate normalization) giving source dimension `2*n-1`. For distinct pairs take the open complement of the diagonal in `M × M`, of dimension `2*n`. Each strict incidence inequality gives a null bad set. The intersection of the two full-measure good sets meets any nonempty open box. Compactness yields `IsEmbedding` for the resulting continuous injection.

Select `δ > 0`, make `g' = gB - δ^2 • G b` a smooth positive metric, and use the padded, scaled **same** height `B : M → E q`. Given `2*n+1 ≤ q`, define coordinate padding by a linear isometry. Give the downstream estimates as

```lean
∃ cb db : ℝ, 0 < cb ∧ 0 < db ∧
  (∀ x y : M, y ∈ connectedComponent x →
    dg x y ≠ ⊤ ∧ cb * (dg x y).toReal ≤ dist (B x) (B y)) ∧
  (∀ x y : M, y ∉ connectedComponent x → db ≤ dist (B x) (B y))
```

This automatically covers empty and one-component sources for the separation claim. Choose any positive `db` if no relevant pair exists. For same-component distinct pairs, positivity of `dg` follows from compatibility with the manifold topology and Hausdorffness, e.g. the metric-induced extended metric structure. For the local chart estimate, project the derivative at the center through a bounded left inverse and bound the derivative of the projected map minus identity by at most 1/2 on a small convex ball. `Convex.lipschitzOnWith_of_nnnorm_fderiv_le` in `Mathlib.Analysis.Calculus.MeanValue` gives the two-point error estimate. A chart segment in the same ball gives the required upper bound for `dg` by its length, using the local metric norm bound along the whole segment. A finite cover of the diagonal and compactness on each remaining component pair give the simultaneous margins. This argument needs the segment estimate; a centered eventual inequality alone leaves a quantifier gap.

The perturbation step at 334–336 can consume existing Mathlib directly. On **each** component with its intrinsic distance, rewrite the height lower bound as `AntilipschitzWith K B`, with `K = c_b⁻¹ : ℝ≥0`. For a discrepancy `V` with `LipschitzWith k V` and `k < K⁻¹`, apply `AntilipschitzWith.add_lipschitzWith` from `Mathlib.Analysis.Normed.Group.Uniform`; the result gives the inverse constant `(K⁻¹ - k)⁻¹` for `fun x ↦ B x + V x`. A physical derivative bound for V still has to be integrated along paths approaching the intrinsic distance (3704–3709). For disjoint compact component images use `Metric.exists_pos_forall_lt_edist` from `Mathlib.Topology.MetricSpace.HausdorffDistance`, then take a finite minimum with an additional positive value for the vacuous family. Apply `dist_triangle4` to the two heights before and after perturbation to retain at least `d_b−2 sup‖V‖` between components.

The two-point chart estimate also has a direct Lean proof route. For the injective chart derivative at the center obtain `∃ K>0, AntilipschitzWith K A` from `LinearMap.injective_iff_antilipschitz`. The C¹ germ has strict derivative A. For any `0<c<K⁻¹` apply `HasStrictFDerivAt.approximates_deriv_on_nhds`, then `ApproximatesLinearOn.lipschitzWith_sub` to get a bound on `f-A` throughout that neighborhood. The preceding additive perturbation lemma applied to the restriction of A gives a uniform lower chart-chord bound for all pairs there. The compactness and intrinsic-distance parts remain as above. No theorem with the complete compact-manifold lower-chord conclusion was found in the examined modules.

## R02, transverse double points and formal injection

TeX 81–215. Candidate public output (with `3 ≤ n`) is the following existence statement; the transverse auxiliary immersion and tangent monomorphism are interior stages.

```lean
∃ u : M → E (2*n-1),
  ContMDiff I 𝓘(ℝ, E (2*n-1)) ∞ u ∧
    ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, E (2*n-1)) u x)
```

For the intermediate `i : M → E (2*n)`, express the double set in `M × M` with `x ≠ y ∧ i x = i y`. Require its finiteness and surjectivity of the derivative of `fun z : M × M ↦ i z.1 - i z.2` at every member. Strict parameter avoidance gives immersion in dimension `2*n` but its strict inequality fails for excluding all double points. The manuscript requests self-transversality there.

A concrete equal-dimension reduction avoids building a general incidence-submanifold library. Put `w=b₀(x)-b₀(y)`, let `a=2*n`, and take the open pair chart where `w j ≠ 0`. Use the `L−1` columns `Q_k` for `k ≠ j` as free variables; solve `Pw=0` by taking the remaining column to be `p_j=−(Σ_{k ≠ j}Q_k w_k)/w_j`. In coordinates the projection of the incidence chart is `(Q,x,y) ↦ (Q,p_j)` between spaces of dimension `a*L`. With `Q` fixed, the last block of the derivative is `−P D w / w_j` at the resulting incidence point. Its noninvertibility is exactly failure of transversality of the double point. Apply `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` in such charts and use a countable union. Prove finite-dimensional identifications, smoothness, the determinant implication and the exclusion of diagonal accumulation. There is no need to bound the entire set of parameters with a double point.

The output of 95–174 is a genuine smooth **family** of linear injections `A : (x : M) → T x →L[ℝ] E (2*n-1)`. Its bundle map `z ↦ (z.1,A z.1 z.2)` over `M` must be smooth (equivalently smooth coefficients in each tangent trivialization). The parity count in the orientation local system, changing the stabilization, zero-index cancellation and cancellation of two trivial lines are obligations. Neither a pointwise family chosen by `Classical.choice` nor a collection of local isometries supplies this output. The finite corrugation of 176–215 then produces the map in the displayed type. The independent upstream h-principle could consume the smooth formal injection; obtain coordinator approval before substituting it for these manuscript steps.

## H1 and H2, debit-dependent placement

TeX 234–315 and the call site 2278–2287. Choose `u_sh, δ, b, g'` and the positive relative shortness margin once. Construct a C¹ map `f : M → E (2*n-1)` with exact `G f = g'B`, including positivity of its differential from this equality. At 292–293 choose a fixed smooth approximation `fRef` with an explicit C¹ tolerance sufficient for the later horizontal polar identification. Its normal field defines `Eref`. Retain `f` after constructing `fRef`.

For H2, for each fixed finite `L₀ ≥ 0`, prove `∃ C>0, ∃ A₀>0, ∀ A∈(0,A₀), ∀ H, …, ∀ η>0, ∃ u, …`. Here `H` is a **smooth symmetric** tensor satisfying the relative uniform quadratic bound `|H x v v| ≤ L₀ * A^2 * g'B x v v` for every `x,v`. Smoothness and symmetry hold for the actual H5 debit used at 2278. The constants depend on the frozen geometric data and `L₀`; `C` is independent of `η` and the chosen debit in this bounded class. The output includes smoothness and injective derivative of this same `u`, and

```text
for every x, v ≠ 0:
  0 < (g'B - H - G u) x v v < η * g'B x v v
for every x:
  ‖u x - f x‖ ≤ C*A
for every x, v:
  ‖(D u x - D f x) v‖² ≤ (C*A)² * g'B x v v
```

The two latter inequalities give a concrete equivalent finite-dimensional C¹ bound; a fixed factor two absorbs switching between a sum and a maximum. Obtain immersion by bounding the total Gram error at each primitive against the short starting immersion, or by smallness of the C¹ perturbation of `f` with fixed scale independent of `η`. An arbitrary tensor with only the displayed size bound need not be approximable to every tolerance by smooth Grams. Carry precisely the actual H5 regularity. Avoid charging estimates for derivatives of `u` of order two or higher before `η` and `u` have been selected.

## R04, normal frame and transport

TeX 317–339. Use a concrete linear isometric identification of `E (criticalDim n)` with the orthogonal direct sum of `E (2*n−1)` and `E q`. In Lean the standard normed product carries the maximum norm; use the Hilbert direct sum (`WithLp 2`), or coordinate inclusions into one `EuclideanSpace ℝ (Fin N)` and its two orthogonal subspaces. Pad `B` once and form `P₀ = incH ∘ u + incV ∘ B`. Define `J_x = π_normal(P₀,x) ∘ incV`. The R04 output must include, for every `v : E q`, the bound
`‖v‖² ≤ (1+‖T_x‖²) * ‖J_x v‖²`, where `T_x` on the horizontal tangent range satisfies `T_x (D u x w) = D B x w`. This follows by minimizing `‖y‖²+‖v-T_x y‖²` over the range of `D u x`, then Cauchy–Schwarz. No lower bound on a particular coordinate of `B` is needed.

Apply `positive_root_orthonormalization` to the images of the standard vertical basis under `J_x`; identify the span explicitly, then use `smooth_positive_matrix_root` in fixed finite vertical coordinates. In the normal space, a vector perpendicular to all these columns has zero vertical component, because inner product with `π_normal(incV v)` equals inner product with `incV v` on that space. The remaining condition is orthogonality to `du(TM)`. Transport that rank-`n−1` horizontal normal to the preselected `Eref` by the isometric polar of nearby projections; this needs the chosen closeness of `u,f,fRef`. Only the `q` columns trivialize globally. The full normal family, including its possibly nontrivial complement, feeds the pulse and all later transports.

The pulse interval at 339 uses only the dimension and bundle from the fixed reference, with the construction at 2043–2056. It precedes the realized graph and the H5-dependent choice of `u`. The ordering instruction at 343–344 requires the rank tests to hold for every allowed deletion before choosing sites, masks and detectors. These outputs continue to the Incidence, Coefficients, Stress, Installation and Convergence owners under the coordinator's frozen DAG.
