# Independent checks for material Hom sections and the angular quotient

This plan fixes three producer modules and two independent consumers for the packet following UT21–24. It adds ten native axiom queries. UT25 and UT26 have strict producer successes. UT27 has a registered implementation in progress. The contracts below precede the independent reader and its verification.

## Eight producer declarations

All names in the table belong to `CriticalEmbedding.NewBatch05`.

| Node | Module | Public declarations |
|---|---|---|
| UT25 | `HomEvaluation` | `contMDiff_bundleHom_iff_totalSpace`, `contMDiff_bundleEquiv_of_totalSpace_diffeomorph` |
| UT26 | `OriginalMaterialKernelHom` | `exists_original_material_kernel_hom_comparison` |
| UT27 | `AngleAtlas` | `realAngleChartedSpace`, `realAngle_isManifold`, `realAngleCircleDiffeomorph`, `realAngleCircleDiffeomorph_apply`, `realAngleCircleDiffeomorph_symm_apply` |

The independent declarations will have prefix `CriticalEmbedding.NewBatch05.ChecksHomAngle.`. The prior material reader and its audit are frozen. The proposed new reader depends on the existing `TerminalHaar.AngularTorus` definition and `GlobalEmbedding.Paper.FreeFiniteProductManifold` in addition to the three production modules.

## 1. `original_material_epimorphism_transport`

Use all the original data of UT26. Write $Z=(M\times I)\times\Theta$, $p:Z\to M$ for the original material projection, $U_z=\ker H_z$ and $K_m=\ker H_{((m,d_0),\theta_0)}$. Here $d_0,\theta_0$ are fixed, $I$ is the actual closed unit interval, and the only bound on the original comparison is its declared strict inequality $\dim G_M+\dim G_\Theta<\dim F-q$. Write $Q$ for UT26's Euclidean kernel model, $I_Z$ for its product model with corners, and $I_M$ for the model of $M$. Fix a material vector bundle $E\to M$ with real normed model $G$. Its fibers may vary with $m$. Use its given fiber topologies and modules, its total-space topology, and its `FiberBundle` and `VectorBundle` instances. In particular the proof works for the manuscript's smooth bundle; the evaluation criterion requires finite dimension of the source model $Q$. It imposes no further finite-rank condition on $G$.

From a **single** UT26 call select $S_z:U_z\simeq_L(p^*K)_z$ and $\Psi:\operatorname{Tot}_Q(U)\simeq_{C^\infty}\operatorname{Tot}_Q(p^*K)$. Retain the forward and inverse Hom smoothness and both fiber-action equations of UT26 for these witnesses. Quantify over the material operator $R$ **after** this choice. With the native Euclidean atlases for $U,K$, the canonical pullback structures for $p^*K,p^*E$, and $m=p(z)$, take

- $R:\prod_m (K_m\to_L E_m)$;
- smoothness of $m\mapsto (m,R_m)$ in the actual Hom bundle over $M$, with target model $I_M\times\mathcal I(\mathbb R,Q\to_L G)$;
- $\forall m,\ \operatorname{Surjective}(R_m)$.

Define the explicitly indexed family
$$T_z=(R_{p(z)}).\mathrm{comp}\big((S_z).\mathrm{toContinuousLinearMap}\big): U_z\to_L (p^*E)_z.$$
The consumer concludes $\forall z,\ \operatorname{Surjective}(T_z)$ and smoothness of the **same** family in the actual Hom bundle
$$
 \operatorname{ContMDiff}\ I_Z\ (I_Z\mathbin{\mathrm{.prod}}\mathcal I(\mathbb R,Q\to_L G))\ \infty\
 \big[z\mapsto \operatorname{TotalSpace.mk'}(Q\to_L G)\ z\ T_z\big].
$$
The Hom family here is `fun z => U z →L[ℝ] ((p : Z → M) *ᵖ E) z`. All base points remain in original parameter order. Explicitly binding $T$ by a local definition makes $T_zv=R_{p(z)}(S_zv)$ available by reduction. No existence of $R$ is assumed in the producer or concluded by the consumer; the implication is useful once the separate `ReferenceEpi` node supplies such a map.

**Proof.** UT25 in the forward direction on $M$ gives the smooth total-space action $A_R(m,k)=(m,R_m k)$ from $\operatorname{Tot}_Q(K)$ to $\operatorname{Tot}_G(E)$. On $\operatorname{Tot}_Q(p^*K)$ apply `contMDiff_into_pullback_iff` to the identity and take its second conclusion. This supplies smoothness of the actual material lift $L_K(z,k)=(p(z),k)$. Use the explicit UT26 total-space type when invoking $\Psi$ and its smoothness. For the candidate $A_T(z,v)=(z,T_zv)$ the projection is the original smooth bundle projection. Its material lift satisfies
$$L_E\circ A_T = A_R\circ L_K\circ\Psi.$$
This equality of ordinary maps into the **given** material total space follows by applying the same forward action formula for $\Psi$ at $(z,v)$. The right side is smooth. Apply the pullback criterion in the reverse direction with target $p^*E$ to obtain smoothness of $A_T$. UT25 in the reverse direction on $Z$ gives the asserted actual Hom section. Fiberwise onto follows by composing $(S_z).\mathrm{surjective}$ with the supplied surjectivity of $R_{p(z)}$. The proof needs neither a trivialization of $E$ nor any smoothness premise on $T$. A rank-zero target and an empty material base are covered by these same arguments.

## 2. `angular_torus_quotient_contMDiff`

Let `P : Type*` have `[Fintype P]`. Set $A_1=\operatorname{EuclideanSpace}_{\mathbb R}(\mathrm{Fin}\,1)$ and $D(P)=P\to\mathbb R$. Use the existing period-$2\pi$ quotient `Real.Angle`, the actual target `CriticalEmbedding.Installation.TerminalHaar.AngularTorus P = P → Real.Angle`, and the standard topology on each. Use UT27's `realAngleChartedSpace` for every factor. Install exactly `GlobalEmbedding.Paper.freeFiniteProductChartedSpace (fun _ : P => A₁) (fun _ : P => Real.Angle)` for this target. The displayed target model is $\mathcal I(\mathbb R,P\to A_1)$ and the domain model is $\mathcal I(\mathbb R,D(P))$.

For arbitrary `n : ℕ∞ω`, let $\pi_P(x)(i)=((x(i):\mathbb R):\mathrm{Real.Angle})$, taking the ordinary quotient of each real coordinate. Return the conjunction

1. `IsManifold 𝓘(ℝ, P → A₁) n (TerminalHaar.AngularTorus P)` in the specified finite product atlas;
2. `ContMDiff 𝓘(ℝ, P → ℝ) 𝓘(ℝ, P → A₁) n πP`;
3. $\forall x:D(P),\ \forall i:P,\ (\pi_P(x)(i)).\mathrm{toCircle}=\mathrm{Circle.exp}(x(i))$.

The first conjunct applies `free_finite_product_isManifold` to UT27's manifold instances. For the second, rewrite the target ordinary Pi self-model by the **proved** equality `free_finite_product_model_eq` to the coordinate Pi model. Apply `contMDiff_pi_iff` for a family of manifold targets. `contMDiff_pi_module_iff` has a vector-valued codomain and would test the wrong family here. Each evaluation $x\mapsto x(i)$ on the ordinary finite real vector space is smooth by `(contDiff_apply ℝ (fun _ : P => ℝ) i).contMDiff`. Compose this evaluation with `contMDiff_circleExp` and the smooth inverse of UT27's very diffeomorphism $e_n=\mathrm{realAngleCircleDiffeomorph}\ n$. The factor identity is $e_n^{-1}(\mathrm{Circle.exp}(r))=(r:\mathrm{Real.Angle})$. Apply $e_n$ to both sides and use its forward formula and `AddCircle.homeomorphCircle'_apply_mk` followed by the inverse law. This also gives the third conjunct with exactly the original physical radian scale. No global real argument function is differentiated.

Grades $n=\omega$ and $n=\infty$ give analytic and smooth quotient lifts. For empty $P$ the coordinate assertions are vacuous and both function spaces are singletons. No coordinate is chosen, and no ordering, `Nonempty P`, torsion character, tangent-coordinate formula, measure normalization, or change to a period-one parameter enters this contract.

## Dependencies and verification

| Consumer | Required production and library edges |
|---|---|
| `original_material_epimorphism_transport` | UT26 same comparison and action equations; UT25 twice; `contMDiff_into_pullback_iff` on the actual kernel and specified target bundle; fiber equivalence and epimorphism composition |
| `angular_torus_quotient_contMDiff` | UT27 and the existing radian homeomorphism; `TerminalHaar.AngularTorus`; the existing finite Pi atlas, model equality and manifold theorem; `contMDiff_pi_iff`, real coordinate evaluation and `contMDiff_circleExp` |

Verify exactly the eight producer names and two consumer names after all three producers have strict success receipts. Keep each precise source, imported object and independent reader hash before and after the single shared-lock run, and record actual native `#print axioms` output. Additional regressions, if needed during elaboration, are private or anonymous. The fixed scope excludes the construction of a reference epimorphism, integer-character derivatives, and the final isometric embedding theorem.
