# AH36 candidate · Surjectivity of the normal block at a second operator

Phase 1 proposal. The proposed production path is `CriticalEmbedding/NewBatch01/SchurNormalTransport/Transport.lean`. The proposal has one public theorem. Its only direct import is the published legacy module `Upgrade.RankQLegalSchurDerivative`, which imports `Upgrade.RankQSchurRank` and `Upgrade.RankQSchurDifferential`. Use ordinary `import` as in PC1, AH32 and the pinned Upgrade source.

## Proposed public declaration

```lean
import Upgrade.RankQLegalSchurDerivative

noncomputable section

open GlobalEmbedding.Upgrade Filter Topology

namespace CriticalEmbedding.NewBatch01

theorem surjective_normalBlock_comp_of_surjective_schur_fderiv_comp
    {S W X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B C : S →L[ℝ] W) (D : X →L[ℝ] (S →L[ℝ] W))
    (hA : (rankQBlockA B C).IsInvertible)
    (hD : Function.Surjective ((fderiv ℝ (rankQSchur B) C).comp D)) :
    Function.Surjective ((rankQNormalBlock C).comp D)

end CriticalEmbedding.NewBatch01
```

The input and output use the same legal directions `D`. Their target spaces are respectively `B.ker →L[ℝ] B.rangeᗮ` and `C.ker →L[ℝ] C.rangeᗮ`. The result allows different ranks, rectangular operators, zero kernels, and any real normed parameter space `X`. The pivot hypothesis concerns `B.range →L[ℝ] B.range`. Finite dimensionality supplies its completeness for the inverse derivative.

## Dependency graph

1. **Keep the fixed pivot invertible near `C`.** From `hA.eventually_nhds` and `(rankQBlockA_contDiff B).continuous.continuousAt`, take the preimage neighborhood to get `∀ᶠ C' in 𝓝 C, (rankQBlockA B C').IsInvertible`. The published `rankQBlockA_eventually_isInvertible` centers at `B`. Applying invertibility openness at the actual `C` permits every point of this pivot domain.

2. **Identify one vector in the actual moving kernel.** Fix `x : C.ker` and put `k := rankQKernelProjection B (x : S) : B.ker`. Set `u C' := rankQKernelGraph B C' k : S`. The exact input order of `rankQKernelGraph_projection_of_mem_ker B C hA (x : S) x.property` gives `u C = (x : S)`. For every `C'` in step 1, `rankQKernelGraph_range_block B C' hA' k` gives zero reference-range component of `C' (u C')`. The complementary component is `rankQKernelGraph_normal_block B C' k`. Coerce both by `congrArg Subtype.val` and add the components by `B.range.starProjection_add_starProjection_orthogonal (C' (u C'))`. This gives the following equality of germs in the ambient target `W`.

   ```lean
   (fun C' => C' (u C')) =ᶠ[𝓝 C]
     fun C' => B.rangeᗮ.subtypeL ((rankQSchur B C') k)
   ```

3. **Differentiate only the fixed-vector graph used in this proof.** Unfold `rankQKernelGraph` at the fixed `k`. The variable factor is `(rankQBlockA B C').inverse.comp (rankQBlockN B C')`. Use `hA.contDiffAt_map_inverse.comp C (rankQBlockA_contDiff B).contDiffAt`, then `ContDiffAt.clm_comp` with `(rankQBlockN_contDiff B).contDiffAt`, followed by constant left composition with `rankQRangeSection B`, subtraction from the constant inclusion, and `ContDiffAt.clm_apply` at the constant `k`. This supplies the local `DifferentiableAt ℝ u C` by `.differentiableAt (by simp)`. The other side uses `(rankQSchur_contDiffAt B C hA).differentiableAt (by simp)`. All these steps occur inside the single theorem.

4. **Compute the quotient of the two derivatives.** Use `hasFDerivAt_id C` and `HasFDerivAt.clm_apply` with the derivative of `u` on the left of the germ equality. On the right use the Schur derivative, `hasFDerivAt_const (𝕜 := ℝ) k C`, `HasFDerivAt.clm_apply`, then `B.rangeᗮ.subtypeL.hasFDerivAt.comp`. Transport the right derivative to the left via `HasFDerivAt.congr_of_eventuallyEq` in the orientation of step 2. Use `HasFDerivAt.unique` and evaluate the equality in any direction `N : S →L[ℝ] W`. The left derivative is `C ((fderiv ℝ u C) N) + N (u C)`. Apply `C.rangeᗮ.orthogonalProjectionOnto`. Its first term vanishes by `Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero` applied to the range witness `⟨(fderiv ℝ u C) N, rfl⟩`. Replacing `u C` by `(x : S)` yields the exact private pointwise identity

   ```lean
   (rankQNormalBlock C N) x =
     C.rangeᗮ.orthogonalProjectionOnto
       (B.rangeᗮ.subtypeL (((fderiv ℝ (rankQSchur B) C) N) k))
   ```

   Unfolding `rankQNormalBlock` or rewriting `rankQNormalBlock_apply` and unfolding `rankQBlockD` identifies its application to `x`. The right-hand side factors through the derivative at `C` in the **fixed** reference `B`. In particular, equal values of this derivative give equal values of the normal block at `C`.

5. **Return a legal preimage for the original target.** Given `Y : C.ker →L[ℝ] C.rangeᗮ`, use `rankQNormalBlock_surjective C Y` to obtain `N` with `rankQNormalBlock C N = Y`. Apply `hD` to `(fderiv ℝ (rankQSchur B) C) N` to obtain `a : X` with identical Schur derivative for `D a` and `N`. Step 4 evaluated on each `x : C.ker` and `ContinuousLinearMap.ext` give `rankQNormalBlock C (D a) = Y`. This step uses the unrestricted ambient surjectivity once and the stated legal surjectivity once.

## Source and binder checks

The geometric package pin is `yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The public project manifest records both. The following hashes identify the dependency objects already used by the public AH32 packet, recorded in its `MovingSchur/Logs/dependency-intake.json`.

| Upgrade module | Source Git blob | Existing package object SHA256 |
|---|---|---|
| RankQSchur | `e391ae109b2133f9e20354cb6991393d1b5a10a9` | `8a0a3bd090f63dbc8988cdafc9b8c06cb224ced4510ac706e0ba56b275ad39b5` |
| RankQSchurRank | `6cee563f4d399342aa682e4e505f1b51308f3f4e` | `6548a48becf21d8ffd13c07cdaac96212fec22bc567e1887816cb82650a60ddc` |
| RankQSchurDifferential | `7279736f1729b4392afb2bb94b540fcb339db6d4` | `d5af61d862a6a6164015446c537d473f8189922126107b69f70ee397dce36fe4` |
| RankQLegalSchurDerivative | `0face82e22baafbf5de864c5aacfc40252882f7f` | `3efe737bd6bcf86d3ffe99750e82bbba734ac8bd048c4853ecab7726f0942a50` |

Read-only decoding of these objects' declaration types gives the following outer binders. All rows have `NormedAddCommGroup S`, `NormedSpace ℝ S`, `FiniteDimensional ℝ S`, `NormedAddCommGroup W` and `InnerProductSpace ℝ W`.

| Existing constant | Additional `FiniteDimensional ℝ W` binder | Remaining explicit arguments |
|---|---|---|
| `rankQBlockA`, `rankQSchur`, `rankQKernelGraph` | absent | `B C` |
| `rankQNormalBlock` | absent | `B` |
| `rankQKernelProjection`, `rankQNormalBlock_surjective` | present | `B` |
| `rankQKernelGraph_projection_of_mem_ker` | present | `B C hA (z : S) (hz : C z = 0)` |
| `rankQKernelGraph_range_block` / `rankQKernelGraph_normal_block` | present | `B C hA (k : B.ker)` / `B C (k : B.ker)` |
| `rankQSchur_contDiffAt` | present | `B C hA` |

The proposed statement keeps the finite target dimension required by these published proofs. The extra-parameter space carries only the normed real vector space instances needed for the two literal CLM composites. The header adds no completeness, inner product on the source, dimension equality, rank-number, marking or invertibility-of-`C` assumption.

Mathlib's product rule for evaluating a varying continuous linear map `HasFDerivAt.clm_apply` is in `Analysis/Calculus/FDeriv/CompCLM.lean` (blob `6c8da1e83ab3c16724395d878ad1cfb8d1c2d2f0`). Germ congruence is in `FDeriv/Congr.lean` (`c12096bdcf965e1e87796b566289cc6447cf8927`), derivative uniqueness in `FDeriv/Basic.lean` (`751d5886dd05b2b4fec8c64bf87f1bbd1859c7b5`), the two orthogonal projection facts in `Analysis/InnerProductSpace/Projection/Basic.lean` (`1f9a1368d958f5ce489b4434bf195531bd516f36`), and the inverse derivative in `Analysis/Calculus/ContDiff/Operations.lean` (`c36d516222b580b03d899cddcf972f6447575dc9`).

## Application and ownership

* AH32 gives one physical `c,L` before quantifying over `e,θ₀`. Set `M (p,θ) := L p (e (1,θ))`, fix the genuine high value `B := M (p₀,0)`, and put `D := ((L p₀).comp e.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ ℝ E)`. The source of the geometric high point, its high corank, and its legal angular surjectivity are still required. Given this surjectivity, `rankQSchur_fderiv_self`, `rankQSchur_continuousAt_fderiv B` and openness of full rank for maps to the finite-dimensional high residual space provide a neighborhood where the proposed `hD` holds. `rankQBlockA_eventually_isInvertible B` supplies the high pivot there.
* The original opening must place its **same elected point** `x* = σ₀ z₀` in that neighborhood. For `C := M (p₀,x*)` the proposed theorem yields the true vertical surjectivity at the ordinary anchor. In AH29 use the particular AH32 chart with `θ₀ := x*` and `R := fun w => rankQSchur C (M w)`. At this anchor `rankQSchur_self C` gives zero. On the ordinary reference germ use `rankQSchur_eq_zero_iff_rank` with the open ordinary pivot and the common two-dimensional kernels. In the old high reference the Schur residual has rank $r-2$ at a nearby ordinary point when the high corank is $r$ and the pencil is square. For $r ≥ 4$ that residual cannot define the zero germ required by AH29. PC1 and AH13 provide the indicated rank comparison and conditional reference host with its original-quadratic germs.
* Original #6's `P01.01.b` identifies the physical derivative at one exact-corank point, including radial vanishing in its null bases. The fixed-rank change-of-basis statement in `Interfaces.md` concerns invertible row/column changes. `P04.02.c` elects and continues the actual groups, `P04.03.b` constructs the signed same-frame ordinary opening, and `P05.01.a` builds a four-pivot chart with a given ambient transverse ordinary point. These original leaves and `P05.02.d` remain with their owners. The proposed implication compares a high $r^2$-dimensional target to a generally different lower-rank target, including the four-dimensional ordinary case. It produces no point, chart, physical reading, root, sign, speed or nonvanishing quadratic germ.
* The public read at `68ef0ec26210aa910fc44cb3f0dc6615144e8c1d` gave the original blueprint blob `59332a953d3320deb921f4e890d99cf8985f8fcd`, original interfaces `190d9ddfbc1e94564eb663fb91f4df70a06eafb4`, AH32 `bff9fc7e556cd813e5d49913442c70f8398b6e60`, AH13 ordinary hosts `68580f9aba927fc6875097b24dcf284e39c21b07`, and AH29 `b51462fcc9d3a1578d0265def4c096f47bead41e`. The claim review reached 475 Issue 1 comments through `7447222371`. Original #6's local opening and frame drafts were inspected for scope only. The two representative files `P04/ElectedOperatorOpening.lean` and `P04/SchurFrameLifts.lean` returned public 404 at this pin. The latter already plans smooth frame lifts. The proposed proof uses only a fixed-vector calculation within its single theorem.

The planning phase includes the public-source and binder checks above. Root's fresh claim review, registration, source production, strict compilation and independent verification are subsequent gates.
