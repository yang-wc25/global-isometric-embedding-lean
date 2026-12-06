# Candidate · A native family through an elected physical ordinary point

The proposed single theorem produces a smooth local parametrization of the **moving physical corank-two stratum**. Its coordinate inverse works on each identified readout fiber. The actual prescribed-cometric unit covectors have the same moving physical kernels as the raw covectors. The angular estimate and the equation use the same family and the same closed guard. The owner chooses the ordinary mark after receiving the high neighborhood. The reference chart and readout are fixed before the prescribed metric, marking map, test quadratics and measures.

## Typed contract

Prospective source `NativeOrdinaryFamily/Reference.lean`. Its direct imports would be `MovingSchur.Transport` (AH32), `RecenteredSchur.Physical` (prospective AH37), `ImmersedPencils.MixedStress` (AH13), `HostRefinements.QuadraticNormalization` (AH8a), `NativeRadialSublevel.Reference` (AH29) and `MovingGram.Family` (AH33), all under `CriticalEmbedding.NewBatch01`. Root selected AH37 as an independent predecessor. Its module and public name are fixed in its planning revision `0b099e48daef2379d5d161555fcd9d376f59d7a60a48ab4ea5039459dac095d8`. The production gate requires published dependencies and root registration. The following code is the proposed declaration, including its local type aliases.

```lean
noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation Bundle Manifold
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff ENNReal

namespace CriticalEmbedding.NewBatch01

theorem exists_native_ordinary_family_at_elected_mixedStress_angle
    {D E V S Y M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    {O : Set D} (hO : IsOpen O) (hpO : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀))
    (hsquare : finrank ℝ S = finrank ℝ Y + finrank ℝ V)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (hcorank : finrank ℝ (mixedStressPencil j (B p₀) (e (1,0))).ker = r)
    (hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j (B p₀) (e (1,0)))).comp
        (mixedStressRieszPencil j (B p₀)))) :
    let κ := fun p : D => fun θ : E =>
      finrank ℝ (mixedStressPencil j (B p) (e (1,θ))).ker
    ∃ (d : ℕ) (U₀ : Set E), IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      (0 : E) ∈ closure (U₀ ∩ {θ : E | κ p₀ θ = 2}) ∧
      let Z := RectPivotData (r - 2) 2 2 × (Fin d → ℝ)
      finrank ℝ Z + 5 = finrank ℝ V ∧
      ∀ θ ∈ U₀, κ p₀ θ = 2 →
        ∃ (H : OpenPartialHomeomorph Z {y : E // κ p₀ y = 2})
          (Ψ : E → Z) (z₀ : Z),
          z₀ ∈ H.source ∧ (H z₀).val = θ ∧ AnalyticAt ℝ Ψ θ ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
              (TangentSpace 𝓘(ℝ, V) : M → Type _))
            (x : D → M) (P : Set D), IsOpen P → p₀ ∈ P →
            ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P →
            let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
            let i := x p₀
            let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
            let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
              (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
              i (x p) i (x p) (g.inner (x p))
            let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
              (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
            ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E) (δ : ℝ),
              IsOpen U ∧ p₀ ∈ U ∧ U ⊆ O ∩ P' ∧
              IsOpen W ∧ z₀ ∈ W ∧ W ⊆ H.source ∧ IsOpen X ∧ θ ∈ X ∧
              0 < δ ∧ IsCompact (Metric.closedBall z₀ δ) ∧
              Metric.closedBall z₀ δ ⊆ W ∧ ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
              (∀ z ∈ W, ψ (p₀,z) = (H z).val) ∧
              (∀ p ∈ U, ∀ z ∈ W, ψ (p,z) ∈ X ∧ Ψ (ψ (p,z)) = z ∧
                ∀ y ∈ X, (κ p y = 2 ∧ Ψ y = z) ↔ ψ (p,z) = y) ∧
              let ξ := fun q : D × Z => e (1, ψ q)
              let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
              ContDiffOn ℝ ∞ ν (U ×ˢ W) ∧
              (∀ q ∈ U ×ˢ W, G q.1 (ν q) = 1 ∧
                (mixedStressPencil j (B q.1) (ν q)).ker =
                  (mixedStressPencil j (B q.1) (ξ q)).ker ∧
                finrank ℝ (mixedStressPencil j (B q.1) (ν q)).ker = 2) ∧
              ∀ T : Set D, IsCompact T → T ⊆ U → ∀ μ : Measure Z, IsAddHaarMeasure μ →
                ∃ (C₀ ε : ℝ) (N : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
                  ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ Metric.closedBall z₀ δ | |Q (ν (p,z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))

end CriticalEmbedding.NewBatch01
```

## Construction in dependency order

1. **Choose the material trivialization and the high neighborhood once.** Apply AH32 `exists_central_kernel_mixedStress_joint_schur_data` to the input family on `O`. Retain its one `c,L`, `c.domain ⊆ O`, smoothness and `L p₀ = mixedStressRieszPencil j (B p₀)`, together with the genuine kernel equality for all covectors on `c.domain`. Apply prospective AH37 `exists_mixedStress_recentered_schur_neighborhood` to `j,B p₀,e,hn` to get `Uₙ`. Apply the published AH13 `exists_immersed_physical_mixed_stress_host_estimates hr j (B p₀) honto hsquare e hcorank hn` once to get `d,U_H`, the host dimension and its constructor at every ordinary mark. Return `U₀ := Uₙ ∩ U_H` before receiving the elected angle. AH13's actual output at `ImmersedPencils/MixedStress.lean:35` is `hacc : (0 : E) ∈ closure {θ : E | κ p₀ θ = 2}` after unfolding `κ`. The published `IsOpen.inter_closure (h : IsOpen s) : s ∩ closure t ⊆ closure (s ∩ t)` in Mathlib `Topology/Neighborhoods.lean:311` gives the new conjunct by `hU₀.inter_closure ⟨h0U₀, hacc⟩`. The witnesses of accumulation can be taken inside the actual common high-point neighborhood. Since `κ p₀ 0 = r ≥ 4`, they also differ from the center. The universal branch still accepts the original owner's nominated ordinary point with its own sign and frame. The returned `c,L` are constant throughout the proof and need no public re-election.

2. **Keep the same metric-independent reference chart.** At the supplied `θ∈U₀` of physical corank two, instantiate that single AH13 constructor to obtain `H,Ψ,z₀,δ_H`, with `(H z₀).val = θ`. Put `σ₀ z := (H z).val` and `Bz := Metric.ball z₀ δ_H`. This open ball is contained in `H.source`. AH13 gives reference analyticity, analyticity of `Ψ` at the image, and its left-inverse germ. Its normalized jet floor on the closed ball implies the AH29 nonzero germs on `Bz`: pull any coordinate test `q` to the original covector space by `q.comp e.symm.toLinearMap`, use cancellation of the two equivalences, and apply `original_quadratic_germ_of_unit_directional_jets` to `σ₀`. The published proof in `HostRefinements/MixedStressSublevel.lean` implements this precise conversion. These witnesses precede `g,x,P`.

3. **Produce the very same physical equation and its derivative.** Let `Mop (p,y) := L p (e (1,y))`, `C⋆ := Mop (p₀,θ)` and `R q := rankQSchur C⋆ (Mop q)`. Use the guard and regularity of AH32 at this particular `e,θ`. Rewrite the reference fiber with AH32's equality for `L p₀`, including the dependent codomain of the residual. One way to avoid a dependent rewrite is to use the physical reference `C⋆ := mixedStressRieszPencil j (B p₀) (e (1,θ))` as a fixed local constant and first prove an equality with `Mop (p₀,θ)`, then rewrite AH32's specialized facts once. AH37 gives surjectivity of `fderiv ℝ (fun y => R (p₀,y)) θ` and the local equivalence between zero and `κ p₀ y = κ p₀ θ`. Pull that equivalence back along `σ₀` using its continuity at `z₀`. Both kernels have dimension two by the subtype of `H` and the supplied ordinary mark. This pays the reference zero germ. The old high-reference Schur matrix has rank `r−2` at this mark.

4. **Pay the dimension and model instances.** Central surjectivity and `hsquare` give equal dimensions of `StrongDual ℝ V` and `(B p₀).ker`, as in AH13. Rank–nullity and `C⋆.range.finrank_add_finrank_orthogonal` now give `finrank ℝ C⋆.ker = finrank ℝ C⋆.rangeᗮ = 2`. Use the finite-dimensional linear equivalence `LinearMap.toContinuousLinearMap` and `Module.finrank_linearMap` to see that the Schur output space has dimension four. From `e`, finite-dimensional duality, `Module.finrank_prod` and the AH13 identity `finrank ℝ Z + 5 = finrank ℝ V`, conclude AH29's required dimension equality. The model `Z` is a product of finite real coordinate spaces, with its Borel and finite-dimensional instances. `ordinary_pivot_model_nontrivial hr` supplies nontriviality, also when `d = 0`.

5. **Apply AH29 once and identify its equation with the moving physical stratum.** For the given `g,x,P`, apply `exists_reference_family_tangent_cometric_radial_sublevel_guard` using steps 2–4 and the actual prescribed cometric. Keep its single `ψ,Uψ,W,X,V₀,δ`. It gives `Uψ ×ˢ X ⊆ Ω`, same-reference equality, its readout uniqueness and the closed angular guard. On every `(p,y)∈Uψ ×ˢ X`, the pivot component of `Ω` and `rankQSchur_eq_zero_iff_rank` identify `R(p,y)=0` with `finrank ℝ (Mop (p,y)).range = finrank ℝ C⋆.range`. Both operators have one fixed source. Their rank–nullity identities turn this into equality of their kernel dimensions. AH32's actual kernel identification at `p`, the center equality, and `κ p₀ θ=2` give the full equivalence

   ```lean
   R (p,y) = 0 ↔ κ p y = 2
   ```

   This step handles every allowed `y`, not only `ψ(p,z)`. Substitution into AH29's uniqueness produces the stated **physical** readout-fiber equivalence. The output covers all ordinary points whose readout belongs to `W` inside `X`.

6. **Keep the native unit angle and the same quantitative guard.** Apply AH33 `tangent_cometric_on_moving_kernel_chart` with the same `c,L,ψ,j,e,g,x` on `Uψ ×ˢ W`. Choose the final material set `U := V₀ ∩ ((Uψ ∩ c.domain) ∩ P')`. It is open, contains `p₀`, and is contained in `O ∩ P'`. Its full native unit kernel and raw kernel agree for the actual shape `B p`; step 5 gives dimension two. Restrict AH29's already chosen angular bound to `T⊆U⊆V₀`, with the same `ψ,δ,μ` and the same universal quantifier over all normalized original forms. The source proof uses the returned angular component of AH29. Its separate radial rectangles and Hausdorff-image endpoint are outside this proposed contract.

## Geometric inputs and ownership

| Input retained by the theorem | Producer or interpretation |
|---|---|
| Actual smooth local shape field `B`, material chart `D,O,p₀`, actual tensor identification `j`, and central shape epimorphism. | Upstream material geometry identifies these data with the installed jet in the applicable physical frame. AH32 constructs the nearby kernel trivialization from them. |
| Critical square budget `finrank S = finrank Y + finrank V`, an affine covector chart `e` centered on the actual high direction, and the high point's exact corank `r≥4`. | Original dimension and high-node election. `Y` has no separate finite-dimensional hypothesis. Surjectivity of `B p₀` and finite-dimensional `S` supply it whenever needed. |
| `hn` for the actual mixed-stress Riesz pencil, as a map on allowed covector directions. | Original high-node transverse election. AH37 proves the common neighborhood from this input. Surjectivity for unconstrained ambient operators would not give it. |
| A prescribed ordinary angle `θ∈U₀` of actual corank two, from the same elected high node and required opening. | Original #6 supplies this mark and its placement by sufficiently small opening. The universal output accepts it without selecting a substitute from a closure. |
| The actual metric `g` and material marking `x` smooth on the stated open `P`. | The public target supplies the metric type. Its identification with the original radial normalization for the problem remains an upstream geometric obligation. AH29/AH33 construct the local tangent-bundle chart, its cometric and the unit representative. |
| Second-label choice and its actual angular law when interpreting the Haar sublevel as a physical sampling probability. | Supplied upstream for that application. The theorem gives a model-Haar inequality on this closed angular guard and tests every normalized ambient quadratic. Its hypotheses contain no determinant Hessian, frame minor floor, conditional sampling law or desired sublevel estimate. |

Original `P05.01.a` owns the original elected ordinary host with its signed opening data and four pivots, and `P05.02.d` retains physical joint low-jet persistence of signs, speeds, ratio endpoints, roots and phase data. This candidate uses the conditional AH13 chart at that externally nominated angle and proves the physical rank equation for an entire moving material/chart product using the AH32 identification. It does not reproduce either original construction. Equality with a *separately prescribed* phase chart or a separately elected `Ψ` would require an actual transition or identification; this statement asserts reference equality with its one returned AH13 chart. The B03 determinant handoff additionally requires the Hessian in a fixed full physical frame and two independent angle parameters. Here `Q` is arbitrary and is chosen after the first anchor and the entire chart/guard. A later upstream caller can set it to its normalized full Hessian on another broad host.

The immutable source read at `88af3ffbaa769c14b3eee9bdd64b9d1f458633aa` verified AH13 mixed hosts `2d91966d7da24f381206be4fab73c52b37342730`, AH8a `e200c136ec0f7cb6410ce63351e8cdfb1f60aeea`, AH29 `b51462fcc9d3a1578d0265def4c096f47bead41e`, AH32 `bff9fc7e556cd813e5d49913442c70f8398b6e60`, AH33 `8717b88188ea7e229ed2067fed0105ba8677ab53`, and the original blueprint `59332a953d3320deb921f4e890d99cf8985f8fcd`. AH36 and AH37 production paths both returned 404 at this immutable revision. Issue 1 has 488 comments through `7447543429` at this planning read. AH36's author, independent and canonical gates were reported complete. AH37 has a proposed DAG and no published production at this planning read. Root's fresh claim review, release verification and formal registration precede any production of this candidate.

## Phase 1 revision

The initially reviewed proposal has SHA256 `d4c3f46e1c60fedc5daba86f5c0f87ac3cdeccc94c36a1eb231b62db5a70d064`. This revision inserts the single shared-open-set accumulation conjunct immediately after `0 ∈ U₀`, and records its proof above. The input list, witness order and supplied elected mark in the subsequent universal branch are identical. The topological source at Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679` has Git blob `664a41d5be85fe2ca5e3b8b8e5ab2c71b4f61cc6`.


## Public readout evidence, reviewed before the first compiler invocation

After registration `7448012862`, the first author draft existed but no AH38
Lean or Lake command had run. Root reviewed the next public consumer
`exists_native_radial_readout_on_reference_guard` (AH34). The previous
output hid the analyticity of its existentially chosen readout. The
stronger header above now returns `AnalyticAt ℝ Ψ θ` immediately after
`(H z₀).val = θ`, before any prescribed metric or marking map is given.
It follows from the second component of AH13's `hreg z₀ hz₀`, rewritten
by that exact center identity. The inputs, every old output and their
quantifier order are unchanged.

The original proof, reuse and independent audit agents each checked the
full AH34 application. Set its `σ₀ z := (H z).val`, `C := B p₀` and both
its `U` and `V₀` to the returned material neighborhood. The required
material inclusion is `U ⊆ U ∩ P'`, obtained from the identity inclusion
and the existing `U ⊆ O ∩ P'`. Its center/reference/readout facts are
exact components of the current output. AH34 itself supplies its smaller
analytic readout neighborhood and closed guard, so no additional
analytic-on-neighborhood output is required here. All its remaining
instances come from the same finite ordinary model and `hr`.

The previous DAG `2b1fed5acf79a96eea44f304481df4115785636c1e84ad47dd2b42e03b79e2d5`,
first phase-1 receipt and uncompiled draft/query are preserved under
`Logs/`. This is an explicit conclusion strengthening before compilation.
Root's supplemental Issue registration precedes editing the production
header or running its first compiler command.
