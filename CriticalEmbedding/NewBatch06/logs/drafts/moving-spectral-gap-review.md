# Moving material and the three initial spectral inputs

For a fixed material mark, H29 and H31 already cover the two actual right readings on an opening. A varying material mark belongs in the parameter of H27. H27 gives the joint regularity of the four actual matrices, including their material partial derivative. H26 gives the central equality for a single prescribed reference pencil and its material derivative. When the material data on the central time line reduce to one such reference, apply H26 **once on that line**. Together with two single-coordinate evaluations this suffices for H30 and H24. The general H27 hypotheses alone have no such central identification. [H26](../../FixedMaterialCentral.lean) · [H27](../../MovingMaterialReadings.lean) · [H29](../../FixedMaterialSpectralInputs.lean) · [H30](../../CrossingSpectralInputs.lean) · [H31](../../FixedMaterialDivisorReserve.lean)

## Material and angular parameters in the manuscript

The physical covector is differentiated in a material direction with both pencil covectors frozen, in the same chart used for the phase (lines 1927–1931). The successful group and its frames continue on a neighborhood of the marked data (1950). The chosen left plane varies in its time coordinate and the ordinary opening varies the angular label (1952–1954). The Gaussian ratio and its interval persist under perturbations of the physical jets and their first material derivative (1956–1965). The installation uses the common family over material point, pulse and torus, with a single elected section (1971–1993). These are distinct parameter roles. A fixed-material proof can cover the angular opening, while the later perturbation step needs control of the actual varying material jets. This observation does not identify a particular Schur lift or assert that its central germs have already been constructed. Verified manuscript blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. [Manuscript, signed pencils](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1927) · [Installation](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1971)

H31 takes one `Bhat`, `Hmetric`, `Dshape`, basis `e` and representation `j`, fixed as `(p,t)` varies. Enlarging its parameter type leaves those values fixed. H27 takes ambient sections `Q` in one trivialization and evaluates the true `fderiv ℝ (fun x => B (z,x)) (m z)` at each `z`. H26 takes left functionals in one reference kernel. Its output uses a fixed complex pair of reference tables throughout a time germ. If its reference shape, material derivative, or target reduction is chosen afresh at each time, it gives a family of reference tables, which is insufficient for H30's single `X₀,F₀`.

Even fixing the value of the row along the central mark need not fix its material derivative. In material coordinates one may take a reference surjection `B*` and the smooth family `B((p₀,s),x) = B* + (1+s) ℓ(x) L` at mark zero, for a material covector `ℓ` and a row perturbation `L`. Its value there is always `B*`, while the material derivative on `k` is `(1+s) ℓ(k) L`. A right reading whose coefficient detects `L Q` can therefore change. Joint smoothness by itself gives no exact central identity.

## Direct specialization and a general conditional interface

When the original material family is explicitly `B ((p,t),x) = Bext (p,x)`, `m (p,t) = mext p`, `H (p,t) = Hext p`, compute all reference values at `p₀`. The central material identifications reduce by definition. Given the three central angle/right/stress germs of the *same* opening, use H27 on the full chart, H26 once on the central slice and H30 with the resulting germs. A general theorem about the existence of an opening or a second full spectral-reserve theorem would add nothing to this argument.

For an uncurried family whose central identifications are propositional, the following is the smallest useful standalone output: exactly H30's three germs at time zero. This is a candidate contract for a future integration check. There is no production claim here. The assumptions refer only to primitive fields, the material first jet and the fixed reference left rows. The displayed common metric is a sufficient direct identification. If a caller has an actual right-null certificate on the same central row, `metricRowCoefficient_independent` also permits changing the positive metric on that row using the annihilation of its kernel. [CovectorReading.lean](../../../Foundations/Phase1/CovectorReading.lean#L52)

```lean
open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem movingMaterial_spectral_input_germs
    {P V S N T ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (e : Basis ι ℝ V)
    (p₀ : P) (O : Set (P × ℝ)) (hO : IsOpen O) (hz₀ : (p₀, (0 : ℝ)) ∈ O)
    (m : P × ℝ → V) (B : (P × ℝ) × V → S →L[ℝ] N)
    (H : P × ℝ → S ≃L[ℝ] StrongDual ℝ S)
    (ξ : P × ℝ → StrongDual ℝ V) (r : P × ℝ → Fin 2 → StrongDual ℝ V)
    (Q : P × ℝ → Fin 2 → S)
    (target : Basis κ ℝ T)
    (red : (B ((p₀, (0 : ℝ)), m (p₀, 0))).ker →L[ℝ] T)
    (ξ₀ : StrongDual ℝ V) (r₀ : Fin 2 → StrongDual ℝ V) (a c₀ c₁ : κ → ℝ)
    (hm : ContDiffOn ℝ ∞ m O)
    (hB : ∀ z ∈ O, ContDiffAt ℝ ∞ B (z, m z))
    (hH : ContDiffOn ℝ ∞ (fun z => (H z).toContinuousLinearMap) O)
    (hpos : ∀ z ∈ O, ∀ q : S, q ≠ 0 → 0 < H z q q)
    (hsurj : ∀ z ∈ O, Function.Surjective (B (z, m z)))
    (hξ : ContDiffOn ℝ ∞ ξ O)
    (hr : ∀ ν, ContDiffOn ℝ ∞ (fun z => r z ν) O)
    (hQ : ∀ h, ContDiffOn ℝ ∞ (fun z => Q z h) O)
    (hcentral :
      let z₀ := (p₀, (0 : ℝ))
      let B₀ := B (z₀, m z₀)
      let D (z : P × ℝ) := fderiv ℝ (fun x : V => B (z,x)) (m z)
      let sharp (u : StrongDual ℝ B₀.ker) : S :=
        ((InnerProductSpace.toDual ℝ B₀.ker).symm u : B₀.ker)
      let row (v : κ → ℝ) : StrongDual ℝ B₀.ker :=
        (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
      ∀ᶠ s in 𝓝 (0 : ℝ),
        let z := (p₀,s)
        B (z, m z) = B₀ ∧ D z = D z₀ ∧ H z = H z₀ ∧
        ξ z = ξ₀ ∧ r z = r₀ ∧ ∀ h : Fin 2, Q z h = sharp (![row a, row (c₀ + s • c₁)] h)) :
    let z₀ := (p₀, (0 : ℝ))
    let Bz (z : P × ℝ) := B (z, m z)
    let D (z : P × ℝ) := fderiv ℝ (fun x : V => B (z,x)) (m z)
    let B₀ := Bz z₀
    let sharp (u : StrongDual ℝ B₀.ker) : S :=
      ((InnerProductSpace.toDual ℝ B₀.ker).symm u : B₀.ker)
    let ref (k : κ) : S := sharp ((target.coord k).toContinuousLinearMap.comp red)
    let A := contractionKernelCovectorOperator j.toLinearMap
    let pos (β : StrongDual ℝ V) (q : S) (i : ι) : ℝ := (e.coord i) (A β q)
    let cov (z : P × ℝ) (angle β : StrongDual ℝ V) (q : S) (i : ι) : ℝ :=
      metricRowCoefficient (H z) (Bz z) (mixedStressCovector j angle β) (D z (e i) q)
    let Xref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => pos (r₀ ν) (ref k) i
    let Fref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => cov z₀ ξ₀ (r₀ ν) (ref k) i
    let X₀ := columnsOfRealImag (Xref 0) (Xref 1)
    let F₀ := columnsOfRealImag (Fref 0) (Fref 1)
    let Xraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => pos (r z ν) (Q z h) i
    let Fraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => cov z (ξ z) (r z ν) (Q z h) i
    let X (z : P × ℝ) := Fintype.linearCombination ℝ (Xraw z)
    let F (z : P × ℝ) := Fintype.linearCombination ℝ (Fraw z)
    let b (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
    (∀ ν : Fin 2, ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun y => X y (b ν)) z) ∧
      (∀ ν : Fin 2, ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun y => F y (b ν)) z) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        physicalRightColumns (X (p₀,s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
        physicalRightColumns (F (p₀,s)) b = F₀ * realPairColumns a (c₀ + s • c₁))
```

A primitive way to discharge the two jet equalities is equality of the central mark with its value at zero and equality as germs of `x ↦ B ((p₀,s),x)` and `x ↦ B ((p₀,0),x)` at that mark. `Filter.EventuallyEq.eq_of_nhds` and `Filter.EventuallyEq.fderiv_eq` then identify the row and its actual material derivative. The contract also permits different material marks in a common chart when the evaluated jets themselves agree. It imposes no constancy of the jet away from the central slice. A changing material basis or stress trivialization must first be pulled back to the same `e,j` used in both sets of readings.

## Lean assembly and ownership

1. Apply `contDiffOn_moving_material_readings` once on `O`. Openness and `hz₀` turn its two `ContDiffOn` results into joint germs at `z₀`. For each coefficient vector `b ν` use `Fintype.linearCombination_apply_single` and `one_smul`, as in H29. The actual four matrices and their derivatives are outputs of this computation.
2. Apply `fixedMaterial_central_readings_eq_reference_pair` once at zero with reference shape `B₀`, derivative `D z₀`, metric `H z₀`, angle `ξ₀`, right pair `r₀` and the actual `target,red`. Feed it the constant angle and right pair and the explicit row pair `fun s => ![row a, row (c₀+s • c₁)]`, whose central hypothesis holds by reflexivity. Rewrite its two output matrices by the six primitive central identities. The ambient `Q` occurs outside the dependent kernel type, so no transport between the moving kernels is required.
3. Apply `exists_spectral_inputs_of_physical_crossing` with the computed `X₀,F₀` and the four crossing fields on those same matrices and ordered frame. Its selected target and interval then supply H24 on the same moving family. Neither H30 nor the moving-germ assembly requires `CompleteSpace P`; the final H24 call retains that requirement. Do not rerun the crossing election on independently chosen tables.

The possible integration leaf above consists of one H27 application, one H26 application, two scalar-coordinate evaluations and finite rewrites of the central primitives. It reuses H30 at the consumer and entails no new material differentiation, Schur opening, Gaussian construction, or choice of frame. The production decision depends on the original family's actual presentation and its ability to supply the displayed central identifications. This document is a source-level design review only.
