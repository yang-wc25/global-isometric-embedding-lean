# H31. Fixed physical readings to the same smooth divisor reserve

This is a proposed single declaration, not a verified theorem. The prospective module is `FixedMaterialDivisorReserve.lean`. This design presupposes a successful H30 implementation with the signature proposed in `CROSSING_SPECTRAL_INPUT_PLAN.md`. The plan and this draft are not claims of upstream completion.

H19 is consumed at the call site. Its selected right sign is already encoded in `r₀`, with the original ordered left coordinates `a,c₀,c₁`. The supplied angular and frame germs concern these very witnesses. If the caller invoked H19 on separately named tables, it must identify both of those tables with the reference tables in the statement below, in the same order and normalization. No rank or independent-evaluation premise is needed after projecting H19's four crossing fields.

## Complete candidate signature

```lean
import CriticalEmbedding.NewBatch06.FixedMaterialSpectralInputs
import CriticalEmbedding.NewBatch06.CrossingSpectralInputs
import CriticalEmbedding.NewBatch06.PhysicalRootDivisors

noncomputable section
open Set Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

theorem exists_fixedMaterial_physical_shifted_divisor_reserve
    {P V S N T ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (Hmetric : S ≃L[ℝ] StrongDual ℝ S)
    (Bhat : S →L[ℝ] N) (Dshape : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (target : Basis κ ℝ T) (red : Bhat.ker →L[ℝ] T)
    (ξ₀ : StrongDual ℝ V) (r₀ : Fin 2 → StrongDual ℝ V)
    (a c₀ c₁ : κ → ℝ) (p₀ : P) (δ : ℝ) (hδ : 0 < δ)
    (ξ : P × ℝ → StrongDual ℝ V) (r : P × ℝ → Fin 2 → StrongDual ℝ V)
    (left : P × ℝ → Fin 2 → StrongDual ℝ Bhat.ker)
    (hjoint : ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)), ContDiffAt ℝ ∞ ξ z ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) z) ∧
      ∀ h, ContDiffAt ℝ ∞ (fun y => left y h) z)
    (hcentral :
      let row (v : κ → ℝ) : StrongDual ℝ Bhat.ker :=
        (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
      ∀ᶠ s in 𝓝 (0 : ℝ), ξ (p₀, s) = ξ₀ ∧ r (p₀, s) = r₀ ∧
        left (p₀, s) = ![row a, row (c₀ + s • c₁)]) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q (u : StrongDual ℝ Bhat.ker) : S :=
      ((InnerProductSpace.toDual ℝ Bhat.ker).symm u : Bhat.ker)
    let pos (β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      (e.coord i) (A β (Q u))
    let cov (angle β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      metricRowCoefficient Hmetric Bhat (mixedStressCovector j angle β)
        (Dshape (e i) (Q u))
    let rowRef (k : κ) : StrongDual ℝ Bhat.ker :=
      (target.coord k).toContinuousLinearMap.comp red
    let Xref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => pos (r₀ ν) (rowRef k) i
    let Fref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => cov ξ₀ (r₀ ν) (rowRef k) i
    let X₀ := columnsOfRealImag (Xref 0) (Xref 1)
    let F₀ := columnsOfRealImag (Fref 0) (Fref 1)
    let Xraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => pos (r z ν) (left z h) i
    let Fraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => cov (ξ z) (r z ν) (left z h) i
    let X (z : P × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
      Fintype.linearCombination ℝ (Xraw z)
    let F (z : P × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
      Fintype.linearCombination ℝ (Fraw z)
    let b (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
    (0 < physicalRealForm X₀ F₀ a a ∧
      0 < physicalRealForm X₀ F₀ c₀ c₀ ∧ physicalRealForm X₀ F₀ a c₀ = 0 ∧
      ∀ s : ℝ, physicalCompatibilityRealForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
        physicalCompatibilityImagForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
        physicalImagForm X₀ F₀ a (c₀ + s • c₁) = s) →
    ∃ q : ℚ, ∃ l t₀ r μ : ℝ,
      0 < l ∧ l < t₀ ∧ t₀ < r ∧ r < δ ∧ 0 < μ ∧
      ∃ g : P × ℝ → ℂ, ∃ H : P × ℝ → Matrix ι ι ℂ, g (p₀, t₀) = 0 ∧
        (∀ᶠ w : (P × ℝ) × ℂ in 𝓝 ((p₀, t₀), 0), physicalCompatibilityCurve
          (physicalRightColumns (X w.1) b) (physicalRightColumns (F w.1) b) w.2 = 0 ↔
            g w.1 = w.2) ∧
        let U := fun y => rightChartColumns (physicalRightColumns (X y) b) (g y)
        let V := fun y => rightChartColumns (physicalRightColumns (F y) b) (g y)
        let Z := fun y => sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
        let actual := fun y => spectralRatio (gramCross (Z y)) (gramDet (Z y))
        let plane := planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀ c₁
        (fun s => actual (p₀, s)) =ᶠ[𝓝 t₀] plane ∧ actual (p₀, t₀) = quadraticSurd q ∧
        ∃ L R η c C ρ ε : ℝ, ∃ τ : P → ℝ, l < L ∧ L < t₀ ∧ t₀ < R ∧ R < r ∧ 0 < η ∧
          0 < c ∧ c < C ∧ 0 < ρ ∧ 0 < ε ∧
          (∀ j : ℕ, 0 < j → ∀ i : ℤ,
            ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * quadraticSurd q - (i : ℝ)|) ∧
          τ p₀ = t₀ ∧ ∀ p : P, dist p p₀ ≤ ρ →
            ContDiffAt ℝ ∞ τ p ∧ actual (p, L) + η < quadraticSurd q ∧
            quadraticSurd q + η < actual (p, R) ∧
            (∀ s ∈ Icc L R,
              let y := (p, s)
              let T := phaseRowGram (U y) (V y)
              let pos := spectralPlus (gramCross (Z y)) (gramDet (Z y))
              let neg := spectralMinus (gramCross (Z y)) (gramDet (Z y))
              (μ / 2 < deriv (fun u => actual (p, u)) s ∧ ContDiffAt ℝ ∞ actual y ∧
                ContDiffAt ℝ ∞ g y ∧ ‖g y‖ < 1 ∧ ContDiffAt ℝ ∞ U y ∧ ContDiffAt ℝ ∞ V y ∧
                phaseCompatibilityMatrix (U y) (V y) = 0 ∧ ContDiffAt ℝ ∞ H y ∧
                (H y).transpose = H y ∧ H y * U y = V y ∧ (phaseImaginaryWeight (H y)).PosDef ∧
                LinearIndependent ℂ (U y).col ∧ T.PosDef ∧ twoColumnGram (Z y) = T ∧
                0 < T.det.re ∧ 0 < pos ∧ neg < 0 ∧
                (pos : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z y)) ∧
                (neg : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z y)) ∧
                pos / |neg| = spectralRatio (T 0 1).im T.det.re ∧ 0 < pos / |neg|) ∧
                c < pos ∧ pos < C ∧ c < |neg| ∧ |neg| < C) ∧
            τ p ∈ Ioo L R ∧ actual (p, τ p) = quadraticSurd q ∧
              (∀ s ∈ Icc L R, actual (p, s) = quadraticSurd q ↔ s = τ p) ∧
              (∀ s ∈ Icc L R, |s - τ p| ≤ |actual (p, s) - quadraticSurd q| / (μ / 2)) ∧
              let pos := spectralPlus (gramCross (Z (p, τ p))) (gramDet (Z (p, τ p)))
              let neg := spectralMinus (gramCross (Z (p, τ p))) (gramDet (Z (p, τ p)))
              ∀ u v : ℕ,
                c * ε / ((u : ℝ) + 1) ^ 2 ≤
                  |((u : ℝ) + 1) * pos + ((v : ℝ) + 1) * neg| ∧
                0 < |((u : ℝ) + 1) * pos + ((v : ℝ) + 1) * neg|

end CriticalEmbedding.NewBatch06
```

## Proof dependencies and witness order

1. Apply `fixedMaterial_spectral_input_germs` once with the primitive data, center time zero and the two genuine input germs. It supplies H30's three local hypotheses about the actual maps `X,F` and their joint central restriction to `X₀,F₀`. All reference matrices and bundled maps in the declaration are the same let-expressions as H29. The local coefficient pair `b ν = Pi.single ν 1` labels the readings of the already signed geometric `r₀ ν`. It is not another physical right-pair election.
2. Apply `exists_spectral_inputs_of_physical_crossing` once, passing those same maps and matrices, the four fields of the complete supplied certificate, and the caller's original `δ,hδ`. Destructure its result as `q,l,t₀,r,μ,hl,hlt,htr,hδr,hμ,hX,hF,hmatch,hzero,hbase,him,hfloor,hcenter`. H30 alone chooses q and the positive interior base time t₀, inside the original radius. No independent call to a bracket or a simple-root theorem is required here.
3. Apply `exists_uniform_physical_shifted_divisor_reserve` once to `X F b p₀ X₀ F₀ a c₀ c₁ q`, then `hlt htr hμ hX hF hmatch hzero hbase him hfloor hcenter`. Prepend only H30's witness list and `hl,hlt,htr,hδr,hμ` to its complete result. Thus the exact target is the same `quadraticSurd q` at t₀ and at every moving hitting time; all phase, Gram, spectrum, closed-ball, uniqueness, inverse and shifted-divisor statements concern this one g,H,τ. The shifted bound applies at τ(p). All H24 conclusions, including its full closed time interval around the center and the strict signed-partial floor, are displayed. The complete parameter space is precisely H24's existing hypothesis; H29/H30 alone do not require it.
4. Reuse H19 with the original supplied maps and input pair, or use the completed fixed-frame certificate already selected by a geometric call site. Apply H31 to those witnesses. A second invocation of H19 inside H31 would select another existential frame while `r,left,hjoint,hcentral` are fixed. Quantifying over arbitrary frame-producing geometries would impose an unjustified condition. No new record, standalone wrapper for H24, or duplicate spectral proof is needed.

## Published opening coverage and unfilled geometric inputs

At public main `e02599d0e33b32fe7399238ca1b99d7d8a25ff26`, a recursive Git tree check returned 7,709 entries with `truncated=false`. Its original `SignedPencils/P04` directory had 21 entries. It contained the public generic `SchurFamilyLift.lean`; `ElectedOperatorOpening.lean`, `OperatorOpeningFrames.lean` and `MarkedSchurFrame.lean` were absent from the full tree. The generic Schur lift does not identify the actual angular pencil and its elected physical rows. [Pinned public directory](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/e02599d0e33b32fe7399238ca1b99d7d8a25ff26/CriticalEmbedding/SignedPencils/P04)

The original working-tree declaration `SignedPencils.P04.exists_elected_full_operator_opening` accepts the selected frame and the transverse Schur residual, returns `ψ(0,s)=0`, and provides joint smoothness of the actual right and left lifts near every base time, including zero. The original `schur_frame_lifts_at_reference` identifies the graph and reduction at the reference operator. The geometric caller must still specialize the opening to `mixedStressRieszPencil` under its transversality hypotheses, attach the angular chart to ψ, use the same material point, row basis and ordered right sign, and identify external election tables with the computed ones. The roles of the two spaces differ: the right reference vectors are the actual covectors `r₀`, while `Pi.single ν 1` only selects the corresponding real matrix after the two actual readings have been bundled. Positivity and surjectivity of the row metric/shape and right nullity are used upstream for interpreting the coefficient as the true material derivative, not as additional algebraic premises of this conditional aggregation.

H30 can use `physicalCompatibility_simple_root` after matching the right complexification on the open subinterval and obtaining `im T₀₁=s>0` from `phaseRowGram_realPair_eq_block`. It suffices to pull the germs of the smoothness neighborhoods back along the continuous map `s ↦ (p₀,s)` before selecting the smaller radius. This prevents transferring mere pointwise smoothness to a neighborhood without evidence.


## Phase-one freeze before source creation

Root and the existing independent audit checked this complete declaration.
The declaration has 6478 UTF-8 bytes, SHA256
b01bffad0ff2e0d05240dd25c30e0df31dc7956d57ed853e9d36765f05a69e79.
After whitespace normalization its entire computed-table block agrees
with H29, and its full conclusion beginning at the g witness agrees with
H24. The same complete parameter-space assumption is explicit.
Fresh main 11083a2da31f38a2bfd40eb43c0009b0eda7e1db: 1561 external
source/docs/control files verified, 427 published owned files unchanged;
404 Issue comments read through 7445389020. The original proof direct
agent owns the single new source; original audit owns its check/evidence.
No production file exists at this freeze and this is not a compiled result.
