import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain
import CriticalEmbedding.Convergence.ErrorTransferJets

/-!
# Homogeneous stage-2 normal cancellation of stage-3 `ker(II_F)` forcing

In critical dimension `criticalDim n = n (n + 1) / 2`, normal vector fields have dimension
`n (n - 1) / 2`, so `NormalMeanReading` annihilates the `n`-dimensional kernel `ker(II_F)`.
At stage 3 (`i = 3`, quartic forcing `-(cross(A, C) + g(B))`), `g(B)` has a nonzero `ker(II_F)`
zero-frequency component that no purely normal `D_4.mean` can absorb.

This module formalizes the exact homogeneous stage-2 normal cancellation mechanism:

1. **Exact normal pointwise-scaling identity (`metricCrossTerm_pointwise_smul_of_normal`,
   `linearStrain_pointwise_smul_of_normal`)**: if `P : M → Y` is pointwise orthogonal to `dF(TM)`,
   then for ANY smooth scalar function `α : M → ℝ`,
   `linearStrain σ F (fun x ↦ α x • P x) = α • linearStrain σ F P`
   identically — **with ZERO derivative loss on `α`**.
2. **Exact `QuarticWeight` homogeneous superposition (`appendWeight`,
   `quarticWeightPrices_append_homogeneous`)**: appending ANY stage-`i` homogeneous solution
   `H_hom` (`QuarticWeightPrices i 0 H_hom ... K₂ L₂`) to a stage-`i` solution `C`
   (`QuarticWeightPrices i H C ... K₁ L₁`) produces a stage-`i` solution `C.append H_hom`
   at price `(K₁ + K₂, L₁ + L₂)`.
3. **Stage-0 → Stage-2 homogeneous normal promotion (`scaleModesConst`,
   `quarticWeightPrices_stage2_of_stage0_scaleConst`)**: multiplying each oscillatory mode `j`
   of a stage-0 primary `A` (`QuarticWeightPrices 0 0 A ... K₀ L₀`, `A.mean = 0`) by ANY signed
   constant `c j : ℝ` with `|c j| ≤ M * v^(-3)` and `M * h * v^(-3) ≤ 1` automatically satisfies
   `QuarticWeightPrices 2 0 (scaleModesConst A c) ... (B₀ * K₀) L₀` at stage 2 (`|√h|^3 = h^(3/2)`).
4. **Exact stage-3 forcing & zero-frequency `formalMean` shift (`quarticFourthForcing_append`,
   `formalMean_stage3_shift_of_scaleModesConst`)**: appending `H_hom = scaleModesConst U c` to
   stage 2 (`Z`) shifts `quarticFourthForcing` by `-metricCrossTerm U.field H_hom.field`, and for
   any `U` with `U.weight.mean = 0` and injective `U.label` (in particular every
   `PhysicalBand.total family s`), shifts the stage-3 zero-frequency `formalMean` by the exact
   signed linear combination `-∑ j, c j * (⟪dU_j^re u, dU_j^re v⟫ + ⟪dU_j^im u, dU_j^im v⟫)` —
   spanning all of `Sym² T*M` (including `ker(II_F)`) with arbitrary sign.
-/

noncomputable section

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace

namespace CriticalEmbedding.Convergence.NeonHomogeneousCancel

open Endpoint Installation Correction.Phase1 Smoothing

section NormalPointwiseScaling

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
/-- **Exact normal pointwise-scaling identity for `metricCrossTerm`.**
If `P (e.symm z)` is orthogonal to `dF(T M)` at `z ∈ e.target`, then multiplying `P` by ANY
smooth scalar function `α : M → ℝ` simply multiplies `metricCrossTerm F P` by `α (e.symm z)`,
with zero `dα` derivative contribution. -/
theorem metricCrossTerm_pointwise_smul_of_normal
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (F P : M → Y) (hF : ContMDiff IM IY ∞ F) (hP : ContMDiff IM IY ∞ P)
    (α : M → ℝ) (hα : ContMDiff IM 𝓘(ℝ, ℝ) ∞ α)
    {z : X} (hz : z ∈ e.target)
    (hnorm : ∀ w : X, ⟪fderiv ℝ (F ∘ (e.symm : X → M)) z w, P (e.symm z)⟫ = 0)
    (u v : X) :
    chartBilinCoefficient e (metricCrossTerm (I := IM) F (fun x ↦ α x • P x)) u v z =
      α (e.symm z) * chartBilinCoefficient e (metricCrossTerm (I := IM) F P) u v z := by
  have hαP : ContMDiff IM IY ∞ (fun x ↦ α x • P x) := hα.smul hP
  have eqL := metricCrossTerm_chart_eqOn e he F (fun x ↦ α x • P x) hF hαP u v hz
  have eqR := metricCrossTerm_chart_eqOn e he F P hF hP u v hz
  have hαc : DifferentiableAt ℝ (α ∘ (e.symm : X → M)) z :=
    ((hα.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).differentiableWithinAt
      (by simp) |>.differentiableAt (e.open_target.mem_nhds hz)
  have hPc : DifferentiableAt ℝ (P ∘ (e.symm : X → M)) z :=
    ((hP.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).differentiableWithinAt
      (by simp) |>.differentiableAt (e.open_target.mem_nhds hz)
  have hderiv (w : X) :
      fderiv ℝ ((fun x ↦ α x • P x) ∘ (e.symm : X → M)) z w =
        α (e.symm z) • fderiv ℝ (P ∘ (e.symm : X → M)) z w +
          (fderiv ℝ (α ∘ (e.symm : X → M)) z w) • P (e.symm z) := by
    have hsm := HasFDerivAt.smul hαc.hasFDerivAt hPc.hasFDerivAt
    have heq : fderiv ℝ ((fun x ↦ α x • P x) ∘ (e.symm : X → M)) z =
        α (e.symm z) • fderiv ℝ (P ∘ (e.symm : X → M)) z +
          (fderiv ℝ (α ∘ (e.symm : X → M)) z).smulRight (P (e.symm z)) := hsm.fderiv
    rw [heq]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [eqL, eqR]
  dsimp only
  rw [hderiv u, hderiv v]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have h1 : ⟪fderiv ℝ (F ∘ (e.symm : X → M)) z u, P (e.symm z)⟫ = 0 := hnorm u
  have h2 : ⟪P (e.symm z), fderiv ℝ (F ∘ (e.symm : X → M)) z v⟫ = 0 := by
    rw [real_inner_comm]; exact hnorm v
  rw [h1, h2]
  ring

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
/-- **Exact normal pointwise-scaling identity for `linearStrain`.**
No `dα` term appears when `P` is pointwise normal to `F`. -/
theorem linearStrain_pointwise_smul_of_normal
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (σ : ℝ) (F P : M → Y) (hF : ContMDiff IM IY ∞ F) (hP : ContMDiff IM IY ∞ P)
    (α : M → ℝ) (hα : ContMDiff IM 𝓘(ℝ, ℝ) ∞ α)
    {z : X} (hz : z ∈ e.target)
    (hnorm : ∀ w : X, ⟪fderiv ℝ (F ∘ (e.symm : X → M)) z w, P (e.symm z)⟫ = 0)
    (u v : X) :
    quarticPacketComponent e u v (linearStrain (I := IM) σ F (fun x ↦ α x • P x)) z =
      α (e.symm z) * quarticPacketComponent e u v (linearStrain (I := IM) σ F P) z := by
  change σ⁻¹ * chartBilinCoefficient e (metricCrossTerm (I := IM) F (fun x ↦ α x • P x)) u v z =
    α (e.symm z) * (σ⁻¹ * chartBilinCoefficient e (metricCrossTerm (I := IM) F P) u v z)
  rw [metricCrossTerm_pointwise_smul_of_normal e he F P hF hP α hα hz hnorm u v]
  ring

/-- Constant scaling of `deriv (fun t ↦ inducedMetric (F + t • (c • P))) 0` (holds for any `P`). -/
theorem quartic_path_deriv_const_smul
    (F P : M → Y) (hF : ContMDiff IM IY ∞ F) (hP : ContMDiff IM IY ∞ P)
    (c : ℝ) (e : OpenPartialHomeomorph M X) (u v z : X) :
    deriv (fun t : ℝ ↦ quarticPacketComponent e u v
      (inducedMetric (I := IM) (fun x ↦ F x + t • (c • P x))) z) 0 =
      c * deriv (fun t : ℝ ↦ quarticPacketComponent e u v
        (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) z) 0 := by
  have hcP : ContMDiff IM IY ∞ (fun x ↦ c • P x) :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ c • y) from contDiff_id.const_smul c).contMDiff.comp hP
  have h1 := deriv_actual_metric_path F (fun x ↦ c • P x) hF hcP (e.symm z)
    (inverseChartTangent e z u) (inverseChartTangent e z v)
  have h2 := deriv_actual_metric_path F P hF hP (e.symm z)
    (inverseChartTangent e z u) (inverseChartTangent e z v)
  change deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun x ↦ F x + t • (c • P x)) (e.symm z)
      (inverseChartTangent e z u) (inverseChartTangent e z v)) 0 =
    c * deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun x ↦ F x + t • P x) (e.symm z)
      (inverseChartTangent e z u) (inverseChartTangent e z v)) 0
  rw [h1, h2]
  have hvel : actualVelocity (I := IM) (fun x ↦ c • P x) (e.symm z) =
      c • actualVelocity (I := IM) P (e.symm z) := by
    unfold actualVelocity
    exact ambientDerivative_const_rescale P hP c (e.symm z)
  change inner ℝ (actualVelocity (I := IM) F (e.symm z) (inverseChartTangent e z u))
        (actualVelocity (I := IM) (fun x ↦ c • P x) (e.symm z) (inverseChartTangent e z v)) +
      inner ℝ (actualVelocity (I := IM) (fun x ↦ c • P x) (e.symm z) (inverseChartTangent e z u))
        (actualVelocity (I := IM) F (e.symm z) (inverseChartTangent e z v)) =
    c * (inner ℝ (actualVelocity (I := IM) F (e.symm z) (inverseChartTangent e z u))
        (actualVelocity (I := IM) P (e.symm z) (inverseChartTangent e z v)) +
      inner ℝ (actualVelocity (I := IM) P (e.symm z) (inverseChartTangent e z u))
        (actualVelocity (I := IM) F (e.symm z) (inverseChartTangent e z v)))
  rw [hvel]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

end NormalPointwiseScaling

section HomogeneousWeightOperations

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Add means and concatenate oscillatory modes of two `QuarticWeight`s. -/
def appendWeight (A B : QuarticWeight n M) : QuarticWeight n M :=
  let J := Fin A.count ⊕ Fin B.count
  let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  { count := Fintype.card J
    mean := A.mean + B.mean
    realField := fun j ↦ Sum.elim A.realField B.realField (pick j)
    imagField := fun j ↦ Sum.elim A.imagField B.imagField (pick j)
    meanSmooth := A.meanSmooth.add B.meanSmooth
    realSmooth := fun j ↦ by
      cases hp : pick j with
      | inl a => simpa only [Sum.elim_inl] using A.realSmooth a
      | inr b => simpa only [Sum.elim_inr] using B.realSmooth b
    wavelength := fun j ↦ Sum.elim A.wavelength B.wavelength (pick j) }

/-- The total field of `A.append B` is literally `A.field + B.field`. -/
theorem appendWeight_field (A B : QuarticWeight n M) :
    (appendWeight A B).field = A.field + B.field := by
  let J := Fin A.count ⊕ Fin B.count
  let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  funext x
  simp only [QuarticWeight.field, Pi.add_apply, Finset.sum_apply, appendWeight]
  have hsum : (∑ j : Fin (Fintype.card J), (Sum.elim A.realField B.realField (pick j)) x) =
      (∑ a, A.realField a x) + (∑ b, B.realField b x) := by
    rw [pick.sum_comp (fun p : J ↦ (Sum.elim A.realField B.realField p) x)]
    simp only [J, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  change A.mean x + B.mean x +
      ∑ j : Fin (Fintype.card J), (Sum.elim A.realField B.realField (pick j)) x = _
  rw [hsum]
  abel

/-- Scale each oscillatory mode `j` of `A` by a signed real scalar `c j`, setting `mean = 0`. -/
def scaleModesConst (A : QuarticWeight n M) (c : Fin A.count → ℝ) :
    QuarticWeight n M where
  count := A.count
  mean := 0
  realField := fun j x ↦ c j • A.realField j x
  imagField := fun j x ↦ c j • A.imagField j x
  meanSmooth := contMDiff_const
  realSmooth := fun j ↦
    (show ContDiff ℝ ∞ (fun y : Y ↦ c j • y) from
      contDiff_id.const_smul (c j)).contMDiff.comp (A.realSmooth j)
  wavelength := A.wavelength

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem nativePacketBound_const_smul
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) (m : ℕ) {δ : ℝ}
    (c : ℝ) {f : M → Y} (hf : ContMDiff IM IY ∞ f) {P : ℝ}
    (hb : NativePacketBound e z m δ f P) :
    NativePacketBound e z m δ (fun x ↦ c • f x) (|c| * P) := by
  refine ⟨?_, ?_⟩
  · simpa only [norm_smul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hb.1 (abs_nonneg c)
  · intro j hj
    have reg : ContDiffWithinAt ℝ (j + 1 : ℕ) (f ∘ (e.symm : X → M)) e.target z :=
      ((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le (by simp)
    change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (c • (f ∘ (e.symm : X → M))) e.target z‖ ≤ |c| * P
    rw [iteratedFDerivWithin_const_smul_apply reg e.open_target.uniqueDiffOn hz,
      norm_smul, Real.norm_eq_abs]
    calc
      δ ^ j * (|c| * ‖iteratedFDerivWithin ℝ (j + 1) (f ∘ (e.symm : X → M)) e.target z‖)
          = |c| * (δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (f ∘ (e.symm : X → M)) e.target z‖) := by ring
      _ ≤ |c| * P := mul_le_mul_of_nonneg_left (hb.2 j hj) (abs_nonneg c)

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem nativePacketBound_zero (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp, ?_⟩
  intro j _
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (fun _ : X ↦ (0 : Y)) e.target z‖ ≤ 0
  rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]
  simp

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem nativePacketBound_add_pub
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {f g : M → Y} (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g)
    {P R : ℝ} (hfP : NativePacketBound e z m δ f P) (hgR : NativePacketBound e z m δ g R) :
    NativePacketBound e z m δ (f + g) (P + R) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hfP.1 hgR.1), ?_⟩
  intro j hj
  have reg (u : M → Y) (hu : ContMDiff IM IY ∞ u) :
      ContDiffWithinAt ℝ (j + 1 : ℕ) (u ∘ (e.symm : X → M)) e.target z :=
    ((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le (by simp)
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1)
    ((f ∘ (e.symm : X → M)) + (g ∘ (e.symm : X → M))) e.target z‖ ≤ P + R
  rw [iteratedFDerivWithin_add_apply (reg f hf) (reg g hg) e.open_target.uniqueDiffOn hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ _)).trans
    (by rw [mul_add]; exact add_le_add (hfP.2 j hj) (hgR.2 j hj))

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem linearStrain_add_apply
    (σ : ℝ) (F P Q : M → Y)
    (hP : ContMDiff IM IY ∞ P) (hQ : ContMDiff IM IY ∞ Q)
    (e : OpenPartialHomeomorph M X) (u v y : X) :
    quarticPacketComponent e u v (linearStrain (I := IM) σ F (P + Q)) y =
      quarticPacketComponent e u v (linearStrain (I := IM) σ F P) y +
        quarticPacketComponent e u v (linearStrain (I := IM) σ F Q) y := by
  have hvel : actualVelocity (I := IM) (P + Q) (e.symm y) =
      actualVelocity (I := IM) P (e.symm y) + actualVelocity (I := IM) Q (e.symm y) := by
    unfold actualVelocity
    exact ambientDerivative_add P Q hP hQ (e.symm y)
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y u))
        (actualVelocity (I := IM) (P + Q) (e.symm y) (inverseChartTangent e y v)) +
      inner ℝ (actualVelocity (I := IM) (P + Q) (e.symm y) (inverseChartTangent e y u))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y v))) =
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y u))
        (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y v)) +
      inner ℝ (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y u))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y v))) +
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y u))
        (actualVelocity (I := IM) Q (e.symm y) (inverseChartTangent e y v)) +
      inner ℝ (actualVelocity (I := IM) Q (e.symm y) (inverseChartTangent e y u))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y v)))
  rw [hvel]
  simp only [add_apply, inner_add_left, inner_add_right]
  ring

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem linearStrain_zero_apply
    (σ : ℝ) (F : M → Y) (e : OpenPartialHomeomorph M X) (u v y : X) :
    quarticPacketComponent e u v (linearStrain (I := IM) σ F (0 : M → Y)) y = 0 := by
  have hvel : actualVelocity (I := IM) (0 : M → Y) (e.symm y) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change (tangentSpaceCastModel (𝓡 (criticalDim n)) (0 : Y))
      (mfderiv IM IY (fun _ : M ↦ (0 : Y)) (e.symm y) w) = 0
    rw [mfderiv_const]
    simp
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y u))
        (actualVelocity (I := IM) (0 : M → Y) (e.symm y) (inverseChartTangent e y v)) +
      inner ℝ (actualVelocity (I := IM) (0 : M → Y) (e.symm y) (inverseChartTangent e y u))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y v))) = 0
  rw [hvel]
  simp

/-- Superpose a `QuarticWeightSlot` for forcing `H` with a homogeneous `QuarticWeightSlot` for `0`. -/
def quarticWeightSlot_append_homogeneous
    {C H_hom : QuarticWeight n M} {H : Tensor} {F : M → Y}
    {σ δ : ℝ} (hδ : 0 ≤ δ) {e : OpenPartialHomeomorph M X} {a d z : X} {k : ℕ}
    {P₁ P₂ : ℝ}
    (s₁ : QuarticWeightSlot C H F σ δ e a d z k P₁)
    (s₂ : QuarticWeightSlot H_hom (0 : Tensor) F σ δ e a d z k P₂) :
    QuarticWeightSlot (appendWeight C H_hom) H F σ δ e a d z k (P₁ + P₂) := by
  let J := Fin C.count ⊕ Fin H_hom.count
  let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let W := s₁.window ∩ s₂.window
  have opW : IsOpen W := s₁.isOpen.inter s₂.isOpen
  have memW : z ∈ W := ⟨s₁.mem, s₂.mem⟩
  let car : Fin (Fintype.card J) → X → ℂ := fun j ↦ Sum.elim s₁.carrier s₂.carrier (pick j)
  let pri : Fin (Fintype.card J) → X → ℂ := fun j ↦ Sum.elim s₁.principal s₂.principal (pick j)
  let trn : Fin (Fintype.card J) → X → ℂ := fun j ↦ Sum.elim s₁.transport s₂.transport (pick j)
  let tfee : Fin (Fintype.card J) → ℝ := fun j ↦ Sum.elim s₁.transportFee s₂.transportFee (pick j)
  have hmeanEq : (fun y ↦ quarticPacketComponent e a d H y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F (appendWeight C H_hom).mean) y -
      ∑ j, (car j y * pri j y).re) =
      (fun y ↦ (quarticPacketComponent e a d H y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F C.mean) y -
          ∑ j, (s₁.carrier j y * s₁.principal j y).re) +
        (quarticPacketComponent e a d (0 : Tensor) y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F H_hom.mean) y -
          ∑ j, (s₂.carrier j y * s₂.principal j y).re)) := by
    funext y
    have hstr := linearStrain_add_apply σ F C.mean H_hom.mean C.meanSmooth H_hom.meanSmooth e a d y
    have hsum : (∑ j : Fin (Fintype.card J), (car j y * pri j y).re) =
        (∑ j, (s₁.carrier j y * s₁.principal j y).re) +
        (∑ j, (s₂.carrier j y * s₂.principal j y).re) := by
      dsimp only [car, pri]
      rw [pick.sum_comp (fun p : J ↦ (Sum.elim s₁.carrier s₂.carrier p y *
        Sum.elim s₁.principal s₂.principal p y).re)]
      simp only [J, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have h0 : quarticPacketComponent e a d (0 : Tensor) y = 0 := rfl
    change quarticPacketComponent e a d H y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F (C.mean + H_hom.mean)) y -
        ∑ j, (car j y * pri j y).re = _
    rw [hstr, hsum, h0]
    ring
  have reg₁ : ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d H y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F C.mean) y -
      ∑ j, (s₁.carrier j y * s₁.principal j y).re) W z :=
    s₁.meanRegular.mono Set.inter_subset_left
  have reg₂ : ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F H_hom.mean) y -
      ∑ j, (s₂.carrier j y * s₂.principal j y).re) W z :=
    s₂.meanRegular.mono Set.inter_subset_right
  refine ⟨W, opW, memW, car, pri, trn, ?_, ?_, s₁.meanFee + s₂.meanFee, tfee, ?_, ?_, ?_, ?_, ?_⟩
  · intro j y hy
    dsimp only [car]
    cases hp : pick j with
    | inl i => simpa only [Sum.elim_inl] using s₁.nonzero i y hy.1
    | inr i => simpa only [Sum.elim_inr] using s₂.nonzero i y hy.2
  · intro y hy j
    dsimp only [car, pri, trn, appendWeight]
    cases hp : pick j with
    | inl i => simpa only [Sum.elim_inl] using s₁.demodulated y hy.1 i
    | inr i => simpa only [Sum.elim_inr] using s₂.demodulated y hy.2 i
  · change ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d H y - quarticPacketComponent e a d (linearStrain (I := IM) σ F (appendWeight C H_hom).mean) y - ∑ j : Fin (Fintype.card J), (car j y * pri j y).re) W z
    rw [hmeanEq]; exact reg₁.add reg₂
  · intro j
    dsimp only [car, trn, appendWeight]
    cases hp : pick j with
    | inl i => simpa only [Sum.elim_inl] using (s₁.transportRegular i).mono Set.inter_subset_left
    | inr i => simpa only [Sum.elim_inr] using (s₂.transportRegular i).mono Set.inter_subset_right
  · let f₁ : X → ℝ := fun y ↦ quarticPacketComponent e a d H y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F C.mean) y -
        ∑ j, (s₁.carrier j y * s₁.principal j y).re
    let f₂ : X → ℝ := fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F H_hom.mean) y -
        ∑ j, (s₂.carrier j y * s₂.principal j y).re
    change δ ^ k * ‖iteratedFDerivWithin ℝ k (fun y ↦ quarticPacketComponent e a d H y - quarticPacketComponent e a d (linearStrain (I := IM) σ F (appendWeight C H_hom).mean) y - ∑ j : Fin (Fintype.card J), (car j y * pri j y).re) W z‖ ≤ s₁.meanFee + s₂.meanFee
    rw [hmeanEq]
    change δ ^ k * ‖iteratedFDerivWithin ℝ k (f₁ + f₂) W z‖ ≤ s₁.meanFee + s₂.meanFee
    rw [iteratedFDerivWithin_add_apply reg₁ reg₂ opW.uniqueDiffOn memW]
    have hb₁ : δ ^ k * ‖iteratedFDerivWithin ℝ k (fun y ↦ quarticPacketComponent e a d H y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F C.mean) y -
        ∑ j, (s₁.carrier j y * s₁.principal j y).re) W z‖ ≤ s₁.meanFee := by
      rw [iteratedFDerivWithin_of_isOpen k opW memW,
        ← iteratedFDerivWithin_of_isOpen k s₁.isOpen s₁.mem]
      exact s₁.meanBound
    have hb₂ : δ ^ k * ‖iteratedFDerivWithin ℝ k (fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F H_hom.mean) y -
        ∑ j, (s₂.carrier j y * s₂.principal j y).re) W z‖ ≤ s₂.meanFee := by
      rw [iteratedFDerivWithin_of_isOpen k opW memW,
        ← iteratedFDerivWithin_of_isOpen k s₂.isOpen s₂.mem]
      exact s₂.meanBound
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)).trans
      (by rw [mul_add]; exact add_le_add hb₁ hb₂)
  · intro j
    dsimp only [car, trn, tfee, appendWeight]
    cases hp : pick j with
    | inl i =>
      simp only [Sum.elim_inl]
      rw [iteratedFDerivWithin_of_isOpen k opW memW,
        ← iteratedFDerivWithin_of_isOpen k s₁.isOpen s₁.mem]
      exact s₁.transportBound i
    | inr i =>
      simp only [Sum.elim_inr]
      rw [iteratedFDerivWithin_of_isOpen k opW memW,
        ← iteratedFDerivWithin_of_isOpen k s₂.isOpen s₂.mem]
      exact s₂.transportBound i
  · have htsum : (∑ j : Fin (Fintype.card J), tfee j) =
        (∑ j, s₁.transportFee j) + (∑ j, s₂.transportFee j) := by
      dsimp only [tfee]
      rw [pick.sum_comp (Sum.elim s₁.transportFee s₂.transportFee)]
      simp only [J, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change s₁.meanFee + s₂.meanFee + (∑ j : Fin (Fintype.card J), tfee j) ≤ (P₁ + P₂) * (‖a‖ * ‖d‖)
    rw [htsum]
    linarith only [s₁.total, s₂.total]

/-- **Homogeneous superposition for `QuarticWeightPrices`.**
Appending a stage-`i` homogeneous solution `H_hom` (`QuarticWeightPrices i 0 H_hom`) to any
stage-`i` solution `C` (`QuarticWeightPrices i H C`) preserves the stage-`i` forcing `H` and
simply adds the movement and comparison constants `(K₁ + K₂, L₁ + L₂)`. -/
def quarticWeightPrices_append_homogeneous
    {i : Fin 4} {H : Tensor} {C H_hom : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {t σ h v K₁ L₁ K₂ L₂ : ℝ} (hv : 0 ≤ v)
    (p₁ : QuarticWeightPrices i H C F e z m t σ h v K₁ L₁)
    (p₂ : QuarticWeightPrices i (0 : Tensor) H_hom F e z m t σ h v K₂ L₂) :
    QuarticWeightPrices i H (appendWeight C H_hom) F e z m t σ h v (K₁ + K₂) (L₁ + L₂) := by
  let J := Fin C.count ⊕ Fin H_hom.count
  let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let pprice : Fin (Fintype.card J) → ℝ := fun j ↦ Sum.elim p₁.packetPrice p₂.packetPrice (pick j)
  refine ⟨p₁.meanPrice + p₂.meanPrice, pprice, fun k ↦ p₁.errorPrice k + p₂.errorPrice k,
    nativePacketBound_add_pub e he hz (m + 2) hv C.meanSmooth H_hom.meanSmooth p₁.mean p₂.mean,
    ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [pprice, appendWeight]
    cases hp : pick j with
    | inl a => simpa only [Sum.elim_inl] using p₁.packet a
    | inr b => simpa only [Sum.elim_inr] using p₂.packet b
  · have hpsum : (∑ j : Fin (Fintype.card J), pprice j) =
        (∑ a, p₁.packetPrice a) + (∑ b, p₂.packetPrice b) := by
      dsimp only [pprice]
      rw [pick.sum_comp (Sum.elim p₁.packetPrice p₂.packetPrice)]
      simp only [J, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change |t| ^ (i.val + 1) * (p₁.meanPrice + p₂.meanPrice + ∑ j : Fin (Fintype.card J), pprice j) ≤ _
    rw [hpsum]
    linarith only [p₁.degree, p₂.degree]
  · intro k hk
    linarith only [p₁.error k hk, p₂.error k hk]
  · intro k hk a d
    exact ⟨quarticWeightSlot_append_homogeneous hv (p₁.slot k hk a d).some (p₂.slot k hk a d).some⟩

/-- **Stage-0 → Stage-2 homogeneous promotion (`scaleModesConst`).**
Scaling each oscillatory mode `j` of a zero-mean stage-0 primary `A` (`QuarticWeightPrices 0 0 A`)
by ANY signed constant `c j : ℝ` with `|c j| ≤ M * v^(-3)` and `M * h * v^(-3) ≤ 1` automatically
produces a stage-2 homogeneous solution `QuarticWeightPrices 2 0 (scaleModesConst A c) ... (B₀ * K₀) L₀`,
with ZERO extra error factor when `A` has zero principal symbols (`∀ j y, principal j y = 0`)! -/
def quarticWeightPrices_stage2_of_stage0_scaleConst
    {A : QuarticWeight n M}
    (hImagSmooth : ∀ j, ContMDiff IM IY ∞ (A.imagField j))
    {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {σ h v K₀ L₀ B₀ : ℝ}
    (hh : 0 < h) (hv : 0 < v) (hB₀ : 0 ≤ B₀) (hL₀ : 0 ≤ L₀)
    (c : Fin A.count → ℝ)
    (hc : ∀ j, |c j| ≤ B₀ * v ^ (-3 : ℝ))
    (hBsmall : B₀ * h * v ^ (-3 : ℝ) ≤ 1)
    (p₀ : QuarticWeightPrices 0 (0 : Tensor) A F e z m (Real.sqrt h) σ h v K₀ L₀)
    (hpriZero : ∀ k (hk : k ≤ m) a d, ∀ y ∈ (p₀.slot k hk a d).some.window, ∀ j,
      (p₀.slot k hk a d).some.principal j y = 0) :
    QuarticWeightPrices 2 (0 : Tensor) (scaleModesConst A c) F e z m (Real.sqrt h) σ h v
      (B₀ * K₀) L₀ := by
  let S := B₀ * v ^ (-3 : ℝ)
  have hS : 0 ≤ S := mul_nonneg hB₀ (Real.rpow_nonneg hv.le _)
  have hsqrt : |Real.sqrt h| = Real.sqrt h := abs_of_nonneg (Real.sqrt_nonneg h)
  have hsq : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
  have hpnonneg (j : Fin A.count) : 0 ≤ p₀.packetPrice j :=
    (norm_nonneg _).trans (p₀.packet j).1
  have hm0 : 0 ≤ p₀.meanPrice := (norm_nonneg _).trans p₀.mean.1
  refine ⟨0, fun j ↦ |c j| * p₀.packetPrice j, fun k ↦ S * p₀.errorPrice k,
    nativePacketBound_zero e z (m + 2) v, ?_, ?_, ?_, ?_⟩
  · intro j
    exact nativePacketBound_const_smul e he hz (m + 2) (c j) (A.realSmooth j) (p₀.packet j)
  · have hsum : (∑ j, |c j| * p₀.packetPrice j) ≤ S * (p₀.meanPrice + ∑ j, p₀.packetPrice j) := by
      calc
        ∑ j, |c j| * p₀.packetPrice j
            ≤ ∑ j, S * p₀.packetPrice j :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc j) (hpnonneg j)
        _ = S * ∑ j, p₀.packetPrice j := (Finset.mul_sum _ _ _).symm
        _ ≤ S * (p₀.meanPrice + ∑ j, p₀.packetPrice j) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm0) hS
    have hdeg := p₀.degree
    simp only [Fin.val_zero, zero_add, pow_one, Nat.cast_zero, mul_zero, zero_div,
      Real.rpow_zero, mul_one, hsqrt] at hdeg
    change |Real.sqrt h| ^ 3 * (0 + ∑ j, |c j| * p₀.packetPrice j) ≤
      (B₀ * K₀) * (h ^ (((2 : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (2 : ℝ) / 2))
    rw [hsqrt, zero_add]
    have hpow : (Real.sqrt h) ^ 3 = h * Real.sqrt h := by
      calc
        (Real.sqrt h) ^ 3 = (Real.sqrt h) ^ 2 * Real.sqrt h := by ring
        _ = h * Real.sqrt h := by rw [hsq]
    have hexp : h ^ (((2 : ℝ) + 1) / 2 - 1 / 40) = h * h ^ ((1 : ℝ) / 2 - 1 / 40) := by
      rw [show (((2 : ℝ) + 1) / 2 - 1 / 40) = 1 + (1 / 2 - 1 / 40) by ring,
        Real.rpow_add hh, Real.rpow_one]
    have hvexp : v ^ (-3 * (2 : ℝ) / 2) = v ^ (-3 : ℝ) := by norm_num
    rw [hpow, hexp, hvexp]
    calc
      h * Real.sqrt h * ∑ j, |c j| * p₀.packetPrice j
          ≤ h * Real.sqrt h * (S * (p₀.meanPrice + ∑ j, p₀.packetPrice j)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hh.le (Real.sqrt_nonneg h))
      _ = (h * S) * (Real.sqrt h * (p₀.meanPrice + ∑ j, p₀.packetPrice j)) := by ring
      _ ≤ (h * S) * (K₀ * h ^ ((1 : ℝ) / 2 - 1 / 40)) :=
            mul_le_mul_of_nonneg_left hdeg (mul_nonneg hh.le hS)
      _ = (B₀ * K₀) * (h * h ^ ((1 : ℝ) / 2 - 1 / 40) * v ^ (-3 : ℝ)) := by
            dsimp only [S]; ring
  · intro k hk
    have herr := p₀.error k hk
    simp only [Fin.val_zero, zero_add, pow_one, hsqrt] at herr
    change |Real.sqrt h| ^ 3 * (S * p₀.errorPrice k) ≤ L₀ * h ^ (2 + 1 / 8 : ℝ)
    rw [hsqrt]
    have hpow : (Real.sqrt h) ^ 3 = h * Real.sqrt h := by
      calc
        (Real.sqrt h) ^ 3 = (Real.sqrt h) ^ 2 * Real.sqrt h := by ring
        _ = h * Real.sqrt h := by rw [hsq]
    rw [hpow]
    calc
      h * Real.sqrt h * (S * p₀.errorPrice k)
          = (B₀ * h * v ^ (-3 : ℝ)) * (Real.sqrt h * p₀.errorPrice k) := by dsimp only [S]; ring
      _ ≤ (B₀ * h * v ^ (-3 : ℝ)) * (L₀ * h ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left herr (by positivity)
      _ ≤ 1 * (L₀ * h ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right hBsmall (mul_nonneg hL₀ (Real.rpow_nonneg hh.le _))
      _ = L₀ * h ^ (2 + 1 / 8 : ℝ) := one_mul _
  · intro k hk a d
    let s := (p₀.slot k hk a d).some
    have hmf0 : 0 ≤ s.meanFee := (mul_nonneg (pow_nonneg hv.le k) (norm_nonneg _)).trans s.meanBound
    have htf0 (j : Fin A.count) : 0 ≤ s.transportFee j :=
      (mul_nonneg (pow_nonneg hv.le k) (norm_nonneg _)).trans (s.transportBound j)
    have hzeroFun : EqOn (fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F (0 : M → Y)) y -
        ∑ j, (s.carrier j y * (0 : ℂ)).re) (0 : X → ℝ) s.window := by
      intro y _
      dsimp only
      have h0 : quarticPacketComponent e a d (0 : Tensor) y = 0 := rfl
      rw [h0, linearStrain_zero_apply]
      simp
    refine ⟨⟨s.window, s.isOpen, s.mem, s.carrier, fun _ _ ↦ 0,
      fun j y ↦ (c j : ℂ) * s.transport j y, s.nonzero, ?_, 0, fun j ↦ |c j| * s.transportFee j,
      ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro y hy j
      have hdem := s.demodulated y hy j
      have hp0 := hpriZero k hk a d y hy j
      rw [hp0, zero_add] at hdem
      have hre := quartic_path_deriv_const_smul F (A.realField j) hF (A.realSmooth j) (c j) e a d y
      have him := quartic_path_deriv_const_smul F (A.imagField j) hF (hImagSmooth j) (c j) e a d y
      change (s.carrier j y)⁻¹ *
          (Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
            (inducedMetric (I := IM) (fun x ↦ F x + t • (c j • A.realField j x))) y) 0) +
          Complex.I * Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
            (inducedMetric (I := IM) (fun x ↦ F x + t • (c j • A.imagField j x))) y) 0)) =
        (σ : ℂ) * (0 + (A.wavelength j : ℂ) * ((c j : ℂ) * s.transport j y))
      rw [hre, him, Complex.ofReal_mul, Complex.ofReal_mul]
      have hdem' :
          (s.carrier j y)⁻¹ *
            (Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
              (inducedMetric (I := IM) (fun x ↦ F x + t • A.realField j x)) y) 0) +
            Complex.I * Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
              (inducedMetric (I := IM) (fun x ↦ F x + t • A.imagField j x)) y) 0)) =
          (σ : ℂ) * ((A.wavelength j : ℂ) * s.transport j y) := hdem
      linear_combination (c j : ℂ) * hdem' 
    · exact contDiffWithinAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hzeroFun) (hzeroFun s.mem)
    · intro j
      have heq : (fun y ↦ A.wavelength j * (s.carrier j y * ((c j : ℂ) * s.transport j y)).re) =
          fun y ↦ c j * (A.wavelength j * (s.carrier j y * s.transport j y).re) := by
        funext y
        have hmul : s.carrier j y * ((c j : ℂ) * s.transport j y) =
            (c j : ℂ) * (s.carrier j y * s.transport j y) := by ring
        rw [hmul, Complex.re_ofReal_mul]
        ring
      dsimp only [scaleModesConst]
      rw [heq]
      exact (s.transportRegular j).const_smul (c j)
    · change v ^ k * ‖iteratedFDerivWithin ℝ k (fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F (0 : M → Y)) y -
          ∑ j, (s.carrier j y * (0 : ℂ)).re) s.window z‖ ≤ 0
      rw [hzeroFun.iteratedFDerivWithin (𝕜 := ℝ) k s.mem, iteratedFDerivWithin_zero,
        Pi.zero_apply, norm_zero, mul_zero]
    · intro j
      have heq : (fun y ↦ A.wavelength j * (s.carrier j y * ((c j : ℂ) * s.transport j y)).re) =
          c j • (fun y ↦ A.wavelength j * (s.carrier j y * s.transport j y).re) := by
        funext y
        have hmul : s.carrier j y * ((c j : ℂ) * s.transport j y) =
            (c j : ℂ) * (s.carrier j y * s.transport j y) := by ring
        rw [hmul, Complex.re_ofReal_mul]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      dsimp only [scaleModesConst]
      rw [heq, iteratedFDerivWithin_const_smul_apply (s.transportRegular j) s.isOpen.uniqueDiffOn s.mem,
        norm_smul, Real.norm_eq_abs]
      calc
        v ^ k * (|c j| * ‖iteratedFDerivWithin ℝ k
            (fun y ↦ A.wavelength j * (s.carrier j y * s.transport j y).re) s.window z‖)
            = |c j| * (v ^ k * ‖iteratedFDerivWithin ℝ k
                (fun y ↦ A.wavelength j * (s.carrier j y * s.transport j y).re) s.window z‖) := by ring
        _ ≤ |c j| * s.transportFee j := mul_le_mul_of_nonneg_left (s.transportBound j) (abs_nonneg _)
    · rw [zero_add]
      calc
        ∑ j, |c j| * s.transportFee j
            ≤ ∑ j, S * s.transportFee j :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc j) (htf0 j)
        _ = S * ∑ j, s.transportFee j := (Finset.mul_sum _ _ _).symm
        _ ≤ S * (s.meanFee + ∑ j, s.transportFee j) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmf0) hS
        _ ≤ S * (p₀.errorPrice k * (‖a‖ * ‖d‖)) := mul_le_mul_of_nonneg_left s.total hS
        _ = (S * p₀.errorPrice k) * (‖a‖ * ‖d‖) := by ring

/-- Exact affine-linear shift of `quarticFourthForcing` when appending a homogeneous stage-2
correction `H_hom` to `C`. -/
private theorem weight_field_smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field := by
  have hsum : (∑ j : Fin W.count, W.realField j) = fun x ↦ ∑ j : Fin W.count, W.realField j x := by
    funext x; exact Finset.sum_apply x Finset.univ W.realField
  unfold QuarticWeight.field
  rw [hsum]
  exact W.meanSmooth.add (ContMDiff.sum fun j _ ↦ W.realSmooth j)

theorem quarticFourthForcing_append_stage2
    (A B C H_hom : QuarticWeight n M) (x : M) (u v : TangentSpace IM x) :
    quarticFourthForcing A B (appendWeight C H_hom) x u v =
      quarticFourthForcing A B C x u v - metricCrossTerm (I := IM) A.field H_hom.field x u v := by
  have hC : ContMDiff IM IY ∞ C.field := weight_field_smooth C
  have hH : ContMDiff IM IY ∞ H_hom.field := weight_field_smooth H_hom
  have hf : (appendWeight C H_hom).field = C.field + H_hom.field := appendWeight_field C H_hom
  have hvel : actualVelocity (I := IM) (appendWeight C H_hom).field x =
      actualVelocity (I := IM) C.field x + actualVelocity (I := IM) H_hom.field x := by
    rw [hf]
    unfold actualVelocity
    exact ambientDerivative_add C.field H_hom.field hC hH x
  change -(inner ℝ (actualVelocity (I := IM) A.field x u)
          (actualVelocity (I := IM) (appendWeight C H_hom).field x v) +
        inner ℝ (actualVelocity (I := IM) (appendWeight C H_hom).field x u)
          (actualVelocity (I := IM) A.field x v) +
        inducedMetric (I := IM) B.field x u v) =
    -(inner ℝ (actualVelocity (I := IM) A.field x u)
          (actualVelocity (I := IM) C.field x v) +
        inner ℝ (actualVelocity (I := IM) C.field x u)
          (actualVelocity (I := IM) A.field x v) +
        inducedMetric (I := IM) B.field x u v) -
      (inner ℝ (actualVelocity (I := IM) A.field x u)
          (actualVelocity (I := IM) H_hom.field x v) +
        inner ℝ (actualVelocity (I := IM) H_hom.field x u)
          (actualVelocity (I := IM) A.field x v))
  rw [hvel]
  simp only [add_apply, inner_add_left, inner_add_right]
  ring

end HomogeneousWeightOperations

#print axioms CriticalEmbedding.Convergence.NeonHomogeneousCancel.metricCrossTerm_pointwise_smul_of_normal
#print axioms CriticalEmbedding.Convergence.NeonHomogeneousCancel.linearStrain_pointwise_smul_of_normal
#print axioms CriticalEmbedding.Convergence.NeonHomogeneousCancel.quartic_path_deriv_const_smul
#print axioms CriticalEmbedding.Convergence.NeonHomogeneousCancel.appendWeight_field
#print axioms CriticalEmbedding.Convergence.NeonHomogeneousCancel.quarticWeightSlot_append_homogeneous
#print axioms CriticalEmbedding.Convergence.NeonHomogeneousCancel.quarticWeightPrices_append_homogeneous
#print axioms CriticalEmbedding.Convergence.NeonHomogeneousCancel.quarticWeightPrices_stage2_of_stage0_scaleConst
#print axioms CriticalEmbedding.Convergence.NeonHomogeneousCancel.quarticFourthForcing_append_stage2

end CriticalEmbedding.Convergence.NeonHomogeneousCancel
