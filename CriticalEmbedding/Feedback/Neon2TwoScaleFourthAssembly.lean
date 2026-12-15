import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint

/-!
# Two-scale fourth-order assembly breaking the stage-3 `ker(II_F)` obstruction

In critical dimension `criticalDim n = n (n + 1) / 2`, normal displacements have rank
`n (n - 1) / 2`, so `NormalMeanReading` annihilates the `n`-dimensional kernel `ker(II_F)`.
In a naive single-scale split-stage chain `![X, Y, Z, U]`, Stage 3 (`i = 2`) asks
`MaterialGridMeanData ... 2` to cancel `mixedFourthZeroTensor live X Y Z` (`= -E_{40}`)
using only `NormalMeanReading`, which is impossible whenever `E_{40}` has a nonzero
`ker(II_F)` component.

Following the paper's two-scale packaging (`V = t X + t^2 (Y + P) + t^3 (Z + R) + t^4 U_4`),
this module proves and connects all five algebraic, Fourier, exponent, and assembly links:

1. **Full additive superposition of `QuarticWeight` and `QuarticWeightPrices`**
   (`appendQuarticWeight`, `appendMixedWeight`, `quarticWeightSlot_append`,
   `quarticWeightPrices_append`) for arbitrary stages `i : Fin 4` and arbitrary forcings
   `H₁, H₂ : TensorSection`, together with homogeneous constant scaling
   (`scaleQuarticWeight`, `quarticWeightSlot_scale`).
2. **Exact algebraic forcing decompositions** (`quarticThirdForcing_append_right`,
   `quarticWeightPrices_stage2_split`, `quarticFourthForcing_twoScale`) as exact
   `TensorSection` equalities.
3. **Disjoint-register (`Sum.inl` vs `Sum.inr`) Fourier theorems** (`HasOnlyLeftLabels`,
   `HasSomeRightLabel`, `physicalGramCoefficients_append_right`,
   `physicalGram_zero_dc_of_disjoint_registers`, `twoScale_stage3_formalMean`,
   `twoScale_stage3_formalMean_eq_fourthZeroTensor_sub`, and the pure multi-letter theorem
   `selectedReturnWordSet_cross_twoScale_card_ge_two` showing `-2 G(dX, dP)` has zero DC
   and zero single-letter harmonics, and `R` automatically inherits `HasSomeRightLabel`).
4. **Sharp exponent budget, Stage-1 promotion of `P = √A₀ • P₀`, Stage-2
   `MaterialGridMeanData` closure, and `observedVelocityWindow` compatibility**:
   - `Stage0MarginPrices` and `quarticWeightPrices_stage1_of_stage0_scale` (general sharp
     condition `ε₀ + loss_c ≤ 1 / 40` and `√h * |c| ≤ B_err`, plus the exact specialization
     `quarticWeightPrices_stage1_of_twoScaleFineAmplitude` at
     `A₀ = (h ^ blockExponent r)^(-3) * h^(-(blockExponent r / 32))` requiring `ε₀ ≤ 1 / 80`).
   - `materialGridMeanData_stage2_of_fine_primary_and_mean`,
     `materialGridMeanData_stage2_of_rescaled_stage0_mean`, and
     `materialGridMeanData_stage2_of_aux_stage0_data`, converting a Stage-0-type normal+primary
     solve of `A₀⁻¹ • mixedFourthZeroTensor live X Y Z` directly into
     `MaterialGridMeanData ... live X (Y + P) (Z + R) 2` (eliminating `ker(II_F)`!).
   - `observedVelocityWindow_scale_promote` and `observedVelocityWindow_append`, showing that
     a `τ`-scaled amplitude `A₀ = C_A * h ^ (-2 * L_A * τ) * δ ^ (-3)` promotes `P₀` natively
     into `ForcingSeedRate.Pays ... 1` inside `prepaidGridBook`.
5. **End-to-end two-scale `PhysicalQuarticPacketSolve` assembly**
   (`physicalQuarticPacketSolve_of_twoScaleWeights` and
   `physicalQuarticPacketSolve_of_twoScaleWeights_fineAmplitude`).
-/

noncomputable section
set_option quotPrecheck false
set_option linter.unusedSectionVars false

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace

namespace CriticalEmbedding.Feedback.Neon2TwoScale

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Additive Superposition and Constant Scaling of `QuarticWeight` -/

section AdditiveWeightOperations

variable {κ : Type*} {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)

theorem quarticPacketComponent_zero (e : OpenPartialHomeomorph M X) (a d y : X) :
    quarticPacketComponent e a d (0 : Tensor) y = 0 := rfl

theorem quarticPacketComponent_add (e : OpenPartialHomeomorph M X) (a d : X)
    (H₁ H₂ : Tensor) (y : X) :
    quarticPacketComponent e a d (H₁ + H₂) y =
      quarticPacketComponent e a d H₁ y + quarticPacketComponent e a d H₂ y := rfl

theorem quarticPacketComponent_neg (e : OpenPartialHomeomorph M X) (a d : X)
    (H : Tensor) (y : X) :
    quarticPacketComponent e a d (-H) y = -quarticPacketComponent e a d H y := rfl

theorem quarticPacketComponent_sub (e : OpenPartialHomeomorph M X) (a d : X)
    (H₁ H₂ : Tensor) (y : X) :
    quarticPacketComponent e a d (H₁ - H₂) y =
      quarticPacketComponent e a d H₁ y - quarticPacketComponent e a d H₂ y := rfl

theorem quarticPacketComponent_smul (e : OpenPartialHomeomorph M X) (a d : X)
    (c : ℝ) (H : Tensor) (y : X) :
    quarticPacketComponent e a d (c • H) y = c * quarticPacketComponent e a d H y := rfl

/-- Scale a symmetric tensor section by a real scalar. -/
def smulSymTensor (c : ℝ) (T : SymTensor) : SymTensor :=
  ⟨c • T.val, fun x ↦ ⟨fun u v ↦ by
    change c * T.val x u v = c * T.val x v u
    rw [(T.property x).eq u v]⟩⟩

/-- Add means and concatenate oscillatory modes of two `QuarticWeight`s using `finSumFinEquiv`. -/
def appendQuarticWeight (W₁ W₂ : QuarticWeight n M) : QuarticWeight n M where
  count := W₁.count + W₂.count
  mean := W₁.mean + W₂.mean
  realField := fun j ↦ Sum.elim W₁.realField W₂.realField (finSumFinEquiv.symm j)
  imagField := fun j ↦ Sum.elim W₁.imagField W₂.imagField (finSumFinEquiv.symm j)
  meanSmooth := W₁.meanSmooth.add W₂.meanSmooth
  realSmooth := fun j ↦ by
    cases hp : finSumFinEquiv.symm j with
    | inl a => simpa only [Sum.elim_inl] using W₁.realSmooth a
    | inr b => simpa only [Sum.elim_inr] using W₂.realSmooth b
  wavelength := fun j ↦ Sum.elim W₁.wavelength W₂.wavelength (finSumFinEquiv.symm j)

/-- The assembled field of `appendQuarticWeight W₁ W₂` is literally `W₁.field + W₂.field`. -/
theorem appendQuarticWeight_field (W₁ W₂ : QuarticWeight n M) :
    (appendQuarticWeight W₁ W₂).field = W₁.field + W₂.field := by
  funext x
  simp only [QuarticWeight.field, Pi.add_apply, Finset.sum_apply, appendQuarticWeight]
  have hsum :
      (∑ j : Fin (W₁.count + W₂.count),
        (Sum.elim W₁.realField W₂.realField (finSumFinEquiv.symm j)) x) =
      (∑ a, W₁.realField a x) + (∑ b, W₂.realField b x) := by
    rw [finSumFinEquiv.symm.sum_comp (fun p : Fin W₁.count ⊕ Fin W₂.count ↦
      (Sum.elim W₁.realField W₂.realField p) x)]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  change W₁.mean x + W₂.mean x +
      ∑ j : Fin (W₁.count + W₂.count),
        (Sum.elim W₁.realField W₂.realField (finSumFinEquiv.symm j)) x = _
  rw [hsum]
  abel

/-- Scale all fields (mean, real modes, imaginary modes) of a `QuarticWeight` by `c : ℝ`. -/
def scaleQuarticWeight (W : QuarticWeight n M) (c : ℝ) : QuarticWeight n M where
  count := W.count
  mean := c • W.mean
  realField := fun j ↦ c • W.realField j
  imagField := fun j ↦ c • W.imagField j
  meanSmooth := contMDiff_const_rescale W.mean W.meanSmooth c
  realSmooth := fun j ↦ contMDiff_const_rescale (W.realField j) (W.realSmooth j) c
  wavelength := W.wavelength

theorem scaleQuarticWeight_field (W : QuarticWeight n M) (c : ℝ) :
    (scaleQuarticWeight W c).field = c • W.field := by
  funext x
  simp only [QuarticWeight.field, scaleQuarticWeight, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, Finset.smul_sum, smul_add]
  rfl

/-- Scale a smooth `QuarticMeanField` by a real scalar `c`. -/
def scaleMeanField (P : QuarticMeanField n M) (c : ℝ) : QuarticMeanField n M where
  field := c • P.field
  smooth := contMDiff_const_rescale P.field P.smooth c

/-- Concatenate two `MixedPhysicalWeight`s while preserving their integer labels. -/
def appendMixedWeight (W₁ W₂ : MixedPhysicalWeight κ n M) : MixedPhysicalWeight κ n M where
  weight := appendQuarticWeight W₁.weight W₂.weight
  label := fun j ↦ Sum.elim W₁.label W₂.label (finSumFinEquiv.symm j)

/-- Scale a `MixedPhysicalWeight` by a real scalar `c`, preserving its integer labels. -/
def scaleMixedWeight (W : MixedPhysicalWeight κ n M) (c : ℝ) : MixedPhysicalWeight κ n M where
  weight := scaleQuarticWeight W.weight c
  label := W.label

private theorem weight_field_smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field := by
  have hsum : (∑ j : Fin W.count, W.realField j) = fun x ↦ ∑ j : Fin W.count, W.realField j x := by
    funext x; exact Finset.sum_apply x Finset.univ W.realField
  unfold QuarticWeight.field
  rw [hsum]
  exact W.meanSmooth.add (ContMDiff.sum fun j _ ↦ W.realSmooth j)

private theorem actualVelocity_zero (x : M) :
    actualVelocity (I := IM) (0 : M → Y) x = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  change (tangentSpaceCastModel (𝓡 (criticalDim n)) (0 : Y))
    (mfderiv IM IY (fun _ : M ↦ (0 : Y)) x w) = 0
  rw [mfderiv_const]
  simp

private theorem linearStrain_add_apply (σ : ℝ) (F P Q : M → Y)
    (hP : ContMDiff IM IY ∞ P) (hQ : ContMDiff IM IY ∞ Q)
    (e : OpenPartialHomeomorph M X) (a d y : X) :
    quarticPacketComponent e a d (linearStrain (I := IM) σ F (P + Q)) y =
      quarticPacketComponent e a d (linearStrain (I := IM) σ F P) y +
        quarticPacketComponent e a d (linearStrain (I := IM) σ F Q) y := by
  have hvel : actualVelocity (I := IM) (P + Q) (e.symm y) =
      actualVelocity (I := IM) P (e.symm y) + actualVelocity (I := IM) Q (e.symm y) := by
    unfold actualVelocity
    exact ambientDerivative_add P Q hP hQ (e.symm y)
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) (P + Q) (e.symm y) (inverseChartTangent e y d)) +
      inner ℝ (actualVelocity (I := IM) (P + Q) (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d))) =
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y d)) +
      inner ℝ (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d))) +
    σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) Q (e.symm y) (inverseChartTangent e y d)) +
      inner ℝ (actualVelocity (I := IM) Q (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d)))
  rw [hvel]
  simp only [add_apply, inner_add_left, inner_add_right]
  ring

private theorem linearStrain_smul_apply (σ c : ℝ) (F P : M → Y)
    (hP : ContMDiff IM IY ∞ P) (e : OpenPartialHomeomorph M X) (a d y : X) :
    quarticPacketComponent e a d (linearStrain (I := IM) σ F (c • P)) y =
      c * quarticPacketComponent e a d (linearStrain (I := IM) σ F P) y := by
  have hvel : actualVelocity (I := IM) (c • P) (e.symm y) =
      c • actualVelocity (I := IM) P (e.symm y) := by
    unfold actualVelocity
    exact ambientDerivative_const_rescale P hP c (e.symm y)
  change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) (c • P) (e.symm y) (inverseChartTangent e y d)) +
      inner ℝ (actualVelocity (I := IM) (c • P) (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d))) =
    c * (σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y d)) +
      inner ℝ (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d))))
  rw [hvel]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem quartic_path_deriv_const_smul (F P : M → Y) (hF : ContMDiff IM IY ∞ F)
    (hP : ContMDiff IM IY ∞ P) (c : ℝ) (e : OpenPartialHomeomorph M X) (a d y : X) :
    deriv (fun t : ℝ ↦ quarticPacketComponent e a d
      (inducedMetric (I := IM) (fun x ↦ F x + t • (c • P) x)) y) 0 =
      c * deriv (fun t : ℝ ↦ quarticPacketComponent e a d
        (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) y) 0 := by
  have hcP : ContMDiff IM IY ∞ (c • P) := contMDiff_const_rescale P hP c
  have h1 := deriv_actual_metric_path F (c • P) hF hcP (e.symm y)
    (inverseChartTangent e y a) (inverseChartTangent e y d)
  have h2 := deriv_actual_metric_path F P hF hP (e.symm y)
    (inverseChartTangent e y a) (inverseChartTangent e y d)
  change deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun x ↦ F x + t • (c • P) x) (e.symm y)
      (inverseChartTangent e y a) (inverseChartTangent e y d)) 0 =
    c * deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun x ↦ F x + t • P x) (e.symm y)
      (inverseChartTangent e y a) (inverseChartTangent e y d)) 0
  rw [h1, h2]
  have hvel : actualVelocity (I := IM) (c • P) (e.symm y) =
      c • actualVelocity (I := IM) P (e.symm y) := by
    unfold actualVelocity
    exact ambientDerivative_const_rescale P hP c (e.symm y)
  change inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) (c • P) (e.symm y) (inverseChartTangent e y d)) +
      inner ℝ (actualVelocity (I := IM) (c • P) (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d)) =
    c * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y d)) +
      inner ℝ (actualVelocity (I := IM) P (e.symm y) (inverseChartTangent e y a))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y d)))
  rw [hvel]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem nativePacketBound_add_local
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

private theorem nativePacketBound_const_smul_local
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) (m : ℕ) {δ : ℝ}
    (c : ℝ) {f : M → Y} (hf : ContMDiff IM IY ∞ f) {P : ℝ}
    (hb : NativePacketBound e z m δ f P) :
    NativePacketBound e z m δ (c • f) (|c| * P) := by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs] using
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

/-- **Full linear superposition for `QuarticWeightSlot`.**
Combines any two `QuarticWeightSlot`s for arbitrary forcings `H₁, H₂ : TensorSection` into
a `QuarticWeightSlot` for `H₁ + H₂` on `appendQuarticWeight W₁ W₂` at price `P₁ + P₂`. -/
def quarticWeightSlot_append
    {W₁ W₂ : QuarticWeight n M} {H₁ H₂ : Tensor} {F : M → Y}
    {σ δ : ℝ} (hδ : 0 ≤ δ) {e : OpenPartialHomeomorph M X} {a d z : X} {k : ℕ}
    {P₁ P₂ : ℝ}
    (s₁ : QuarticWeightSlot W₁ H₁ F σ δ e a d z k P₁)
    (s₂ : QuarticWeightSlot W₂ H₂ F σ δ e a d z k P₂) :
    QuarticWeightSlot (appendQuarticWeight W₁ W₂) (H₁ + H₂) F σ δ e a d z k (P₁ + P₂) := by
  let W := s₁.window ∩ s₂.window
  have opW : IsOpen W := s₁.isOpen.inter s₂.isOpen
  have memW : z ∈ W := ⟨s₁.mem, s₂.mem⟩
  let car : Fin (W₁.count + W₂.count) → X → ℂ :=
    fun j ↦ Sum.elim s₁.carrier s₂.carrier (finSumFinEquiv.symm j)
  let pri : Fin (W₁.count + W₂.count) → X → ℂ :=
    fun j ↦ Sum.elim s₁.principal s₂.principal (finSumFinEquiv.symm j)
  let trn : Fin (W₁.count + W₂.count) → X → ℂ :=
    fun j ↦ Sum.elim s₁.transport s₂.transport (finSumFinEquiv.symm j)
  let tfee : Fin (W₁.count + W₂.count) → ℝ :=
    fun j ↦ Sum.elim s₁.transportFee s₂.transportFee (finSumFinEquiv.symm j)
  have hmeanEq : (fun y ↦ quarticPacketComponent e a d (H₁ + H₂) y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F (appendQuarticWeight W₁ W₂).mean) y -
      ∑ j, (car j y * pri j y).re) =
      (fun y ↦ (quarticPacketComponent e a d H₁ y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F W₁.mean) y -
          ∑ j, (s₁.carrier j y * s₁.principal j y).re) +
        (quarticPacketComponent e a d H₂ y -
          quarticPacketComponent e a d (linearStrain (I := IM) σ F W₂.mean) y -
          ∑ j, (s₂.carrier j y * s₂.principal j y).re)) := by
    funext y
    have hH := quarticPacketComponent_add e a d H₁ H₂ y
    have hstr := linearStrain_add_apply σ F W₁.mean W₂.mean W₁.meanSmooth W₂.meanSmooth e a d y
    have hsum : (∑ j : Fin (W₁.count + W₂.count), (car j y * pri j y).re) =
        (∑ j, (s₁.carrier j y * s₁.principal j y).re) +
        (∑ j, (s₂.carrier j y * s₂.principal j y).re) := by
      dsimp only [car, pri]
      rw [finSumFinEquiv.symm.sum_comp (fun p : Fin W₁.count ⊕ Fin W₂.count ↦
        (Sum.elim s₁.carrier s₂.carrier p y * Sum.elim s₁.principal s₂.principal p y).re)]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change quarticPacketComponent e a d (H₁ + H₂) y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F (W₁.mean + W₂.mean)) y -
        ∑ j, (car j y * pri j y).re = _
    rw [hH, hstr, hsum]
    ring
  have reg₁ : ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d H₁ y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F W₁.mean) y -
      ∑ j, (s₁.carrier j y * s₁.principal j y).re) W z :=
    s₁.meanRegular.mono Set.inter_subset_left
  have reg₂ : ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d H₂ y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F W₂.mean) y -
      ∑ j, (s₂.carrier j y * s₂.principal j y).re) W z :=
    s₂.meanRegular.mono Set.inter_subset_right
  refine ⟨W, opW, memW, car, pri, trn, ?_, ?_, s₁.meanFee + s₂.meanFee, tfee, ?_, ?_, ?_, ?_, ?_⟩
  · intro j y hy
    dsimp only [car]
    cases hp : finSumFinEquiv.symm j with
    | inl i => simpa only [Sum.elim_inl] using s₁.nonzero i y hy.1
    | inr i => simpa only [Sum.elim_inr] using s₂.nonzero i y hy.2
  · intro y hy j
    dsimp only [car, pri, trn, appendQuarticWeight]
    cases hp : finSumFinEquiv.symm j with
    | inl i => simpa only [Sum.elim_inl] using s₁.demodulated y hy.1 i
    | inr i => simpa only [Sum.elim_inr] using s₂.demodulated y hy.2 i
  · change ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d (H₁ + H₂) y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F (appendQuarticWeight W₁ W₂).mean) y -
      ∑ j : Fin (W₁.count + W₂.count), (car j y * pri j y).re) W z
    rw [hmeanEq]
    exact reg₁.add reg₂
  · intro j
    dsimp only [car, trn, appendQuarticWeight]
    cases hp : finSumFinEquiv.symm j with
    | inl i => simpa only [Sum.elim_inl] using (s₁.transportRegular i).mono Set.inter_subset_left
    | inr i => simpa only [Sum.elim_inr] using (s₂.transportRegular i).mono Set.inter_subset_right
  · let f₁ : X → ℝ := fun y ↦ quarticPacketComponent e a d H₁ y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F W₁.mean) y -
        ∑ j, (s₁.carrier j y * s₁.principal j y).re
    let f₂ : X → ℝ := fun y ↦ quarticPacketComponent e a d H₂ y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F W₂.mean) y -
        ∑ j, (s₂.carrier j y * s₂.principal j y).re
    change δ ^ k * ‖iteratedFDerivWithin ℝ k (fun y ↦ quarticPacketComponent e a d (H₁ + H₂) y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F (appendQuarticWeight W₁ W₂).mean) y -
      ∑ j : Fin (W₁.count + W₂.count), (car j y * pri j y).re) W z‖ ≤ s₁.meanFee + s₂.meanFee
    rw [hmeanEq]
    change δ ^ k * ‖iteratedFDerivWithin ℝ k (f₁ + f₂) W z‖ ≤ s₁.meanFee + s₂.meanFee
    rw [iteratedFDerivWithin_add_apply reg₁ reg₂ opW.uniqueDiffOn memW]
    have hb₁ : δ ^ k * ‖iteratedFDerivWithin ℝ k f₁ W z‖ ≤ s₁.meanFee := by
      rw [iteratedFDerivWithin_of_isOpen k opW memW, ← iteratedFDerivWithin_of_isOpen k s₁.isOpen s₁.mem]
      exact s₁.meanBound
    have hb₂ : δ ^ k * ‖iteratedFDerivWithin ℝ k f₂ W z‖ ≤ s₂.meanFee := by
      rw [iteratedFDerivWithin_of_isOpen k opW memW, ← iteratedFDerivWithin_of_isOpen k s₂.isOpen s₂.mem]
      exact s₂.meanBound
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)).trans
      (by rw [mul_add]; exact add_le_add hb₁ hb₂)
  · intro j
    dsimp only [car, trn, tfee, appendQuarticWeight]
    cases hp : finSumFinEquiv.symm j with
    | inl i =>
      simp only [Sum.elim_inl]
      rw [iteratedFDerivWithin_of_isOpen k opW memW, ← iteratedFDerivWithin_of_isOpen k s₁.isOpen s₁.mem]
      exact s₁.transportBound i
    | inr i =>
      simp only [Sum.elim_inr]
      rw [iteratedFDerivWithin_of_isOpen k opW memW, ← iteratedFDerivWithin_of_isOpen k s₂.isOpen s₂.mem]
      exact s₂.transportBound i
  · have htsum : (∑ j : Fin (W₁.count + W₂.count), tfee j) =
        (∑ j, s₁.transportFee j) + (∑ j, s₂.transportFee j) := by
      dsimp only [tfee]
      rw [finSumFinEquiv.symm.sum_comp (Sum.elim s₁.transportFee s₂.transportFee)]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change s₁.meanFee + s₂.meanFee + (∑ j : Fin (W₁.count + W₂.count), tfee j) ≤
      (P₁ + P₂) * (‖a‖ * ‖d‖)
    rw [htsum]
    linarith only [s₁.total, s₂.total]

/-- **Full linear superposition for `QuarticWeightPrices`.**
Combines `(H₁, W₁, K₁, L₁)` and `(H₂, W₂, K₂, L₂)` at ANY stage `i : Fin 4` into
`(H₁ + H₂, appendQuarticWeight W₁ W₂, K₁ + K₂, L₁ + L₂)`. -/
def quarticWeightPrices_append
    {i : Fin 4} {H₁ H₂ : Tensor} {W₁ W₂ : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {t σ h v K₁ L₁ K₂ L₂ : ℝ} (hv : 0 ≤ v)
    (p₁ : QuarticWeightPrices i H₁ W₁ F e z m t σ h v K₁ L₁)
    (p₂ : QuarticWeightPrices i H₂ W₂ F e z m t σ h v K₂ L₂) :
    QuarticWeightPrices i (H₁ + H₂) (appendQuarticWeight W₁ W₂) F e z m t σ h v
      (K₁ + K₂) (L₁ + L₂) := by
  let pprice : Fin (W₁.count + W₂.count) → ℝ :=
    fun j ↦ Sum.elim p₁.packetPrice p₂.packetPrice (finSumFinEquiv.symm j)
  refine ⟨p₁.meanPrice + p₂.meanPrice, pprice, fun k ↦ p₁.errorPrice k + p₂.errorPrice k,
    nativePacketBound_add_local e he hz (m + 2) hv W₁.meanSmooth W₂.meanSmooth p₁.mean p₂.mean,
    ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [pprice, appendQuarticWeight]
    cases hp : finSumFinEquiv.symm j with
    | inl a => simpa only [Sum.elim_inl] using p₁.packet a
    | inr b => simpa only [Sum.elim_inr] using p₂.packet b
  · have hpsum : (∑ j : Fin (W₁.count + W₂.count), pprice j) =
        (∑ a, p₁.packetPrice a) + (∑ b, p₂.packetPrice b) := by
      dsimp only [pprice]
      rw [finSumFinEquiv.symm.sum_comp (Sum.elim p₁.packetPrice p₂.packetPrice)]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change |t| ^ (i.val + 1) *
      (p₁.meanPrice + p₂.meanPrice + ∑ j : Fin (W₁.count + W₂.count), pprice j) ≤ _
    rw [hpsum]
    linarith only [p₁.degree, p₂.degree]
  · intro k hk
    linarith only [p₁.error k hk, p₂.error k hk]
  · intro k hk a d
    exact ⟨quarticWeightSlot_append hv (p₁.slot k hk a d).some (p₂.slot k hk a d).some⟩

/-- Stage-1 corollary: appending a homogeneous `0`-forcing weight `P` to `Y` preserves the forcing `H`. -/
def quarticWeightPrices_append_right_zero
    {i : Fin 4} {H : Tensor} {W₁ W₂ : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {t σ h v K₁ L₁ K₂ L₂ : ℝ} (hv : 0 ≤ v)
    (p₁ : QuarticWeightPrices i H W₁ F e z m t σ h v K₁ L₁)
    (p₂ : QuarticWeightPrices i (0 : Tensor) W₂ F e z m t σ h v K₂ L₂) :
    QuarticWeightPrices i H (appendQuarticWeight W₁ W₂) F e z m t σ h v
      (K₁ + K₂) (L₁ + L₂) := by
  simpa only [add_zero] using quarticWeightPrices_append he hz hv p₁ p₂

/-- **Constant scaling of a homogeneous `QuarticWeightSlot` (`H = 0`).**
Holds for ANY `W` with smooth imaginary fields (without requiring `mean = 0` or `principal = 0`). -/
def quarticWeightSlot_scale
    {W : QuarticWeight n M} (hImag : ∀ j, ContMDiff IM IY ∞ (W.imagField j))
    {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {σ δ : ℝ} {e : OpenPartialHomeomorph M X} {a d z : X} {k : ℕ} {P : ℝ}
    (c : ℝ) (s : QuarticWeightSlot W (0 : Tensor) F σ δ e a d z k P) :
    QuarticWeightSlot (scaleQuarticWeight W c) (0 : Tensor) F σ δ e a d z k (|c| * P) := by
  have hmeanEq :
      (fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F (c • W.mean)) y -
        ∑ j, (s.carrier j y * ((c : ℂ) * s.principal j y)).re) =
      c • (fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
        quarticPacketComponent e a d (linearStrain (I := IM) σ F W.mean) y -
        ∑ j, (s.carrier j y * s.principal j y).re) := by
    funext y
    have h0 : quarticPacketComponent e a d (0 : Tensor) y = 0 := rfl
    have hstr := linearStrain_smul_apply σ c F W.mean W.meanSmooth e a d y
    have hsum : (∑ j, (s.carrier j y * ((c : ℂ) * s.principal j y)).re) =
        c * ∑ j, (s.carrier j y * s.principal j y).re := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hmul : s.carrier j y * ((c : ℂ) * s.principal j y) =
          (c : ℂ) * (s.carrier j y * s.principal j y) := by ring
      rw [hmul, Complex.re_ofReal_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h0, hstr, hsum]
    ring
  have htrnEq (j : Fin W.count) :
      (fun y ↦ W.wavelength j * (s.carrier j y * ((c : ℂ) * s.transport j y)).re) =
      c • (fun y ↦ W.wavelength j * (s.carrier j y * s.transport j y).re) := by
    funext y
    have hmul : s.carrier j y * ((c : ℂ) * s.transport j y) =
        (c : ℂ) * (s.carrier j y * s.transport j y) := by ring
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hmul, Complex.re_ofReal_mul]
    ring
  refine ⟨s.window, s.isOpen, s.mem, s.carrier,
    fun j y ↦ (c : ℂ) * s.principal j y,
    fun j y ↦ (c : ℂ) * s.transport j y,
    s.nonzero, ?_, |c| * s.meanFee, fun j ↦ |c| * s.transportFee j, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy j
    have hdem := s.demodulated y hy j
    have hre := quartic_path_deriv_const_smul F (W.realField j) hF (W.realSmooth j) c e a d y
    have him := quartic_path_deriv_const_smul F (W.imagField j) hF (hImag j) c e a d y
    change (s.carrier j y)⁻¹ *
        (Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
          (inducedMetric (I := IM) (fun x ↦ F x + t • (c • W.realField j) x)) y) 0) +
        Complex.I * Complex.ofReal (deriv (fun t : ℝ ↦ quarticPacketComponent e a d
          (inducedMetric (I := IM) (fun x ↦ F x + t • (c • W.imagField j) x)) y) 0)) =
      (σ : ℂ) * ((c : ℂ) * s.principal j y + (W.wavelength j : ℂ) * ((c : ℂ) * s.transport j y))
    rw [hre, him, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination (c : ℂ) * hdem
  · change ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F (c • W.mean)) y -
      ∑ j, (s.carrier j y * ((c : ℂ) * s.principal j y)).re) s.window z
    rw [hmeanEq]
    exact s.meanRegular.const_smul c
  · intro j
    dsimp only [scaleQuarticWeight]
    rw [htrnEq j]
    exact (s.transportRegular j).const_smul c
  · change δ ^ k * ‖iteratedFDerivWithin ℝ k (fun y ↦ quarticPacketComponent e a d (0 : Tensor) y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F (c • W.mean)) y -
      ∑ j, (s.carrier j y * ((c : ℂ) * s.principal j y)).re) s.window z‖ ≤ |c| * s.meanFee
    rw [hmeanEq, iteratedFDerivWithin_const_smul_apply s.meanRegular s.isOpen.uniqueDiffOn s.mem,
      norm_smul, Real.norm_eq_abs]
    calc
      δ ^ k * (|c| * ‖iteratedFDerivWithin ℝ k _ s.window z‖)
          = |c| * (δ ^ k * ‖iteratedFDerivWithin ℝ k _ s.window z‖) := by ring
      _ ≤ |c| * s.meanFee := mul_le_mul_of_nonneg_left s.meanBound (abs_nonneg c)
  · intro j
    dsimp only [scaleQuarticWeight]
    rw [htrnEq j, iteratedFDerivWithin_const_smul_apply (s.transportRegular j) s.isOpen.uniqueDiffOn s.mem,
      norm_smul, Real.norm_eq_abs]
    calc
      δ ^ k * (|c| * ‖iteratedFDerivWithin ℝ k _ s.window z‖)
          = |c| * (δ ^ k * ‖iteratedFDerivWithin ℝ k _ s.window z‖) := by ring
      _ ≤ |c| * s.transportFee j := mul_le_mul_of_nonneg_left (s.transportBound j) (abs_nonneg c)
  · dsimp only [scaleQuarticWeight]
    rw [← Finset.mul_sum, ← mul_add]
    calc
      |c| * (s.meanFee + ∑ j, s.transportFee j)
          ≤ |c| * (P * (‖a‖ * ‖d‖)) := mul_le_mul_of_nonneg_left s.total (abs_nonneg c)
      _ = (|c| * P) * (‖a‖ * ‖d‖) := by ring

end AdditiveWeightOperations

/-! ## Section 2: Exact Algebraic Forcing Decompositions for `![X, Y + P, Z + R, U_4]` -/

section TwoScaleForcingIdentities

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

theorem metricCrossTerm_add_right (A B C : M → Y)
    (hB : ContMDiff IM IY ∞ B) (hC : ContMDiff IM IY ∞ C) :
    metricCrossTerm (I := IM) A (B + C) =
      metricCrossTerm (I := IM) A B + metricCrossTerm (I := IM) A C := by
  funext x
  ext u v
  have hvel : actualVelocity (I := IM) (B + C) x =
      actualVelocity (I := IM) B x + actualVelocity (I := IM) C x := by
    unfold actualVelocity
    exact ambientDerivative_add B C hB hC x
  change inner ℝ (actualVelocity (I := IM) A x u) (actualVelocity (I := IM) (B + C) x v) +
      inner ℝ (actualVelocity (I := IM) (B + C) x u) (actualVelocity (I := IM) A x v) =
    (inner ℝ (actualVelocity (I := IM) A x u) (actualVelocity (I := IM) B x v) +
      inner ℝ (actualVelocity (I := IM) B x u) (actualVelocity (I := IM) A x v)) +
    (inner ℝ (actualVelocity (I := IM) A x u) (actualVelocity (I := IM) C x v) +
      inner ℝ (actualVelocity (I := IM) C x u) (actualVelocity (I := IM) A x v))
  rw [hvel]
  simp only [add_apply, inner_add_left, inner_add_right]
  ring

theorem inducedMetric_add_eq (A B : M → Y)
    (hA : ContMDiff IM IY ∞ A) (hB : ContMDiff IM IY ∞ B) :
    inducedMetric (I := IM) (A + B) =
      inducedMetric (I := IM) A + metricCrossTerm (I := IM) A B + inducedMetric (I := IM) B := by
  funext x
  ext u v
  have hvel : actualVelocity (I := IM) (A + B) x =
      actualVelocity (I := IM) A x + actualVelocity (I := IM) B x := by
    unfold actualVelocity
    exact ambientDerivative_add A B hA hB x
  change inner ℝ (actualVelocity (I := IM) (A + B) x u) (actualVelocity (I := IM) (A + B) x v) =
    inner ℝ (actualVelocity (I := IM) A x u) (actualVelocity (I := IM) A x v) +
      (inner ℝ (actualVelocity (I := IM) A x u) (actualVelocity (I := IM) B x v) +
        inner ℝ (actualVelocity (I := IM) B x u) (actualVelocity (I := IM) A x v)) +
      inner ℝ (actualVelocity (I := IM) B x u) (actualVelocity (I := IM) B x v)
  rw [hvel]
  simp only [add_apply, inner_add_left, inner_add_right]
  ring

/-- Exact Stage-2 (`quarticThirdForcing`) decomposition for `W₁ = Y + P`. -/
theorem quarticThirdForcing_append_right (A B P : QuarticWeight n M) :
    quarticThirdForcing A (appendQuarticWeight B P) =
      quarticThirdForcing A B + (-metricCrossTerm (I := IM) A.field P.field) := by
  unfold quarticThirdForcing
  rw [appendQuarticWeight_field B P,
    metricCrossTerm_add_right A.field B.field P.field
      (weight_field_smooth B) (weight_field_smooth P)]
  abel

/-- Combine Stage-2 solves `Z` (for `-2 G(dX, dY)`) and `R` (for `-2 G(dX, dP)`)
into `appendQuarticWeight Z R` solving `quarticThirdForcing X (appendQuarticWeight Y P)`. -/
def quarticWeightPrices_stage2_split
    {A B P C R : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {t σ h v K₁ L₁ K₂ L₂ : ℝ} (hv : 0 ≤ v)
    (pZ : QuarticWeightPrices 2 (quarticThirdForcing A B) C F e z m t σ h v K₁ L₁)
    (pR : QuarticWeightPrices 2 (quarticThirdForcing A P) R F e z m t σ h v K₂ L₂) :
    QuarticWeightPrices 2 (quarticThirdForcing A (appendQuarticWeight B P))
      (appendQuarticWeight C R) F e z m t σ h v (K₁ + K₂) (L₁ + L₂) := by
  rw [quarticThirdForcing_append_right A B P]
  exact quarticWeightPrices_append he hz hv pZ pR

/-- Exact Stage-3 (`quarticFourthForcing`) decomposition for `W₁ = Y + P`, `W₂ = Z + R`. -/
theorem quarticFourthForcing_twoScale (A B P C R : QuarticWeight n M) :
    quarticFourthForcing A (appendQuarticWeight B P) (appendQuarticWeight C R) =
      quarticFourthForcing A B C - metricCrossTerm (I := IM) B.field P.field -
        metricCrossTerm (I := IM) A.field R.field - inducedMetric (I := IM) P.field := by
  unfold quarticFourthForcing
  rw [appendQuarticWeight_field B P, appendQuarticWeight_field C R,
    metricCrossTerm_add_right A.field C.field R.field
      (weight_field_smooth C) (weight_field_smooth R),
    inducedMetric_add_eq B.field P.field
      (weight_field_smooth B) (weight_field_smooth P)]
  abel

end TwoScaleForcingIdentities

/-! ## Section 3: Disjoint-Register (`Sum.inl` vs `Sum.inr`) Fourier Cancellation -/

section DisjointRegisterFourier

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Row" => κ →₀ ℤ

/-- Every mode label of `W` is supported strictly on the left (`Sum.inl`) register. -/
def HasOnlyLeftLabels (W : MixedPhysicalWeight Reg n M) : Prop :=
  ∀ j k, W.label j (Sum.inr k) = 0

/-- Every mode label of `W` uses at least one left (`Sum.inl`) coordinate. -/
def HasSomeLeftLabel (W : MixedPhysicalWeight Reg n M) : Prop :=
  ∀ j, ∃ k, W.label j (Sum.inl k) ≠ 0

/-- Every mode label of `W` is supported strictly on the right (`Sum.inr`) register. -/
def HasOnlyRightLabels (W : MixedPhysicalWeight Reg n M) : Prop :=
  ∀ j k, W.label j (Sum.inl k) = 0

/-- Every mode label of `W` uses at least one right (`Sum.inr`) coordinate. -/
def HasSomeRightLabel (W : MixedPhysicalWeight Reg n M) : Prop :=
  ∀ j, ∃ k, W.label j (Sum.inr k) ≠ 0

theorem hasOnlyLeftLabels_scale (W : MixedPhysicalWeight Reg n M) (c : ℝ)
    (h : HasOnlyLeftLabels W) : HasOnlyLeftLabels (scaleMixedWeight W c) := h

theorem hasOnlyRightLabels_scale (W : MixedPhysicalWeight Reg n M) (c : ℝ)
    (h : HasOnlyRightLabels W) : HasOnlyRightLabels (scaleMixedWeight W c) := h

theorem hasSomeRightLabel_scale (W : MixedPhysicalWeight Reg n M) (c : ℝ)
    (h : HasSomeRightLabel W) : HasSomeRightLabel (scaleMixedWeight W c) := h

theorem scaleMixedWeight_mean_zero (W : MixedPhysicalWeight κ n M) (c : ℝ)
    (hm : W.weight.mean = 0) : (scaleMixedWeight W c).weight.mean = 0 := by
  change c • W.weight.mean = 0
  rw [hm, smul_zero]

private def gramSlotTerm {G : Type*} [AddCommGroup G] (k₁ k₂ : G) (L R : Y × Y) :
    (G →₀ ℝ) × (G →₀ ℝ) :=
  (Finsupp.single (k₁ - k₂) ((inner ℝ L.1 R.1 + inner ℝ L.2 R.2) / 2) +
      Finsupp.single (k₁ + k₂) ((inner ℝ L.1 R.1 - inner ℝ L.2 R.2) / 2),
    Finsupp.single (k₁ - k₂) ((inner ℝ L.2 R.1 - inner ℝ L.1 R.2) / 2) +
      Finsupp.single (k₁ + k₂) ((inner ℝ L.2 R.1 + inner ℝ L.1 R.2) / 2))

private theorem gramSlotTerm_zero_left {G : Type*} [AddCommGroup G] (k₁ k₂ : G) (R : Y × Y) :
    gramSlotTerm k₁ k₂ 0 R = 0 := by
  apply Prod.ext <;> simp [gramSlotTerm]

private theorem gramSlotTerm_zero_right {G : Type*} [AddCommGroup G] (k₁ k₂ : G) (L : Y × Y) :
    gramSlotTerm k₁ k₂ L 0 = 0 := by
  apply Prod.ext <;> simp [gramSlotTerm]

private theorem physicalGramCoefficients_eq_slot_sum {G : Type*} [AddCommGroup G]
    {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa G) (kb : LiftedWeightCarriers pb G)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    physicalGramCoefficients ka kb e z u v =
      ∑ i : Option (Fin A.count), ∑ j : Option (Fin B.count),
        gramSlotTerm (ka.slotLabel i) (kb.slotLabel j)
          (realVelocityCoefficients pa e z u i) (realVelocityCoefficients pb e z v j) := by
  unfold physicalGramCoefficients trigGramCoefficients
  simp only [Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
    Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ i : Option (Fin A.count), ∀ j : Option (Fin A.count),
      gramSlotTerm (n := n) (ka.slotLabel i) (ka.slotLabel j) (realVelocityCoefficients pa e z u i) (0 : Y × Y) = 0 :=
    fun i j ↦ gramSlotTerm_zero_right (n := n) _ _ _
  have h2 : ∀ i : Option (Fin B.count), ∀ j : Option (Fin A.count),
      gramSlotTerm (n := n) (kb.slotLabel i) (ka.slotLabel j) (0 : Y × Y) (0 : Y × Y) = 0 :=
    fun i j ↦ gramSlotTerm_zero_left (n := n) _ _ _
  have h3 : ∀ i : Option (Fin B.count), ∀ j : Option (Fin B.count),
      gramSlotTerm (n := n) (kb.slotLabel i) (kb.slotLabel j) (0 : Y × Y) (realVelocityCoefficients pb e z v j) = 0 :=
    fun i j ↦ gramSlotTerm_zero_left (n := n) _ _ _
  change (∑ i, ((∑ j, gramSlotTerm (n := n) (ka.slotLabel i) (ka.slotLabel j)
          (realVelocityCoefficients pa e z u i) (0 : Y × Y)) +
        (∑ j, gramSlotTerm (n := n) (ka.slotLabel i) (kb.slotLabel j)
          (realVelocityCoefficients pa e z u i) (realVelocityCoefficients pb e z v j)))) +
      (∑ i, ((∑ j, gramSlotTerm (n := n) (kb.slotLabel i) (ka.slotLabel j) (0 : Y × Y) (0 : Y × Y)) +
        (∑ j, gramSlotTerm (n := n) (kb.slotLabel i) (kb.slotLabel j) (0 : Y × Y)
          (realVelocityCoefficients pb e z v j)))) = _
  simp only [h1, h2, h3, Finset.sum_const_zero, zero_add, add_zero]

private theorem realVelocityCoefficients_none_of_mean_zero
    {W : QuarticWeight n M} (T : WeightCarrierTable W) (hm : W.mean = 0)
    (e : OpenPartialHomeomorph M X) (z u : X) :
    realVelocityCoefficients T e z u none = 0 := by
  have hv0 : weightChartVelocity e (0 : M → Y) z u = 0 := by
    unfold weightChartVelocity
    rw [actualVelocity_zero]
    rfl
  apply Prod.ext <;> ext c <;>
    simp [realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot, weightRealSlot,
      weightImagSlot, hm, hv0, demodulatedVelocity]

private theorem realVelocityCoefficients_append_none
    (B C : MixedPhysicalWeight κ n M) (hCmean : C.weight.mean = 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u : X) :
    realVelocityCoefficients
      (WeightCarrierTable.integer (appendMixedWeight B C).weight (appendMixedWeight B C).label φ wave)
      e z u none =
    realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z u none := by
  have hm : (appendMixedWeight B C).weight.mean = B.weight.mean := by
    change B.weight.mean + C.weight.mean = B.weight.mean
    rw [hCmean, add_zero]
  simp only [realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot, weightRealSlot,
    weightImagSlot, hm]

private theorem realVelocityCoefficients_append_inl
    (B C : MixedPhysicalWeight κ n M) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X) (b : Fin B.weight.count) :
    realVelocityCoefficients
      (WeightCarrierTable.integer (appendMixedWeight B C).weight (appendMixedWeight B C).label φ wave)
      e z u (some (finSumFinEquiv (Sum.inl b))) =
    realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z u (some b) := by
  simp only [realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot, weightRealSlot,
    weightImagSlot, WeightCarrierTable.integer, appendMixedWeight, appendQuarticWeight,
    Equiv.symm_apply_apply, Sum.elim_inl]

private theorem realVelocityCoefficients_append_inr
    (B C : MixedPhysicalWeight κ n M) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X) (c : Fin C.weight.count) :
    realVelocityCoefficients
      (WeightCarrierTable.integer (appendMixedWeight B C).weight (appendMixedWeight B C).label φ wave)
      e z u (some (finSumFinEquiv (Sum.inr c))) =
    realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z u (some c) := by
  simp only [realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot, weightRealSlot,
    weightImagSlot, WeightCarrierTable.integer, appendMixedWeight, appendQuarticWeight,
    Equiv.symm_apply_apply, Sum.elim_inr]

private theorem realVelocityCoefficients_scale
    (W : MixedPhysicalWeight κ n M) (hImag : ∀ j, ContMDiff IM IY ∞ (W.weight.imagField j))
    (c : ℝ) (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u : X)
    (i : Option (Fin W.weight.count)) :
    realVelocityCoefficients
      (WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label φ wave)
      e z u i =
    (c • (realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label φ wave) e z u i).1,
     c • (realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label φ wave) e z u i).2) := by
  have hvelR : weightChartVelocity e (weightRealSlot (scaleQuarticWeight W.weight c) i) z u =
      c • weightChartVelocity e (weightRealSlot W.weight i) z u := by
    cases i with
    | none =>
      unfold weightChartVelocity weightRealSlot scaleQuarticWeight
      dsimp only
      rw [show actualVelocity (I := IM) (c • W.weight.mean) (e.symm z) =
        c • actualVelocity (I := IM) W.weight.mean (e.symm z) from
        ambientDerivative_const_rescale W.weight.mean W.weight.meanSmooth c (e.symm z)]
      rfl
    | some j =>
      unfold weightChartVelocity weightRealSlot scaleQuarticWeight
      dsimp only
      rw [show actualVelocity (I := IM) (c • W.weight.realField j) (e.symm z) =
        c • actualVelocity (I := IM) (W.weight.realField j) (e.symm z) from
        ambientDerivative_const_rescale (W.weight.realField j) (W.weight.realSmooth j) c (e.symm z)]
      rfl
  have hvelI : weightChartVelocity e (weightImagSlot (scaleQuarticWeight W.weight c) i) z u =
      c • weightChartVelocity e (weightImagSlot W.weight i) z u := by
    cases i with
    | none =>
      change weightChartVelocity e (0 : M → Y) z u = c • weightChartVelocity e (0 : M → Y) z u
      have hv0 : weightChartVelocity e (0 : M → Y) z u = 0 := by
        unfold weightChartVelocity; rw [actualVelocity_zero]; rfl
      rw [hv0, smul_zero]
    | some j =>
      unfold weightChartVelocity weightImagSlot scaleQuarticWeight
      dsimp only
      rw [show actualVelocity (I := IM) (c • W.weight.imagField j) (e.symm z) =
        c • actualVelocity (I := IM) (W.weight.imagField j) (e.symm z) from
        ambientDerivative_const_rescale (W.weight.imagField j) (hImag j) c (e.symm z)]
      rfl
  have hfourier (k : Fin (criticalDim n)) :
      weightFourierVelocity (scaleMixedWeight W c).weight
        (WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label φ wave).phase
        e i z u k =
      (c : ℂ) * weightFourierVelocity W.weight
        (WeightCarrierTable.integer W.weight W.label φ wave).phase e i z u k := by
    unfold weightFourierVelocity demodulatedVelocity
    change (weightPhaseSlot (WeightCarrierTable.integer W.weight W.label φ wave).phase i z)⁻¹ *
        ((weightChartVelocity e (weightRealSlot (scaleQuarticWeight W.weight c) i) z u k : ℂ) +
        Complex.I * (weightChartVelocity e (weightImagSlot (scaleQuarticWeight W.weight c) i) z u k : ℂ)) = _
    rw [hvelR, hvelI]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  apply Prod.ext <;> ext k
  · change (weightFourierVelocity (scaleMixedWeight W c).weight
        (WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label φ wave).phase
        e i z u k).re =
      c * (weightFourierVelocity W.weight
        (WeightCarrierTable.integer W.weight W.label φ wave).phase e i z u k).re
    rw [hfourier k, Complex.re_ofReal_mul]
  · change -(weightFourierVelocity (scaleMixedWeight W c).weight
        (WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label φ wave).phase
        e i z u k).im =
      c * -(weightFourierVelocity W.weight
        (WeightCarrierTable.integer W.weight W.label φ wave).phase e i z u k).im
    rw [hfourier k, Complex.im_ofReal_mul]
    ring

/-- **Full Fourier-table right additivity under `appendMixedWeight`** whenever `C.weight.mean = 0`. -/
theorem physicalGramCoefficients_append_right
    (A B C : MixedPhysicalWeight κ n M) (hCmean : C.weight.mean = 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    physicalGramCoefficients (A.carriers φ wave) ((appendMixedWeight B C).carriers φ wave) e z u v =
      physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v +
      physicalGramCoefficients (A.carriers φ wave) (C.carriers φ wave) e z u v := by
  rw [physicalGramCoefficients_eq_slot_sum, physicalGramCoefficients_eq_slot_sum,
    physicalGramCoefficients_eq_slot_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_option]
  have hC0 : realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z v none = 0 :=
    realVelocityCoefficients_none_of_mean_zero _ hCmean e z v
  rw [hC0, gramSlotTerm_zero_right, zero_add]
  have hnone :
      gramSlotTerm ((A.carriers φ wave).slotLabel i)
          (((appendMixedWeight B C).carriers φ wave).slotLabel none)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i)
          (realVelocityCoefficients (WeightCarrierTable.integer (appendMixedWeight B C).weight
            (appendMixedWeight B C).label φ wave) e z v none) =
      gramSlotTerm ((A.carriers φ wave).slotLabel i) ((B.carriers φ wave).slotLabel none)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z v none) := by
    rw [realVelocityCoefficients_append_none B C hCmean]
    rfl
  have hmodes :
      (∑ j : Fin (B.weight.count + C.weight.count),
        gramSlotTerm ((A.carriers φ wave).slotLabel i)
          (((appendMixedWeight B C).carriers φ wave).slotLabel (some j))
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i)
          (realVelocityCoefficients (WeightCarrierTable.integer (appendMixedWeight B C).weight
            (appendMixedWeight B C).label φ wave) e z v (some j))) =
      (∑ b : Fin B.weight.count,
        gramSlotTerm ((A.carriers φ wave).slotLabel i) ((B.carriers φ wave).slotLabel (some b))
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z v (some b))) +
      (∑ c : Fin C.weight.count,
        gramSlotTerm ((A.carriers φ wave).slotLabel i) ((C.carriers φ wave).slotLabel (some c))
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i)
          (realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z v (some c))) := by
    rw [← finSumFinEquiv.sum_comp]
    simp only [Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl; intro b _
      rw [realVelocityCoefficients_append_inl]
      change gramSlotTerm _ (Sum.elim B.label C.label (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl b)))) _ _ = _
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      rfl
    · apply Finset.sum_congr rfl; intro c _
      rw [realVelocityCoefficients_append_inr]
      change gramSlotTerm _ (Sum.elim B.label C.label (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr c)))) _ _ = _
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      rfl
  rw [hnone]
  change _ + (∑ j : Fin (B.weight.count + C.weight.count),
      gramSlotTerm ((A.carriers φ wave).slotLabel i)
        (((appendMixedWeight B C).carriers φ wave).slotLabel (some j))
        (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i)
        (realVelocityCoefficients (WeightCarrierTable.integer (appendMixedWeight B C).weight
          (appendMixedWeight B C).label φ wave) e z v (some j))) = _
  rw [hmodes, add_assoc]

private lemma slotLabel_append_inl
    (B C : MixedPhysicalWeight κ n M) (φ : κ → X → ℝ) (wave : κ → ℝ) (b : Fin B.weight.count) :
    ((appendMixedWeight B C).carriers φ wave).slotLabel (some (finSumFinEquiv (Sum.inl b))) =
      (B.carriers φ wave).slotLabel (some b) := by
  change Sum.elim B.label C.label (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl b))) = B.label b
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]

private lemma slotLabel_append_inr
    (B C : MixedPhysicalWeight κ n M) (φ : κ → X → ℝ) (wave : κ → ℝ) (c : Fin C.weight.count) :
    ((appendMixedWeight B C).carriers φ wave).slotLabel (some (finSumFinEquiv (Sum.inr c))) =
      (C.carriers φ wave).slotLabel (some c) := by
  change Sum.elim B.label C.label (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr c))) = C.label c
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]

/-- **Full Fourier-table left additivity under `appendMixedWeight`** whenever `C.weight.mean = 0`. -/
theorem physicalGramCoefficients_append_left
    (A B C : MixedPhysicalWeight κ n M) (hCmean : C.weight.mean = 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    physicalGramCoefficients ((appendMixedWeight B C).carriers φ wave) (A.carriers φ wave) e z u v =
      physicalGramCoefficients (B.carriers φ wave) (A.carriers φ wave) e z u v +
      physicalGramCoefficients (C.carriers φ wave) (A.carriers φ wave) e z u v := by
  rw [physicalGramCoefficients_eq_slot_sum, physicalGramCoefficients_eq_slot_sum,
    physicalGramCoefficients_eq_slot_sum]
  have hsplit (W : MixedPhysicalWeight κ n M) :
      (∑ i : Option (Fin W.weight.count), ∑ j : Option (Fin A.weight.count),
        gramSlotTerm ((W.carriers φ wave).slotLabel i) ((A.carriers φ wave).slotLabel j)
          (realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label φ wave) e z u i)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j)) =
      (∑ j : Option (Fin A.weight.count),
        gramSlotTerm ((W.carriers φ wave).slotLabel none) ((A.carriers φ wave).slotLabel j)
          (realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label φ wave) e z u none)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j)) +
      (∑ i : Fin W.weight.count, ∑ j : Option (Fin A.weight.count),
        gramSlotTerm ((W.carriers φ wave).slotLabel (some i)) ((A.carriers φ wave).slotLabel j)
          (realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label φ wave) e z u (some i))
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j)) :=
    Fintype.sum_option _
  rw [hsplit (appendMixedWeight B C), hsplit B, hsplit C]
  have hC0 : realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z u none = 0 :=
    realVelocityCoefficients_none_of_mean_zero _ hCmean e z u
  have hC0sum : (∑ j : Option (Fin A.weight.count),
      gramSlotTerm ((C.carriers φ wave).slotLabel none) ((A.carriers φ wave).slotLabel j)
        (realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z u none)
        (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j)) = 0 := by
    simp only [hC0, gramSlotTerm_zero_left, Finset.sum_const_zero]
  rw [hC0sum, zero_add]
  have hnone :
      (∑ j : Option (Fin A.weight.count),
        gramSlotTerm (((appendMixedWeight B C).carriers φ wave).slotLabel none)
          ((A.carriers φ wave).slotLabel j)
          (realVelocityCoefficients (WeightCarrierTable.integer (appendMixedWeight B C).weight
            (appendMixedWeight B C).label φ wave) e z u none)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j)) =
      ∑ j : Option (Fin A.weight.count),
        gramSlotTerm ((B.carriers φ wave).slotLabel none) ((A.carriers φ wave).slotLabel j)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z u none)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j) := by
    apply Finset.sum_congr rfl; intro j _
    rw [realVelocityCoefficients_append_none B C hCmean]
    rfl
  have hmodes :
      (∑ i : Fin (appendMixedWeight B C).weight.count,
        ∑ j : Option (Fin A.weight.count),
          gramSlotTerm (((appendMixedWeight B C).carriers φ wave).slotLabel (some i))
            ((A.carriers φ wave).slotLabel j)
            (realVelocityCoefficients (WeightCarrierTable.integer (appendMixedWeight B C).weight
              (appendMixedWeight B C).label φ wave) e z u (some i))
            (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j)) =
      (∑ b : Fin B.weight.count,
        ∑ j : Option (Fin A.weight.count),
          gramSlotTerm ((B.carriers φ wave).slotLabel (some b)) ((A.carriers φ wave).slotLabel j)
            (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z u (some b))
            (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j)) +
      (∑ c : Fin C.weight.count,
        ∑ j : Option (Fin A.weight.count),
          gramSlotTerm ((C.carriers φ wave).slotLabel (some c)) ((A.carriers φ wave).slotLabel j)
            (realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z u (some c))
            (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j)) := by
    let eFin : Fin B.weight.count ⊕ Fin C.weight.count ≃ Fin (appendMixedWeight B C).weight.count :=
      finSumFinEquiv
    rw [← eFin.sum_comp, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro j _
      dsimp only [eFin]
      rw [realVelocityCoefficients_append_inl, slotLabel_append_inl]
    · apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro j _
      dsimp only [eFin]
      rw [realVelocityCoefficients_append_inr, slotLabel_append_inr]
  rw [hnone, hmodes, add_assoc]

/-- Quadratic scaling of the DC self-Gram `formalTrigMean (physicalGramCoefficients P P)` under `scaleMixedWeight P c`. -/
theorem formalTrigMean_scale_self
    (P : MixedPhysicalWeight κ n M) (hImag : ∀ j, ContMDiff IM IY ∞ (P.weight.imagField j))
    (c : ℝ) (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients
        ((scaleMixedWeight P c).carriers φ wave) ((scaleMixedWeight P c).carriers φ wave) e z u v) =
      c ^ 2 * formalTrigMean (physicalGramCoefficients (P.carriers φ wave) (P.carriers φ wave) e z u v) := by
  classical
  have hEq : ∀ (A : MixedPhysicalWeight κ n M),
      formalTrigMean (physicalGramCoefficients (A.carriers φ wave) (A.carriers φ wave) e z u v) =
        ∑ i, ∑ j,
          let L := realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i
          let R := realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j
          (if (A.carriers φ wave).slotLabel i = (A.carriers φ wave).slotLabel j then
            (inner ℝ L.1 R.1 + inner ℝ L.2 R.2) / 2 else 0) +
          (if (A.carriers φ wave).slotLabel i + (A.carriers φ wave).slotLabel j = 0 then
            (inner ℝ L.1 R.1 - inner ℝ L.2 R.2) / 2 else 0) := by
    intro A
    rw [physicalGramCoefficients_mean]
    simp only [Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
      Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
      add_zero, zero_add, sub_zero, zero_div, ite_self, Finset.sum_const_zero]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rfl
  rw [hEq (scaleMixedWeight P c), hEq P, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hL := realVelocityCoefficients_scale P hImag c φ wave e z u i
  have hR := realVelocityCoefficients_scale P hImag c φ wave e z v j
  dsimp only
  rw [hL, hR]
  have hlab : ∀ p, ((scaleMixedWeight P c).carriers φ wave).slotLabel p = (P.carriers φ wave).slotLabel p := by
    intro p; cases p <;> rfl
  simp only [hlab, real_inner_smul_left, real_inner_smul_right]
  split_ifs <;> ring

/-- **Disjoint-register Zero-DC Theorem.**
If `A` uses only `Sum.inl` labels, `B` uses at least one `Sum.inr` label on every mode,
and `B.weight.mean = 0`, then BOTH ordered cross-Grams have identically zero DC component. -/
theorem physicalGram_zero_dc_of_disjoint_registers
    (A B : MixedPhysicalWeight Reg n M)
    (hA : HasOnlyLeftLabels A) (hB : HasSomeRightLabel B) (hBmean : B.weight.mean = 0)
    (φ : Reg → X → ℝ) (wave : Reg → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v) = 0 ∧
    formalTrigMean (physicalGramCoefficients (B.carriers φ wave) (A.carriers φ wave) e z u v) = 0 := by
  classical
  have hAzero : ∀ p : Option (Fin A.weight.count), ∀ k : ℕ,
      (A.carriers φ wave).slotLabel p (Sum.inr k) = 0 := by
    intro p k
    cases p with
    | none => rfl
    | some i => exact hA i k
  have hnoMatch : ∀ (p : Option (Fin A.weight.count)) (j : Fin B.weight.count),
      (A.carriers φ wave).slotLabel p ≠ (B.carriers φ wave).slotLabel (some j) ∧
      (A.carriers φ wave).slotLabel p + (B.carriers φ wave).slotLabel (some j) ≠ 0 := by
    intro p j
    obtain ⟨k, hk⟩ := hB j
    constructor
    · intro heq
      have := DFunLike.congr_fun heq (Sum.inr k)
      rw [hAzero p k] at this
      exact hk this.symm
    · intro hadd
      have := DFunLike.congr_fun hadd (Sum.inr k)
      simp only [Finsupp.add_apply, Finsupp.zero_apply, hAzero p k, zero_add] at this
      exact hk this
  have hB0 (w : X) :
      realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z w none = 0 :=
    realVelocityCoefficients_none_of_mean_zero _ hBmean e z w
  have hLeft : formalTrigMean (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v) = 0 := by
    rw [physicalGramCoefficients_mean]
    simp only [Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
      Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
      add_zero, zero_add, sub_zero, zero_div, ite_self, Finset.sum_const_zero]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    cases q with
    | none => simp [hB0 v]
    | some j =>
      obtain ⟨hne, hadd⟩ := hnoMatch p j
      simp [hne, hadd]
  refine ⟨hLeft, ?_⟩
  rw [show formalTrigMean (physicalGramCoefficients (B.carriers φ wave) (A.carriers φ wave) e z u v) =
    formalTrigMean (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z v u) from
      physicalGram_zero_transpose (B.carriers φ wave) (A.carriers φ wave) e z u v]
  rw [physicalGramCoefficients_mean]
  simp only [Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
    Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
    add_zero, zero_add, sub_zero, zero_div, ite_self, Finset.sum_const_zero]
  apply Finset.sum_eq_zero; intro p _
  apply Finset.sum_eq_zero; intro q _
  cases q with
  | none => simp [hB0 u]
  | some j =>
    obtain ⟨hne, hadd⟩ := hnoMatch p j
    simp [hne, hadd]

/-- **Exact Two-Scale Stage-3 Formal Mean Identity.**
Adding fine right-register `P` to Stage 1 (`Y + P`) and cross-response `R` to Stage 2 (`Z + R`)
shifts the Stage-3 formal mean by EXACTLY `-formalTrigMean(gram P P)` with ZERO cross DC terms. -/
theorem twoScale_stage3_formalMean
    (L : MixedPhysicalSite Reg «ι» n M)
    (A B P C R : MixedPhysicalWeight Reg n M)
    (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B)
    (hP : HasSomeRightLabel P) (hPmean : P.weight.mean = 0)
    (hR : HasSomeRightLabel R) (hRmean : R.weight.mean = 0)
    (a : «ι») (u v z : X) :
    (mixedChartLift L A (appendMixedWeight B P) (appendMixedWeight C R) 2).formalMean a (L.chart a) u v z =
      (mixedChartLift L A B C 2).formalMean a (L.chart a) u v z -
        formalTrigMean (physicalGramCoefficients (P.carriers (L.phase a) (L.wavelength a))
          (P.carriers (L.phase a) (L.wavelength a)) (L.chart a) z u v) := by
  let φ := L.phase a
  let wave := L.wavelength a
  let e := L.chart a
  let g (U V : MixedPhysicalWeight Reg n M) :=
    formalTrigMean (physicalGramCoefficients (U.carriers φ wave) (V.carriers φ wave) e z u v)
  have hAR : g A R = 0 ∧ g R A = 0 :=
    physicalGram_zero_dc_of_disjoint_registers A R hA hR hRmean φ wave e z u v
  have hBP : g B P = 0 ∧ g P B = 0 :=
    physicalGram_zero_dc_of_disjoint_registers B P hB hP hPmean φ wave e z u v
  have hA_CR : g A (appendMixedWeight C R) = g A C + g A R := by
    change (physicalGramCoefficients _ _ e z u v).1 0 = _
    rw [physicalGramCoefficients_append_right A C R hRmean φ wave e z u v]
    rfl
  have hCR_A : g (appendMixedWeight C R) A = g C A + g R A := by
    change (physicalGramCoefficients _ _ e z u v).1 0 = _
    rw [physicalGramCoefficients_append_left A C R hRmean φ wave e z u v]
    rfl
  have hBP_BP : g (appendMixedWeight B P) (appendMixedWeight B P) =
      g B B + g B P + g P B + g P P := by
    change (physicalGramCoefficients _ _ e z u v).1 0 = _
    rw [physicalGramCoefficients_append_left (appendMixedWeight B P) B P hPmean φ wave e z u v,
      physicalGramCoefficients_append_right B B P hPmean φ wave e z u v,
      physicalGramCoefficients_append_right P B P hPmean φ wave e z u v]
    change (g B B + g B P) + (g P B + g P P) = _
    ring
  change -(g A (appendMixedWeight C R) + g (appendMixedWeight C R) A +
      g (appendMixedWeight B P) (appendMixedWeight B P)) =
    -(g A C + g C A + g B B) - g P P
  rw [hA_CR, hCR_A, hBP_BP, hAR.1, hAR.2, hBP.1, hBP.2]
  ring

/-- **Two-Scale Stage-3 Formal Mean in Terms of `mixedFourthZeroTensor`.**
On every chart target `z ∈ (site.chart a).target`, the Stage-3 formal mean for
`(X, Y + P, Z + R)` is identically `mixedFourthZeroTensor live X Y Z - [G(dP, dP)]_0` —
the exact Stage-0 form for target `T₄ := mixedFourthZeroTensor live X Y Z` and primary `P`! -/
theorem twoScale_stage3_formalMean_eq_fourthZeroTensor_sub
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (A B P C R : MixedPhysicalWeight Reg n M)
    (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B)
    (hP : HasSomeRightLabel P) (hPmean : P.weight.mean = 0)
    (hR : HasSomeRightLabel R) (hRmean : R.weight.mean = 0)
    (a : «ι») (z u v : X) (hz : z ∈ (site.chart a).target) :
    let live := site.withMaterialPhases phase wave
    (mixedChartLift live A (appendMixedWeight B P) (appendMixedWeight C R) 2).formalMean a
        (live.chart a) u v z =
      chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live A B C).val u v z -
        formalTrigMean (physicalGramCoefficients (P.carriers (live.phase a) (live.wavelength a))
          (P.carriers (live.phase a) (live.wavelength a)) (live.chart a) z u v) := by
  intro live
  rw [twoScale_stage3_formalMean live A B P C R hA hB hP hPmean hR hRmean a u v z,
    mixed_fourth_zero_tensor_mean site phase wave A B C a z u v hz]

/-- Every active character in `physicalGramCoefficients A B` for left-register `A` and
right-register `B` (both zero-mean) has BOTH a nonzero `Sum.inl` coordinate AND a nonzero
`Sum.inr` coordinate — hence `2 ≤ m.support.card` (ZERO DC, ZERO single-letter harmonics!). -/
theorem cross_twoScale_gram_support_of_nonzero
    (A B : MixedPhysicalWeight Reg n M)
    (hAl : HasOnlyLeftLabels A) (hAs : HasSomeLeftLabel A) (hAm : A.weight.mean = 0)
    (hBr : HasOnlyRightLabels B) (hBs : HasSomeRightLabel B) (hBm : B.weight.mean = 0)
    (φ : Reg → X → ℝ) (wave : Reg → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X)
    (m : Reg →₀ ℤ)
    (hact : (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).1 m ≠ 0 ∨
            (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).2 m ≠ 0) :
    (∃ k₁, m (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, m (Sum.inr k₂) ≠ 0) ∧ 2 ≤ m.support.card := by
  classical
  have hgood (i : Fin A.weight.count) (j : Fin B.weight.count) :
      ∀ s : Reg →₀ ℤ, (s = A.label i - B.label j ∨ s = A.label i + B.label j) →
        (∃ k₁, s (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, s (Sum.inr k₂) ≠ 0) := by
    intro s hs
    obtain ⟨k₁, hk₁⟩ := hAs i
    obtain ⟨k₂, hk₂⟩ := hBs j
    rcases hs with rfl | rfl
    · refine ⟨⟨k₁, ?_⟩, ⟨k₂, ?_⟩⟩
      · simp [hBr j k₁, hk₁]
      · simp [hAl i k₂, hk₂]
    · refine ⟨⟨k₁, ?_⟩, ⟨k₂, ?_⟩⟩
      · simp [hBr j k₁, hk₁]
      · simp [hAl i k₂, hk₂]
  have hzero_of_bad :
      ¬ ((∃ k₁, m (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, m (Sum.inr k₂) ≠ 0)) →
      (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).1 m = 0 ∧
      (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).2 m = 0 := by
    intro hbad
    rw [physicalGramCoefficients_eq_slot_sum]
    have hA0 := realVelocityCoefficients_none_of_mean_zero
      (WeightCarrierTable.integer A.weight A.label φ wave) hAm e z u
    have hB0 := realVelocityCoefficients_none_of_mean_zero
      (WeightCarrierTable.integer B.weight B.label φ wave) hBm e z v
    have hterm (p : Option (Fin A.weight.count)) (q : Option (Fin B.weight.count)) :
        (gramSlotTerm ((A.carriers φ wave).slotLabel p) ((B.carriers φ wave).slotLabel q)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u p)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z v q)).1 m = 0 ∧
        (gramSlotTerm ((A.carriers φ wave).slotLabel p) ((B.carriers φ wave).slotLabel q)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u p)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z v q)).2 m = 0 := by
      cases p with
      | none => rw [hA0, gramSlotTerm_zero_left]; exact ⟨rfl, rfl⟩
      | some i =>
        cases q with
        | none => rw [hB0, gramSlotTerm_zero_right]; exact ⟨rfl, rfl⟩
        | some j =>
          have hne₁ : A.label i - B.label j ≠ m := fun h ↦ hbad (hgood i j m (Or.inl h.symm))
          have hne₂ : A.label i + B.label j ≠ m := fun h ↦ hbad (hgood i j m (Or.inr h.symm))
          simp [gramSlotTerm, LiftedWeightCarriers.slotLabel, MixedPhysicalWeight.carriers,
            LiftedWeightCarriers.integer, hne₁, hne₂]
    constructor
    · simp only [Prod.fst_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ (hterm p q).1
    · simp only [Prod.snd_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ (hterm p q).2
  have hboth : (∃ k₁, m (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, m (Sum.inr k₂) ≠ 0) := by
    by_contra hbad
    obtain ⟨h1, h2⟩ := hzero_of_bad hbad
    exact hact.elim (fun h ↦ h h1) (fun h ↦ h h2)
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hboth
  refine ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ?_⟩
  have hsub : ({Sum.inl k₁, Sum.inr k₂} : Finset Reg) ⊆ m.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr hk₁
    · exact Finsupp.mem_support_iff.mpr hk₂
  have hcard : ({Sum.inl k₁, Sum.inr k₂} : Finset Reg).card = 2 := by
    rw [Finset.card_pair]
    exact Sum.inl_ne_inr
  calc
    2 = ({Sum.inl k₁, Sum.inr k₂} : Finset Reg).card := hcard.symm
    _ ≤ m.support.card := Finset.card_le_card hsub

/-- Same multi-letter guarantee for the reversed cross-Gram `physicalGramCoefficients B A`. -/
theorem cross_twoScale_gram_rev_support_of_nonzero
    (A B : MixedPhysicalWeight Reg n M)
    (hAl : HasOnlyLeftLabels A) (hAs : HasSomeLeftLabel A) (hAm : A.weight.mean = 0)
    (hBr : HasOnlyRightLabels B) (hBs : HasSomeRightLabel B) (hBm : B.weight.mean = 0)
    (φ : Reg → X → ℝ) (wave : Reg → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X)
    (m : Reg →₀ ℤ)
    (hact : (physicalGramCoefficients (B.carriers φ wave) (A.carriers φ wave) e z u v).1 m ≠ 0 ∨
            (physicalGramCoefficients (B.carriers φ wave) (A.carriers φ wave) e z u v).2 m ≠ 0) :
    (∃ k₁, m (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, m (Sum.inr k₂) ≠ 0) ∧ 2 ≤ m.support.card := by
  classical
  have hgood (j : Fin B.weight.count) (i : Fin A.weight.count) :
      ∀ s : Reg →₀ ℤ, (s = B.label j - A.label i ∨ s = B.label j + A.label i) →
        (∃ k₁, s (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, s (Sum.inr k₂) ≠ 0) := by
    intro s hs
    obtain ⟨k₁, hk₁⟩ := hAs i
    obtain ⟨k₂, hk₂⟩ := hBs j
    rcases hs with rfl | rfl
    · refine ⟨⟨k₁, ?_⟩, ⟨k₂, ?_⟩⟩
      · simp [hBr j k₁, hk₁]
      · simp [hAl i k₂, hk₂]
    · refine ⟨⟨k₁, ?_⟩, ⟨k₂, ?_⟩⟩
      · simp [hBr j k₁, hk₁]
      · simp [hAl i k₂, hk₂]
  have hzero_of_bad :
      ¬ ((∃ k₁, m (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, m (Sum.inr k₂) ≠ 0)) →
      (physicalGramCoefficients (B.carriers φ wave) (A.carriers φ wave) e z u v).1 m = 0 ∧
      (physicalGramCoefficients (B.carriers φ wave) (A.carriers φ wave) e z u v).2 m = 0 := by
    intro hbad
    rw [physicalGramCoefficients_eq_slot_sum]
    have hA0 := realVelocityCoefficients_none_of_mean_zero
      (WeightCarrierTable.integer A.weight A.label φ wave) hAm e z v
    have hB0 := realVelocityCoefficients_none_of_mean_zero
      (WeightCarrierTable.integer B.weight B.label φ wave) hBm e z u
    have hterm (q : Option (Fin B.weight.count)) (p : Option (Fin A.weight.count)) :
        (gramSlotTerm ((B.carriers φ wave).slotLabel q) ((A.carriers φ wave).slotLabel p)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z u q)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v p)).1 m = 0 ∧
        (gramSlotTerm ((B.carriers φ wave).slotLabel q) ((A.carriers φ wave).slotLabel p)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z u q)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v p)).2 m = 0 := by
      cases q with
      | none => rw [hB0, gramSlotTerm_zero_left]; exact ⟨rfl, rfl⟩
      | some j =>
        cases p with
        | none => rw [hA0, gramSlotTerm_zero_right]; exact ⟨rfl, rfl⟩
        | some i =>
          have hne₁ : B.label j - A.label i ≠ m := fun h ↦ hbad (hgood j i m (Or.inl h.symm))
          have hne₂ : B.label j + A.label i ≠ m := fun h ↦ hbad (hgood j i m (Or.inr h.symm))
          simp [gramSlotTerm, LiftedWeightCarriers.slotLabel, MixedPhysicalWeight.carriers,
            LiftedWeightCarriers.integer, hne₁, hne₂]
    constructor
    · simp only [Prod.fst_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun p _ ↦ (hterm q p).1
    · simp only [Prod.snd_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun p _ ↦ (hterm q p).2
  have hboth : (∃ k₁, m (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, m (Sum.inr k₂) ≠ 0) := by
    by_contra hbad
    obtain ⟨h1, h2⟩ := hzero_of_bad hbad
    exact hact.elim (fun h ↦ h h1) (fun h ↦ h h2)
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hboth
  refine ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ?_⟩
  have hsub : ({Sum.inl k₁, Sum.inr k₂} : Finset Reg) ⊆ m.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr hk₁
    · exact Finsupp.mem_support_iff.mpr hk₂
  have hcard : ({Sum.inl k₁, Sum.inr k₂} : Finset Reg).card = 2 := by
    rw [Finset.card_pair]
    exact Sum.inl_ne_inr
  calc
    2 = ({Sum.inl k₁, Sum.inr k₂} : Finset Reg).card := hcard.symm
    _ ≤ m.support.card := Finset.card_le_card hsub

/-- **Stage-2 Cross-Forcing Pure Multi-Letter Theorem.**
Every active label `m` of `site.forcing X P Z 1` (`= -2 G(dX, dP)`) has BOTH a left coordinate
and a right coordinate, hence `2 ≤ m.support.card` (ZERO mean, ZERO single-letter harmonics!). -/
theorem cross_twoScale_forcing_active_support
    (site : MixedPhysicalSite Reg «ι» n M)
    (A P Z : MixedPhysicalWeight Reg n M)
    (hAl : HasOnlyLeftLabels A) (hAs : HasSomeLeftLabel A) (hAm : A.weight.mean = 0)
    (hPr : HasOnlyRightLabels P) (hPs : HasSomeRightLabel P) (hPm : P.weight.mean = 0)
    (b : «ι») (u v z : X) (m : Reg →₀ ℤ)
    (hact : foldedIntegerSource (site.forcing A P Z 1 b u v z) m ≠ 0) :
    (∃ k₁, m (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, m (Sum.inr k₂) ≠ 0) ∧ 2 ≤ m.support.card := by
  have hraw := (foldedIntegerSource_ne_zero_iff _ m).1 hact
  let g₁ := physicalGramCoefficients (A.carriers (site.phase b) (site.wavelength b))
    (P.carriers (site.phase b) (site.wavelength b)) (site.chart b) z u v
  let g₂ := physicalGramCoefficients (P.carriers (site.phase b) (site.wavelength b))
    (A.carriers (site.phase b) (site.wavelength b)) (site.chart b) z u v
  have hf : site.forcing A P Z 1 b u v z = -(g₁ + g₂) := rfl
  rw [hf] at hraw
  have hneg (s : Reg →₀ ℤ) :
      ((∃ k₁, (-s) (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, (-s) (Sum.inr k₂) ≠ 0) ∧ 2 ≤ (-s).support.card) →
      (∃ k₁, s (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, s (Sum.inr k₂) ≠ 0) ∧ 2 ≤ s.support.card := by
    rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hc⟩
    refine ⟨⟨k₁, ?_⟩, ⟨k₂, ?_⟩, ?_⟩
    · simpa only [Finsupp.neg_apply, neg_ne_zero] using hk₁
    · simpa only [Finsupp.neg_apply, neg_ne_zero] using hk₂
    · simpa only [Finsupp.support_neg] using hc
  have hsplit :
      (g₁.1 m ≠ 0 ∨ g₁.2 m ≠ 0) ∨ (g₂.1 m ≠ 0 ∨ g₂.2 m ≠ 0) ∨
      (g₁.1 (-m) ≠ 0 ∨ g₁.2 (-m) ≠ 0) ∨ (g₂.1 (-m) ≠ 0 ∨ g₂.2 (-m) ≠ 0) := by
    by_contra hall
    push Not at hall
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hall
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
      Finsupp.neg_apply, Finsupp.add_apply, a1, a2, b1, b2, c1, c2, d1, d2,
      add_zero, neg_zero, sub_zero, ne_eq, not_true_eq_false, or_self] at hraw
  rcases hsplit with h1 | h2 | h3 | h4
  · exact cross_twoScale_gram_support_of_nonzero A P hAl hAs hAm hPr hPs hPm
      (site.phase b) (site.wavelength b) (site.chart b) z u v m h1
  · exact cross_twoScale_gram_rev_support_of_nonzero A P hAl hAs hAm hPr hPs hPm
      (site.phase b) (site.wavelength b) (site.chart b) z u v m h2
  · exact hneg m (cross_twoScale_gram_support_of_nonzero A P hAl hAs hAm hPr hPs hPm
      (site.phase b) (site.wavelength b) (site.chart b) z u v (-m) h3)
  · exact hneg m (cross_twoScale_gram_rev_support_of_nonzero A P hAl hAs hAm hPr hPs hPm
      (site.phase b) (site.wavelength b) (site.chart b) z u v (-m) h4)

/-- Every word selected for `R` (`selectedReturnWordSet` of `site.forcing X P Z 1`) has
`2 ≤ m.support.card`, with at least one `Sum.inl` and one `Sum.inr` coordinate. -/
theorem selectedReturnWordSet_cross_twoScale_card_ge_two
    (site : MixedPhysicalSite Reg «ι» n M)
    (A P Z : MixedPhysicalWeight Reg n M)
    (hAl : HasOnlyLeftLabels A) (hAs : HasSomeLeftLabel A) (hAm : A.weight.mean = 0)
    (hPr : HasOnlyRightLabels P) (hPs : HasSomeRightLabel P) (hPm : P.weight.mean = 0)
    (pal : Finset Reg) (k : ℕ) (O : Set X) (b : «ι»)
    {m : Reg →₀ ℤ} (hm : m ∈ selectedReturnWordSet pal k O (site.forcing A P Z 1 b)) :
    (∃ k₁, m (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, m (Sum.inr k₂) ≠ 0) ∧ 2 ≤ m.support.card := by
  obtain ⟨_, _, _, y, _, u, v, hne⟩ := selectedReturnWordSet_spec hm
  exact cross_twoScale_forcing_active_support site A P Z hAl hAs hAm hPr hPs hPm b u v y m hne

/-- The Stage-2 cross-forcing `-2 G(dX, dP)` has identically zero formal mean (no mean solver needed for `R`). -/
theorem cross_twoScale_formalMean_eq_zero
    (site : MixedPhysicalSite Reg «ι» n M)
    (A P Z : MixedPhysicalWeight Reg n M)
    (hAl : HasOnlyLeftLabels A) (hPs : HasSomeRightLabel P) (hPm : P.weight.mean = 0)
    (b : «ι») (u v z : X) :
    (mixedChartLift site A P Z 1).formalMean b (site.chart b) u v z = 0 := by
  have h := physicalGram_zero_dc_of_disjoint_registers A P hAl hPs hPm
    (site.phase b) (site.wavelength b) (site.chart b) z u v
  change -(formalTrigMean (physicalGramCoefficients _ _ _ _ _ _) +
    formalTrigMean (physicalGramCoefficients _ _ _ _ _ _)) = 0
  rw [h.1, h.2, add_zero, neg_zero]

/-- Any cross-response `R` whose modes are supported on active words of `site.forcing X P Z 1`
AUTOMATICALLY satisfies `HasSomeRightLabel R`, `HasSomeLeftLabel R`, and `2 ≤ (R.label j).support.card`. -/
theorem cross_response_hasSomeRightLabel
    (site : MixedPhysicalSite Reg «ι» n M)
    (A P Z R : MixedPhysicalWeight Reg n M)
    (hAl : HasOnlyLeftLabels A) (hAs : HasSomeLeftLabel A) (hAm : A.weight.mean = 0)
    (hPr : HasOnlyRightLabels P) (hPs : HasSomeRightLabel P) (hPm : P.weight.mean = 0)
    (hActive : ∀ j : Fin R.weight.count,
      ∃ b y u v, foldedIntegerSource (site.forcing A P Z 1 b u v y) (R.label j) ≠ 0) :
    HasSomeLeftLabel R ∧ HasSomeRightLabel R ∧ ∀ j, 2 ≤ (R.label j).support.card := by
  have hall (j : Fin R.weight.count) :
      (∃ k₁, R.label j (Sum.inl k₁) ≠ 0) ∧ (∃ k₂, R.label j (Sum.inr k₂) ≠ 0) ∧
        2 ≤ (R.label j).support.card := by
    obtain ⟨b, y, u, v, hne⟩ := hActive j
    exact cross_twoScale_forcing_active_support site A P Z hAl hAs hAm hPr hPs hPm b u v y (R.label j) hne
  exact ⟨fun j ↦ (hall j).1, fun j ↦ (hall j).2.1, fun j ↦ (hall j).2.2⟩

/-- Left-register preservation: if both `A` and `B` have `HasOnlyLeftLabels`, then every active
character in `physicalGramCoefficients A B` has zero `Sum.inr` coordinates. -/
theorem left_gram_preserves_left_labels
    (A B : MixedPhysicalWeight Reg n M)
    (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B)
    (φ : Reg → X → ℝ) (wave : Reg → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X)
    (m : Reg →₀ ℤ)
    (hact : (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).1 m ≠ 0 ∨
            (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).2 m ≠ 0) :
    ∀ k : ℕ, m (Sum.inr k) = 0 := by
  classical
  have hslotA (p : Option (Fin A.weight.count)) (k : ℕ) :
      (A.carriers φ wave).slotLabel p (Sum.inr k) = 0 := by
    cases p with | none => rfl | some i => exact hA i k
  have hslotB (q : Option (Fin B.weight.count)) (k : ℕ) :
      (B.carriers φ wave).slotLabel q (Sum.inr k) = 0 := by
    cases q with | none => rfl | some j => exact hB j k
  intro k
  by_contra hk
  have hzero :
      (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).1 m = 0 ∧
      (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v).2 m = 0 := by
    rw [physicalGramCoefficients_eq_slot_sum]
    have hterm (p : Option (Fin A.weight.count)) (q : Option (Fin B.weight.count)) :
        (gramSlotTerm ((A.carriers φ wave).slotLabel p) ((B.carriers φ wave).slotLabel q)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u p)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z v q)).1 m = 0 ∧
        (gramSlotTerm ((A.carriers φ wave).slotLabel p) ((B.carriers φ wave).slotLabel q)
          (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u p)
          (realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z v q)).2 m = 0 := by
      have hne₁ : (A.carriers φ wave).slotLabel p - (B.carriers φ wave).slotLabel q ≠ m := by
        intro heq
        have := DFunLike.congr_fun heq (Sum.inr k)
        simp only [Finsupp.sub_apply, hslotA p k, hslotB q k, sub_self] at this
        exact hk this.symm
      have hne₂ : (A.carriers φ wave).slotLabel p + (B.carriers φ wave).slotLabel q ≠ m := by
        intro heq
        have := DFunLike.congr_fun heq (Sum.inr k)
        simp only [Finsupp.add_apply, hslotA p k, hslotB q k, add_zero] at this
        exact hk this.symm
      simp [gramSlotTerm, hne₁, hne₂]
    constructor
    · simp only [Prod.fst_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ (hterm p q).1
    · simp only [Prod.snd_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ (hterm p q).2
  exact hact.elim (fun h ↦ h hzero.1) (fun h ↦ h hzero.2)

end DisjointRegisterFourier

/-! ## Section 4: Exact Exponent Arithmetic, Stage-1 Promotion, Stage-2 `MaterialGridMeanData`, and `observedVelocityWindow` -/

section TwoScaleExponents

/-- The paper's two-scale fine primary amplitude `A₀ = (h ^ coarse)^(-3) * h ^ (-(coarse / 32))`. -/
def twoScaleFineAmplitude (r : ℕ) (h : ℝ) : ℝ :=
  (h ^ blockExponent r) ^ (-3 : ℝ) * h ^ (-(blockExponent r / 32))

theorem twoScaleFineAmplitude_pos (r : ℕ) {h : ℝ} (hh : 0 < h) :
    0 < twoScaleFineAmplitude r h := by
  unfold twoScaleFineAmplitude
  exact mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hh _) _) (Real.rpow_pos_of_pos hh _)

theorem twoScaleFineAmplitude_eq_rpow (r : ℕ) {h : ℝ} (hh : 0 < h) :
    twoScaleFineAmplitude r h = h ^ (-(3 * blockExponent r + blockExponent r / 32)) := by
  unfold twoScaleFineAmplitude
  rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  congr 1
  ring

theorem sqrt_twoScaleFineAmplitude_eq_rpow (r : ℕ) {h : ℝ} (hh : 0 < h) :
    Real.sqrt (twoScaleFineAmplitude r h) =
      h ^ (-(3 * blockExponent r / 2 + blockExponent r / 64)) := by
  rw [twoScaleFineAmplitude_eq_rpow r hh, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
  congr 1
  ring

theorem twoScaleFineAmplitude_le_delta_pow (r : ℕ) {h β : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hβ : 0 ≤ β) :
    twoScaleFineAmplitude r h ≤
      h ^ (-(blockExponent r / 32)) * (h ^ (blockExponent r + 2 * β)) ^ (-3 : ℝ) := by
  rw [twoScaleFineAmplitude_eq_rpow r hh, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh h1
  linarith

theorem sqrt_twoScaleFineAmplitude_le_delta_pow (r : ℕ) {h β : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hβ : 0 ≤ β) :
    Real.sqrt (twoScaleFineAmplitude r h) ≤
      h ^ (-(blockExponent r / 64)) * (h ^ (blockExponent r + 2 * β)) ^ (-3 / 2 : ℝ) := by
  rw [sqrt_twoScaleFineAmplitude_eq_rpow r hh, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh h1
  linarith

theorem mul_twoScaleFineAmplitude_le_one (r : ℕ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    h * twoScaleFineAmplitude r h ≤ 1 := by
  rw [twoScaleFineAmplitude_eq_rpow r hh]
  calc
    h * h ^ (-(3 * blockExponent r + blockExponent r / 32))
        = h ^ (1 : ℝ) * h ^ (-(3 * blockExponent r + blockExponent r / 32)) := by rw [Real.rpow_one]
    _ = h ^ (1 + -(3 * blockExponent r + blockExponent r / 32)) := (Real.rpow_add hh _ _).symm
    _ ≤ 1 := Real.rpow_le_one hh.le h1 (by have hle := blockExponent_le r; linarith)

theorem sqrt_mul_sqrt_twoScaleFineAmplitude_le_one (r : ℕ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    Real.sqrt h * Real.sqrt (twoScaleFineAmplitude r h) ≤ 1 := by
  rw [← Real.sqrt_mul hh.le, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (mul_twoScaleFineAmplitude_le_one r hh h1)

theorem blockExponent_div_64_le (r : ℕ) : blockExponent r / 64 ≤ 1 / 80 := by
  have hle := blockExponent_le r
  linarith

theorem blockExponent_div_32_le (r : ℕ) : blockExponent r / 32 ≤ 1 / 80 := by
  have hle := blockExponent_le r
  linarith

end TwoScaleExponents

section Stage1PromotionAndStage2Mean

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Stage-0 homogeneous weight prices with explicit movement-exponent loss `ε₀`
(instead of hardcoding `1 / 40`). A primary constructed with `ε₀ ≤ 1 / 80` has enough
exponent margin to absorb `√A₀ = h ^ (-(3/2) * coarse - coarse / 64)` at Stage 1. -/
structure Stage0MarginPrices (W : QuarticWeight n M) (F : M → Y)
    (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (σ h v K₀ L₀ ε₀ : ℝ) where
  meanPrice : ℝ
  packetPrice : Fin W.count → ℝ
  errorPrice : ℕ → ℝ
  mean : NativePacketBound e z (m + 2) v W.mean meanPrice
  packet : ∀ j, NativePacketBound e z (m + 2) v (W.realField j) (packetPrice j)
  degree : Real.sqrt h * (meanPrice + ∑ j, packetPrice j) ≤ K₀ * h ^ ((1 : ℝ) / 2 - ε₀)
  error : ∀ k ≤ m, Real.sqrt h * errorPrice k ≤ L₀ * h ^ (2 + 1 / 8 : ℝ)
  slot : ∀ k ≤ m, ∀ a d, Nonempty (QuarticWeightSlot W (0 : Tensor) F σ v e a d z k (errorPrice k))

/-- **General Stage-0 → Stage-1 homogeneous promotion of `scaleQuarticWeight P₀ c`.**
If `P₀` has Stage-0 movement loss `ε₀` and `|c| ≤ B_vel * h ^ (-loss_c) * v ^ (-3/2)` with
`ε₀ + loss_c ≤ 1 / 40` and `√h * |c| ≤ B_err`, then `scaleQuarticWeight P₀ c` satisfies
`QuarticWeightPrices 1 0 ... (B_vel * K₀) (B_err * L₀)`. -/
def quarticWeightPrices_stage1_of_stage0_scale
    {P₀ : QuarticWeight n M} (hImag : ∀ j, ContMDiff IM IY ∞ (P₀.imagField j))
    {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {m : ℕ} {σ h v K₀ L₀ ε₀ c B_vel loss_c B_err : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hv : 0 < v)
    (hK₀ : 0 ≤ K₀) (hL₀ : 0 ≤ L₀) (hBvel : 0 ≤ B_vel)
    (hcVel : |c| ≤ B_vel * h ^ (-loss_c) * v ^ (-3 / 2 : ℝ))
    (hMargin : ε₀ + loss_c ≤ 1 / 40)
    (hcErr : Real.sqrt h * |c| ≤ B_err)
    (p₀ : Stage0MarginPrices P₀ F e z m σ h v K₀ L₀ ε₀) :
    QuarticWeightPrices 1 (0 : Tensor) (scaleQuarticWeight P₀ c) F e z m
      (Real.sqrt h) σ h v (B_vel * K₀) (B_err * L₀) := by
  have hsqrt : |Real.sqrt h| = Real.sqrt h := abs_of_nonneg (Real.sqrt_nonneg h)
  have hsq : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
  have hSnonneg : 0 ≤ p₀.meanPrice + ∑ j, p₀.packetPrice j :=
    add_nonneg ((norm_nonneg _).trans p₀.mean.1)
      (Finset.sum_nonneg fun j _ ↦ (norm_nonneg _).trans (p₀.packet j).1)
  refine ⟨|c| * p₀.meanPrice, fun j ↦ |c| * p₀.packetPrice j, fun k ↦ |c| * p₀.errorPrice k,
    nativePacketBound_const_smul_local e he hz (m + 2) c P₀.meanSmooth p₀.mean,
    fun j ↦ nativePacketBound_const_smul_local e he hz (m + 2) c (P₀.realSmooth j) (p₀.packet j),
    ?_, ?_, ?_⟩
  · dsimp only [scaleQuarticWeight]
    simp only [Fin.val_one, Nat.cast_one, hsqrt, hsq]
    rw [← Finset.mul_sum, ← mul_add]
    have hexp1 : Real.sqrt h * (h ^ (-loss_c) * h ^ ((1 : ℝ) / 2 - ε₀)) = h ^ (1 - (ε₀ + loss_c)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1
      ring
    have hexp2 : h ^ (1 - (ε₀ + loss_c)) ≤ h ^ (((1 : ℝ) + 1) / 2 - 1 / 40) :=
      Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
    have hvexp : v ^ (-3 / 2 : ℝ) = v ^ (-3 * (1 : ℝ) / 2) := by norm_num
    calc
      h * (|c| * (p₀.meanPrice + ∑ j : Fin P₀.count, p₀.packetPrice j))
          = (Real.sqrt h * Real.sqrt h) * (|c| * (p₀.meanPrice + ∑ j : Fin P₀.count, p₀.packetPrice j)) := by
            rw [Real.mul_self_sqrt hh.le]
      _ = (Real.sqrt h * |c|) * (Real.sqrt h * (p₀.meanPrice + ∑ j : Fin P₀.count, p₀.packetPrice j)) := by ring
      _ ≤ (Real.sqrt h * |c|) * (K₀ * h ^ ((1 : ℝ) / 2 - ε₀)) :=
            mul_le_mul_of_nonneg_left p₀.degree (mul_nonneg (Real.sqrt_nonneg h) (abs_nonneg c))
      _ ≤ (Real.sqrt h * (B_vel * h ^ (-loss_c) * v ^ (-3 / 2 : ℝ))) * (K₀ * h ^ ((1 : ℝ) / 2 - ε₀)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcVel (Real.sqrt_nonneg h))
              (mul_nonneg hK₀ (Real.rpow_nonneg hh.le _))
      _ = (B_vel * K₀) * ((Real.sqrt h * (h ^ (-loss_c) * h ^ ((1 : ℝ) / 2 - ε₀))) * v ^ (-3 / 2 : ℝ)) := by ring
      _ = (B_vel * K₀) * (h ^ (1 - (ε₀ + loss_c)) * v ^ (-3 * (1 : ℝ) / 2)) := by rw [hexp1, hvexp]
      _ ≤ (B_vel * K₀) * (h ^ (((1 : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp2 (Real.rpow_nonneg hv.le _))
              (mul_nonneg hBvel hK₀)
  · intro k hk
    simp only [Fin.val_one, hsqrt, hsq]
    have hsplit : h * (|c| * p₀.errorPrice k) = (Real.sqrt h * |c|) * (Real.sqrt h * p₀.errorPrice k) := by
      calc
        h * (|c| * p₀.errorPrice k)
            = (Real.sqrt h * Real.sqrt h) * (|c| * p₀.errorPrice k) := by rw [Real.mul_self_sqrt hh.le]
        _ = _ := by ring
    rw [hsplit]
    calc
      (Real.sqrt h * |c|) * (Real.sqrt h * p₀.errorPrice k)
          ≤ (Real.sqrt h * |c|) * (L₀ * h ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left (p₀.error k hk) (mul_nonneg (Real.sqrt_nonneg h) (abs_nonneg c))
      _ ≤ B_err * (L₀ * h ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcErr (mul_nonneg hL₀ (Real.rpow_nonneg hh.le _))
      _ = (B_err * L₀) * h ^ (2 + 1 / 8 : ℝ) := by ring
  · intro k hk a d
    exact ⟨quarticWeightSlot_scale hImag hF c (p₀.slot k hk a d).some⟩

/-- **Specialization of Stage-1 promotion to the paper's `twoScaleFineAmplitude r h`.**
Whenever the unit-scale fresh primary `P₀` has movement loss `ε₀ ≤ 1 / 80`, rescaling by
`√(twoScaleFineAmplitude r h)` achieves Stage-1 prices `(K₀, L₀)` with ZERO constant blowup! -/
def quarticWeightPrices_stage1_of_twoScaleFineAmplitude
    {P₀ : QuarticWeight n M} (hImag : ∀ j, ContMDiff IM IY ∞ (P₀.imagField j))
    {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) {r m : ℕ} {σ h β K₀ L₀ ε₀ : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hβ : 0 ≤ β)
    (hK₀ : 0 ≤ K₀) (hL₀ : 0 ≤ L₀) (hε₀ : ε₀ ≤ 1 / 80)
    (p₀ : Stage0MarginPrices P₀ F e z m σ h (h ^ (blockExponent r + 2 * β)) K₀ L₀ ε₀) :
    QuarticWeightPrices 1 (0 : Tensor)
      (scaleQuarticWeight P₀ (Real.sqrt (twoScaleFineAmplitude r h)))
      F e z m (Real.sqrt h) σ h (h ^ (blockExponent r + 2 * β)) K₀ L₀ := by
  have hv : 0 < h ^ (blockExponent r + 2 * β) := Real.rpow_pos_of_pos hh _
  have habs : |Real.sqrt (twoScaleFineAmplitude r h)| = Real.sqrt (twoScaleFineAmplitude r h) :=
    abs_of_nonneg (Real.sqrt_nonneg _)
  have hcVel : |Real.sqrt (twoScaleFineAmplitude r h)| ≤
      1 * h ^ (-(blockExponent r / 64)) * (h ^ (blockExponent r + 2 * β)) ^ (-3 / 2 : ℝ) := by
    rw [habs, one_mul]
    exact sqrt_twoScaleFineAmplitude_le_delta_pow r hh h1 hβ
  have hMargin : ε₀ + blockExponent r / 64 ≤ 1 / 40 := by
    have h64 := blockExponent_div_64_le r
    linarith
  have hcErr : Real.sqrt h * |Real.sqrt (twoScaleFineAmplitude r h)| ≤ 1 := by
    rw [habs]
    exact sqrt_mul_sqrt_twoScaleFineAmplitude_le_one r hh h1
  simpa only [one_mul] using
    quarticWeightPrices_stage1_of_stage0_scale hImag hF he hz hh h1 hv hK₀ hL₀ zero_le_one
      hcVel hMargin hcErr p₀

/-! ### Scaling of `NormalMeanChart`, `NormalMeanReading`, `meanObservationPrice`, and `QuarticComponentJet` -/

/-- Scale a `NormalMeanChart`'s forcing by `c : ℝ`. Its solved position scales by `c`. -/
def scaleNormalMeanChart {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    [FiniteDimensional ℝ S₀] {d : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (M₀ : NormalMeanChart (n := n) S₀ d F e σ) (c : ℝ) :
    NormalMeanChart (n := n) S₀ d F e σ where
  domain := M₀.domain
  openDomain := M₀.openDomain
  inside := M₀.inside
  support := M₀.support
  compact := M₀.compact
  buffered := M₀.buffered
  stress := M₀.stress
  metric := M₀.metric
  row := M₀.row
  frame := M₀.frame
  forcing := fun z ↦ c • M₀.forcing z
  metricSmooth := M₀.metricSmooth
  rowSmooth := M₀.rowSmooth
  frameSmooth := M₀.frameSmooth
  forcingSmooth := M₀.forcingSmooth.const_smul c
  positive := M₀.positive
  onto := M₀.onto
  vanishes := fun z hz out ↦ by rw [M₀.vanishes z hz out, smul_zero]
  normal := M₀.normal
  shape := M₀.shape

theorem scaleNormalMeanChart_position {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    [FiniteDimensional ℝ S₀] {d : ℕ} {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (M₀ : NormalMeanChart (n := n) S₀ d F e σ) (c : ℝ) (z : X) :
    (scaleNormalMeanChart M₀ c).position z = c • M₀.position z := by
  simp only [NormalMeanChart.position, NormalMeanChart.coefficient, scaleNormalMeanChart,
    Phase1.metricRowCoefficient, ContinuousLinearMap.smul_comp, smul_comm (-1 / 2 : ℝ) c, map_smul]

/-- Scaling a `QuarticMeanField` by `c` scales its `NormalMeanReading` by `c`. -/
theorem normalMeanReading_scale {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {P : QuarticMeanField n M} {O : Set X} {read : X → X → X → ℝ}
    (h : NormalMeanReading F e σ P O read) (c : ℝ) :
    NormalMeanReading F e σ (scaleMeanField P c) O (fun u v y ↦ c * read u v y) := by
  cases h with
  | active M₀ inside same ann =>
    have hread : (fun u v y ↦ c * M₀.forcing y (M₀.stress.symm (symmetricSquareProduct X u v))) =
        (fun u v y ↦ (scaleNormalMeanChart M₀ c).forcing y
          ((scaleNormalMeanChart M₀ c).stress.symm (symmetricSquareProduct X u v))) := rfl
    rw [hread]
    refine NormalMeanReading.active (scaleNormalMeanChart M₀ c) inside ?_ ?_
    · intro y hy
      change c • P.field (e.symm y) = (scaleNormalMeanChart M₀ c).position y
      rw [scaleNormalMeanChart_position, ← same hy]
      rfl
    · intro y hy q hq
      change c * M₀.forcing y q = 0
      rw [ann y hy q hq, mul_zero]
  | inactive outside =>
    have hread : (fun u v y : X ↦ c * (0 : ℝ)) = (fun _ _ _ ↦ 0) := by
      funext u v y; exact mul_zero c
    rw [hread]
    refine NormalMeanReading.inactive ?_
    intro y hy
    have h0 : P.field =ᶠ[𝓝 (e.symm y)] 0 := notMem_tsupport_iff_eventuallyEq.mp (outside y hy)
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [h0] with x hx
    change c • P.field x = 0
    simp only [hx, Pi.zero_apply, smul_zero]

theorem finiteNormalMean_scale {α : Type*} (I : Finset α) (P : α → QuarticMeanField n M) (c : ℝ) :
    (finiteNormalMean I (fun t ↦ scaleMeanField (P t) c)).field =
      c • (finiteNormalMean I P).field := by
  funext x
  simp only [finiteNormalMean, scaleMeanField, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]

theorem meanObservationPrice_mono {f : X → Y} {z : X} {m₁ m₂ : ℕ} {δ : ℝ}
    (hm : m₁ ≤ m₂) (hδ : 0 ≤ δ) :
    meanObservationPrice f z m₁ δ ≤ meanObservationPrice f z m₂ δ := by
  unfold meanObservationPrice
  apply max_le_max le_rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine ih.trans ?_
    change (∑ j : Fin (m₁ + d + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖) ≤
      ∑ j : Fin ((m₁ + d + 3) + 1), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hδ _)
      (norm_nonneg (iteratedFDeriv ℝ (Fin.last (m₁ + d + 3)).val (fderiv ℝ f) z)))

theorem meanObservationPrice_scale_le (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {z : X} (hz : z ∈ e.target) (m : ℕ) {δ : ℝ} (c : ℝ) :
    meanObservationPrice ((c • P.field) ∘ (e.symm : X → M)) z m δ ≤
      |c| * meanObservationPrice (P.field ∘ (e.symm : X → M)) z m δ := by
  let f : X → Y := P.field ∘ (e.symm : X → M)
  have hfSmooth : ContDiffOn ℝ ∞ f e.target :=
    (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have hfdEq : fderiv ℝ (c • f) =ᶠ[𝓝 z] c • fderiv ℝ f := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    have hdiff : DifferentiableAt ℝ f y :=
      (hfSmooth.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.const_smul c).fderiv
  have hfdSmooth : ContDiffOn ℝ ∞ (fderiv ℝ f) e.target :=
    hfSmooth.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  unfold meanObservationPrice
  apply max_le
  · calc
      ‖(c • P.field) (e.symm z)‖ = |c| * ‖f z‖ := by
        simp only [f, Function.comp_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * max ‖f z‖ (∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg c)
  · have hsum :
        (∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ (c • f)) z‖) =
        |c| * ∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [(hfdEq.iteratedFDeriv ℝ j.val).eq_of_nhds,
        ← iteratedFDerivWithin_of_isOpen j.val e.open_target hz,
        ← iteratedFDerivWithin_of_isOpen j.val e.open_target hz,
        iteratedFDerivWithin_const_smul_apply
          ((hfdSmooth z hz).of_le (by simp)) e.open_target.uniqueDiffOn hz,
        norm_smul, Real.norm_eq_abs]
      ring
    change (∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ (c • f)) z‖) ≤ _
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg c)

private def quarticComponentJet_scale {f : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (c : ℝ) (j : QuarticComponentJet f z k δ fee) :
    QuarticComponentJet (fun y ↦ c * f y) z k δ (|c| * fee) where
  window := j.window
  isOpen := j.isOpen
  mem := j.mem
  reg := j.reg.const_smul c
  bound := by
    change δ ^ k * ‖iteratedFDerivWithin ℝ k (c • f) j.window z‖ ≤ |c| * fee
    rw [iteratedFDerivWithin_const_smul_apply j.reg j.isOpen.uniqueDiffOn j.mem,
      norm_smul, Real.norm_eq_abs]
    calc
      δ ^ k * (|c| * ‖iteratedFDerivWithin ℝ k f j.window z‖)
          = |c| * (δ ^ k * ‖iteratedFDerivWithin ℝ k f j.window z‖) := by ring
      _ ≤ |c| * fee := mul_le_mul_of_nonneg_left j.bound (abs_nonneg c)

private def quarticComponentJet_congr_open {f g : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (j : QuarticComponentJet f z k δ fee) {O : Set X} (opO : IsOpen O) (hz : z ∈ O)
    (heq : EqOn g f O) :
    QuarticComponentJet g z k δ fee := by
  let W := j.window ∩ O
  have opW : IsOpen W := j.isOpen.inter opO
  have memW : z ∈ W := ⟨j.mem, hz⟩
  have heqW : EqOn g f W := heq.mono Set.inter_subset_right
  refine ⟨W, opW, memW, ?_, ?_⟩
  · exact (j.reg.mono Set.inter_subset_left).congr_of_eventuallyEq_of_mem
      (heqW.eventuallyEq_of_mem self_mem_nhdsWithin) memW
  · rw [heqW.iteratedFDerivWithin (𝕜 := ℝ) k memW]
    exact j.restrict_bound opW memW

/-! ### Stage-2 `MaterialGridMeanData` Closure (Breaking the `ker(II_F)` Wall) -/

section Stage2MeanClosure

variable [Fintype «ι»] [DecidableEq «ι»] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space M] [CompactSpace M]

/-- **Direct Two-Scale Stage-2 `MaterialGridMeanData` Construction.**
If fine right-register primary `P` and normal mean summands `summands` approximate
`mixedFourthZeroTensor live X Y Z - [G(dP, dP)]_0` within Stage 2's budget, then
`summands` directly yields `MaterialGridMeanData ... live X (Y + P) (Z + R) 2`
— completely bypassing the `ker(II_F)` obstruction! -/
def materialGridMeanData_stage2_of_fine_primary_and_mean
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (βb : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (A B P C R : MixedPhysicalWeight Reg n M)
    (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B)
    (hP : HasSomeRightLabel P) (hPmean : P.weight.mean = 0)
    (hR : HasSomeRightLabel R) (hRmean : R.weight.mean = 0)
    (cnt : ℕ) (summands : Fin cnt → QuarticMeanField n M)
    (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (movement : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘
        (((site.withMaterialPhases phase wave).chart a).symm : X → M))
        z (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)
        (site.withMaterialPhases phase wave).δ ≤ value a z)
    (remaining : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2, ∀ u v : X,
      let live := site.withMaterialPhases phase wave
      ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ) (continuum : X → ℝ) (left right : ℝ),
        IsOpen O ∧ z ∈ O ∧
        (∀ t ∈ Finset.univ, NormalMeanReading live.G (live.chart a) live.slope (summands t) O (read t)) ∧
        left + right ≤ error a z k * (‖u‖ * ‖v‖) ∧
        Nonempty (QuarticComponentJet (fun x ↦
          chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live A B C).val u v x -
            formalTrigMean (physicalGramCoefficients (P.carriers (live.phase a) (live.wavelength a))
              (P.carriers (live.phase a) (live.wavelength a)) (live.chart a) x u v) - continuum x)
          z k live.δ left) ∧
        Nonempty (QuarticComponentJet (fun x ↦ continuum x - ∑ t, read t u v x) z k live.δ right))
    (paidPosition : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      (Real.sqrt site.amplitude) ^ 4 * value a z ≤
        (rawCost.meanMovement 2 : ℝ) *
          (site.amplitude ^ (((3 : ℝ) + 1) / 2 - 1 / 40) *
            (site.withMaterialPhases phase wave).δ ^ (-3 * (3 : ℝ) / 2)))
    (paidError : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2,
        (Real.sqrt site.amplitude) ^ 4 * error a z k ≤
          (rawCost.meanError 2 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ)) :
    MaterialGridMeanData (q := q) j βb basis site phase wave r m rawRates rawCost
      A (appendMixedWeight B P) (appendMixedWeight C R) 2 where
  count := cnt
  summands := summands
  value := value
  error := error
  movement := movement
  remaining := by
    intro a z hz k hk u v
    let live := site.withMaterialPhases phase wave
    obtain ⟨O, read, continuum, left, right, opO, memO, hnorm, hsum, ⟨jLeft⟩, jRight⟩ :=
      remaining a z hz k hk u v
    have ht : z ∈ (site.chart a).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
    have heq : EqOn
        (fun x ↦ (mixedChartLift live A (appendMixedWeight B P) (appendMixedWeight C R) 2).formalMean
          a (live.chart a) u v x - continuum x)
        (fun x ↦ chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live A B C).val u v x -
          formalTrigMean (physicalGramCoefficients (P.carriers (live.phase a) (live.wavelength a))
            (P.carriers (live.phase a) (live.wavelength a)) (live.chart a) x u v) - continuum x)
        (site.chart a).target := by
      intro x hx
      dsimp only
      rw [twoScale_stage3_formalMean_eq_fourthZeroTensor_sub site phase wave A B P C R
        hA hB hP hPmean hR hRmean a x u v hx]
    refine ⟨O, read, continuum, left, right, opO, memO, hnorm, hsum,
      ⟨quarticComponentJet_congr_open jLeft (site.chart a).open_target ht heq⟩, jRight⟩
  paidPosition := paidPosition
  paidError := paidError
  jets := by
    intro l hl
    fin_cases l <;> exact absurd hl (by decide)

/-- **Rescaled Stage-0 → Stage-2 `MaterialGridMeanData` Bridge (for arbitrary scale `A₀ > 0`).**
Given a unit-scale fine right-register primary `P₀` and unit-scale normal mean summands `M₀`
solving the Stage-0-type mean equation for `A₀⁻¹ • mixedFourthZeroTensor live X Y Z` at order
`m = quarticFeedbackBase m depth 2`, rescaling `(P = √A₀ • P₀, M_fine = A₀ • M₀)` produces
`MaterialGridMeanData ... live X (Y + P) (Z + R) 2` whenever:
- `A₀ ≤ B_A * h ^ (-loss_A) * δ ^ (-3)`,
- `h * A₀ ≤ B_err`,
- `h * value₀ ≤ C₀ * (h ^ (1 - ε_m) * δ ^ (-3/2))` with `ε_m + loss_A ≤ 1 / 40` and `B_A * C₀ ≤ meanMovement 2`,
- `h * error₀ ≤ E₀ * h ^ (2 + 1/8)` with `B_err * E₀ ≤ meanError 2`. -/
def materialGridMeanData_stage2_of_rescaled_stage0_mean
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (βb : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (A B P₀ C R : MixedPhysicalWeight Reg n M)
    (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B)
    (hP₀ : HasSomeRightLabel P₀) (hP₀mean : P₀.weight.mean = 0)
    (hP₀imag : ∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l))
    (hR : HasSomeRightLabel R) (hRmean : R.weight.mean = 0)
    {A₀ B_A loss_A B_err C₀ ε_m E₀ : ℝ}
    (hA₀pos : 0 < A₀) (hBA : 0 ≤ B_A) (hC₀ : 0 ≤ C₀) (hE₀ : 0 ≤ E₀)
    (hA₀vel : A₀ ≤ B_A * site.amplitude ^ (-loss_A) * site.δ ^ (-3 : ℝ))
    (hA₀err : site.amplitude * A₀ ≤ B_err)
    (hMargin : ε_m + loss_A ≤ 1 / 40)
    (hMoveCap : B_A * C₀ ≤ (rawCost.meanMovement 2 : ℝ))
    (hErrCap : B_err * E₀ ≤ (rawCost.meanError 2 : ℝ))
    (cnt : ℕ) (summands₀ : Fin cnt → QuarticMeanField n M)
    (value₀ : «ι» → X → ℝ) (error₀ : «ι» → X → ℕ → ℝ)
    (movement₀ : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ summands₀).field ∘
        (((site.withMaterialPhases phase wave).chart a).symm : X → M))
        z (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)
        (site.withMaterialPhases phase wave).δ ≤ value₀ a z)
    (remaining₀ : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2, ∀ u v : X,
      let live := site.withMaterialPhases phase wave
      ∃ (O : Set X) (read₀ : Fin cnt → X → X → X → ℝ) (continuum₀ : X → ℝ) (left₀ right₀ : ℝ),
        IsOpen O ∧ z ∈ O ∧
        (∀ t ∈ Finset.univ, NormalMeanReading live.G (live.chart a) live.slope (summands₀ t) O (read₀ t)) ∧
        left₀ + right₀ ≤ error₀ a z k * (‖u‖ * ‖v‖) ∧
        Nonempty (QuarticComponentJet (fun x ↦
          A₀⁻¹ * chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live A B C).val u v x -
            formalTrigMean (physicalGramCoefficients (P₀.carriers (live.phase a) (live.wavelength a))
              (P₀.carriers (live.phase a) (live.wavelength a)) (live.chart a) x u v) - continuum₀ x)
          z k live.δ left₀) ∧
        Nonempty (QuarticComponentJet (fun x ↦ continuum₀ x - ∑ t, read₀ t u v x) z k live.δ right₀))
    (paidPos₀ : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      site.amplitude * value₀ a z ≤ C₀ * (site.amplitude ^ (1 - ε_m) * site.δ ^ (-3 / 2 : ℝ)))
    (paidErr₀ : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2,
        site.amplitude * error₀ a z k ≤ E₀ * site.amplitude ^ (2 + 1 / 8 : ℝ)) :
    MaterialGridMeanData (q := q) j βb basis site phase wave r m rawRates rawCost
      A (appendMixedWeight B (scaleMixedWeight P₀ (Real.sqrt A₀))) (appendMixedWeight C R) 2 := by
  let P := scaleMixedWeight P₀ (Real.sqrt A₀)
  let summands : Fin cnt → QuarticMeanField n M := fun t ↦ scaleMeanField (summands₀ t) A₀
  have hP : HasSomeRightLabel P := hasSomeRightLabel_scale P₀ _ hP₀
  have hPmean : P.weight.mean = 0 := scaleMixedWeight_mean_zero P₀ _ hP₀mean
  have hsq : (Real.sqrt site.amplitude) ^ 2 = site.amplitude := Real.sq_sqrt site.positive.le
  have hpow4 : (Real.sqrt site.amplitude) ^ 4 = site.amplitude ^ 2 := by
    calc
      (Real.sqrt site.amplitude) ^ 4 = ((Real.sqrt site.amplitude) ^ 2) ^ 2 := by ring
      _ = site.amplitude ^ 2 := by rw [hsq]
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  refine materialGridMeanData_stage2_of_fine_primary_and_mean (q := q) j βb basis site phase wave
    r m rawRates rawCost A B P C R hA hB hP hPmean hR hRmean
    cnt summands (fun a z ↦ A₀ * value₀ a z) (fun a z k ↦ A₀ * error₀ a z k) ?_ ?_ ?_ ?_
  · intro a z hz
    have ht : z ∈ (site.chart a).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
    have hf : (finiteNormalMean Finset.univ summands).field =
        A₀ • (finiteNormalMean Finset.univ summands₀).field :=
      finiteNormalMean_scale Finset.univ summands₀ A₀
    rw [hf]
    calc
      meanObservationPrice ((A₀ • (finiteNormalMean Finset.univ summands₀).field) ∘
          ((site.chart a).symm : X → M)) z _ site.δ
          ≤ |A₀| * meanObservationPrice ((finiteNormalMean Finset.univ summands₀).field ∘
              ((site.chart a).symm : X → M)) z _ site.δ :=
            meanObservationPrice_scale_le (finiteNormalMean Finset.univ summands₀)
              (site.chart a) he ht _ A₀
      _ = A₀ * meanObservationPrice ((finiteNormalMean Finset.univ summands₀).field ∘
              ((site.chart a).symm : X → M)) z _ site.δ := by rw [abs_of_pos hA₀pos]
      _ ≤ A₀ * value₀ a z := mul_le_mul_of_nonneg_left (movement₀ a z hz) hA₀pos.le
  · intro a z hz k hk u v
    let live := site.withMaterialPhases phase wave
    obtain ⟨O, read₀, continuum₀, left₀, right₀, opO, memO, hnorm₀, hsum₀, ⟨jLeft₀⟩, ⟨jRight₀⟩⟩ :=
      remaining₀ a z hz k hk u v
    refine ⟨O, fun t u' v' y ↦ A₀ * read₀ t u' v' y, fun y ↦ A₀ * continuum₀ y,
      A₀ * left₀, A₀ * right₀, opO, memO, ?_, ?_, ?_, ?_⟩
    · intro t _
      exact normalMeanReading_scale (hnorm₀ t (Finset.mem_univ t)) A₀
    · calc
        A₀ * left₀ + A₀ * right₀ = A₀ * (left₀ + right₀) := by ring
        _ ≤ A₀ * (error₀ a z k * (‖u‖ * ‖v‖)) := mul_le_mul_of_nonneg_left hsum₀ hA₀pos.le
        _ = (A₀ * error₀ a z k) * (‖u‖ * ‖v‖) := by ring
    · have hLeftSc : QuarticComponentJet
          (fun x ↦ A₀ * (A₀⁻¹ * chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live A B C).val u v x -
            formalTrigMean (physicalGramCoefficients (P₀.carriers (live.phase a) (live.wavelength a))
              (P₀.carriers (live.phase a) (live.wavelength a)) (live.chart a) x u v) - continuum₀ x))
          z k live.δ (A₀ * left₀) := by
        simpa only [abs_of_pos hA₀pos] using quarticComponentJet_scale A₀ jLeft₀
      have hEq : (fun x ↦ chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live A B C).val u v x -
            formalTrigMean (physicalGramCoefficients (P.carriers (live.phase a) (live.wavelength a))
              (P.carriers (live.phase a) (live.wavelength a)) (live.chart a) x u v) - A₀ * continuum₀ x) =
          (fun x ↦ A₀ * (A₀⁻¹ * chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live A B C).val u v x -
            formalTrigMean (physicalGramCoefficients (P₀.carriers (live.phase a) (live.wavelength a))
              (P₀.carriers (live.phase a) (live.wavelength a)) (live.chart a) x u v) - continuum₀ x)) := by
        funext x
        rw [formalTrigMean_scale_self P₀ hP₀imag (Real.sqrt A₀), Real.sq_sqrt hA₀pos.le]
        have hmul : A₀ * A₀⁻¹ = 1 := mul_inv_cancel₀ hA₀pos.ne'
        calc
          _ = (A₀ * A₀⁻¹) * chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live A B C).val u v x -
              A₀ * formalTrigMean (physicalGramCoefficients (P₀.carriers (live.phase a) (live.wavelength a))
                (P₀.carriers (live.phase a) (live.wavelength a)) (live.chart a) x u v) -
              A₀ * continuum₀ x := by rw [hmul, one_mul]
          _ = _ := by ring
      rw [hEq]
      exact ⟨hLeftSc⟩
    · have hRightSc : QuarticComponentJet
          (fun x ↦ A₀ * (continuum₀ x - ∑ t, read₀ t u v x)) z k live.δ (A₀ * right₀) := by
        simpa only [abs_of_pos hA₀pos] using quarticComponentJet_scale A₀ jRight₀
      have hEq : (fun x ↦ A₀ * continuum₀ x - ∑ t, A₀ * read₀ t u v x) =
          (fun x ↦ A₀ * (continuum₀ x - ∑ t, read₀ t u v x)) := by
        funext x
        rw [← Finset.mul_sum]
        ring
      rw [hEq]
      exact ⟨hRightSc⟩
  · intro a z hz
    rw [hpow4]
    have hδexp : site.δ ^ (-3 : ℝ) * site.δ ^ (-3 / 2 : ℝ) = site.δ ^ (-3 * (3 : ℝ) / 2) := by
      rw [← Real.rpow_add hδpos]
      congr 1; norm_num
    have hhexp : site.amplitude * (site.amplitude ^ (-loss_A) * site.amplitude ^ (1 - ε_m)) =
        site.amplitude ^ (2 - (ε_m + loss_A)) := by
      calc
        site.amplitude * (site.amplitude ^ (-loss_A) * site.amplitude ^ (1 - ε_m))
            = site.amplitude ^ (1 : ℝ) * (site.amplitude ^ (-loss_A) * site.amplitude ^ (1 - ε_m)) := by
              rw [Real.rpow_one]
        _ = site.amplitude ^ (1 : ℝ) * site.amplitude ^ (-loss_A + (1 - ε_m)) := by
              rw [← Real.rpow_add site.positive]
        _ = site.amplitude ^ (1 + (-loss_A + (1 - ε_m))) := (Real.rpow_add site.positive _ _).symm
        _ = site.amplitude ^ (2 - (ε_m + loss_A)) := by congr 1; ring
    have hhle : site.amplitude ^ (2 - (ε_m + loss_A)) ≤ site.amplitude ^ (((3 : ℝ) + 1) / 2 - 1 / 40) :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith)
    calc
      site.amplitude ^ 2 * (A₀ * value₀ a z)
          = (site.amplitude * A₀) * (site.amplitude * value₀ a z) := by ring
      _ ≤ (site.amplitude * A₀) * (C₀ * (site.amplitude ^ (1 - ε_m) * site.δ ^ (-3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (paidPos₀ a z hz) (mul_nonneg site.positive.le hA₀pos.le)
      _ ≤ (site.amplitude * (B_A * site.amplitude ^ (-loss_A) * site.δ ^ (-3 : ℝ))) *
            (C₀ * (site.amplitude ^ (1 - ε_m) * site.δ ^ (-3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hA₀vel site.positive.le)
              (mul_nonneg hC₀ (mul_nonneg (Real.rpow_nonneg site.positive.le _)
                (Real.rpow_nonneg hδpos.le _)))
      _ = (B_A * C₀) * ((site.amplitude * (site.amplitude ^ (-loss_A) * site.amplitude ^ (1 - ε_m))) *
            (site.δ ^ (-3 : ℝ) * site.δ ^ (-3 / 2 : ℝ))) := by ring
      _ = (B_A * C₀) * (site.amplitude ^ (2 - (ε_m + loss_A)) * site.δ ^ (-3 * (3 : ℝ) / 2)) := by
            rw [hhexp, hδexp]
      _ ≤ (B_A * C₀) * (site.amplitude ^ (((3 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 * (3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hhle (Real.rpow_nonneg hδpos.le _))
              (mul_nonneg hBA hC₀)
      _ ≤ (rawCost.meanMovement 2 : ℝ) *
            (site.amplitude ^ (((3 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 * (3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hMoveCap
              (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg hδpos.le _))
  · intro a z hz k hk
    rw [hpow4]
    calc
      site.amplitude ^ 2 * (A₀ * error₀ a z k)
          = (site.amplitude * A₀) * (site.amplitude * error₀ a z k) := by ring
      _ ≤ (site.amplitude * A₀) * (E₀ * site.amplitude ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left (paidErr₀ a z hz k hk) (mul_nonneg site.positive.le hA₀pos.le)
      _ ≤ B_err * (E₀ * site.amplitude ^ (2 + 1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right hA₀err (mul_nonneg hE₀ (Real.rpow_nonneg site.positive.le _))
      _ = (B_err * E₀) * site.amplitude ^ (2 + 1 / 8 : ℝ) := by ring
      _ ≤ (rawCost.meanError 2 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hErrCap (Real.rpow_nonneg site.positive.le _)

/-- **Direct Bridge from an Auxiliary Stage-0 `MaterialGridMeanData` (e.g. `PhysicalBand.first_mean_by_refinement`)
to Stage-2 `MaterialGridMeanData`.**
Note: `mean₀` produced by `MaterialGridMeanData.of_broad_physical_error_jets` has
`mean₀.value a z = C₀ * site.δ ^ (-3/2)`, satisfying `hval₀` with `ε_m = 0`! -/
def materialGridMeanData_stage2_of_aux_stage0_data
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (βb : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost rawCost₀ : NativeGridSeedCosts)
    (A B P₀ C R V₀ Z₀ : MixedPhysicalWeight Reg n M)
    (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B)
    (hP₀ : HasSomeRightLabel P₀) (hP₀mean : P₀.weight.mean = 0)
    (hP₀imag : ∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l))
    (hR : HasSomeRightLabel R) (hRmean : R.weight.mean = 0)
    {A₀ B_A loss_A B_err C₀ ε_m : ℝ}
    (hA₀pos : 0 < A₀) (hBA : 0 ≤ B_A) (hC₀ : 0 ≤ C₀)
    (hA₀vel : A₀ ≤ B_A * site.amplitude ^ (-loss_A) * site.δ ^ (-3 : ℝ))
    (hA₀err : site.amplitude * A₀ ≤ B_err)
    (hMargin : ε_m + loss_A ≤ 1 / 40)
    (hMoveCap : B_A * C₀ ≤ (rawCost.meanMovement 2 : ℝ))
    (hErrCap : B_err * (rawCost₀.meanError 0 : ℝ) ≤ (rawCost.meanError 2 : ℝ))
    (mean₀ : MaterialGridMeanData (q := q) j βb basis
      { site with demand := smulSymTensor A₀⁻¹ (mixedFourthZeroTensor (site.withMaterialPhases phase wave) A B C) }
      phase wave r m rawRates rawCost₀ P₀ V₀ Z₀ 0)
    (hval₀ : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      site.amplitude * mean₀.value a z ≤ C₀ * (site.amplitude ^ (1 - ε_m) * site.δ ^ (-3 / 2 : ℝ))) :
    MaterialGridMeanData (q := q) j βb basis site phase wave r m rawRates rawCost
      A (appendMixedWeight B (scaleMixedWeight P₀ (Real.sqrt A₀))) (appendMixedWeight C R) 2 := by
  have hgrade : quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2 ≤
      quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 := by
    have hv := quarticFeedbackBase_values m (nativeGridFeedbackDepth n r)
    omega
  have hsq : (Real.sqrt site.amplitude) ^ 2 = site.amplitude := Real.sq_sqrt site.positive.le
  refine materialGridMeanData_stage2_of_rescaled_stage0_mean (q := q) j βb basis site phase wave
    r m rawRates rawCost A B P₀ C R hA hB hP₀ hP₀mean hP₀imag hR hRmean
    hA₀pos hBA hC₀ (rawCost₀.meanError 0).property hA₀vel hA₀err hMargin hMoveCap hErrCap
    mean₀.count mean₀.summands mean₀.value mean₀.error ?_ ?_ hval₀ ?_
  · intro a z hz
    exact (meanObservationPrice_mono hgrade (Real.rpow_nonneg site.positive.le _)).trans
      (mean₀.movement a z hz)
  · intro a z hz k hk u v
    exact mean₀.remaining a z hz k (hk.trans hgrade) u v
  · intro a z hz k hk
    have hpow : (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) = site.amplitude := by
      simpa only [Fin.val_succ, Fin.val_zero] using hsq
    have h := mean₀.paidError a z hz k (hk.trans hgrade)
    change (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) * mean₀.error a z k ≤
      (rawCost₀.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ) at h
    rwa [hpow] at h

end Stage2MeanClosure

/-! ### `observedVelocityWindow` Promotion and Superposition (Connecting to `prepaidGridBook`) -/

section VelocityWindowBridge

private theorem fullIntegerVelocityOperators_scale
    (W : MixedPhysicalWeight κ n M) (hImag : ∀ j, ContMDiff IM IY ∞ (W.weight.imagField j))
    (c : ℝ) (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z : X)
    (i : Option (Fin W.weight.count)) :
    (fullIntegerVelocityOperators
        (WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label φ wave) e z i).1 =
      c • (fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label φ wave) e z i).1 ∧
    (fullIntegerVelocityOperators
        (WeightCarrierTable.integer (scaleMixedWeight W c).weight (scaleMixedWeight W c).label φ wave) e z i).2 =
      c • (fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label φ wave) e z i).2 := by
  have hvelR : actualVelocity (I := IM) (weightRealSlot (scaleQuarticWeight W.weight c) i) (e.symm z) =
      c • actualVelocity (I := IM) (weightRealSlot W.weight i) (e.symm z) := by
    cases i with
    | none =>
      exact ambientDerivative_const_rescale W.weight.mean W.weight.meanSmooth c (e.symm z)
    | some j =>
      exact ambientDerivative_const_rescale (W.weight.realField j) (W.weight.realSmooth j) c (e.symm z)
  have hvelI : actualVelocity (I := IM) (weightImagSlot (scaleQuarticWeight W.weight c) i) (e.symm z) =
      c • actualVelocity (I := IM) (weightImagSlot W.weight i) (e.symm z) := by
    cases i with
    | none =>
      change actualVelocity (I := IM) (0 : M → Y) (e.symm z) =
        c • actualVelocity (I := IM) (0 : M → Y) (e.symm z)
      ext u
      simp [actualVelocity_zero]
    | some j =>
      exact ambientDerivative_const_rescale (W.weight.imagField j) (hImag j) c (e.symm z)
  unfold fullIntegerVelocityOperators
  dsimp only [scaleMixedWeight]
  rw [hvelR, hvelI]
  constructor <;>
    (ext u; simp only [WeightCarrierTable.integer, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_sub, smul_comm _ c]; rfl)

/-- **Promote `observedVelocityWindow` from `prior = 0` to `prior = 1` under `scaleMixedWeight P₀ c`.**
This directly witnesses that a `τ`-scaled amplitude `A₀ = C_A * h ^ (-2 * L_A * τ) * δ ^ (-3)`
(so `|√A₀| ≤ ⟨√C_A, L_A⟩.value h δ τ 1`) plugs `P = √A₀ • P₀` natively into `prepaidGridBook`! -/
theorem observedVelocityWindow_scale_promote
    (L : MixedPhysicalSite κ «ι» n M)
    (P₀ : MixedPhysicalWeight κ n M) (hImag : ∀ j, ContMDiff IM IY ∞ (P₀.weight.imagField j))
    (i : «ι») (N : ℕ) (ell : Pos) (rate₀ rate_c : ForcingSeedRate) (τ c : ℝ) (z : X)
    (hc : |c| ≤ rate_c.value L.amplitude L.δ τ 1)
    (hwin : L.observedVelocityWindow P₀ i N ell rate₀ τ 0 z) :
    L.observedVelocityWindow (scaleMixedWeight P₀ c) i N ell (rate₀.times rate_c) τ 1 z := by
  obtain ⟨O, fees, opO, memO, subO, htab, hpays⟩ := hwin
  have hsubz : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr memO
  refine ⟨O, fun p ↦ |c| * fees p, opO, memO, subO, ?_, ?_⟩
  · intro p
    have h1 := ForcingJet.scale opO hsubz c (htab p).1
    have h2 := ForcingJet.scale opO hsubz c (htab p).2
    refine ⟨ForcingJet.congr opO hsubz h1 (fun y _ ↦ (fullIntegerVelocityOperators_scale P₀ hImag c
        (L.phase i) (L.wavelength i) (L.chart i) y p).1),
      ForcingJet.congr opO hsubz h2 (fun y _ ↦ (fullIntegerVelocityOperators_scale P₀ hImag c
        (L.phase i) (L.wavelength i) (L.chart i) y p).2)⟩
  · change (rate₀.times rate_c).Pays L.amplitude L.δ τ 1
      (∑ p : Option (Fin P₀.weight.count), |c| * fees p)
    rw [← Finset.mul_sum, mul_comm |c|]
    have hcpays : rate_c.Pays L.amplitude L.δ τ 1 |c| := ⟨abs_nonneg c, hc⟩
    simpa only [zero_add] using hpays.mul L.positive (Real.rpow_pos_of_pos L.positive _) hcpays

/-- **Additive superposition of `observedVelocityWindow` under `appendMixedWeight`** (when `B.weight.mean = 0`).
Combines `Y`'s and `P`'s velocity windows into `(Y + P)`'s velocity window at `rateY.plus rateP`! -/
theorem observedVelocityWindow_append
    (L : MixedPhysicalSite κ «ι» n M)
    (A B : MixedPhysicalWeight κ n M) (hBmean : B.weight.mean = 0)
    (i : «ι») (N : ℕ) (ell : Pos) (rateA rateB : ForcingSeedRate)
    {τ : ℝ} (hτ : 0 ≤ τ) (prior : ℕ) (z : X)
    (hA : L.observedVelocityWindow A i N ell rateA τ prior z)
    (hB : L.observedVelocityWindow B i N ell rateB τ prior z) :
    L.observedVelocityWindow (appendMixedWeight A B) i N ell (rateA.plus rateB) τ prior z := by
  obtain ⟨OA, feesA, opOA, memOA, subOA, tabA, paysA⟩ := hA
  obtain ⟨OB, feesB, opOB, memOB, subOB, tabB, paysB⟩ := hB
  let O := OA ∩ OB
  have opO : IsOpen O := opOA.inter opOB
  have memO : z ∈ O := ⟨memOA, memOB⟩
  have subO : O ⊆ (L.chart i).target := Set.inter_subset_left.trans subOA
  have hsubz : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr memO
  let fees : Option (Fin (A.weight.count + B.weight.count)) → ℝ
    | none => feesA none
    | some j => Sum.elim (fun a ↦ feesA (some a)) (fun b ↦ feesB (some b)) (finSumFinEquiv.symm j)
  have hrestrict {U : Set X} {f : X → (X →L[ℝ] Y)} {C : ℝ} (sub : O ⊆ U)
      (h : ForcingJet N ell U {z} f C) : ForcingJet N ell O {z} f C :=
    ⟨h.smooth.mono sub, h.budget.1.mono sub, h.budget.2.1, h.budget.2.2⟩
  have htab : FullVelocityJetTable
      (WeightCarrierTable.integer (appendMixedWeight A B).weight (appendMixedWeight A B).label
        (L.phase i) (L.wavelength i)) (L.chart i) N ell O {z} fees := by
    intro p
    cases p with
    | none =>
      have hm : (appendMixedWeight A B).weight.mean = A.weight.mean := by
        change A.weight.mean + B.weight.mean = A.weight.mean
        rw [hBmean, add_zero]
      have heq (y : X) :
          fullIntegerVelocityOperators
            (WeightCarrierTable.integer (appendMixedWeight A B).weight (appendMixedWeight A B).label
              (L.phase i) (L.wavelength i)) (L.chart i) y none =
          fullIntegerVelocityOperators
            (WeightCarrierTable.integer A.weight A.label (L.phase i) (L.wavelength i))
            (L.chart i) y none := by
        simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, weightPhaseSlot, hm]
      refine ⟨ForcingJet.congr opO hsubz (hrestrict Set.inter_subset_left (tabA none).1)
          (fun y _ ↦ congrArg Prod.fst (heq y)),
        ForcingJet.congr opO hsubz (hrestrict Set.inter_subset_left (tabA none).2)
          (fun y _ ↦ congrArg Prod.snd (heq y))⟩
    | some j =>
      cases hp : finSumFinEquiv.symm j with
      | inl a =>
        have hfee : fees (some j) = feesA (some a) := by simp [fees, hp]
        have heq (y : X) :
            fullIntegerVelocityOperators
              (WeightCarrierTable.integer (appendMixedWeight A B).weight (appendMixedWeight A B).label
                (L.phase i) (L.wavelength i)) (L.chart i) y (some j) =
            fullIntegerVelocityOperators
              (WeightCarrierTable.integer A.weight A.label (L.phase i) (L.wavelength i))
              (L.chart i) y (some a) := by
          simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, weightPhaseSlot,
            WeightCarrierTable.integer, appendMixedWeight, appendQuarticWeight, hp, Sum.elim_inl]
        rw [hfee]
        refine ⟨ForcingJet.congr opO hsubz (hrestrict Set.inter_subset_left (tabA (some a)).1)
            (fun y _ ↦ congrArg Prod.fst (heq y)),
          ForcingJet.congr opO hsubz (hrestrict Set.inter_subset_left (tabA (some a)).2)
            (fun y _ ↦ congrArg Prod.snd (heq y))⟩
      | inr b =>
        have hfee : fees (some j) = feesB (some b) := by simp [fees, hp]
        have heq (y : X) :
            fullIntegerVelocityOperators
              (WeightCarrierTable.integer (appendMixedWeight A B).weight (appendMixedWeight A B).label
                (L.phase i) (L.wavelength i)) (L.chart i) y (some j) =
            fullIntegerVelocityOperators
              (WeightCarrierTable.integer B.weight B.label (L.phase i) (L.wavelength i))
              (L.chart i) y (some b) := by
          simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, weightPhaseSlot,
            WeightCarrierTable.integer, appendMixedWeight, appendQuarticWeight, hp, Sum.elim_inr]
        rw [hfee]
        refine ⟨ForcingJet.congr opO hsubz (hrestrict Set.inter_subset_right (tabB (some b)).1)
            (fun y _ ↦ congrArg Prod.fst (heq y)),
          ForcingJet.congr opO hsubz (hrestrict Set.inter_subset_right (tabB (some b)).2)
            (fun y _ ↦ congrArg Prod.snd (heq y))⟩
  refine ⟨O, fees, opO, memO, subO, htab, ?_⟩
  have hnonneg : 0 ≤ ∑ p, fees p :=
    Finset.sum_nonneg fun p _ ↦ (htab p).1.budget.2.1
  have hle : (∑ p, fees p) ≤ (∑ p, feesA p) + (∑ q, feesB q) := by
    simp only [Fintype.sum_option]
    have hsplit : (∑ j : Fin (A.weight.count + B.weight.count), fees (some j)) =
        (∑ a, feesA (some a)) + (∑ b, feesB (some b)) := by
      dsimp only [fees]
      rw [finSumFinEquiv.symm.sum_comp (Sum.elim (fun a ↦ feesA (some a)) (fun b ↦ feesB (some b)))]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hB0 : 0 ≤ feesB none := (tabB none).1.budget.2.1
    change feesA none + ∑ j : Fin (A.weight.count + B.weight.count), fees (some j) ≤ _
    rw [hsplit]
    linarith
  exact (paysA.add L.positive L.small (Real.rpow_pos_of_pos L.positive _) hτ paysB).down hnonneg hle

end VelocityWindowBridge

end Stage1PromotionAndStage2Mean

/-! ## Section 5: End-to-End Two-Scale `PhysicalQuarticPacketSolve` Assembly -/

section EndToEndTwoScaleAssembly

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- **End-to-End Two-Scale `PhysicalQuarticPacketSolve` Assembly.**
Packages `X`, `Y`, rescaled fresh fine primary `P = scaleQuarticWeight P₀ c`, `Z`, cross-response `R`,
and `U_4` into `QuarticPacketFamily.ofWeights ![X, Y + P, Z + R, U_4]` and proves
`PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s : ℝ) * μ) r P.β p` under the explicit
velocity and comparison block price inequalities. -/
theorem physicalQuarticPacketSolve_of_twoScaleWeights
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (P : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (W₀ W_Y P₀ W_Z W_R U₄ : QuarticWeight n M)
    (hP₀imag : ∀ j, ContMDiff IM IY ∞ (P₀.imagField j))
    {c_scale K_X L_X K_Y L_Y K_P0 L_P0 ε₀ B_vel loss_c B_err K_Z L_Z K_R L_R K_U L_U K_tot E_tot : ℝ}
    (hKP0 : 0 ≤ K_P0) (hLP0 : 0 ≤ L_P0) (hBvel : 0 ≤ B_vel)
    (hcVel : |c_scale| ≤ B_vel * p.amplitude ^ (-loss_c) *
      (p.amplitude ^ (blockExponent r + 2 * P.β)) ^ (-3 / 2 : ℝ))
    (hMargin : ε₀ + loss_c ≤ 1 / 40)
    (hcErr : Real.sqrt p.amplitude * |c_scale| ≤ B_err)
    (hKtot0 : 0 ≤ K_tot)
    (hKcaps : K_X ≤ K_tot ∧ K_Y + B_vel * K_P0 ≤ K_tot ∧ K_Z + K_R ≤ K_tot ∧ K_U ≤ K_tot)
    (hEcaps : L_X ≤ E_tot ∧ L_Y + B_err * L_P0 ≤ E_tot ∧ L_Z + L_R ≤ E_tot ∧ L_U ≤ E_tot)
    (hBlockBudget : 4 * K_tot ≤ (B.block r).velocityPrice ∧
      4 * E_tot + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * K_tot ^ 2) ≤ (B.block r).comparisonPrice) :
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r P p windows
    let m := (B.block (r + 1)).grade
    let P_fine := scaleQuarticWeight P₀ c_scale
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 0 0 W₀ site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_X L_X)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 1 (quarticSecondForcing site.demand W₀) W_Y
        site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_Y L_Y)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (Stage0MarginPrices P₀ site.reference (site.chart a) z m
        site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 2 (quarticThirdForcing W₀ W_Y) W_Z
        site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_Z L_Z)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 2 (quarticThirdForcing W₀ P_fine) W_R
        site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_R L_R)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 3
        (quarticFourthForcing W₀ (appendQuarticWeight W_Y P_fine) (appendQuarticWeight W_Z W_R)) U₄
        site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_U L_U)) →
    PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r P.β p := by
  intro site m P_fine hX hY hP₀ hZ hR hU
  let ws : Fin 4 → QuarticWeight n M :=
    ![W₀, appendQuarticWeight W_Y P_fine, appendQuarticWeight W_Z W_R, U₄]
  refine ⟨QuarticPacketFamily.ofWeights ws, ?_⟩
  intro a z hz
  change z ∈ site.obs a at hz
  have ht : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  refine ⟨quarticPacketPrices_of_weightPrices ws site.demand site.reference
    (site.chart a) z (B.block r) m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
    K_tot E_tot hKtot0 hBlockBudget.1 hBlockBudget.2 ?_⟩
  intro i
  apply Classical.choice
  fin_cases i <;> refine ⟨?_⟩
  · exact (hX a z hz).some.enlarge site.positive.le hδpos.le hKcaps.1 hEcaps.1
  · have pP : QuarticWeightPrices 1 (0 : TensorSection (I := IM) (M := M)) P_fine
        site.reference (site.chart a) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
        (B_vel * K_P0) (B_err * L_P0) :=
      quarticWeightPrices_stage1_of_stage0_scale hP₀imag site.smooth he ht
        site.positive site.small hδpos hKP0 hLP0 hBvel hcVel hMargin hcErr (hP₀ a z hz).some
    exact (quarticWeightPrices_append_right_zero he ht hδpos.le (hY a z hz).some pP).enlarge
      site.positive.le hδpos.le hKcaps.2.1 hEcaps.2.1
  · exact (quarticWeightPrices_stage2_split he ht hδpos.le (hZ a z hz).some (hR a z hz).some).enlarge
      site.positive.le hδpos.le hKcaps.2.2.1 hEcaps.2.2.1
  · exact (hU a z hz).some.enlarge site.positive.le hδpos.le hKcaps.2.2.2 hEcaps.2.2.2

/-- **Specialization of the Two-Scale `PhysicalQuarticPacketSolve` Assembly to `twoScaleFineAmplitude r p.amplitude`.**
Requires ONLY `ε₀ ≤ 1 / 80` on the unit-scale fresh primary `P₀`, with `B_vel = 1, B_err = 1`! -/
theorem physicalQuarticPacketSolve_of_twoScaleWeights_fineAmplitude
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (P : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (W₀ W_Y P₀ W_Z W_R U₄ : QuarticWeight n M)
    (hP₀imag : ∀ j, ContMDiff IM IY ∞ (P₀.imagField j))
    {K_X L_X K_Y L_Y K_P0 L_P0 ε₀ K_Z L_Z K_R L_R K_U L_U K_tot E_tot : ℝ}
    (hKP0 : 0 ≤ K_P0) (hLP0 : 0 ≤ L_P0) (hε₀ : ε₀ ≤ 1 / 80)
    (hKtot0 : 0 ≤ K_tot)
    (hKcaps : K_X ≤ K_tot ∧ K_Y + K_P0 ≤ K_tot ∧ K_Z + K_R ≤ K_tot ∧ K_U ≤ K_tot)
    (hEcaps : L_X ≤ E_tot ∧ L_Y + L_P0 ≤ E_tot ∧ L_Z + L_R ≤ E_tot ∧ L_U ≤ E_tot)
    (hBlockBudget : 4 * K_tot ≤ (B.block r).velocityPrice ∧
      4 * E_tot + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * K_tot ^ 2) ≤ (B.block r).comparisonPrice) :
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r P p windows
    let m := (B.block (r + 1)).grade
    let P_fine := scaleQuarticWeight P₀ (Real.sqrt (twoScaleFineAmplitude r p.amplitude))
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 0 0 W₀ site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_X L_X)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 1 (quarticSecondForcing site.demand W₀) W_Y
        site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_Y L_Y)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (Stage0MarginPrices P₀ site.reference (site.chart a) z m
        site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 2 (quarticThirdForcing W₀ W_Y) W_Z
        site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_Z L_Z)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 2 (quarticThirdForcing W₀ P_fine) W_R
        site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_R L_R)) →
    (∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices 3
        (quarticFourthForcing W₀ (appendQuarticWeight W_Y P_fine) (appendQuarticWeight W_Z W_R)) U₄
        site.reference (site.chart a) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K_U L_U)) →
    PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r P.β p := by
  have habs : |Real.sqrt (twoScaleFineAmplitude r p.amplitude)| =
      Real.sqrt (twoScaleFineAmplitude r p.amplitude) := abs_of_nonneg (Real.sqrt_nonneg _)
  have hcVel : |Real.sqrt (twoScaleFineAmplitude r p.amplitude)| ≤
      1 * p.amplitude ^ (-(blockExponent r / 64)) *
        (p.amplitude ^ (blockExponent r + 2 * P.β)) ^ (-3 / 2 : ℝ) := by
    rw [habs, one_mul]
    exact sqrt_twoScaleFineAmplitude_le_delta_pow r p.positive p.small.le P.beta_pos.le
  have hMargin : ε₀ + blockExponent r / 64 ≤ 1 / 40 := by
    have h64 := blockExponent_div_64_le r
    linarith
  have hcErr : Real.sqrt p.amplitude * |Real.sqrt (twoScaleFineAmplitude r p.amplitude)| ≤ 1 := by
    rw [habs]
    exact sqrt_mul_sqrt_twoScaleFineAmplitude_le_one r p.positive p.small.le
  exact physicalQuarticPacketSolve_of_twoScaleWeights A B centers s hs g Fstar smooth μ hμ hμ₁ r P p
    windows W₀ W_Y P₀ W_Z W_R U₄ hP₀imag hKP0 hLP0 zero_le_one hcVel hMargin hcErr hKtot0
    (by simpa only [one_mul] using hKcaps) (by simpa only [one_mul] using hEcaps) hBlockBudget

end EndToEndTwoScaleAssembly

#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.quarticWeightSlot_append
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.quarticWeightPrices_append
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.quarticWeightSlot_scale
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.quarticThirdForcing_append_right
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.quarticFourthForcing_twoScale
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.physicalGram_zero_dc_of_disjoint_registers
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.twoScale_stage3_formalMean
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.twoScale_stage3_formalMean_eq_fourthZeroTensor_sub
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.selectedReturnWordSet_cross_twoScale_card_ge_two
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.cross_response_hasSomeRightLabel
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.quarticWeightPrices_stage1_of_stage0_scale
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.quarticWeightPrices_stage1_of_twoScaleFineAmplitude
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.materialGridMeanData_stage2_of_fine_primary_and_mean
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.materialGridMeanData_stage2_of_rescaled_stage0_mean
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.materialGridMeanData_stage2_of_aux_stage0_data
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.observedVelocityWindow_scale_promote
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.observedVelocityWindow_append
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.physicalQuarticPacketSolve_of_twoScaleWeights
#print axioms CriticalEmbedding.Feedback.Neon2TwoScale.physicalQuarticPacketSolve_of_twoScaleWeights_fineAmplitude

end CriticalEmbedding.Feedback.Neon2TwoScale
