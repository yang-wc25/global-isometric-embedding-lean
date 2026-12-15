import CriticalEmbedding.Feedback.NeonHomogeneousStage2Cancellation
import CriticalEmbedding.Convergence.PhysicalMixedFourierRemainder
import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly
import CriticalEmbedding.Endpoint.MeanKernelCompatibility

/-!
# Stage-3 Kernel Annihilation via Homogeneous Stage-2 Normal Mode Promotion

This module connects `NeonHomogeneousStage2Cancellation` (`appendWeight`, `scaleModesConst`,
`quarticWeightPrices_append_homogeneous`, `quarticWeightPrices_stage2_of_stage0_scaleConst`)
to the exact Fourier-mean and `NormalMeanChart` stress-kernel machinery of
`PhysicalMixedFourierRemainder` and `MeanKernelCompatibility`.

Main proved results (all modular, zero extra axioms):
1. **Phase-free quadrature metric (`realVelocityCoefficients_inner_phase_free`)**:
   For ANY unit carrier table `T : WeightCarrierTable W`, the Hermitian diagonal pairing
   `⟪(realVelocityCoefficients T e z u (some a)).1, (realVelocityCoefficients T e z v (some a)).1⟫ +
    ⟪(realVelocityCoefficients T e z u (some a)).2, (realVelocityCoefficients T e z v (some a)).2⟫`
   equals the completely phase-independent symmetric bilinear form
   `modeQuadratureMetric W e a z u v = ⟪dW_a^re u, dW_a^re v⟫ + ⟪dW_a^im u, dW_a^im v⟫`,
   which descends via `symmetricBilinearDescend` to a continuous stress covector
   `modeQuadratureCovector stress W e a z : StrongDual ℝ S`.
2. **Exact full-frequency Gram additivity (`physicalGramCoefficients_appendMixed_right`,
   `physicalGramCoefficients_appendMixed_left`)**:
   Whenever `H.weight.mean = 0`, appending `H` to `C` (`appendMixed C H`) splits
   `physicalGramCoefficients` additively at **every** integer frequency `g : κ →₀ ℤ`
   (not merely at `g = 0`).
3. **Exact stage-3 `formalMean` and full-forcing shift
   (`formalTrigMean_gram_scaleMixedConst`, `formalMean_stage3_append_scaleMixedConst`,
   `stage3_forcing_append_scaleMixedConst`, `sampledPrimaryLabel_properties`)**:
   For ANY `U` with `U.weight.mean = 0` and nonzero, injective, no-opposite labels
   (satisfied unconditionally by `sampledPrimaryLabel`), appending `scaleMixedConst U c`
   to stage-2 `C` shifts `(mixedChartLift L U B C 2).formalMean o (L.chart o) u v z` by
   `-∑ a, c a * modeQuadratureMetric U.weight (L.chart o) a z u v` and introduces **zero**
   new primary letters outside `U.label`.
4. **Quantitative Hilbert-space kernel annihilation (`exists_bounded_kernel_annihilating_weights`)**:
   Pure finite-dimensional linear algebra stripped of all manifold/chart parameters:
   given ANY subspace `K : Submodule ℝ S`, functionals `g : Fin N → StrongDual ℝ S`, target
   `φ : StrongDual ℝ S`, and coercivity floor `μ > 0` with
   `∀ q ∈ K, μ * ‖q‖ ≤ √(∑ a, (g a q) ^ 2)`, constructs the minimum-`ℓ²`-norm vector
   `c : Fin N → ℝ` annihilating `φ - ∑ a, c a • g a` on ALL of `K` with exact quantitative
   bound `√(∑ a, (c a) ^ 2) ≤ ‖φ‖ / μ` and `∀ a, |c a| ≤ ‖φ‖ / μ`.
5. **Combined stage-2 price + stage-3 `ker(chartD.row z)` annihilation
   (`exists_stage3_kernel_annihilating_scale`)**:
   Simultaneously produces the shifted stage-2 weight `appendMixed C (scaleMixedConst U c)`
   satisfying BOTH `QuarticWeightPrices 2` (with bounded prices) AND exact `NormalMeanChart`
   kernel annihilation `∀ q ∈ (chartD.row z).ker, φ_shifted q = 0`.
-/

noncomputable section

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace ComplexConjugate

namespace CriticalEmbedding.Feedback.NeonFourthCancel

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Installation
  CriticalEmbedding.Convergence.NeonHomogeneousCancel CriticalEmbedding.Phase1
  CriticalEmbedding.Correction.Phase1

section PhaseFreeMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Lift `appendWeight` to `MixedPhysicalWeight`, preserving exact labels via the same
`Fintype.equivFin` reindexing. -/
def appendMixed {κ : Type*} (A B : MixedPhysicalWeight κ n M) :
    MixedPhysicalWeight κ n M :=
  let J := Fin A.weight.count ⊕ Fin B.weight.count
  let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  { weight := appendWeight A.weight B.weight
    label := fun j ↦ Sum.elim A.label B.label (pick j) }

/-- Lift `scaleModesConst` to `MixedPhysicalWeight`, preserving the exact labels of `U`. -/
def scaleMixedConst {κ : Type*} (U : MixedPhysicalWeight κ n M)
    (c : Fin U.weight.count → ℝ) : MixedPhysicalWeight κ n M where
  weight := scaleModesConst U.weight c
  label := U.label

/-- Completely phase-free symmetric quadrature metric of oscillatory mode `a` at chart point `z`. -/
def modeQuadratureMetric (W : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (a : Fin W.count) (z u v : X) : ℝ :=
  ⟪weightChartVelocity e (W.realField a) z u, weightChartVelocity e (W.realField a) z v⟫ +
    ⟪weightChartVelocity e (W.imagField a) z u, weightChartVelocity e (W.imagField a) z v⟫

/-- Bilinear form packaging `modeQuadratureMetric W e a z` on `X`. -/
def modeQuadratureBilin (W : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (a : Fin W.count) (z : X) : LinearMap.BilinForm ℝ X :=
  let Lre : X →ₗ[ℝ] Y :=
    (actualVelocity (I := IM) (W.realField a) (e.symm z)).toLinearMap.comp
      (inverseChartTangent e z).toLinearMap
  let Lim : X →ₗ[ℝ] Y :=
    (actualVelocity (I := IM) (W.imagField a) (e.symm z)).toLinearMap.comp
      (inverseChartTangent e z).toLinearMap
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪Lre u, Lre v⟫ + ⟪Lim u, Lim v⟫)
    (fun u₁ u₂ v ↦ by simp only [map_add, inner_add_left]; ring)
    (fun c u v ↦ by simp only [map_smul, real_inner_smul_left]; ring)
    (fun u v₁ v₂ ↦ by simp only [map_add, inner_add_right]; ring)
    (fun c u v ↦ by simp only [map_smul, real_inner_smul_right]; ring)

theorem modeQuadratureBilin_apply (W : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (a : Fin W.count) (z u v : X) :
    modeQuadratureBilin W e a z u v = modeQuadratureMetric W e a z u v := by
  rfl

theorem modeQuadratureBilin_symm (W : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (a : Fin W.count) (z u v : X) :
    modeQuadratureBilin W e a z u v = modeQuadratureBilin W e a z v u := by
  simp only [modeQuadratureBilin_apply, modeQuadratureMetric, real_inner_comm]

/-- Continuous covector on any finite-dimensional stress space `S ≃ₗ[ℝ] SymmetricSquare X`
representing `modeQuadratureMetric W e a z`. -/
def modeQuadratureCovector {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (W : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (a : Fin W.count) (z : X) : StrongDual ℝ S :=
  ((symmetricBilinearDescend (modeQuadratureBilin W e a z)
      (modeQuadratureBilin_symm W e a z)).comp stress.toLinearMap).toContinuousLinearMap

theorem modeQuadratureCovector_slot {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (W : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (a : Fin W.count) (z u v : X) :
    modeQuadratureCovector stress W e a z (stress.symm (symmetricSquareProduct X u v)) =
      modeQuadratureMetric W e a z u v := by
  change symmetricBilinearDescend (modeQuadratureBilin W e a z)
      (modeQuadratureBilin_symm W e a z) (stress (stress.symm (symmetricSquareProduct X u v))) = _
  rw [stress.apply_symm_apply, symmetricBilinearDescend_product]
  rfl

/-- Pure scalar complex-unit invariance: stripping a unit phase `a` (`‖a‖ = 1`) preserves
the real Hermitian pairing `r₁ r₂ + i₁ i₂`. -/
private theorem unit_phase_demod_scalar {a : ℂ} (ha : ‖a‖ = 1) (r₁ i₁ r₂ i₂ : ℝ) :
    let L₁ : ℂ := a⁻¹ * ((r₁ : ℂ) + Complex.I * (i₁ : ℂ))
    let L₂ : ℂ := a⁻¹ * ((r₂ : ℂ) + Complex.I * (i₂ : ℂ))
    L₁.re * L₂.re + (-L₁.im) * (-L₂.im) = r₁ * r₂ + i₁ * i₂ := by
  intro L₁ L₂
  have hnormSq : Complex.normSq a = 1 := by
    rw [Complex.normSq_eq_norm_sq, ha, one_pow]
  have hinv_normSq : Complex.normSq (a⁻¹) = 1 := by
    rw [map_inv₀, hnormSq, inv_one]
  have hconj : conj (a⁻¹) * a⁻¹ = 1 := by
    rw [mul_comm, Complex.mul_conj, hinv_normSq, Complex.ofReal_one]
  have h1 : L₁.re * L₂.re + (-L₁.im) * (-L₂.im) = (conj L₁ * L₂).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1]
  have h2 : conj L₁ * L₂ =
      (conj (a⁻¹) * a⁻¹) * (conj ((r₁ : ℂ) + Complex.I * (i₁ : ℂ)) * ((r₂ : ℂ) + Complex.I * (i₂ : ℂ))) := by
    dsimp only [L₁, L₂]
    rw [map_mul]
    ring
  rw [h2, hconj, one_mul]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- **Phase-free quadrature identity**: for ANY unit carrier table `T : WeightCarrierTable W`,
the sum of cosine and sine inner products of `realVelocityCoefficients` at slot `some a`
equals `modeQuadratureMetric W e a z u v`, completely independent of `T.phase`. -/
theorem realVelocityCoefficients_inner_phase_free
    {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (a : Fin W.count) (z u v : X) :
    ⟪(realVelocityCoefficients T e z u (some a)).1, (realVelocityCoefficients T e z v (some a)).1⟫ +
      ⟪(realVelocityCoefficients T e z u (some a)).2, (realVelocityCoefficients T e z v (some a)).2⟫ =
      modeQuadratureMetric W e a z u v := by
  simp only [PiLp.inner_apply, Real.inner_apply, realVelocityCoefficients, modeQuadratureMetric,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have hsc := unit_phase_demod_scalar (T.unit a z)
    (weightChartVelocity e (W.realField a) z u c)
    (weightChartVelocity e (W.imagField a) z u c)
    (weightChartVelocity e (W.realField a) z v c)
    (weightChartVelocity e (W.imagField a) z v c)
  dsimp only [weightFourierVelocity, weightPhaseSlot, weightRealSlot, weightImagSlot,
    demodulatedVelocity] at hsc ⊢
  linarith

/-- `sampledPrimaryLabel` is unconditionally nonzero, injective, and has no opposite-sign pairs. -/
theorem sampledPrimaryLabel_properties {N : ℕ} :
    (∀ a : Fin N, sampledPrimaryLabel a ≠ 0) ∧
    Function.Injective (sampledPrimaryLabel (N := N)) ∧
    (∀ a b : Fin N, sampledPrimaryLabel a + sampledPrimaryLabel b ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a h
    have h1 := DFunLike.congr_fun h (.inl a.val)
    simp only [sampledPrimaryLabel, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
    omega
  · intro a b h
    have h1 := DFunLike.congr_fun h (.inl a.val)
    simp only [sampledPrimaryLabel, Finsupp.single_eq_same] at h1
    by_contra hne
    have hne' : (Sum.inl b.val : ℕ ⊕ ℕ) ≠ Sum.inl a.val := by
      intro heq
      apply hne
      exact Fin.ext (Sum.inl.inj heq).symm
    rw [Finsupp.single_eq_of_ne hne'.symm] at h1
    omega
  · intro a b h
    have h1 := DFunLike.congr_fun h (.inl a.val)
    simp only [sampledPrimaryLabel, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.zero_apply] at h1
    by_cases hab : (Sum.inl b.val : ℕ ⊕ ℕ) = Sum.inl a.val
    · rw [hab, Finsupp.single_eq_same] at h1; omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hab)] at h1; omega

end PhaseFreeMetric

section GramAdditivityAndDiagonal

variable {κ : Type*} {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem weightChartVelocity_zero (e : OpenPartialHomeomorph M X) (z u : X) :
    weightChartVelocity e (0 : M → Y) z u = 0 := by
  unfold weightChartVelocity actualVelocity
  change (mfderiv IM IY (fun _ : M ↦ (0 : Y)) (e.symm z)) (inverseChartTangent e z u) = 0
  rw [mfderiv_const]
  rfl

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem weightChartVelocity_const_smul (e : OpenPartialHomeomorph M X) (c : ℝ)
    {P : M → Y} (hP : ContMDiff IM IY ∞ P) (z u : X) :
    weightChartVelocity e (fun x ↦ c • P x) z u = c • weightChartVelocity e P z u := by
  unfold weightChartVelocity actualVelocity
  have h := ambientDerivative_const_rescale (I := IM) P hP c (e.symm z)
  exact congrArg (fun L : TangentSpace IM (e.symm z) →L[ℝ] Y ↦ L (inverseChartTangent e z u)) h

private theorem realVelocityCoefficients_mean_zero {W : QuarticWeight n M}
    (T : WeightCarrierTable W) (hzero : W.mean = 0)
    (e : OpenPartialHomeomorph M X) (z u : X) :
    realVelocityCoefficients T e z u none = 0 := by
  have hre : weightChartVelocity e (weightRealSlot W none) z u = 0 := by
    change weightChartVelocity e W.mean z u = 0
    rw [hzero]
    exact weightChartVelocity_zero e z u
  have him : weightChartVelocity e (weightImagSlot W none) z u = 0 :=
    weightChartVelocity_zero e z u
  apply Prod.ext <;> (ext c; simp only [realVelocityCoefficients, weightFourierVelocity, hre, him,
    demodulatedVelocity, PiLp.zero_apply, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.zero_re, Complex.zero_im, neg_zero, Prod.fst_zero, Prod.snd_zero])

private theorem realVelocityCoefficients_scaleMixedConst
    (U : MixedPhysicalWeight κ n M) (hImagSmooth : ∀ a, ContMDiff IM IY ∞ (U.weight.imagField a))
    (c : Fin U.weight.count → ℝ) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X) (a : Fin U.weight.count) :
    let H := scaleMixedConst U c
    realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z u (some a) =
      (c a • (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).1,
       c a • (realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).2) := by
  intro H
  have hre : weightChartVelocity e (H.weight.realField a) z u =
      c a • weightChartVelocity e (U.weight.realField a) z u :=
    weightChartVelocity_const_smul e (c a) (U.weight.realSmooth a) z u
  have him : weightChartVelocity e (H.weight.imagField a) z u =
      c a • weightChartVelocity e (U.weight.imagField a) z u :=
    weightChartVelocity_const_smul e (c a) (hImagSmooth a) z u
  have hdemod (j : Fin (criticalDim n)) :
      weightFourierVelocity H.weight (WeightCarrierTable.integer H.weight H.label φ wave).phase e (some a) z u j =
        (c a : ℂ) * weightFourierVelocity U.weight (WeightCarrierTable.integer U.weight U.label φ wave).phase e (some a) z u j := by
    change (materialIntegerPhase (U.label a) φ wave z)⁻¹ *
        ((weightChartVelocity e (H.weight.realField a) z u j : ℂ) +
          Complex.I * (weightChartVelocity e (H.weight.imagField a) z u j : ℂ)) =
      (c a : ℂ) * ((materialIntegerPhase (U.label a) φ wave z)⁻¹ *
        ((weightChartVelocity e (U.weight.realField a) z u j : ℂ) +
          Complex.I * (weightChartVelocity e (U.weight.imagField a) z u j : ℂ)))
    rw [hre, him]
    simp only [PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  apply Prod.ext
  · ext j
    simp only [realVelocityCoefficients, hdemod, PiLp.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · ext j
    simp only [realVelocityCoefficients, hdemod, PiLp.smul_apply, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_neg]

/-- Generic index-splitting lemma for `trigGramCoefficients` when left vectors live on `inl`
and right vectors live on `inr`, and the `inr` index decomposes as `none ⊕ (Fin a ⊕ Fin b)`. -/
private theorem trigGramCoefficients_bipartite {G V : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    (k₁ : L₁ → G) (k₂ : L₂ → G)
    (A B : L₁ → V) (C Dv : L₂ → V) :
    trigGramCoefficients (Finset.univ : Finset (L₁ ⊕ L₂)) (Sum.elim k₁ k₂)
      (Sum.elim A (fun _ ↦ 0)) (Sum.elim B (fun _ ↦ 0))
      (Sum.elim (fun _ ↦ 0) C) (Sum.elim (fun _ ↦ 0) Dv) =
    ∑ i : L₁, ∑ j : L₂,
      (Finsupp.single (k₁ i - k₂ j) ((⟪A i, C j⟫ + ⟪B i, Dv j⟫) / 2) +
         Finsupp.single (k₁ i + k₂ j) ((⟪A i, C j⟫ - ⟪B i, Dv j⟫) / 2),
       Finsupp.single (k₁ i - k₂ j) ((⟪B i, C j⟫ - ⟪A i, Dv j⟫) / 2) +
         Finsupp.single (k₁ i + k₂ j) ((⟪B i, C j⟫ + ⟪A i, Dv j⟫) / 2)) := by
  unfold trigGramCoefficients
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_div,
    Finsupp.single_zero, Prod.mk_zero_zero, Finset.sum_const_zero, zero_add]

/-- Helper identifying `physicalGramCoefficients` with a clean bipartite double sum over
`Option (Fin A.weight.count)` and `Option (Fin B.weight.count)`. -/
private theorem physicalGramCoefficients_bipartite
    [DecidableEq κ]
    (A B : MixedPhysicalWeight κ n M) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    let ka := A.carriers φ wave
    let kb := B.carriers φ wave
    let rvA := realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u
    let rvB := realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z v
    physicalGramCoefficients ka kb e z u v =
      ∑ i : Option (Fin A.weight.count), ∑ j : Option (Fin B.weight.count),
        (Finsupp.single (ka.slotLabel i - kb.slotLabel j)
            ((⟪(rvA i).1, (rvB j).1⟫ + ⟪(rvA i).2, (rvB j).2⟫) / 2) +
          Finsupp.single (ka.slotLabel i + kb.slotLabel j)
            ((⟪(rvA i).1, (rvB j).1⟫ - ⟪(rvA i).2, (rvB j).2⟫) / 2),
         Finsupp.single (ka.slotLabel i - kb.slotLabel j)
            ((⟪(rvA i).2, (rvB j).1⟫ - ⟪(rvA i).1, (rvB j).2⟫) / 2) +
          Finsupp.single (ka.slotLabel i + kb.slotLabel j)
            ((⟪(rvA i).2, (rvB j).1⟫ + ⟪(rvA i).1, (rvB j).2⟫) / 2)) := by
  intro ka kb rvA rvB
  unfold physicalGramCoefficients jointVelocityLabels jointLeftVelocity jointRightVelocity
  have h1 : (fun j ↦ (Sum.elim rvA (fun _ : Option (Fin B.weight.count) ↦ (0 : Y × Y)) j).1) =
      Sum.elim (fun i ↦ (rvA i).1) (fun _ ↦ 0) := by funext j; cases j <;> rfl
  have h2 : (fun j ↦ (Sum.elim rvA (fun _ : Option (Fin B.weight.count) ↦ (0 : Y × Y)) j).2) =
      Sum.elim (fun i ↦ (rvA i).2) (fun _ ↦ 0) := by funext j; cases j <;> rfl
  have h3 : (fun j ↦ (Sum.elim (fun _ : Option (Fin A.weight.count) ↦ (0 : Y × Y)) rvB j).1) =
      Sum.elim (fun _ ↦ 0) (fun j ↦ (rvB j).1) := by funext j; cases j <;> rfl
  have h4 : (fun j ↦ (Sum.elim (fun _ : Option (Fin A.weight.count) ↦ (0 : Y × Y)) rvB j).2) =
      Sum.elim (fun _ ↦ 0) (fun j ↦ (rvB j).2) := by funext j; cases j <;> rfl
  change trigGramCoefficients Finset.univ (Sum.elim ka.slotLabel kb.slotLabel)
    (fun j ↦ (Sum.elim rvA (fun _ ↦ 0) j).1) (fun j ↦ (Sum.elim rvA (fun _ ↦ 0) j).2)
    (fun j ↦ (Sum.elim (fun _ ↦ 0) rvB j).1) (fun j ↦ (Sum.elim (fun _ ↦ 0) rvB j).2) = _
  rw [h1, h2, h3, h4]
  exact trigGramCoefficients_bipartite ka.slotLabel kb.slotLabel
    (fun i ↦ (rvA i).1) (fun i ↦ (rvA i).2) (fun j ↦ (rvB j).1) (fun j ↦ (rvB j).2)

private theorem appendMixed_mean_eq {C H : MixedPhysicalWeight κ n M} (hH0 : H.weight.mean = 0) :
    (appendMixed C H).weight.mean = C.weight.mean := by
  funext x
  change C.weight.mean x + H.weight.mean x = C.weight.mean x
  rw [hH0]
  simp

private theorem realVelocityCoefficients_appendMixed_some
    (C H : MixedPhysicalWeight κ n M) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X)
    (j : Fin (appendMixed C H).weight.count) :
    let J := Fin C.weight.count ⊕ Fin H.weight.count
    let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    let CH := appendMixed C H
    realVelocityCoefficients (WeightCarrierTable.integer CH.weight CH.label φ wave) e z u (some j) =
      Sum.elim
        (fun a ↦ realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z u (some a))
        (fun b ↦ realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z u (some b))
        (pick j) := by
  intro J pick CH
  cases hp : pick j with
  | inl a =>
    have hre : CH.weight.realField j = C.weight.realField a := by
      dsimp only [CH, appendMixed, appendWeight]; rw [hp]; rfl
    have him : CH.weight.imagField j = C.weight.imagField a := by
      dsimp only [CH, appendMixed, appendWeight]; rw [hp]; rfl
    have hlab : CH.label j = C.label a := by
      dsimp only [CH, appendMixed]; rw [hp]; rfl
    simp only [Sum.elim_inl, realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot,
      weightRealSlot, weightImagSlot, WeightCarrierTable.integer, hre, him, hlab]
  | inr b =>
    have hre : CH.weight.realField j = H.weight.realField b := by
      dsimp only [CH, appendMixed, appendWeight]; rw [hp]; rfl
    have him : CH.weight.imagField j = H.weight.imagField b := by
      dsimp only [CH, appendMixed, appendWeight]; rw [hp]; rfl
    have hlab : CH.label j = H.label b := by
      dsimp only [CH, appendMixed]; rw [hp]; rfl
    simp only [Sum.elim_inr, realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot,
      weightRealSlot, weightImagSlot, WeightCarrierTable.integer, hre, him, hlab]

private theorem realVelocityCoefficients_appendMixed_none
    (C H : MixedPhysicalWeight κ n M) (hH0 : H.weight.mean = 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u : X) :
    let CH := appendMixed C H
    realVelocityCoefficients (WeightCarrierTable.integer CH.weight CH.label φ wave) e z u none =
      realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z u none := by
  intro CH
  have hm : CH.weight.mean = C.weight.mean := appendMixed_mean_eq hH0
  simp only [realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot,
    weightRealSlot, weightImagSlot, hm]

/-- **Exact full-frequency additivity (right slot)**:
When `H.weight.mean = 0`, appending `H` to `C` splits `physicalGramCoefficients` additively
at EVERY frequency `g : κ →₀ ℤ`. -/
theorem physicalGramCoefficients_appendMixed_right
    [DecidableEq κ]
    (A C H : MixedPhysicalWeight κ n M) (hH0 : H.weight.mean = 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    physicalGramCoefficients (A.carriers φ wave) ((appendMixed C H).carriers φ wave) e z u v =
      physicalGramCoefficients (A.carriers φ wave) (C.carriers φ wave) e z u v +
        physicalGramCoefficients (A.carriers φ wave) (H.carriers φ wave) e z u v := by
  let CH := appendMixed C H
  let J := Fin C.weight.count ⊕ Fin H.weight.count
  let pick : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  rw [physicalGramCoefficients_bipartite A CH, physicalGramCoefficients_bipartite A C,
    physicalGramCoefficients_bipartite A H, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hHnone : realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z v none = 0 :=
    realVelocityCoefficients_mean_zero _ hH0 e z v
  have hCHnone : realVelocityCoefficients (WeightCarrierTable.integer CH.weight CH.label φ wave) e z v none =
      realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z v none :=
    realVelocityCoefficients_appendMixed_none C H hH0 φ wave e z v
  simp only [Fintype.sum_option, hHnone, hCHnone, Prod.fst_zero, Prod.snd_zero,
    inner_zero_right, add_zero, sub_zero, zero_div, Finsupp.single_zero, Prod.mk_zero_zero,
    zero_add]
  -- Split `∑ j : Fin (Fintype.card J)` via `pick` into `Fin C.weight.count` + `Fin H.weight.count`.
  let term (g : κ →₀ ℤ) (w : Y × Y) : ((κ →₀ ℤ) →₀ ℝ) × ((κ →₀ ℤ) →₀ ℝ) :=
    let rvA := realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i
    let la := (A.carriers φ wave).slotLabel i
    (Finsupp.single (la - g) ((⟪rvA.1, w.1⟫ + ⟪rvA.2, w.2⟫) / 2) +
       Finsupp.single (la + g) ((⟪rvA.1, w.1⟫ - ⟪rvA.2, w.2⟫) / 2),
     Finsupp.single (la - g) ((⟪rvA.2, w.1⟫ - ⟪rvA.1, w.2⟫) / 2) +
       Finsupp.single (la + g) ((⟪rvA.2, w.1⟫ + ⟪rvA.1, w.2⟫) / 2))
  have hsplit :
      (∑ j : Fin CH.weight.count,
        term ((CH.carriers φ wave).slotLabel (some j))
          (realVelocityCoefficients (WeightCarrierTable.integer CH.weight CH.label φ wave) e z v (some j))) =
      (∑ a : Fin C.weight.count,
        term ((C.carriers φ wave).slotLabel (some a))
          (realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z v (some a))) +
      (∑ b : Fin H.weight.count,
        term ((H.carriers φ wave).slotLabel (some b))
          (realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z v (some b))) := by
    let F : J → ((κ →₀ ℤ) →₀ ℝ) × ((κ →₀ ℤ) →₀ ℝ) :=
      Sum.elim
        (fun a ↦ term (C.label a)
          (realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z v (some a)))
        (fun b ↦ term (H.label b)
          (realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z v (some b)))
    have hcongr : ∀ j : Fin (Fintype.card J),
        term ((CH.carriers φ wave).slotLabel (some j))
          (realVelocityCoefficients (WeightCarrierTable.integer CH.weight CH.label φ wave) e z v (some j)) =
        F (pick j) := by
      intro j
      have hrv := realVelocityCoefficients_appendMixed_some C H φ wave e z v j
      change term (Sum.elim C.label H.label (pick j)) _ = F (pick j)
      rw [hrv]
      cases pick j <;> rfl
    change (∑ j : Fin (Fintype.card J),
      term ((CH.carriers φ wave).slotLabel (some j))
        (realVelocityCoefficients (WeightCarrierTable.integer CH.weight CH.label φ wave) e z v (some j))) = _
    rw [Finset.sum_congr rfl (fun j _ ↦ hcongr j), pick.sum_comp F]
    simp only [J, F, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  change term 0 _ + ∑ j : Fin CH.weight.count, _ =
    (term 0 _ + ∑ a : Fin C.weight.count, _) + ∑ b : Fin H.weight.count, _
  rw [hsplit, add_assoc]

/-- **Exact full-frequency additivity (left slot)**:
When `H.weight.mean = 0`, appending `H` to `C` splits `physicalGramCoefficients` additively
at EVERY frequency `g : κ →₀ ℤ`. -/
private theorem sum_option_append_aux {α β γ : Type*} [AddCommMonoid γ]
    [Fintype α] [Fintype β] (f : Option (Fin (Fintype.card (α ⊕ β))) → γ)
    (g : Option α → γ) (h : Option β → γ)
    (hnone : f none = g none) (hhnone : h none = 0)
    (hsome : ∀ i, f (some i) = Sum.elim (fun a ↦ g (some a)) (fun b ↦ h (some b))
      ((Fintype.equivFin (α ⊕ β)).symm i)) :
    (∑ i : Option (Fin (Fintype.card (α ⊕ β))), f i) =
      (∑ a : Option α, g a) + (∑ b : Option β, h b) := by
  let pick := (Fintype.equivFin (α ⊕ β)).symm
  simp only [Fintype.sum_option, hnone, hhnone, zero_add]
  have hsplit : (∑ i : Fin (Fintype.card (α ⊕ β)), f (some i)) =
      (∑ a : α, g (some a)) + (∑ b : β, h (some b)) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hsome i), pick.sum_comp]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hsplit, add_assoc]

theorem physicalGramCoefficients_appendMixed_left
    [DecidableEq κ]
    (C H A : MixedPhysicalWeight κ n M) (hH0 : H.weight.mean = 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    physicalGramCoefficients ((appendMixed C H).carriers φ wave) (A.carriers φ wave) e z u v =
      physicalGramCoefficients (C.carriers φ wave) (A.carriers φ wave) e z u v +
        physicalGramCoefficients (H.carriers φ wave) (A.carriers φ wave) e z u v := by
  let CH := appendMixed C H
  rw [physicalGramCoefficients_bipartite CH A, physicalGramCoefficients_bipartite C A,
    physicalGramCoefficients_bipartite H A]
  let row (g : κ →₀ ℤ) (w : Y × Y) : ((κ →₀ ℤ) →₀ ℝ) × ((κ →₀ ℤ) →₀ ℝ) :=
    ∑ j : Option (Fin A.weight.count),
      let rvA := realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v j
      let la := (A.carriers φ wave).slotLabel j
      (Finsupp.single (g - la) ((⟪w.1, rvA.1⟫ + ⟪w.2, rvA.2⟫) / 2) +
         Finsupp.single (g + la) ((⟪w.1, rvA.1⟫ - ⟪w.2, rvA.2⟫) / 2),
       Finsupp.single (g - la) ((⟪w.2, rvA.1⟫ - ⟪w.1, rvA.2⟫) / 2) +
         Finsupp.single (g + la) ((⟪w.2, rvA.1⟫ + ⟪w.1, rvA.2⟫) / 2))
  have hrow0 : row 0 (0 : Y × Y) = 0 := by
    dsimp only [row]
    simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_left, add_zero, sub_zero, zero_div,
      Finsupp.single_zero, Prod.mk_zero_zero, Finset.sum_const_zero]
  exact sum_option_append_aux (α := Fin C.weight.count) (β := Fin H.weight.count)
    (f := fun i : Option (Fin (appendMixed C H).weight.count) ↦
      row (((appendMixed C H).carriers φ wave).slotLabel i)
        (realVelocityCoefficients (WeightCarrierTable.integer (appendMixed C H).weight (appendMixed C H).label φ wave) e z u i))
    (g := fun a ↦ row ((C.carriers φ wave).slotLabel a)
      (realVelocityCoefficients (WeightCarrierTable.integer C.weight C.label φ wave) e z u a))
    (h := fun b ↦ row ((H.carriers φ wave).slotLabel b)
      (realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z u b))
    (by
      have hnone := realVelocityCoefficients_appendMixed_none C H hH0 φ wave e z u
      exact congrArg (row 0) hnone)
    (by rw [realVelocityCoefficients_mean_zero _ hH0 e z u]; exact hrow0)
    (fun i ↦ by
      let i' : Fin (appendMixed C H).weight.count := i
      have hrv := realVelocityCoefficients_appendMixed_some C H φ wave e z u i'
      change row (Sum.elim C.label H.label ((Fintype.equivFin (Fin C.weight.count ⊕ Fin H.weight.count)).symm i'))
        (realVelocityCoefficients (WeightCarrierTable.integer (appendMixed C H).weight (appendMixed C H).label φ wave) e z u (some i')) = _
      rw [hrv]
      cases (Fintype.equivFin (Fin C.weight.count ⊕ Fin H.weight.count)).symm i' <;> rfl)

/-- **Exact diagonal collapse for `scaleMixedConst`**:
For any `U` with `U.weight.mean = 0` and nonzero, injective, no-opposite labels,
`formalTrigMean (gram U (scaleMixedConst U c))` collapses to the exact phase-free diagonal sum
`∑ a, c a * (modeQuadratureMetric U.weight e a z u v / 2)`. -/
theorem formalTrigMean_gram_scaleMixedConst
    [DecidableEq κ]
    (U : MixedPhysicalWeight κ n M)
    (hMean0 : U.weight.mean = 0)
    (hImagSmooth : ∀ a, ContMDiff IM IY ∞ (U.weight.imagField a))
    (hInj : Function.Injective U.label)
    (hNoOpp : ∀ a b, U.label a + U.label b ≠ 0)
    (c : Fin U.weight.count → ℝ)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients (U.carriers φ wave)
      ((scaleMixedConst U c).carriers φ wave) e z u v) =
      ∑ a : Fin U.weight.count, c a * (modeQuadratureMetric U.weight e a z u v / 2) := by
  let H := scaleMixedConst U c
  rw [physicalGramCoefficients_mean (U.carriers φ wave) (H.carriers φ wave) e z u v]
  have hUnone : realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u none = 0 :=
    realVelocityCoefficients_mean_zero _ hMean0 e z u
  have hHnone : realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z v none = 0 :=
    realVelocityCoefficients_mean_zero _ rfl e z v
  simp only [Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
    Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero,
    inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_div, ite_self,
    Finset.sum_const_zero, zero_add]
  simp only [Fintype.sum_option, hUnone, hHnone, Prod.fst_zero, Prod.snd_zero,
    inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_div, ite_self,
    Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro a _
  have hterm (b : Fin U.weight.count) :
      ((if (U.carriers φ wave).slotLabel (some a) = (H.carriers φ wave).slotLabel (some b) then
          (⟪(realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).1,
             (realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z v (some b)).1⟫ +
           ⟪(realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).2,
             (realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z v (some b)).2⟫) / 2
        else 0) +
       (if (U.carriers φ wave).slotLabel (some a) + (H.carriers φ wave).slotLabel (some b) = 0 then
          (⟪(realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).1,
             (realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z v (some b)).1⟫ -
           ⟪(realVelocityCoefficients (WeightCarrierTable.integer U.weight U.label φ wave) e z u (some a)).2,
             (realVelocityCoefficients (WeightCarrierTable.integer H.weight H.label φ wave) e z v (some b)).2⟫) / 2
        else 0)) =
      if b = a then c a * (modeQuadratureMetric U.weight e a z u v / 2) else 0 := by
    have hopp : (U.carriers φ wave).slotLabel (some a) + (H.carriers φ wave).slotLabel (some b) ≠ 0 :=
      hNoOpp a b
    have heq : ((U.carriers φ wave).slotLabel (some a) = (H.carriers φ wave).slotLabel (some b)) ↔ b = a := by
      change U.label a = U.label b ↔ b = a
      exact ⟨fun h ↦ (hInj h).symm, fun h ↦ by rw [h]⟩
    simp only [hopp, ↓reduceIte, add_zero]
    by_cases hba : b = a
    · simp only [heq.mpr hba, hba, ↓reduceIte]
      subst hba
      rw [realVelocityCoefficients_scaleMixedConst U hImagSmooth c φ wave e z v b]
      simp only [real_inner_smul_right]
      have hpf := realVelocityCoefficients_inner_phase_free
        (WeightCarrierTable.integer U.weight U.label φ wave) e b z u v
      rw [← hpf]
      ring
    · simp only [mt heq.mp hba, hba, ↓reduceIte]
  refine (Finset.sum_congr rfl (fun b _ ↦ hterm b)).trans ?_
  change (∑ b : Fin U.weight.count, if b = a then c a * (modeQuadratureMetric U.weight e a z u v / 2) else 0) = _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Exact stage-3 (`i = 2`) zero-frequency `formalMean` shift**:
Appending `scaleMixedConst U c` to stage-2 `C` shifts `(mixedChartLift L U B C 2).formalMean`
by `-∑ a, c a * modeQuadratureMetric U.weight (L.chart o) a z u v`. -/
theorem formalMean_stage3_append_scaleMixedConst
    {«ι» : Type*} [DecidableEq κ]
    (L : MixedPhysicalSite κ «ι» n M)
    (U B C : MixedPhysicalWeight κ n M)
    (hMean0 : U.weight.mean = 0)
    (hImagSmooth : ∀ a, ContMDiff IM IY ∞ (U.weight.imagField a))
    (hInj : Function.Injective U.label)
    (hNoOpp : ∀ a b, U.label a + U.label b ≠ 0)
    (c : Fin U.weight.count → ℝ) (o : «ι») (z u v : X) :
    (mixedChartLift L U B (appendMixed C (scaleMixedConst U c)) 2).formalMean o (L.chart o) u v z =
      (mixedChartLift L U B C 2).formalMean o (L.chart o) u v z -
        ∑ a : Fin U.weight.count, c a * modeQuadratureMetric U.weight (L.chart o) a z u v := by
  let H := scaleMixedConst U c
  let CH := appendMixed C H
  change -(formalTrigMean (physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
            (CH.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) +
          formalTrigMean (physicalGramCoefficients (CH.carriers (L.phase o) (L.wavelength o))
            (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) +
          formalTrigMean (physicalGramCoefficients (B.carriers (L.phase o) (L.wavelength o))
            (B.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v)) =
        -(formalTrigMean (physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
            (C.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) +
          formalTrigMean (physicalGramCoefficients (C.carriers (L.phase o) (L.wavelength o))
            (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) +
          formalTrigMean (physicalGramCoefficients (B.carriers (L.phase o) (L.wavelength o))
            (B.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v)) -
          ∑ a : Fin U.weight.count, c a * modeQuadratureMetric U.weight (L.chart o) a z u v
  rw [physicalGramCoefficients_appendMixed_right U C H rfl,
      physicalGramCoefficients_appendMixed_left C H U rfl]
  have hadd (p q : ((κ →₀ ℤ) →₀ ℝ) × ((κ →₀ ℤ) →₀ ℝ)) :
      formalTrigMean (p + q) = formalTrigMean p + formalTrigMean q := rfl
  rw [hadd, hadd]
  have hUH := formalTrigMean_gram_scaleMixedConst U hMean0 hImagSmooth hInj hNoOpp c
    (L.phase o) (L.wavelength o) (L.chart o) z u v
  have hHU : formalTrigMean (physicalGramCoefficients (H.carriers (L.phase o) (L.wavelength o))
      (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) =
      ∑ a : Fin U.weight.count, c a * (modeQuadratureMetric U.weight (L.chart o) a z u v / 2) := by
    have htr := physicalGram_zero_transpose (H.carriers (L.phase o) (L.wavelength o))
      (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v
    change formalTrigMean (physicalGramCoefficients (H.carriers (L.phase o) (L.wavelength o))
      (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) = _
    rw [show formalTrigMean (physicalGramCoefficients (H.carriers (L.phase o) (L.wavelength o))
        (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) =
        formalTrigMean (physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
        (H.carriers (L.phase o) (L.wavelength o)) (L.chart o) z v u) from htr]
    rw [formalTrigMean_gram_scaleMixedConst U hMean0 hImagSmooth hInj hNoOpp c
      (L.phase o) (L.wavelength o) (L.chart o) z v u]
    apply Finset.sum_congr rfl
    intro a _
    rw [show modeQuadratureMetric U.weight (L.chart o) a z v u =
      modeQuadratureMetric U.weight (L.chart o) a z u v from
        modeQuadratureBilin_symm U.weight (L.chart o) a z v u]
  rw [hUH, hHU]
  have hdouble :
      (∑ a : Fin U.weight.count, c a * (modeQuadratureMetric U.weight (L.chart o) a z u v / 2)) +
      (∑ a : Fin U.weight.count, c a * (modeQuadratureMetric U.weight (L.chart o) a z u v / 2)) =
      ∑ a : Fin U.weight.count, c a * modeQuadratureMetric U.weight (L.chart o) a z u v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  linarith

/-- **Exact full-frequency stage-3 forcing decomposition**:
Appending `scaleMixedConst U c` to stage-2 `C` shifts `L.forcing U B C 2` by exactly
`-(gram U H + gram H U)` at EVERY frequency `g : κ →₀ ℤ`. -/
theorem stage3_forcing_append_scaleMixedConst
    {«ι» : Type*} [DecidableEq κ]
    (L : MixedPhysicalSite κ «ι» n M)
    (U B C : MixedPhysicalWeight κ n M)
    (c : Fin U.weight.count → ℝ) (o : «ι») (u v z : X) :
    let H := scaleMixedConst U c
    L.forcing U B (appendMixed C H) 2 o u v z =
      L.forcing U B C 2 o u v z -
        (physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
          (H.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
         physicalGramCoefficients (H.carriers (L.phase o) (L.wavelength o))
          (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) := by
  intro H
  change -(physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
            ((appendMixed C H).carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
          physicalGramCoefficients ((appendMixed C H).carriers (L.phase o) (L.wavelength o))
            (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
          physicalGramCoefficients (B.carriers (L.phase o) (L.wavelength o))
            (B.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) = _
  rw [physicalGramCoefficients_appendMixed_right U C H rfl,
      physicalGramCoefficients_appendMixed_left C H U rfl]
  change -(physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
            (C.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
          physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
            (H.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
          (physicalGramCoefficients (C.carriers (L.phase o) (L.wavelength o))
            (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
           physicalGramCoefficients (H.carriers (L.phase o) (L.wavelength o))
            (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) +
          physicalGramCoefficients (B.carriers (L.phase o) (L.wavelength o))
            (B.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) =
         -(physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
            (C.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
           physicalGramCoefficients (C.carriers (L.phase o) (L.wavelength o))
            (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
           physicalGramCoefficients (B.carriers (L.phase o) (L.wavelength o))
            (B.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v) -
          (physicalGramCoefficients (U.carriers (L.phase o) (L.wavelength o))
            (H.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v +
           physicalGramCoefficients (H.carriers (L.phase o) (L.wavelength o))
            (U.carriers (L.phase o) (L.wavelength o)) (L.chart o) z u v)
  abel

/-- Every label carried by `appendMixed C (scaleMixedConst U c)` already belongs to either
`C.label` or `U.label` — zero new primary letters are introduced. -/
theorem appendMixed_scaleMixedConst_label_mem
    (U C : MixedPhysicalWeight κ n M) (c : Fin U.weight.count → ℝ)
    (j : Fin (appendMixed C (scaleMixedConst U c)).weight.count) :
    (∃ a : Fin C.weight.count, (appendMixed C (scaleMixedConst U c)).label j = C.label a) ∨
    (∃ b : Fin U.weight.count, (appendMixed C (scaleMixedConst U c)).label j = U.label b) := by
  dsimp only [appendMixed, scaleMixedConst]
  change (∃ a, Sum.elim C.label U.label ((Fintype.equivFin (Fin C.weight.count ⊕ Fin U.weight.count)).symm j) = C.label a) ∨
    (∃ b, Sum.elim C.label U.label ((Fintype.equivFin (Fin C.weight.count ⊕ Fin U.weight.count)).symm j) = U.label b)
  cases hp : (Fintype.equivFin (Fin C.weight.count ⊕ Fin U.weight.count)).symm j with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr b => exact Or.inr ⟨b, rfl⟩

end GramAdditivityAndDiagonal

section HilbertKernelAnnihilation

/-- Pure `ℓ²` norm-squared formula on `EuclideanSpace ℝ (Fin N)`. -/
private theorem euclidean_norm_sq_eq_sum {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ^ 2 = ∑ a : Fin N, (v a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Real.inner_apply, sq]

private theorem euclidean_norm_eq_sqrt_sum {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ = Real.sqrt (∑ a : Fin N, (v a) ^ 2) := by
  rw [← euclidean_norm_sq_eq_sum v, Real.sqrt_sq (norm_nonneg v)]

/-- **Quantitative Hilbert-space kernel annihilation (zero manifold parameters)**:
Given ANY finite-dimensional real normed space `S`, subspace `K : Submodule ℝ S`,
finite family of covectors `g : Fin N → StrongDual ℝ S`, target covector `φ : StrongDual ℝ S`,
and coercivity floor `μ > 0` with `∀ q ∈ K, μ * ‖q‖ ≤ √(∑ a, (g a q) ^ 2)`,
there exists `c : Fin N → ℝ` such that:
1. `∀ q ∈ K, φ q - ∑ a, c a * g a q = 0` (exact annihilation on ALL of `K`);
2. `Real.sqrt (∑ a, (c a) ^ 2) ≤ ‖φ‖ / μ` (minimum-`ℓ²`-norm quantitative bound);
3. `∀ a, |c a| ≤ ‖φ‖ / μ` (uniform entrywise bound). -/
theorem exists_bounded_kernel_annihilating_weights
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {N : ℕ} (K : Submodule ℝ S) (g : Fin N → StrongDual ℝ S) (φ : StrongDual ℝ S)
    {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ q ∈ K, μ * ‖q‖ ≤ Real.sqrt (∑ a : Fin N, (g a q) ^ 2)) :
    ∃ c : Fin N → ℝ,
      (∀ q ∈ K, φ q - ∑ a : Fin N, c a * g a q = 0) ∧
      Real.sqrt (∑ a : Fin N, (c a) ^ 2) ≤ ‖φ‖ / μ ∧
      (∀ a : Fin N, |c a| ≤ ‖φ‖ / μ) := by
  let EN := EuclideanSpace ℝ (Fin N)
  let A : K →ₗ[ℝ] EN :=
    { toFun := fun q ↦ WithLp.toLp 2 (fun a ↦ g a q.1)
      map_add' := fun q₁ q₂ ↦ by ext a; exact map_add (g a) q₁.1 q₂.1
      map_smul' := fun r q ↦ by ext a; exact map_smul (g a) r q.1 }
  have hAnorm (q : K) : ‖A q‖ = Real.sqrt (∑ a : Fin N, (g a q.1) ^ 2) :=
    euclidean_norm_eq_sqrt_sum (A q)
  have hAcoer (q : K) : μ * ‖q.1‖ ≤ ‖A q‖ := by
    rw [hAnorm q]; exact hcoer q.1 q.2
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hle : μ * ‖q.1‖ ≤ 0 := by
      have h := hAcoer q; rw [hq, norm_zero] at h; exact h
    have hnorm0 : ‖q.1‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hμ) (norm_nonneg q.1)
    exact Subtype.ext (norm_eq_zero.mp hnorm0)
  let W : Submodule ℝ EN := LinearMap.range A
  let eA : K ≃ₗ[ℝ] W := LinearEquiv.ofInjective A hAinj
  let proj : EN →L[ℝ] EN := W.starProjection
  let liftProj : EN →ₗ[ℝ] W :=
    { toFun := fun x ↦ ⟨proj x, W.starProjection_apply_mem x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add proj x y)
      map_smul' := fun r x ↦ Subtype.ext (map_smul proj r x) }
  let ψLin : EN →ₗ[ℝ] ℝ := ((φ.toLinearMap.comp K.subtype).comp eA.symm.toLinearMap).comp liftProj
  let Ψ : StrongDual ℝ EN := ψLin.toContinuousLinearMap
  have hΨ_apply (x : EN) : Ψ x = φ (eA.symm (liftProj x)).1 := rfl
  have hΨ_on_A (q : K) : Ψ (A q) = φ q.1 := by
    rw [hΨ_apply]
    have hfix : liftProj (A q) = eA q := by
      apply Subtype.ext
      change W.starProjection (A q) = A q
      exact W.starProjection_eq_self_iff.mpr ⟨q, rfl⟩
    rw [hfix, eA.symm_apply_apply]
  have hΨ_bound (x : EN) : ‖Ψ x‖ ≤ (‖φ‖ / μ) * ‖x‖ := by
    let q : K := eA.symm (liftProj x)
    have hAq : A q = proj x := by
      have h := congrArg Subtype.val (eA.apply_symm_apply (liftProj x))
      exact h
    have hq_norm : ‖q.1‖ ≤ ‖proj x‖ / μ := by
      rw [le_div_iff₀ hμ, mul_comm, ← hAq]
      exact hAcoer q
    have hproj_le : ‖proj x‖ ≤ ‖x‖ := W.norm_starProjection_apply_le x
    calc
      ‖Ψ x‖ = ‖φ q.1‖ := by rw [hΨ_apply]
      _ ≤ ‖φ‖ * ‖q.1‖ := φ.le_opNorm q.1
      _ ≤ ‖φ‖ * (‖proj x‖ / μ) := mul_le_mul_of_nonneg_left hq_norm (norm_nonneg φ)
      _ = (‖φ‖ / μ) * ‖proj x‖ := by ring
      _ ≤ (‖φ‖ / μ) * ‖x‖ := mul_le_mul_of_nonneg_left hproj_le (div_nonneg (norm_nonneg φ) hμ.le)
  have hΨ_norm : ‖Ψ‖ ≤ ‖φ‖ / μ :=
    ContinuousLinearMap.opNorm_le_bound Ψ (div_nonneg (norm_nonneg φ) hμ.le) hΨ_bound
  let v : EN := (InnerProductSpace.toDual ℝ EN).symm Ψ
  have hv_norm : ‖v‖ ≤ ‖φ‖ / μ := by
    have heq : ‖v‖ = ‖Ψ‖ := (InnerProductSpace.toDual ℝ EN).symm.norm_map Ψ
    rw [heq]; exact hΨ_norm
  refine ⟨fun a ↦ v a, ?_, ?_, ?_⟩
  · intro q hq
    have hinner : ⟪v, A ⟨q, hq⟩⟫ = Ψ (A ⟨q, hq⟩) := by
      change (InnerProductSpace.toDual ℝ EN) ((InnerProductSpace.toDual ℝ EN).symm Ψ) (A ⟨q, hq⟩) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hΨ_on_A ⟨q, hq⟩] at hinner
    have hsum : ∑ a : Fin N, v a * g a q = ⟪v, A ⟨q, hq⟩⟫ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro a _
      change v a * g a q = g a q * v a
      ring
    rw [hsum, hinner, sub_self]
  · rw [← euclidean_norm_eq_sqrt_sum v]
    exact hv_norm
  · intro a
    calc
      |v a| = ‖v a‖ := (Real.norm_eq_abs (v a)).symm
      _ ≤ ‖v‖ := PiLp.norm_apply_le v a
      _ ≤ ‖φ‖ / μ := hv_norm

end HilbertKernelAnnihilation

section Stage3KernelClosure

variable {κ «ι» M : Type*} {S : Type*} {n k : ℕ}
  [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- **Combined Stage-2 homogeneous promotion + Stage-3 `NormalMeanChart` kernel annihilation**:
At a fixed observation chart `o` and point `z ∈ D.domain`, given:
- Stage-0 primary `U` (`U.weight.mean = 0`, nonzero/injective/no-opposite labels,
  smooth imaginary fields, homogeneous stage-0 `QuarticWeightPrices 0 0 U.weight`),
- Stage-1 `B` and Stage-2 `C` (`QuarticWeightPrices 2 H₂ C.weight`),
- Coercivity floor `μ > 0` of the primary mode covectors `modeQuadratureCovector chartD.stress U.weight (L.chart o) a z`
  on `(chartD.row z).ker`,
- Stage-3 target formal-mean covector `φ₀ : StrongDual ℝ S` reading `(mixedChartLift L U B C 2).formalMean`,
- Budget compatibility `(‖φ₀‖ / μ) ≤ B₀ * v ^ (-3)` and `B₀ * h * v ^ (-3) ≤ 1`,
there exists a signed scalar vector `c : Fin U.weight.count → ℝ` such that `C' := appendMixed C (scaleMixedConst U c)`
SIMULTANEOUSLY satisfies:
1. `∀ a, |c a| ≤ ‖φ₀‖ / μ` and `√(∑ a, (c a) ^ 2) ≤ ‖φ₀‖ / μ`;
2. **Exact stage-3 kernel annihilation**: for EVERY `q ∈ (chartD.row z).ker`,
   `(φ₀ - ∑ a, c a • modeQuadratureCovector chartD.stress U.weight (L.chart o) a z) q = 0`,
   and this shifted covector evaluates on every `chartD.stress.symm (symmetricSquareProduct X u v)` to
   the exact `(mixedChartLift L U B C' 2).formalMean o (L.chart o) u v z`;
3. **Preserved Stage-2 `QuarticWeightPrices 2`**: `C'.weight` solves the exact same stage-2
   equation `H₂` at explicit price `(K₂ + B₀ * K₀, L₂ + L₀)`! -/
theorem exists_stage3_kernel_annihilating_scale
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι»)
    (chartD : NormalMeanChart (n := n) S k L.reference (L.chart o) L.σ)
    (U B C : MixedPhysicalWeight κ n M)
    (hMean0 : U.weight.mean = 0)
    (hImagSmooth : ∀ a, ContMDiff IM IY ∞ (U.weight.imagField a))
    (hInj : Function.Injective U.label)
    (hNoOpp : ∀ a b, U.label a + U.label b ≠ 0)
    (z : X) (hz : z ∈ (L.chart o).target)
    (hF : ContMDiff IM IY ∞ L.reference)
    (he : L.chart o ∈ IsManifold.maximalAtlas IM ∞ M)
    (φ₀ : StrongDual ℝ S)
    (hφ₀ : ∀ u v : X,
      φ₀ (chartD.stress.symm (symmetricSquareProduct X u v)) =
        (mixedChartLift L U B C 2).formalMean o (L.chart o) u v z)
    {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ q ∈ (chartD.row z).ker,
      μ * ‖q‖ ≤ Real.sqrt (∑ a : Fin U.weight.count,
        (modeQuadratureCovector chartD.stress U.weight (L.chart o) a z q) ^ 2))
    {m : ℕ} {H₂ : TensorSection (I := IM) (M := M)}
    {h v K₀ L₀ K₂ L₂ B₀ : ℝ}
    (hh : 0 < h) (hv : 0 < v) (hB₀ : 0 ≤ B₀) (hL₀ : 0 ≤ L₀)
    (hBudget : ‖φ₀‖ / μ ≤ B₀ * v ^ (-3 : ℝ))
    (hBsmall : B₀ * h * v ^ (-3 : ℝ) ≤ 1)
    (p₀ : QuarticWeightPrices 0 (0 : TensorSection (I := IM) (M := M)) U.weight
      L.reference (L.chart o) z m (Real.sqrt h) L.σ h v K₀ L₀)
    (hpriZero : ∀ k' (hk : k' ≤ m) a d, ∀ y ∈ (p₀.slot k' hk a d).some.window, ∀ j,
      (p₀.slot k' hk a d).some.principal j y = 0)
    (p₂ : QuarticWeightPrices 2 H₂ C.weight
      L.reference (L.chart o) z m (Real.sqrt h) L.σ h v K₂ L₂) :
    ∃ c : Fin U.weight.count → ℝ,
      let C' := appendMixed C (scaleMixedConst U c)
      let φ' : StrongDual ℝ S :=
        φ₀ - ∑ a : Fin U.weight.count,
          c a • modeQuadratureCovector chartD.stress U.weight (L.chart o) a z
      (∀ a, |c a| ≤ ‖φ₀‖ / μ) ∧
      Real.sqrt (∑ a : Fin U.weight.count, (c a) ^ 2) ≤ ‖φ₀‖ / μ ∧
      (∀ q ∈ (chartD.row z).ker, φ' q = 0) ∧
      (∀ u v : X, φ' (chartD.stress.symm (symmetricSquareProduct X u v)) =
        (mixedChartLift L U B C' 2).formalMean o (L.chart o) u v z) ∧
      Nonempty (QuarticWeightPrices 2 H₂ C'.weight
        L.reference (L.chart o) z m (Real.sqrt h) L.σ h v (K₂ + B₀ * K₀) (L₂ + L₀)) := by
  obtain ⟨c, hann, hl2, hinf⟩ := exists_bounded_kernel_annihilating_weights
    (chartD.row z).ker (fun a ↦ modeQuadratureCovector chartD.stress U.weight (L.chart o) a z) φ₀ hμ hcoer
  refine ⟨c, hinf, hl2, ?_, ?_, ?_⟩
  · intro q hq
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact hann q hq
  · intro u v
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hφ₀, modeQuadratureCovector_slot]
    exact (formalMean_stage3_append_scaleMixedConst L U B C hMean0 hImagSmooth hInj hNoOpp c o z u v).symm
  · have hcBound : ∀ j, |c j| ≤ B₀ * v ^ (-3 : ℝ) := fun j ↦ (hinf j).trans hBudget
    have pHom := quarticWeightPrices_stage2_of_stage0_scaleConst hImagSmooth hF he hz
      hh hv hB₀ hL₀ c hcBound hBsmall p₀ hpriZero
    exact ⟨quarticWeightPrices_append_homogeneous he hz hv.le p₂ pHom⟩

end Stage3KernelClosure

#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.modeQuadratureCovector_slot
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.realVelocityCoefficients_inner_phase_free
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.sampledPrimaryLabel_properties
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.physicalGramCoefficients_appendMixed_right
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.physicalGramCoefficients_appendMixed_left
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.formalTrigMean_gram_scaleMixedConst
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.formalMean_stage3_append_scaleMixedConst
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.stage3_forcing_append_scaleMixedConst
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.appendMixed_scaleMixedConst_label_mem
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.exists_bounded_kernel_annihilating_weights
#print axioms CriticalEmbedding.Feedback.NeonFourthCancel.exists_stage3_kernel_annihilating_scale

end CriticalEmbedding.Feedback.NeonFourthCancel
