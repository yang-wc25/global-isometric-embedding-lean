import CriticalEmbedding.Feedback.Neon2LocalOffsetPrices

/-! # Round 4 Part 2: Deliverable 1 — Single-Step Hermite Solver & Finite Delayed Iteration -/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical ComplexConjugate

namespace CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.NewBatch08
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Key" => (ℕ ⊕ ℕ)
local notation "Pos" => {s : ℝ // 0 < s}

private def evalRowAt {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tests : Fin 2 → V) (F : SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ)) (i : Fin 2) :
    SchwartzMap (CriticalEmbedding.E n) ℂ :=
  SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) F

private lemma registeredFineReading_evalRowAt {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {rect : Finset (ℕ × ℕ)} {tests : Fin 2 → V}
    {F : SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ)} {val : ℝ}
    (h : RegisteredFineReading rect tests F val) (i : Fin 2) :
    (rect.sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)) (evalRowAt tests F i) ≤
      ‖ContinuousLinearMap.apply ℝ ℂ (tests i)‖ * val :=
  h.2.1 i
/-! ## Section 3: Deliverable 1 — Single-Step Delayed Hermite Solver & Finite Iteration -/

section Section3DelayedHermiteStepSolver

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private abbrev stepMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev stepMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev stepMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
attribute [local instance 2300] stepMapNorm stepMapSeminorm stepMapSpace
private abbrev stepMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev stepMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := stepMapNorm A B
  infer_instance
attribute [local instance 2300] stepMapOpNorm stepMapTopology
@[reducible] private local instance hermiteStepChartFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance hermiteStepChartFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance hermiteStepStrongDualNorm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E) (F := ℝ)
@[reducible] private local instance hermiteStepStrongDualSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := E) (F := ℝ)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Stress0" => StressCoordinateModel n
local notation "qDim" => (criticalDim n - n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "axisₛ" => (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

/-- Pre-state linear-algebraic conditioning of a single-letter slot `(j_slot, c, t)` inside
a `MaterialHaarRoom` at spectral separation `ε`:
- `std`: standard basis on the room
- `hsep`: spectral separation of the two-column Hermite ratio at `ε`
- `hgauss`: Gaussian polynomial floor/cap bounds `(floor, cap)`
- `hcorank`: corank 2 of the mixed stress pencil `M₀`
- `hgram`: pre-state upper bound `B_gram` on the frozen 2×2 Hermite Gram/row/spectral-minus factor
- `T_comp`, `hT_spec`, `hT_norm`: bounded right inverse of `M₀` on the 2-test annihilator
  (whose existence is always guaranteed by `MaterialHaarRoom.pure_draw_complementary_section`)
- `hleft`: pre-state norm bound `B_left` on the two left-stress kernel tests `q_left 0, q_left 1`. -/
structure SlotInverseConditioning
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (ε floor cap B_gram B_comp B_left : ℝ) where
  std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  hsep : Endpoint.SpectralSeparated (P.slotFieldRatio j_slot c t) ε
  hgauss : P.SlotHessianBounds j_slot c t floor cap
  hcorank :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    Module.finrank ℝ (mixedStressPencil N₁.stress (N₁.row c) (field.frequency pt)).ker = 2
  hgram :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
    (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 *
      (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹) ≤ B_gram
  T_comp : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X
  hT_spec :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let q_left : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    let M₀ := mixedStressPencil N₁.stress (N₁.row c) (field.frequency pt)
    ∀ r : StrongDual ℝ (N₁.row c).ker, (∀ i, r (q_left i) = 0) ↔ M₀ (T_comp r) = r
  hT_norm : ∀ r : StrongDual ℝ (N₁.row c).ker, ‖T_comp r‖ ≤ B_comp * ‖r‖
  hleft :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    ∀ i : Fin 2, ‖field.angular.left pt i‖ ≤ B_left

/-! ### Finite-Dimensional Kernel Helpers (`RegisteredFineReading` & `SchwartzMap`) -/

private theorem opNorm_re_im_compL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hpos : 0 < Module.finrank ℝ V) :
    1 ≤ ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM‖ ∧
    1 ≤ ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM‖ := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let e : V := (‖v‖⁻¹) • v
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let φ : StrongDual ℝ V := InnerProductSpace.toDual ℝ V e
  have hφ : ‖φ‖ = 1 := by simp [φ, he]
  have hφe : φ e = 1 := by
    change inner ℝ e e = 1
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  constructor
  · let L : V →L[ℝ] ℂ := Complex.ofRealCLM.comp φ
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w; rw [one_mul]
      change ‖(φ w : ℂ)‖ ≤ ‖w‖
      rw [Complex.norm_real]
      exact (φ.le_opNorm w).trans (by rw [hφ, one_mul])
    have h1 := ((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM).le_opNorm L
    have h2 : 1 ≤ ‖((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM) L‖ := by
      have h3 := (((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM) L).le_opNorm e
      have hval : (((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM) L) e = 1 := by
        change (Complex.ofRealCLM (φ e)).re = 1
        simp [hφe]
      rw [hval, he, mul_one, norm_one] at h3
      exact h3
    exact h2.trans (h1.trans (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hL))
  · let L : V →L[ℝ] ℂ := (Complex.I • Complex.ofRealCLM).comp φ
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w; rw [one_mul]
      change ‖Complex.I * (φ w : ℂ)‖ ≤ ‖w‖
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (φ.le_opNorm w).trans (by rw [hφ, one_mul])
    have h1 := ((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM).le_opNorm L
    have h2 : 1 ≤ ‖((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM) L‖ := by
      have h3 := (((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM) L).le_opNorm e
      have hval : (((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM) L) e = 1 := by
        change (Complex.I * (φ e : ℂ)).im = 1
        simp [hφe]
      rw [hval, he, mul_one, norm_one] at h3
      exact h3
    exact h2.trans (h1.trans (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hL))

private theorem opNorm_apply_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (v : V) :
    ‖ContinuousLinearMap.apply ℝ ℂ v‖ = ‖v‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
    intro L; rw [mul_comm]; exact L.le_opNorm v
  · by_cases hv : v = 0
    · subst hv; rw [norm_zero]; exact ContinuousLinearMap.opNorm_nonneg _
    · let e : V := (‖v‖⁻¹) • v
      let L : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ V e)
      have hL : ‖L‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro w; rw [one_mul]
        change ‖(inner ℝ e w : ℂ)‖ ≤ ‖w‖
        rw [Complex.norm_real]
        have he : ‖e‖ = 1 := by
          simp only [e, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
        exact (norm_inner_le_norm e w).trans (by rw [he, one_mul])
      have hval : ‖(ContinuousLinearMap.apply ℝ ℂ v) L‖ = ‖v‖ := by
        change ‖(inner ℝ e v : ℂ)‖ = ‖v‖
        rw [Complex.norm_real]
        have hin : inner ℝ e v = ‖v‖ := by
          simp only [e, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
          field_simp [norm_ne_zero_iff.mpr hv]
        rw [hin, Real.norm_of_nonneg (norm_nonneg v)]
      calc
        ‖v‖ = ‖(ContinuousLinearMap.apply ℝ ℂ v) L‖ := hval.symm
        _ ≤ ‖ContinuousLinearMap.apply ℝ ℂ v‖ * ‖L‖ := (ContinuousLinearMap.apply ℝ ℂ v).le_opNorm L
        _ ≤ ‖ContinuousLinearMap.apply ℝ ℂ v‖ := mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hL

theorem registeredFineReading_sInf {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {rect : Finset (ℕ × ℕ)} {tests : Fin 2 → V} {F : SchwartzMap X (V →L[ℝ] ℂ)}
    {v₀ : ℝ} (hv₀ : RegisteredFineReading rect tests F v₀) :
    let V_opt := sInf {v : ℝ | RegisteredFineReading rect tests F v}
    RegisteredFineReading rect tests F V_opt ∧
      ∀ v, RegisteredFineReading rect tests F v → V_opt ≤ v := by
  intro V_opt
  let S_vals : Set ℝ := {v : ℝ | RegisteredFineReading rect tests F v}
  have hS_ne : S_vals.Nonempty := ⟨v₀, hv₀⟩
  have hS_bdd : BddBelow S_vals := ⟨0, fun _ hv ↦ hv.1⟩
  refine ⟨⟨le_csInf hS_ne fun _ hv ↦ hv.1, fun j ↦ ?_, ?_, ?_⟩, fun _ hv ↦ csInf_le hS_bdd hv⟩
  · by_cases hn : ‖ContinuousLinearMap.apply ℝ ℂ (tests j)‖ = 0
    · have h0 := hv₀.2.1 j
      rw [hn, zero_mul] at h0 ⊢; exact h0
    · have hpos : 0 < ‖ContinuousLinearMap.apply ℝ ℂ (tests j)‖ :=
        lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg _) (Ne.symm hn)
      rw [← div_le_iff₀' hpos]
      exact le_csInf hS_ne fun v hv ↦ (div_le_iff₀' hpos).mpr (hv.2.1 j)
  · by_cases hn : ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM‖ = 0
    · have h0 := hv₀.2.2.1; rw [hn, zero_mul] at h0 ⊢; exact h0
    · have hpos : 0 < ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM‖ :=
        lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg _) (Ne.symm hn)
      rw [← div_le_iff₀' hpos]
      exact le_csInf hS_ne fun v hv ↦ (div_le_iff₀' hpos).mpr hv.2.2.1
  · by_cases hn : ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM‖ = 0
    · have h0 := hv₀.2.2.2; rw [hn, zero_mul] at h0 ⊢; exact h0
    · have hpos : 0 < ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM‖ :=
        lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg _) (Ne.symm hn)
      rw [← div_le_iff₀' hpos]
      exact le_csInf hS_ne fun v hv ↦ (div_le_iff₀' hpos).mpr hv.2.2.2

/-- Builds a `SchwartzMap X (K →L[ℝ] ℂ)` from a compactly supported smooth family of scalar
evaluations `eval : K → X → ℂ` that is ℝ-linear in `K`, and proves `RegisteredFineReading`
from a uniform pointwise seminorm bound `M * ‖q‖`. -/
theorem schwartz_and_reading_of_kernel_eval
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (eval : K → X → ℂ)
    (hlin_add : ∀ q₁ q₂ y, eval (q₁ + q₂) y = eval q₁ y + eval q₂ y)
    (hlin_smul : ∀ (a : ℝ) q y, eval (a • q) y = (a : ℂ) * eval q y)
    (hsm : ∀ q, ContDiff ℝ ∞ (eval q))
    {S_comp : Set X} (hcompS : IsCompact S_comp)
    (hsupp : ∀ q, tsupport (eval q) ⊆ S_comp) :
    ∃ F : SchwartzMap X (K →L[ℝ] ℂ),
      (∀ y q, F y q = eval q y) ∧
      tsupport (F : X → K →L[ℝ] ℂ) ⊆ S_comp ∧
      ∀ (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → K) (M : ℝ), 0 ≤ M →
        (∀ q : K, ∀ z ∈ rect, ∀ y : X,
          ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (eval q) y‖ ≤ M * ‖q‖) →
        RegisteredFineReading rect tests F (max 1 (Module.finrank ℝ K : ℝ) * M) := by
  classical
  let dK := Module.finrank ℝ K
  let bK : OrthonormalBasis (Fin dK) ℝ K := stdOrthonormalBasis ℝ K
  let attach : Fin dK → ℂ →L[ℝ] (K →L[ℝ] ℂ) := fun i ↦
    let dual_i : StrongDual ℝ K := InnerProductSpace.toDual ℝ K (bK i)
    let lin : ℂ →ₗ[ℝ] (K →L[ℝ] ℂ) := {
      toFun := fun c ↦ dual_i.smulRight c
      map_add' := fun c₁ c₂ ↦ by ext q; simp [smul_add]
      map_smul' := fun r c ↦ by ext q; simp [Complex.real_smul]; ring }
    { toLinearMap := lin
      cont := LinearMap.continuous_of_finiteDimensional lin }
  have hattach_norm (i : Fin dK) : ‖attach i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro c; rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c)
    intro q
    change ‖(inner ℝ (bK i) q) • c‖ ≤ ‖c‖ * ‖q‖
    rw [norm_smul, mul_comm ‖c‖]
    exact mul_le_mul_of_nonneg_right
      ((norm_inner_le_norm (bK i) q).trans (by rw [bK.orthonormal.1 i, one_mul])) (norm_nonneg c)
  let raw : X → K →L[ℝ] ℂ := fun y ↦ ∑ i : Fin dK, attach i (eval (bK i) y)
  have hraw_eval (y : X) (q : K) : raw y q = eval q y := by
    have hq_exp : q = ∑ i : Fin dK, inner ℝ (bK i) q • bK i := (bK.sum_repr' q).symm
    have heval_sum (s : Finset (Fin dK)) (f : Fin dK → K) :
        eval (∑ i ∈ s, f i) y = ∑ i ∈ s, eval (f i) y := by
      induction s using Finset.induction_on with
      | empty =>
        have h0 : eval 0 y = 0 := by
          have := hlin_smul 0 0 y
          simpa using this
        simpa using h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin_add, ih]
    conv_rhs => rw [hq_exp, heval_sum]
    simp only [raw, sum_apply, attach]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ (bK i) q • eval (bK i) y = eval (inner ℝ (bK i) q • bK i) y
    rw [hlin_smul, Complex.real_smul]
  have hraw_sm : ContDiff ℝ ∞ raw :=
    ContDiff.sum fun i _ ↦ (attach i).contDiff.comp (hsm (bK i))
  have hraw_supp : tsupport raw ⊆ S_comp := by
    apply closure_minimal _ hcompS.isClosed
    intro y hy
    by_contra hout
    apply hy
    have hzero : ∀ i : Fin dK, eval (bK i) y = 0 := fun i ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hout (hsupp (bK i) hmem)
    simp [raw, hzero]
  have hraw_comp : HasCompactSupport raw := hcompS.of_isClosed_subset (isClosed_tsupport _) hraw_supp
  let F : SchwartzMap X (K →L[ℝ] ℂ) := hraw_comp.toSchwartzMap hraw_sm
  have hFeq : ∀ y q, F y q = eval q y := hraw_eval
  refine ⟨F, hFeq, hraw_supp, ?_⟩
  intro rect tests M hM hbd
  have hmax1 : 1 ≤ max 1 (dK : ℝ) := le_max_left _ _
  have hdK_le : (dK : ℝ) ≤ max 1 (dK : ℝ) := le_max_right _ _
  refine ⟨mul_nonneg (zero_le_one.trans hmax1) hM, ?_, ?_, ?_⟩
  · intro j
    apply Seminorm.finset_sup_apply_le (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
    intro z hz
    apply SchwartzMap.seminorm_le_bound ℂ z.1 z.2 _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
    intro y
    have heq_fn : (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests j)) F : X → ℂ) =
        eval (tests j) := funext fun w ↦ hFeq w (tests j)
    rw [heq_fn, opNorm_apply_eq]
    calc
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (eval (tests j)) y‖
        ≤ M * ‖tests j‖ := hbd (tests j) z hz y
      _ = ‖tests j‖ * (1 * M) := by ring
      _ ≤ ‖tests j‖ * (max 1 (dK : ℝ) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax1 hM) (norm_nonneg _)
  · let reCLM : (K →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ K :=
      (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
    by_cases hd0 : dK = 0
    · have hsub : Subsingleton K := Module.finrank_zero_iff.mp hd0
      have hzero_sw : SchwartzMap.postcompCLM reCLM F = 0 := by
        ext y q; simp [Subsingleton.elim q 0]
      rw [hzero_sw, map_zero]; positivity
    · have hpos : 0 < dK := Nat.pos_of_ne_zero hd0
      have hre1 : 1 ≤ ‖reCLM‖ := (opNorm_re_im_compL K hpos).1
      apply Seminorm.finset_sup_apply_le (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
      intro z hz
      apply SchwartzMap.seminorm_le_bound ℝ z.1 z.2 _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
      intro y
      have hre_le : ‖reCLM‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro L; rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
        intro q; change ‖(L q).re‖ ≤ ‖L‖ * ‖q‖
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (L.le_opNorm q)
      have hcomp := reCLM.norm_iteratedFDeriv_comp_left (F.smooth'.contDiffAt.of_le (by simp))
        (x := y) (n := z.2) le_rfl
      have hsum : iteratedFDeriv ℝ z.2 raw y =
          ∑ i : Fin dK, iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y :=
        iteratedFDeriv_fun_sum_apply fun i _ ↦
          ((attach i).contDiff.comp (hsm (bK i))).contDiffAt.of_le (by simp)
      have hnorm_raw : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 raw y‖ ≤ (dK : ℝ) * M := by
        rw [hsum]
        calc
          ‖y‖ ^ z.1 * ‖∑ i : Fin dK, iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖
            ≤ ‖y‖ ^ z.1 * ∑ i : Fin dK, ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
          _ = ∑ i : Fin dK, ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _i : Fin dK, M := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hc := (attach i).norm_iteratedFDeriv_comp_left ((hsm (bK i)).contDiffAt.of_le (by simp))
                (x := y) (n := z.2) le_rfl
              have hle1 : ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ ≤
                  ‖iteratedFDeriv ℝ z.2 (eval (bK i)) y‖ :=
                hc.trans (mul_le_of_le_one_left (norm_nonneg _) (hattach_norm i))
              have hbi := hbd (bK i) z hz y
              rw [bK.orthonormal.1 i, mul_one] at hbi
              exact (mul_le_mul_of_nonneg_left hle1 (pow_nonneg (norm_nonneg _) _)).trans hbi
          _ = (dK : ℝ) * M := by simp
      calc
        ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (SchwartzMap.postcompCLM reCLM F : X → StrongDual ℝ K) y‖
          ≤ ‖y‖ ^ z.1 * (‖reCLM‖ * ‖iteratedFDeriv ℝ z.2 raw y‖) :=
            mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 raw y‖ :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hre_le) (pow_nonneg (norm_nonneg _) _)
        _ ≤ (dK : ℝ) * M := hnorm_raw
        _ ≤ ‖reCLM‖ * (max 1 (dK : ℝ) * M) := by
            calc
              (dK : ℝ) * M ≤ 1 * (max 1 (dK : ℝ) * M) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_right hdK_le hM
              _ ≤ ‖reCLM‖ * (max 1 (dK : ℝ) * M) :=
                mul_le_mul_of_nonneg_right hre1 (mul_nonneg (zero_le_one.trans hmax1) hM)
  · let imCLM : (K →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ K :=
      (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
    by_cases hd0 : dK = 0
    · have hsub : Subsingleton K := Module.finrank_zero_iff.mp hd0
      have hzero_sw : SchwartzMap.postcompCLM imCLM F = 0 := by
        ext y q; simp [Subsingleton.elim q 0]
      rw [hzero_sw, map_zero]; positivity
    · have hpos : 0 < dK := Nat.pos_of_ne_zero hd0
      have him1 : 1 ≤ ‖imCLM‖ := (opNorm_re_im_compL K hpos).2
      apply Seminorm.finset_sup_apply_le (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
      intro z hz
      apply SchwartzMap.seminorm_le_bound ℝ z.1 z.2 _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
      intro y
      have him_le : ‖imCLM‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro L; rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
        intro q; change ‖(L q).im‖ ≤ ‖L‖ * ‖q‖
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (L.le_opNorm q)
      have hcomp := imCLM.norm_iteratedFDeriv_comp_left (F.smooth'.contDiffAt.of_le (by simp))
        (x := y) (n := z.2) le_rfl
      have hsum : iteratedFDeriv ℝ z.2 raw y =
          ∑ i : Fin dK, iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y :=
        iteratedFDeriv_fun_sum_apply fun i _ ↦
          ((attach i).contDiff.comp (hsm (bK i))).contDiffAt.of_le (by simp)
      have hnorm_raw : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 raw y‖ ≤ (dK : ℝ) * M := by
        rw [hsum]
        calc
          ‖y‖ ^ z.1 * ‖∑ i : Fin dK, iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖
            ≤ ‖y‖ ^ z.1 * ∑ i : Fin dK, ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
          _ = ∑ i : Fin dK, ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _i : Fin dK, M := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hc := (attach i).norm_iteratedFDeriv_comp_left ((hsm (bK i)).contDiffAt.of_le (by simp))
                (x := y) (n := z.2) le_rfl
              have hle1 : ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ ≤
                  ‖iteratedFDeriv ℝ z.2 (eval (bK i)) y‖ :=
                hc.trans (mul_le_of_le_one_left (norm_nonneg _) (hattach_norm i))
              have hbi := hbd (bK i) z hz y
              rw [bK.orthonormal.1 i, mul_one] at hbi
              exact (mul_le_mul_of_nonneg_left hle1 (pow_nonneg (norm_nonneg _) _)).trans hbi
          _ = (dK : ℝ) * M := by simp
      calc
        ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (SchwartzMap.postcompCLM imCLM F : X → StrongDual ℝ K) y‖
          ≤ ‖y‖ ^ z.1 * (‖imCLM‖ * ‖iteratedFDeriv ℝ z.2 raw y‖) :=
            mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 raw y‖ :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) him_le) (pow_nonneg (norm_nonneg _) _)
        _ ≤ (dK : ℝ) * M := hnorm_raw
        _ ≤ ‖imCLM‖ * (max 1 (dK : ℝ) * M) := by
            calc
              (dK : ℝ) * M ≤ 1 * (max 1 (dK : ℝ) * M) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_right hdK_le hM
              _ ≤ ‖imCLM‖ * (max 1 (dK : ℝ) * M) :=
                mul_le_mul_of_nonneg_right him1 (mul_nonneg (zero_le_one.trans hmax1) hM)

/-! ### Public `ordinaryKernelAction` Test Identity & Seminorm Bounds -/

omit [ChartedSpace X M] [IsManifold IM ∞ M] [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- Proves from PUBLIC `P.slotOrdinaryKernelAction_first` + `P.slotProjectedOrdinarySymbol_jet` that
evaluating `P.slotOrdinaryKernelAction j_slot c t 2 A B` at the two left-stress tests `q_left i`
gives the exact two-row physical Hermite system solved by `exists_slot_double_rows_rectangle`! -/
private theorem ordinaryKernelAction_at_left_tests
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (A B : SchwartzMap X ℂ) (y : X) (i : Fin 2) :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let q_left : (N₁.row c).ker := ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    P.slotOrdinaryKernelAction j_slot c t 2 A B y q_left =
      physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
        physicalOrdinaryStressRow 2 (fun a ↦ conj (pair.1 a i)) (fun a ↦ conj (pair.2 a i)) B y := by
  intro field pt phys q_left pair
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let pos := P.slotOrdinaryOffsetSymbols j_slot c t q_left 1
  let neg := P.slotOrdinaryOffsetSymbols j_slot c t q_left (-1)
  have hfirst := (P.slotOrdinaryKernelAction_first std j_slot c hc t 2 A B y q_left).1
  rw [hfirst]
  change ordinaryOffsetFirst 2 c pos.1 pos.2.1 A y + ordinaryOffsetFirst 2 c neg.1 neg.2.1 B y = _
  have hdir (a : Fin n) : pos.2.1 a c = pair.1 a i ∧ neg.2.1 a c = conj (pair.1 a i) := by
    have h0 := (P.slotProjectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β 0) q_left 0).1
    have h1 := (P.slotProjectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β 1) q_left 0).1
    dsimp only [pos, neg, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, pt, β]
    rw [h0, h1]
    simp only [pair, nativePhysicalPair, openedRightTable, physicalRightColumns, fullShapeJetTable,
      fullShapeJetTableFor, Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      Fintype.linearCombination_apply_single, one_smul, columnsOfRealImag, std,
      EuclideanSpace.basisFun_repr, mixedStressPencil_apply, q_left, β, field, pt]
    constructor <;> apply Complex.ext <;> simp <;> rfl
  have hsym_reg (u : Fin 2) : DifferentiableAt ℝ (P.slotProjectedOrdinarySymbol c ξ (β u) q_left) c := by
    let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
    have reg : ContDiffAt ℝ ∞ proj c :=
      (contDiffOn_metricKernelProjection _ _ N₁.metricSmooth N₁.rowSmooth N₁.positive N₁.onto).contDiffAt
        (N₁.openDomain.mem_nhds (P.inDomain hc))
    exact ((mixedStressCovector N₁.stress ξ (β u)).contDiff.contDiffAt.comp c
      (reg.clm_apply contDiffAt_const)).differentiableAt (by simp)
  have hfder_pos (a : Fin n) : fderiv ℝ pos.1 c (axisₛ a) = -pair.2 a i := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 0).hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 1).hasFDerivAt).const_smul Complex.I)).fderiv
    have hval := congrArg (fun L : X →L[ℝ] ℂ ↦ L (axisₛ a)) h
    have h0 := (P.slotProjectedOrdinarySymbol_jet c hc ξ (β 0) q_left (axisₛ a)).2
    have h1 := (P.slotProjectedOrdinarySymbol_jet c hc ξ (β 1) q_left (axisₛ a)).2
    have hp1 : pos.1 = (Complex.ofRealCLM ∘ P.slotProjectedOrdinarySymbol c ξ (β 0) q_left) +
        Complex.I • (Complex.ofRealCLM ∘ P.slotProjectedOrdinarySymbol c ξ (β 1) q_left) := by
      funext z; simp [pos, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, pt, ξ, β]
    rw [← hp1] at hval
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, h0, h1, smul_eq_mul] at hval
    rw [hval]
    simp only [pair, nativePhysicalPair, fullShapeJetTable, fullShapeJetTableFor,
      openedRightTable, physicalRightColumns, columnsOfRealImag,
      Fintype.linearCombination_apply, Fin.sum_univ_two, Pi.single_apply,
      std, q_left, ξ, β, field, pt]
    apply Complex.ext <;> simp
  have hfder_neg (a : Fin n) : fderiv ℝ neg.1 c (axisₛ a) = -conj (pair.2 a i) := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 0).hasFDerivAt).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 1).hasFDerivAt).const_smul Complex.I)).fderiv
    have hval := congrArg (fun L : X →L[ℝ] ℂ ↦ L (axisₛ a)) h
    have h0 := (P.slotProjectedOrdinarySymbol_jet c hc ξ (β 0) q_left (axisₛ a)).2
    have h1 := (P.slotProjectedOrdinarySymbol_jet c hc ξ (β 1) q_left (axisₛ a)).2
    have hn1 : neg.1 = (Complex.ofRealCLM ∘ P.slotProjectedOrdinarySymbol c ξ (β 0) q_left) -
        Complex.I • (Complex.ofRealCLM ∘ P.slotProjectedOrdinarySymbol c ξ (β 1) q_left) := by
      funext z; simp [neg, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, pt, ξ, β, sub_eq_add_neg]
    rw [← hn1] at hval
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, h0, h1, smul_eq_mul] at hval
    rw [hval]
    simp only [pair, nativePhysicalPair, fullShapeJetTable, fullShapeJetTableFor,
      openedRightTable, physicalRightColumns, columnsOfRealImag,
      Fintype.linearCombination_apply, Fin.sum_univ_two, Pi.single_apply,
      std, q_left, ξ, β, field, pt]
    apply Complex.ext <;> simp
  have hexp_pos : fderiv ℝ pos.1 c y = -(∑ a : Fin n, pair.2 a i * (y a : ℂ)) := by
    have he := physical_coordinate_expand (fderiv ℝ pos.1 c) y
    rw [he, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfder_pos a]; ring
  have hexp_neg : fderiv ℝ neg.1 c y = -(∑ a : Fin n, conj (pair.2 a i) * (y a : ℂ)) := by
    have he := physical_coordinate_expand (fderiv ℝ neg.1 c) y
    rw [he, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfder_neg a]; ring
  have hsum_pos : (∑ a : Fin n, pos.2.1 a c * fderiv ℝ (A : X → ℂ) y (axisₛ a)) =
      ∑ a : Fin n, pair.1.col i a * fderiv ℝ (A : X → ℂ) y (axisₛ a) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [(hdir a).1]; rfl
  have hsum_neg : (∑ a : Fin n, neg.2.1 a c * fderiv ℝ (B : X → ℂ) y (axisₛ a)) =
      ∑ a : Fin n, conj (pair.1 a i) * fderiv ℝ (B : X → ℂ) y (axisₛ a) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [(hdir a).2]
  simp only [ordinaryOffsetFirst, physicalOrdinaryStressRow, hexp_pos, hexp_neg, hsum_pos, hsum_neg]
  have hcol2 : (∑ a : Fin n, pair.2.col i a * (y a : ℂ)) = ∑ a : Fin n, pair.2 a i * (y a : ℂ) := rfl
  rw [hcol2]; ring

/-- Bounds `‖y‖^k * ‖iteratedFDeriv ℝ l (fun z ↦ L z * f z) y‖` for any fixed CLM `L : X →L[ℝ] ℂ`
and `f : SchwartzMap X ℂ` using only `(k + 1, l)` and `(k, l - 1)` seminorms of `f`. -/
private theorem linear_mul_schwartz_seminorm_le
    (L : X →L[ℝ] ℂ) (f : SchwartzMap X ℂ) (k l : ℕ) (y : X) :
    ‖y‖ ^ k * ‖iteratedFDeriv ℝ l (fun z ↦ L z * f z) y‖ ≤
      ((1 + l : ℕ) : ℝ) * ‖L‖ *
        ((Finset.Iic (k + 1, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := by
  let S := ((Finset.Iic (k + 1, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f
  have hS0 : 0 ≤ S := apply_nonneg _ _
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := l) L.contDiff f.smooth' y (by simp)
  apply (mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg _) k)).trans
  rw [Finset.mul_sum]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (l + 1)) :
      ‖y‖ ^ k * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i L y‖ * ‖iteratedFDeriv ℝ (l - i) (f : X → ℂ) y‖) ≤
        (if i = 0 then 1 else if i = 1 then (l : ℝ) else 0) * (‖L‖ * S) := by
    rcases i with _ | (_ | m)
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero, Nat.sub_zero,
        ↓reduceIte]
      calc
        ‖y‖ ^ k * (‖L y‖ * ‖iteratedFDeriv ℝ l (f : X → ℂ) y‖)
          ≤ ‖y‖ ^ k * (‖L‖ * ‖y‖ * ‖iteratedFDeriv ℝ l (f : X → ℂ) y‖) := by
            gcongr; exact L.le_opNorm y
        _ = ‖L‖ * (‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ l (f : X → ℂ) y‖) := by rw [pow_succ]; ring
        _ ≤ ‖L‖ * S := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hle1 : SchwartzMap.seminorm ℂ (k + 1) l f ≤ S := by
              change schwartzSeminormFamily ℂ X ℂ (k + 1, l) f ≤
                ((Finset.Iic (k + 1, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f
              exact Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr le_rfl)
            exact (SchwartzMap.le_seminorm ℂ (k + 1) l f y).trans hle1
    · rw [zero_add]
      simp only [Nat.choose_one_right, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv,
        show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      calc
        ‖y‖ ^ k * ((l : ℝ) * ‖L‖ * ‖iteratedFDeriv ℝ (l - 1) (f : X → ℂ) y‖)
          = (l : ℝ) * (‖L‖ * (‖y‖ ^ k * ‖iteratedFDeriv ℝ (l - 1) (f : X → ℂ) y‖)) := by ring
        _ ≤ (l : ℝ) * (‖L‖ * S) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (Nat.cast_nonneg _)
            have hle2 : SchwartzMap.seminorm ℂ k (l - 1) f ≤ S := by
              change schwartzSeminormFamily ℂ X ℂ (k, l - 1) f ≤
                ((Finset.Iic (k + 1, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f
              exact Seminorm.le_finset_sup_apply
                (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.le_succ k, Nat.sub_le l 1⟩))
            exact (SchwartzMap.le_seminorm ℂ k (l - 1) f y).trans hle2
    · have h2 : iteratedFDeriv ℝ (m + 2) (L : X → ℂ) y = 0 := by
        rw [show m + 2 = (m + 1) + 1 by omega]
        have hf1 : fderiv ℝ (L : X → ℂ) = fun _ ↦ L := funext fun _ ↦ L.fderiv
        have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := (L : X → ℂ)) (x := y) (n := m + 1)
        have h0 : ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ (L : X → ℂ)) y‖ = 0 := by
          rw [hf1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; simp
        rw [h0] at h1
        exact norm_eq_zero.mp h1.symm
      simp [h2]
  have hsum_le := Finset.sum_le_sum hterm
  refine hsum_le.trans ?_
  rw [← Finset.sum_mul]
  have hcoef : (∑ i ∈ Finset.range (l + 1), (if i = 0 then (1 : ℝ) else if i = 1 then (l : ℝ) else 0)) ≤
      ((1 + l : ℕ) : ℝ) := by
    cases l with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hrest : (∑ x ∈ Finset.range m,
          if x + 1 + 1 = 1 then (m : ℝ) + 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      rw [hrest]; linarith
  calc
    (∑ i ∈ Finset.range (l + 1), (if i = 0 then (1 : ℝ) else if i = 1 then (l : ℝ) else 0)) * (‖L‖ * S)
      ≤ ((1 + l : ℕ) : ℝ) * (‖L‖ * S) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (norm_nonneg _) hS0)
    _ = ((1 + l : ℕ) : ℝ) * ‖L‖ * S := by ring

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- Pre-state seminorm bound on `P.slotOrdinaryKernelAction j_slot c t 2 A B` at any `(k, l) ≤ (J_in, J_in + 1)`,
in terms of `A, B` on `Finset.Iic (J_in + 1, J_in + 2)`. -/
private theorem ordinaryKernelAction_seminorm_le
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X) (hstress : N₁.stress = j_st)
    (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    {B_row I_row freq Bβ : ℝ} (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    {ord : ℕ} {t_row : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (b_row : Pos) (hfit_row : (b_row : ℝ) ≤ 2 * t_row)
    (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
    (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
    (A B : SchwartzMap X ℂ) (J_in : ℕ) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let C_act := (4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) +
      (n : ℝ) * (2 * Bβ * C_mix))
    ∀ q : (N₁.row c).ker, ∀ z ∈ Finset.Iic (J_in, J_in + 1), ∀ y : X,
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ P.slotOrdinaryKernelAction j_slot c t 2 A B w q) y‖ ≤
        C_act * ‖q.val‖ *
          (((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) A +
           ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) B) := by
  intro C_mix C_act q z hz y
  have hkJ : z.1 ≤ J_in := (Finset.mem_Iic.mp hz).1
  have hlJ : z.2 ≤ J_in + 1 := (Finset.mem_Iic.mp hz).2
  let field := P.original j_slot
  let pt := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  have hβi (u : Fin 2) : ‖β u‖ ≤ Bβ := (norm_le_pi_norm β u).trans hβ
  have hmix_le (ζ η_v : StrongDual ℝ X) : ‖mixedStressCovector j_st ζ η_v‖ ≤ ‖ζ‖ * ‖η_v‖ * C_mix := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap η_v v)‖ ≤ _
    calc
      ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap η_v v)‖
        ≤ ‖ζ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap η_v v‖ := ζ.le_opNorm _
      _ ≤ ‖ζ‖ * (‖contractionKernelCovectorOperator j_st.toLinearMap η_v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((contractionKernelCovectorOperator j_st.toLinearMap η_v).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖ζ‖ * ((C_mix * ‖η_v‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm η_v) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖ζ‖ * ‖η_v‖ * C_mix * ‖v‖ := by ring
  have hdrow_c : ‖fderiv ℝ N₁.row c‖ ≤ B_row := by
    obtain ⟨_, hder, _⟩ := paid.2 b_row hfit_row P.window Subset.rfl
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hder.2 0 (Nat.zero_le _) c hc
  have hinv_c : ‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ ≤ I_row := by
    rw [hmet]; exact (paid.1 c hc).2.2.1
  have hsym_reg (u : Fin 2) : DifferentiableAt ℝ (P.slotProjectedOrdinarySymbol c ξ (β u) q) c := by
    let proj := fun w ↦ metricKernelProjection (N₁.metric w) (N₁.row w)
    have reg : ContDiffAt ℝ ∞ proj c :=
      (contDiffOn_metricKernelProjection _ _ N₁.metricSmooth N₁.rowSmooth N₁.positive N₁.onto).contDiffAt
        (N₁.openDomain.mem_nhds (P.inDomain hc))
    exact ((mixedStressCovector N₁.stress ξ (β u)).contDiff.contDiffAt.comp c
      (reg.clm_apply contDiffAt_const)).differentiableAt (by simp)
  have hcoeff_norm (s : ℝ) (hs : |s| ≤ 1) :
      let sy := P.slotOrdinaryOffsetSymbols j_slot c t q s
      ‖fderiv ℝ sy.1 c‖ ≤ 2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ ∧
      ∀ a : Fin n, ‖sy.2.1 a c‖ ≤ 2 * Bβ * C_mix * ‖q.val‖ := by
    intro sy
    constructor
    · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      have hfd : fderiv ℝ sy.1 c v =
          ((fderiv ℝ (P.slotProjectedOrdinarySymbol c ξ (β 0) q) c v : ℝ) : ℂ) +
          Complex.I * (s : ℂ) * ((fderiv ℝ (P.slotProjectedOrdinarySymbol c ξ (β 1) q) c v : ℝ) : ℂ) := by
        have h := ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 0).hasFDerivAt).add
          ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 1).hasFDerivAt).const_smul (Complex.I * (s : ℂ)))).fderiv
        have hsy1 : sy.1 = (Complex.ofRealCLM ∘ P.slotProjectedOrdinarySymbol c ξ (β 0) q) +
            (Complex.I * (s : ℂ)) • (Complex.ofRealCLM ∘ P.slotProjectedOrdinarySymbol c ξ (β 1) q) := by
          funext w; simp [sy, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, pt, ξ, β]
        rw [← hsy1] at h
        simpa using congrArg (fun L : X →L[ℝ] ℂ ↦ L v) h
      have hcomp (u : Fin 2) :
          ‖fderiv ℝ (P.slotProjectedOrdinarySymbol c ξ (β u) q) c v‖ ≤
            freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ * ‖v‖ := by
        rw [(P.slotProjectedOrdinarySymbol_jet c hc ξ (β u) q v).2, norm_neg]
        change ‖(mixedStressCovector N₁.stress ξ (β u))
          (metricRowRightInverse (N₁.metric c) (N₁.row c) (fderiv ℝ N₁.row c v q.val))‖ ≤ _
        rw [hstress]
        calc
          ‖mixedStressCovector j_st ξ (β u) (metricRowRightInverse (N₁.metric c) (N₁.row c) (fderiv ℝ N₁.row c v q.val))‖
            ≤ ‖mixedStressCovector j_st ξ (β u)‖ *
                ‖metricRowRightInverse (N₁.metric c) (N₁.row c) (fderiv ℝ N₁.row c v q.val)‖ :=
              (mixedStressCovector j_st ξ (β u)).le_opNorm _
          _ ≤ (‖ξ‖ * ‖β u‖ * C_mix) *
                (‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ * (‖fderiv ℝ N₁.row c‖ * ‖v‖ * ‖q.val‖)) := by
              refine mul_le_mul (hmix_le ξ (β u)) ?_ (norm_nonneg _) (by positivity)
              calc
                ‖metricRowRightInverse (N₁.metric c) (N₁.row c) (fderiv ℝ N₁.row c v q.val)‖
                  ≤ ‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ * ‖fderiv ℝ N₁.row c v q.val‖ :=
                    (metricRowRightInverse (N₁.metric c) (N₁.row c)).le_opNorm _
                _ ≤ ‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ *
                      (‖fderiv ℝ N₁.row c v‖ * ‖q.val‖) :=
                    mul_le_mul_of_nonneg_left ((fderiv ℝ N₁.row c v).le_opNorm q.val) (norm_nonneg _)
                _ ≤ ‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ *
                      (‖fderiv ℝ N₁.row c‖ * ‖v‖ * ‖q.val‖) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      ((fderiv ℝ N₁.row c).le_opNorm v) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ (freq * Bβ * C_mix) * (I_row * (B_row * ‖v‖ * ‖q.val‖)) := by
              gcongr
              exact hβi u
          _ = freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ * ‖v‖ := by ring
      rw [hfd]
      have hIs : ‖Complex.I * (s : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs
      calc
        ‖((fderiv ℝ (P.slotProjectedOrdinarySymbol c ξ (β 0) q) c v : ℝ) : ℂ) +
            Complex.I * (s : ℂ) * ((fderiv ℝ (P.slotProjectedOrdinarySymbol c ξ (β 1) q) c v : ℝ) : ℂ)‖
          ≤ ‖fderiv ℝ (P.slotProjectedOrdinarySymbol c ξ (β 0) q) c v‖ +
              1 * ‖fderiv ℝ (P.slotProjectedOrdinarySymbol c ξ (β 1) q) c v‖ := by
            refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real]) ?_)
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right hIs (norm_nonneg _)
        _ ≤ 2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ * ‖v‖ := by
            linarith [hcomp 0, hcomp 1]
    · intro a
      have h0 := (P.slotProjectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β 0) q 0).1
      have h1 := (P.slotProjectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β 1) q 0).1
      have hpa : ‖(EuclideanSpace.proj a : StrongDual ℝ X)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v; rw [one_mul]; exact PiLp.norm_apply_le v a
      have hterm (u : Fin 2) : ‖P.slotProjectedOrdinarySymbol c (EuclideanSpace.proj a) (β u) q c‖ ≤
          Bβ * C_mix * ‖q.val‖ := by
        rw [(P.slotProjectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β u) q 0).1]
        change ‖mixedStressCovector N₁.stress (EuclideanSpace.proj a) (β u) q.val‖ ≤ _
        rw [hstress]
        calc
          ‖mixedStressCovector j_st (EuclideanSpace.proj a) (β u) q.val‖
            ≤ ‖mixedStressCovector j_st (EuclideanSpace.proj a) (β u)‖ * ‖q.val‖ :=
              (mixedStressCovector j_st (EuclideanSpace.proj a) (β u)).le_opNorm q.val
          _ ≤ (1 * Bβ * C_mix) * ‖q.val‖ := by
              refine mul_le_mul_of_nonneg_right ((hmix_le _ _).trans ?_) (norm_nonneg _)
              gcongr; exact hβi u
          _ = Bβ * C_mix * ‖q.val‖ := by ring
      have hIs : ‖Complex.I * (s : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs
      dsimp only [sy, MaterialHaarRoom.slotOrdinaryOffsetSymbols, field, pt, β]
      calc
        ‖(P.slotProjectedOrdinarySymbol c (EuclideanSpace.proj a) (β 0) q c : ℂ) +
            Complex.I * (s : ℂ) * (P.slotProjectedOrdinarySymbol c (EuclideanSpace.proj a) (β 1) q c : ℂ)‖
          ≤ ‖P.slotProjectedOrdinarySymbol c (EuclideanSpace.proj a) (β 0) q c‖ +
              1 * ‖P.slotProjectedOrdinarySymbol c (EuclideanSpace.proj a) (β 1) q c‖ := by
            refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real]) ?_)
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right hIs (norm_nonneg _)
        _ ≤ 2 * Bβ * C_mix * ‖q.val‖ := by linarith [hterm 0, hterm 1]
  -- Bound `ordinaryOffsetFirst 2 c sy.1 sy.2.1 f` for `(s, f) = (1, A)` and `(-1, B)`
  have hone (s : ℝ) (hs : |s| ≤ 1) (f : SchwartzMap X ℂ) :
      let sy := P.slotOrdinaryOffsetSymbols j_slot c t q s
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (ordinaryOffsetFirst 2 c sy.1 sy.2.1 f) y‖ ≤
        C_act * ‖q.val‖ * ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) f := by
    intro sy
    obtain ⟨hLbd, hdbd⟩ := hcoeff_norm s hs
    let L0 : X →L[ℝ] ℂ := (Complex.I * (2 : ℂ)) • fderiv ℝ sy.1 c
    have hL0n : ‖L0‖ ≤ 2 * (2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖) := by
      calc
        ‖L0‖ ≤ ‖Complex.I * (2 : ℂ)‖ * ‖fderiv ℝ sy.1 c‖ := by
          dsimp only [L0]; exact norm_smul_le (Complex.I * (2 : ℂ)) (fderiv ℝ sy.1 c)
        _ = 2 * ‖fderiv ℝ sy.1 c‖ := by rw [norm_mul, Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ 2 * (2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖) :=
            mul_le_mul_of_nonneg_left hLbd (by norm_num)
    let term0 := fun w : X ↦ L0 w * f w
    let term1 := fun w : X ↦ ∑ a : Fin n, sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a)
    have hsplit : ordinaryOffsetFirst 2 c sy.1 sy.2.1 f = term0 + term1 := by
      funext w; simp [ordinaryOffsetFirst, term0, term1, L0, mul_assoc]
    have ht0_sm : ContDiff ℝ ∞ term0 := L0.contDiff.mul f.smooth'
    have ht1_sm : ContDiff ℝ ∞ term1 :=
      ContDiff.sum fun a _ ↦ contDiff_const.mul ((f.smooth'.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const)
    rw [hsplit, iteratedFDeriv_add_apply (ht0_sm.contDiffAt.of_le (by simp)) (ht1_sm.contDiffAt.of_le (by simp))]
    let Sf := ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) f
    have hSf0 : 0 ≤ Sf := apply_nonneg _ _
    have hsub : Finset.Iic (z.1 + 1, z.2) ⊆ Finset.Iic (J_in + 1, J_in + 2) :=
      Finset.Iic_subset_Iic.mpr ⟨Nat.succ_le_succ hkJ, hlJ.trans (Nat.le_succ _)⟩
    have hb0 : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term0 y‖ ≤
        4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) * ‖q.val‖ * Sf := by
      have hraw := linear_mul_schwartz_seminorm_le L0 f z.1 z.2 y
      have hmono : ((Finset.Iic (z.1 + 1, z.2)).sup (schwartzSeminormFamily ℂ X ℂ)) f ≤ Sf :=
        (Finset.sup_mono (f := schwartzSeminormFamily ℂ X ℂ) hsub) f
      have hl_cast : ((1 + z.2 : ℕ) : ℝ) ≤ ((J_in + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 + z.2 ≤ J_in + 2 by omega)
      calc
        ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term0 y‖
          ≤ ((1 + z.2 : ℕ) : ℝ) * ‖L0‖ * Sf :=
            hraw.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
        _ ≤ ((J_in + 2 : ℕ) : ℝ) * (2 * (2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖)) * Sf := by
            gcongr
        _ ≤ 4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) * ‖q.val‖ * Sf := by
            have hnn : 0 ≤ ((J_in + 2 : ℕ) : ℝ) * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ * Sf := by positivity
            linarith
    have hb1 : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term1 y‖ ≤
        (n : ℝ) * (2 * Bβ * C_mix) * ‖q.val‖ * Sf := by
      have hsum := iteratedFDeriv_fun_sum_apply (n := z.2) (x := y)
        (f := fun (a : Fin n) (w : X) ↦ sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a))
        (fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) ↦
          ((contDiff_const (c := sy.2.1 a c)).mul
            ((f.smooth'.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
              (contDiff_const (c := axisₛ a)))).contDiffAt.of_le (by simp))
      change ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ ∑ a : Fin n, sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖ ≤ _
      rw [hsum]
      calc
        ‖y‖ ^ z.1 * ‖∑ a : Fin n, iteratedFDeriv ℝ z.2 (fun w ↦ sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖
          ≤ ∑ a : Fin n, ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖ := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ∑ _a : Fin n, (2 * Bβ * C_mix * ‖q.val‖) * Sf := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hsm_a : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ (f : X → ℂ) w (axisₛ a)) y :=
              ((f.smooth'.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const).contDiffAt
            change ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ sy.2.1 a c • fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖ ≤ _
            rw [iteratedFDeriv_const_smul_apply' (hsm_a.of_le (by simp)), norm_smul]
            have hclm := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := axisₛ a) (n := z.2) (x := y)
              ((f.smooth'.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt) (by simp)
            rw [norm_iteratedFDeriv_fderiv] at hclm
            have hax : ‖axisₛ a‖ ≤ 1 := by simp [EuclideanSpace.single, PiLp.norm_single]
            have hsem : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ (z.2 + 1) (f : X → ℂ) y‖ ≤ Sf :=
              (SchwartzMap.le_seminorm ℂ z.1 (z.2 + 1) f y).trans
                (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ X ℂ) (x := f)
                  (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hkJ.trans (Nat.le_succ _), Nat.succ_le_succ hlJ⟩)))
            calc
              ‖y‖ ^ z.1 * (‖sy.2.1 a c‖ * ‖iteratedFDeriv ℝ z.2 (fun w ↦ fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖)
                = ‖sy.2.1 a c‖ * (‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖) := by ring
              _ ≤ (2 * Bβ * C_mix * ‖q.val‖) * Sf :=
                  mul_le_mul (hdbd a)
                    ((mul_le_mul_of_nonneg_left (hclm.trans (mul_le_of_le_one_left (norm_nonneg _) hax))
                      (pow_nonneg (norm_nonneg _) _)).trans hsem)
                    (by positivity) (by positivity)
        _ = (n : ℝ) * (2 * Bβ * C_mix) * ‖q.val‖ * Sf := by simp; ring
    calc
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term0 y + iteratedFDeriv ℝ z.2 term1 y‖
        ≤ ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term0 y‖ + ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term1 y‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ 4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) * ‖q.val‖ * Sf +
            (n : ℝ) * (2 * Bβ * C_mix) * ‖q.val‖ * Sf := add_le_add hb0 hb1
      _ = C_act * ‖q.val‖ * Sf := by dsimp only [C_act]; ring
  have heq_fn : (fun w ↦ P.slotOrdinaryKernelAction j_slot c t 2 A B w q) =
      ordinaryOffsetFirst 2 c (P.slotOrdinaryOffsetSymbols j_slot c t q 1).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q 1).2.1 A +
      ordinaryOffsetFirst 2 c (P.slotOrdinaryOffsetSymbols j_slot c t q (-1)).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q (-1)).2.1 B :=
    funext fun w ↦ (P.slotOrdinaryKernelAction_first std j_slot c hc t 2 A B w q).1
  have hsm_of (s : ℝ) (f : SchwartzMap X ℂ) :
      ContDiff ℝ ∞ (ordinaryOffsetFirst 2 c (P.slotOrdinaryOffsetSymbols j_slot c t q s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1 f) := by
    unfold ordinaryOffsetFirst
    exact ((contDiff_const.mul (fderiv ℝ _ c).contDiff).mul f.smooth').add
      (ContDiff.sum fun a _ ↦ contDiff_const.mul ((f.smooth'.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const))
  rw [heq_fn, iteratedFDeriv_add_apply ((hsm_of 1 A).contDiffAt.of_le (by simp))
    ((hsm_of (-1) B).contDiffAt.of_le (by simp))]
  calc
    ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 _ y + iteratedFDeriv ℝ z.2 _ y‖
      ≤ ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 _ y‖ + ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 _ y‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg _) _)
    _ ≤ C_act * ‖q.val‖ * ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) A +
        C_act * ‖q.val‖ * ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) B :=
        add_le_add (hone 1 (by norm_num) A) (hone (-1) (by norm_num) B)
    _ = _ := by ring

/-! ### Helper for Terms 2, 3b, 3c (Dilated `ForcingJet` × Schwartz Product) -/

private theorem dilated_jet_mul_schwartz_le
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    {u b_g : ℝ} (hu : 0 < u) (hub : u ≤ b_g)
    {g : X → ℂ} {J : ℕ} {M_g : ℝ}
    (hg_sm : ContDiffOn ℝ ∞ g Ω) (hMg0 : 0 ≤ M_g)
    (hg_jet : ∀ k ≤ J, ∀ x ∈ closedBall c R, b_g ^ k * ‖iteratedFDeriv ℝ k g x‖ ≤ M_g)
    (hsupp_g : tsupport g ⊆ closedBall c R)
    (f : X → ℂ) (hf_sm : ContDiff ℝ ∞ f)
    {p l : ℕ} (hl : l ≤ J) {M_f : ℝ} (hMf0 : 0 ≤ M_f)
    (hf_bd : ∀ s ≤ l, ∀ y : X, ‖y‖ ^ p * ‖iteratedFDeriv ℝ s f y‖ ≤ M_f)
    (Y : X) :
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ g (c + u • z) * f z) Y‖ ≤
      (2 : ℝ) ^ l * M_g * M_f := by
  by_cases hhit : c + u • Y ∈ tsupport g
  · have hYball : c + u • Y ∈ closedBall c R := hsupp_g hhit
    have hYΩ : c + u • Y ∈ Ω := hball hYball
    let V_open : Set X := (fun z : X ↦ c + u • z) ⁻¹' Ω
    have opV : IsOpen V_open := opΩ.preimage (continuous_const.add (continuous_id.const_smul u))
    have hg_on : ContDiffOn ℝ ∞ (fun z ↦ g (c + u • z)) V_open :=
      hg_sm.comp (contDiff_const.add (contDiff_id.const_smul u)).contDiffOn (fun _ hz ↦ hz)
    have hmul := local_norm_iteratedFDeriv_mul_le opV hg_on hf_sm.contDiffOn hYΩ l
    apply (mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg Y) p)).trans
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.range (l + 1),
          ‖Y‖ ^ p * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ g (c + u • z)) Y‖ *
            ‖iteratedFDeriv ℝ (l - i) f Y‖)
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (M_g * M_f) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hgi : ‖iteratedFDeriv ℝ i (fun z ↦ g (c + u • z)) Y‖ ≤ M_g := by
            rw [local_dilatedJet opΩ g hg_sm c u hu.le i Y hYΩ]
            have hle := hg_jet i (hil.trans hl) (c + u • Y) hYball
            calc
              u ^ i * ‖iteratedFDeriv ℝ i g (c + u • Y)‖
                ≤ b_g ^ i * ‖iteratedFDeriv ℝ i g (c + u • Y)‖ := by gcongr
              _ ≤ M_g := hle
          calc
            ‖Y‖ ^ p * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ g (c + u • z)) Y‖ *
                ‖iteratedFDeriv ℝ (l - i) f Y‖)
              = (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ g (c + u • z)) Y‖ *
                  (‖Y‖ ^ p * ‖iteratedFDeriv ℝ (l - i) f Y‖) := by ring
            _ ≤ (l.choose i : ℝ) * M_g * M_f :=
                mul_le_mul (mul_le_mul_of_nonneg_left hgi (Nat.cast_nonneg _))
                  (hf_bd (l - i) (Nat.sub_le l i) Y) (by positivity) (mul_nonneg (Nat.cast_nonneg _) hMg0)
            _ = (l.choose i : ℝ) * (M_g * M_f) := by ring
      _ = ((∑ i ∈ Finset.range (l + 1), l.choose i : ℕ) : ℝ) * (M_g * M_f) := by
          push_cast; rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ l * M_g * M_f := by rw [Nat.sum_range_choose]; push_cast; ring
  · have hzero : (fun z ↦ g (c + u • z) * f z) =ᶠ[𝓝 Y] 0 := by
      have h1 : g =ᶠ[𝓝 (c + u • Y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hhit
      have hcont : ContinuousAt (fun z : X ↦ c + u • z) Y :=
        (continuous_const.add (continuous_id.const_smul u)).continuousAt
      filter_upwards [h1.comp_tendsto hcont] with z hz
      simp only [Function.comp_apply, Pi.zero_apply] at hz
      change g (c + u • z) * f z = 0
      rw [hz, zero_mul]
    rw [(hzero.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
    positivity

/-! ### Private Helpers for Terms 2, 3a, 3b, 3c of `ordinaryDoubleKernelRemainder` -/

private theorem for_forcingJet_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} {b : Pos} {Ω Z : Set X} (opΩ : IsOpen Ω)
    {f : X → F} {C : ℝ} (hf : ForcingJet (N + 1) b Ω Z f C) :
    ForcingJet N b Ω Z (fderiv ℝ f) (C / (b : ℝ)) := by
  have hsm : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := hf.smooth.fderiv_of_isOpen opΩ (by simp)
  refine ⟨hsm, hsm.of_le (by simp), div_nonneg hf.budget.2.1 b.property.le, ?_⟩
  intro k hk x hx
  rw [le_div_iff₀ b.property, norm_iteratedFDeriv_fderiv]
  have h1 := hf.budget.2.2 (k + 1) (Nat.succ_le_succ hk) x hx
  rwa [pow_succ, mul_assoc, mul_comm (b : ℝ), ← mul_assoc] at h1

private theorem cut_column_eval_bound
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (proj : X → Stress0 →L[ℝ] Stress0) (J_in : ℕ) (b bχ u : Pos)
    (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ)
    {C_proj Cχ Bβ : ℝ} (hCp0 : 0 ≤ C_proj) (hCχ0 : 0 ≤ Cχ) (hBβ0 : 0 ≤ Bβ)
    (hproj_jet : ForcingJet J_in b Ω (closedBall c R) proj C_proj)
    (χ : X → ℝ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet (J_in + 1) bχ univ univ χ Cχ)
    (β : Fin 2 → StrongDual ℝ X) (hβ : ‖β‖ ≤ Bβ)
    (f : SchwartzMap X ℂ) (s : ℝ) (hs : |s| ≤ 1)
    (q : Stress0) {p l : ℕ} (hl : l ≤ J_in) (Y : X) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let cut := fun x : X ↦
      (mixedStressCovector j_st (fderiv ℝ χ x) (β 0) (proj x q) : ℂ) +
        Complex.I * (s : ℂ) * (mixedStressCovector j_st (fderiv ℝ χ x) (β 1) (proj x q) : ℂ)
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) Y‖ ≤
      ((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
        ‖q‖ * ((Finset.Iic (p, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := by
  intro C_mix cut
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  have hβi (i : Fin 2) : ‖β i‖ ≤ Bβ := (norm_le_pi_norm β i).trans hβ
  have hdχ : ForcingJet J_in bχ Ω (closedBall c R) (fderiv ℝ χ) (Cχ / (bχ : ℝ)) := by
    have h1 := for_forcingJet_fderiv_le isOpen_univ hχ_jet
    exact ⟨h1.smooth.mono (subset_univ _), h1.smooth.mono (subset_univ _) |>.of_le (by simp),
      h1.budget.2.1, fun k hk x _ ↦ h1.budget.2.2 k hk x (mem_univ _)⟩
  let b_min : Pos := ⟨min (b : ℝ) (bχ : ℝ), lt_min b.property bχ.property⟩
  have hu_bmin : (u : ℝ) ≤ (b_min : ℝ) := le_min hub hubχ
  have hdχ_min : ForcingJet J_in b_min Ω (closedBall c R) (fderiv ℝ χ) (Cχ / (bχ : ℝ)) := by
    have hle : (b_min : ℝ) ≤ bχ := min_le_right _ _
    simpa only [max_eq_left ((div_le_one bχ.property).mpr hle), one_pow, one_mul] using
      hdχ.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hproj_min : ForcingJet J_in b_min Ω (closedBall c R) proj C_proj := by
    have hle : (b_min : ℝ) ≤ b := min_le_left _ _
    simpa only [max_eq_left ((div_le_one b.property).mpr hle), one_pow, one_mul] using
      hproj_jet.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hproj_q : ForcingJet J_in b_min Ω (closedBall c R) (fun x ↦ proj x q) (C_proj * ‖q‖) := by
    have hev := ForcingJet.linear opΩ hball (ContinuousLinearMap.apply ℝ Stress0 q) hproj_min
    refine hev.increase ?_
    have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q‖ ≤ ‖q‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
        (T.le_opNorm q).trans_eq (mul_comm _ _)
    rw [mul_comm C_proj]
    exact mul_le_mul_of_nonneg_right hn hCp0
  have hpair (i : Fin 2) :
      ForcingJet J_in b_min Ω (closedBall c R)
        (fun x ↦ mixedStressCovector j_st (fderiv ℝ χ x) (β i) (proj x q))
        ((2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖)) := by
    let op : StrongDual ℝ X →L[ℝ] (Stress0 →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ Stress0 X ℝ
        |>.flip (contractionKernelCovectorOperator j_st.toLinearMap (β i))
    have hop_norm : ‖op‖ ≤ Bβ * C_mix := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBβ0 hCmix0)
      intro ζ
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      change ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap (β i) v)‖ ≤ _
      calc
        ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap (β i) v)‖
          ≤ ‖ζ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap (β i) v‖ := ζ.le_opNorm _
        _ ≤ ‖ζ‖ * (‖contractionKernelCovectorOperator j_st.toLinearMap (β i)‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((contractionKernelCovectorOperator j_st.toLinearMap (β i)).le_opNorm v) (norm_nonneg _)
        _ ≤ ‖ζ‖ * ((C_mix * ‖β i‖) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm (β i)) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ‖ζ‖ * ((C_mix * Bβ) * ‖v‖) := by gcongr; exact hβi i
        _ = Bβ * C_mix * ‖ζ‖ * ‖v‖ := by ring
    have hL := (ForcingJet.linear opΩ hball op hdχ_min).increase
      (mul_le_mul_of_nonneg_right hop_norm (div_nonneg hCχ0 bχ.property.le))
    have hbil := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
      ContinuousLinearMap.norm_id_le hL hproj_q
    exact ForcingJet.congr opΩ hball hbil (fun _ _ ↦ rfl)
  have hbχ_pos : 0 < (bχ : ℝ) := bχ.property
  have hcut_jet : ForcingJet J_in b_min Ω (closedBall c R) (fun x ↦ (u : ℂ) * cut x)
      (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj) * ‖q‖) := by
    have h0 := (ForcingJet.linear opΩ hball Complex.ofRealCLM (hpair 0)).increase
      (mul_le_of_le_one_left (by positivity) (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro t; simp))
    have h1 := (ForcingJet.linear opΩ hball ((Complex.I * (s : ℂ)) • Complex.ofRealCLM) (hpair 1)).increase
      (mul_le_of_le_one_left (by positivity) (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro t
        change ‖Complex.I * (s : ℂ) * (t : ℂ)‖ ≤ 1 * ‖t‖
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hs))
    have hsum := ForcingJet.add opΩ hball h0 h1
    have hsc := ForcingJet.linear opΩ hball ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) hsum
    have hsc_n : ‖(u : ℂ) • ContinuousLinearMap.id ℝ ℂ‖ ≤ (u : ℝ) := by
      apply ContinuousLinearMap.opNorm_le_bound _ u.property.le
      intro z; change ‖(u : ℂ) * z‖ ≤ (u : ℝ) * ‖z‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg u.property.le]
    refine ForcingJet.congr opΩ hball (hsc.increase ?_) (fun x _ ↦ by
      simp only [cut, Function.comp_apply, Pi.add_apply, smul_apply, ContinuousLinearMap.id_apply,
        Complex.ofRealCLM_apply, smul_eq_mul])
    calc
      ‖(u : ℂ) • ContinuousLinearMap.id ℝ ℂ‖ *
          ((2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖) +
           (2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖))
        ≤ (u : ℝ) * ((2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖) +
           (2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖)) :=
          mul_le_mul_of_nonneg_right hsc_n (by positivity)
      _ = ((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj) * ‖q‖ := by ring
  have hsupp_cut : tsupport (fun x ↦ (u : ℂ) * cut x) ⊆ closedBall c R := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hout
    apply hx
    have hzero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hout (hχ_supp h)
    have hfd0 : fderiv ℝ χ x = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    simp [cut, hfd0]
  have hf_bd : ∀ r ≤ l, ∀ y : X, ‖y‖ ^ p * ‖iteratedFDeriv ℝ r (f : X → ℂ) y‖ ≤
      ((Finset.Iic (p, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := fun r hr y ↦
    (SchwartzMap.le_seminorm ℂ p r f y).trans
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ X ℂ) (x := f)
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hr⟩)))
  have hcomm : (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) =
      fun z ↦ ((u : ℂ) * cut (c + (u : ℝ) • z)) * f z := funext fun z ↦ by ring
  rw [hcomm]
  have hmain := dilated_jet_mul_schwartz_le opΩ c hball u.property hu_bmin hcut_jet.smooth
    hcut_jet.budget.2.1 hcut_jet.budget.2.2 hsupp_cut (f : X → ℂ) f.smooth' hl
    (apply_nonneg _ _) hf_bd Y
  exact hmain.trans_eq (by ring)

private theorem cut_column_eval_bound_annulus
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (proj : X → Stress0 →L[ℝ] Stress0) (J_in : ℕ) (b bχ u : Pos)
    (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ)
    {C_proj Cχ Bβ : ℝ} (hCp0 : 0 ≤ C_proj) (hCχ0 : 0 ≤ Cχ) (hBβ0 : 0 ≤ Bβ)
    (hproj_jet : ForcingJet J_in b Ω (closedBall c R) proj C_proj)
    (χ : X → ℝ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet (J_in + 1) bχ univ univ χ Cχ)
    (M_ann : ℕ) (R_ann : Pos) (hann : ∀ x ∈ tsupport (fderiv ℝ χ), (R_ann : ℝ) ≤ dist x c)
    (β : Fin 2 → StrongDual ℝ X) (hβ : ‖β‖ ≤ Bβ)
    (f : SchwartzMap X ℂ) (s : ℝ) (hs : |s| ≤ 1)
    (q : Stress0) {p l : ℕ} (hl : l ≤ J_in) (Y : X) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let cut := fun x : X ↦
      (mixedStressCovector j_st (fderiv ℝ χ x) (β 0) (proj x q) : ℂ) +
        Complex.I * (s : ℂ) * (mixedStressCovector j_st (fderiv ℝ χ x) (β 1) (proj x q) : ℂ)
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) Y‖ ≤
      (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
        ‖q‖ * ((Finset.Iic (p + M_ann, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := by
  intro C_mix cut
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  have hu_pos : 0 < (u : ℝ) := u.property
  have hRann_pos : 0 < (R_ann : ℝ) := R_ann.property
  have hSf0 : 0 ≤ ((Finset.Iic (p + M_ann, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := apply_nonneg _ _
  by_cases hit : c + (u : ℝ) • Y ∈ tsupport (fderiv ℝ χ)
  · have hdist := hann _ hit
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg u.property.le] at hdist
    have h1Y : (1 : ℝ) ≤ ((u : ℝ) / (R_ann : ℝ)) * ‖Y‖ := by
      rw [div_mul_eq_mul_div, one_le_div R_ann.property]; exact hdist
    have hMY : (1 : ℝ) ≤ ((u : ℝ) / (R_ann : ℝ)) ^ M_ann * ‖Y‖ ^ M_ann := by
      rw [← mul_pow]; exact one_le_pow₀ h1Y
    have hbase := cut_column_eval_bound opΩ c hball j_st proj J_in b bχ u hub hubχ
      hCp0 hCχ0 hBβ0 hproj_jet χ hχ_supp hχ_jet β hβ f s hs q (p := p + M_ann) hl Y
    have hubχ1 : (u : ℝ) / (bχ : ℝ) ≤ 1 := (div_le_one bχ.property).mpr hubχ
    have hbase1 : ‖Y‖ ^ (p + M_ann) * ‖iteratedFDeriv ℝ l (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) Y‖ ≤
        ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
          ‖q‖ * ((Finset.Iic (p + M_ann, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := by
      calc
        _ ≤ ((u : ℝ) / (bχ : ℝ)) * (((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
              ‖q‖ * ((Finset.Iic (p + M_ann, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f) := by
            linarith only [hbase]
        _ ≤ 1 * (((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
              ‖q‖ * ((Finset.Iic (p + M_ann, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f) :=
            mul_le_mul_of_nonneg_right hubχ1 (by positivity)
        _ = _ := one_mul _
    calc
      ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) Y‖
        = 1 * (‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) Y‖) := (one_mul _).symm
      _ ≤ (((u : ℝ) / (R_ann : ℝ)) ^ M_ann * ‖Y‖ ^ M_ann) *
            (‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) Y‖) :=
          mul_le_mul_of_nonneg_right hMY (by positivity)
      _ = ((u : ℝ) / (R_ann : ℝ)) ^ M_ann *
            (‖Y‖ ^ (p + M_ann) * ‖iteratedFDeriv ℝ l (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) Y‖) := by
          rw [pow_add]; ring
      _ ≤ ((u : ℝ) / (R_ann : ℝ)) ^ M_ann *
            (((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
              ‖q‖ * ((Finset.Iic (p + M_ann, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f) :=
          mul_le_mul_of_nonneg_left hbase1 (by positivity)
      _ = _ := by ring
  · have hzero : fderiv ℝ χ =ᶠ[𝓝 (c + (u : ℝ) • Y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hit
    let aff : X → X := fun z ↦ c + (u : ℝ) • z
    have haff_c : Continuous aff := continuous_const.add (continuous_id.const_smul (u : ℝ))
    have hzero_Y : (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) =ᶠ[𝓝 Y] 0 := by
      filter_upwards [hzero.comp_tendsto haff_c.continuousAt] with z hz
      have hfd : fderiv ℝ χ (c + (u : ℝ) • z) = 0 := hz
      simp [cut, hfd]
    rw [(hzero_Y.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
    positivity

private theorem complement_drift_eval_bound
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hR0 : 0 ≤ R) (hball : closedBall c R ⊆ Ω)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (met : Stress0 ≃L[ℝ] StrongDual ℝ Stress0) (hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v)
    (row : X → Stress0 →L[ℝ] CriticalEmbedding.E qDim)
    (hrow_sm : ContDiffOn ℝ ∞ row Ω) (hrow_onto : ∀ x ∈ Ω, Surjective (row x))
    {J_in : ℕ} (b bχ u : Pos)
    (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ)
    {B_row I_row Cχ freq M_drift : ℝ} (hCχ0 : 0 ≤ Cχ) (hf0 : 0 ≤ freq) (hMd0 : 0 ≤ M_drift)
    (hrow_pos : ∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ closedBall c R, (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i row z‖ ≤ B_row)
    (hinv : ∀ z ∈ closedBall c R, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      (row z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row)
    (hdrift_buy : ∀ (b' : Pos) (Ω' K' : Set X) (B' : X → Stress0 →L[ℝ] CriticalEmbedding.E qDim),
      IsOpen Ω' → Convex ℝ K' → K' ⊆ Ω' → (∀ x ∈ Ω', Surjective (B' x)) →
      ContDiffOn ℝ ∞ B' Ω' →
      (∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ K', (b' : ℝ) ^ i * ‖iteratedFDeriv ℝ i B' z‖ ≤ B_row) →
      (∀ z ∈ K', ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
        (B' z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row) →
      ∀ (c' : X), c' ∈ K' → ∀ (d : ℝ), 0 < d → d ≤ (b' : ℝ) →
      ∀ (χ' : X → ℝ) (bχ' : Pos) (Cχ' : ℝ), ForcingJet J_in bχ' univ univ χ' Cχ' → tsupport χ' ⊆ K' →
      ∀ (L : StrongDual ℝ Stress0) (e : X) (a : SchwartzMap X (StrongDual ℝ X)) (w : ℕ),
        let x := fun Y : X ↦ c' + d • Y
        let P := fun z ↦ metricKernelProjection met (B' z)
        let cost := (2 : ℝ) ^ J_in * ((max 1 (d / (bχ' : ℝ))) ^ J_in * Cχ') *
          (‖L‖ * ((2 : ℝ) ^ J_in * M_drift * (d / (b' : ℝ)) * ‖e‖ * ∑ i ∈ Finset.range (J_in + 1),
            (SchwartzMap.seminorm ℝ w i a + SchwartzMap.seminorm ℝ (w + 1) i a)))
        ∀ (q : (B' c').ker) (Y : X) (k : ℕ), k ≤ J_in →
          ‖Y‖ ^ w * ‖iteratedFDeriv ℝ k
            (fun Z ↦ χ' (x Z) * (L (P (x Z) q.val - q.val) * (a Z e))) Y‖ ≤ cost * ‖q.val‖)
    (χ : X → ℝ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet J_in bχ univ univ χ Cχ)
    (ξ : StrongDual ℝ X) (hξ : ‖ξ‖ ≤ freq)
    (h_cov : SchwartzMap X (StrongDual ℝ X))
    (q : (row c).ker) {p l : ℕ} (hp : p + 1 ≤ J_in) (hl : l ≤ J_in) (Y : X) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let P := fun x ↦ metricKernelProjection met (row x)
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦
      (χ (c + (u : ℝ) • z) : ℂ) * (Complex.I * 2) *
        (mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val) : ℂ)) Y‖ ≤
      ((u : ℝ) / (b : ℝ)) *
        (2 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
          ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ)))))) *
        ‖q.val‖ * ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_cov := by
  intro C_mix P
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  have hpay := hdrift_buy b Ω (closedBall c R) row opΩ (convex_closedBall c R) hball
    hrow_onto hrow_sm hrow_pos hinv c (mem_closedBall_self hR0) u u.property hub χ bχ Cχ hχ_jet hχ_supp
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let L := fun i : Fin n ↦ mixedStressCovector j_st ξ (InnerProductSpace.toDual ℝ X (e i))
  let term := fun (i : Fin n) (z : X) ↦
    χ (c + (u : ℝ) • z) * (L i (P (c + (u : ℝ) • z) q.val - q.val) * (h_cov z (e i)))
  have hexpand (z : X) :
      χ (c + (u : ℝ) • z) * mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val) =
        ∑ i : Fin n, term i z := by
    have h1 : mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val) =
        ∑ i : Fin n, L i (P (c + (u : ℝ) • z) q.val - q.val) * h_cov z (e i) := by
      have coords := congrArg (fun φ : StrongDual ℝ X ↦
        mixedStressCovector j_st ξ φ (P (c + (u : ℝ) • z) q.val - q.val))
        (primaryDerivative_coordinates (h_cov z))
      simpa only [L, e, mixedStressCovector_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using coords
    rw [h1, Finset.mul_sum]
  have hP_sm : ContDiffOn ℝ ∞ P Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const hrow_sm (fun _ _ ↦ hmet_pos) hrow_onto
  have sx : ContDiff ℝ ∞ (fun z : X ↦ c + (u : ℝ) • z) := contDiff_const.add (contDiff_id.const_smul (u : ℝ))
  have hterm_sm (i : Fin n) : ContDiffAt ℝ ∞ (term i) Y := by
    by_cases hit : c + (u : ℝ) • Y ∈ Ω
    · have hp' := (hP_sm.contDiffAt (opΩ.mem_nhds hit)).comp Y sx.contDiffAt
      have htest := (hp'.clm_apply (contDiffAt_const (c := q.val))).sub (contDiffAt_const (c := q.val))
      have hslot := (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.contDiffAt.comp Y h_cov.smooth'.contDiffAt
      have hsc := (contDiffOn_univ.mp hχ_jet.smooth).contDiffAt.comp Y sx.contDiffAt
      exact hsc.mul (((L i).contDiff.contDiffAt.comp Y htest).mul hslot)
    · have hoff : c + (u : ℝ) • Y ∉ tsupport χ := fun h ↦ hit (hball (hχ_supp h))
      have hzero := (notMem_tsupport_iff_eventuallyEq.mp hoff).comp_tendsto sx.continuous.continuousAt
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hzero] with z hz
      simp only [Function.comp_apply, Pi.zero_apply] at hz
      simp [term, hz]
  let realFun := fun z : X ↦
    χ (c + (u : ℝ) • z) * mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val)
  have hrf_eq : realFun = fun z ↦ ∑ i : Fin n, term i z := funext hexpand
  have hrf_sm : ContDiffAt ℝ ∞ realFun Y := by
    rw [hrf_eq]; exact ContDiffAt.sum fun i _ ↦ hterm_sm i
  let cCLM : ℝ →L[ℝ] ℂ := (Complex.I * 2) • Complex.ofRealCLM
  have hcCLM_norm : ‖cCLM‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro r
    change ‖Complex.I * 2 * (r : ℂ)‖ ≤ 2 * ‖r‖
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real]
  have hcf_eq : (fun z ↦ (χ (c + (u : ℝ) • z) : ℂ) * (Complex.I * 2) *
      (mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val) : ℂ)) =
      fun z ↦ cCLM (realFun z) := by
    funext z; simp only [cCLM, realFun, smul_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_mul, smul_eq_mul]; ring
  rw [hcf_eq]
  have hcomp := cCLM.norm_iteratedFDeriv_comp_left (hrf_sm.of_le (by simp)) (x := Y) (n := l) le_rfl
  have hmax1 : max 1 ((u : ℝ) / (bχ : ℝ)) = 1 :=
    max_eq_left ((div_le_one bχ.property).mpr hubχ)
  let S_cov := ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_cov
  have hScov0 : 0 ≤ S_cov := apply_nonneg _ _
  have hrect_le : (∑ i ∈ Finset.range (J_in + 1),
      (SchwartzMap.seminorm ℝ p i h_cov + SchwartzMap.seminorm ℝ (p + 1) i h_cov)) ≤
      2 * ((J_in + 1 : ℕ) : ℝ) * S_cov := by
    calc
      ∑ i ∈ Finset.range (J_in + 1),
          (SchwartzMap.seminorm ℝ p i h_cov + SchwartzMap.seminorm ℝ (p + 1) i h_cov)
        ≤ ∑ _i ∈ Finset.range (J_in + 1), (S_cov + S_cov) := by
          refine Finset.sum_le_sum fun i hi ↦ add_le_add ?_ ?_
          · exact Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
              (x := h_cov) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩))
          · exact Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
              (x := h_cov) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hp, by have := Finset.mem_range.mp hi; omega⟩))
      _ = 2 * ((J_in + 1 : ℕ) : ℝ) * S_cov := by simp; ring
  have hL_norm (i : Fin n) : ‖L i‖ ≤ freq * C_mix := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hf0 hCmix0)
    intro v
    change ‖ξ (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (e i)) v)‖ ≤ _
    have hei : ‖InnerProductSpace.toDual ℝ X (e i)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single]
    calc
      ‖ξ (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (e i)) v)‖
        ≤ ‖ξ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (e i)) v‖ :=
          ξ.le_opNorm _
      _ ≤ ‖ξ‖ * ((C_mix * ‖InnerProductSpace.toDual ℝ X (e i)‖) * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact ((contractionKernelCovectorOperator j_st.toLinearMap _).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm _) (norm_nonneg _))
      _ ≤ freq * ((C_mix * 1) * ‖v‖) := by rw [hei]; gcongr
      _ = freq * C_mix * ‖v‖ := by ring
  have hreal_bd : ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l realFun Y‖ ≤
      (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
        ((2 : ℝ) ^ J_in * M_drift * ((u : ℝ) / (b : ℝ)) * (2 * ((J_in + 1 : ℕ) : ℝ) * S_cov)))) * ‖q.val‖ := by
    rw [hrf_eq, iteratedFDeriv_fun_sum_apply fun i _ ↦ (hterm_sm i).of_le (by simp)]
    calc
      ‖Y‖ ^ p * ‖∑ i : Fin n, iteratedFDeriv ℝ l (term i) Y‖
        ≤ ∑ i : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (term i) Y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ _i : Fin n, ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
            ((2 : ℝ) ^ J_in * M_drift * ((u : ℝ) / (b : ℝ)) * (2 * ((J_in + 1 : ℕ) : ℝ) * S_cov)))) * ‖q.val‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hb_i := hpay (L i) (e i) h_cov p q Y l hl
          have hei : ‖e i‖ = 1 := by simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single]
          rw [hmax1, one_pow, one_mul, hei, mul_one] at hb_i
          refine hb_i.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          have hu_pos : 0 < (u : ℝ) := u.property
          have hb_pos : 0 < (b : ℝ) := b.property
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (J_in + 1),
              (SchwartzMap.seminorm ℝ p i h_cov + SchwartzMap.seminorm ℝ (p + 1) i h_cov) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
          gcongr
          exact hL_norm i
      _ = _ := by simp [Finset.sum_const]; ring
  calc
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ cCLM (realFun z)) Y‖
      ≤ ‖Y‖ ^ p * (‖cCLM‖ * ‖iteratedFDeriv ℝ l realFun Y‖) :=
        mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
    _ ≤ 2 * (‖Y‖ ^ p * ‖iteratedFDeriv ℝ l realFun Y‖) := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_right hcCLM_norm (by positivity)
    _ ≤ 2 * ((n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
        ((2 : ℝ) ^ J_in * M_drift * ((u : ℝ) / (b : ℝ)) * (2 * ((J_in + 1 : ℕ) : ℝ) * S_cov)))) * ‖q.val‖) :=
        mul_le_mul_of_nonneg_left hreal_bd (by norm_num)
    _ = _ := by ring

private theorem complement_stress_and_cut_eval_bound
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (G_map : X → Target) (proj : X → Stress0 →L[ℝ] Stress0)
    (J_in : ℕ) (b bχ u : Pos)
    (hb1 : (b : ℝ) ≤ 1) (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ) (hu1 : (u : ℝ) ≤ 1)
    {C_proj Cχ cG G₀ Δ R₀ R_B F₀ E₀ σ₁ : ℝ}
    {frame : X → CriticalEmbedding.E qDim →L[ℝ] Target}
    (hCp0 : 0 ≤ C_proj) (hCχ0 : 0 ≤ Cχ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀)
    (geoRef : PhysicalSourceRowGeometry j_st σ₁ G_map frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
      Ω (closedBall c R) b Δ (J_in + 1) cG G₀ R₀ R_B F₀ E₀)
    (hproj_jet : ForcingJet J_in b Ω (closedBall c R) proj C_proj)
    (χ : X → ℝ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet (J_in + 1) bχ univ univ χ Cχ)
    (M_ann : ℕ) (R_ann : Pos) (hann : ∀ x ∈ tsupport (fderiv ℝ χ), (R_ann : ℝ) ≤ dist x c)
    (h_cov : SchwartzMap X (StrongDual ℝ X))
    (q : Stress0) {p l : ℕ} (hpM : p + M_ann ≤ J_in) (hl : l ≤ J_in) (Y : X) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let R_conn := (2 : ℝ) ^ J_in * G₀ * slowInverseMajorant cG⁻¹ ((2 : ℝ) ^ J_in * G₀ ^ 2) J_in
    let C_conn := ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J_in * R_conn * G₀)
    let e_h := fun z : X ↦ (InnerProductSpace.toDual ℝ X).symm (h_cov ((u : ℝ)⁻¹ • (z - c)))
    let S_cov := ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_cov
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦
      (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • z) : ℂ) *
        (homogeneousStress j_st G_map e_h (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q) : ℂ) +
        (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z)
          (proj (c + (u : ℝ) • z) q) : ℂ))) Y‖ ≤
      ((u : ℝ) / (b : ℝ)) *
        ((n : ℝ) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj))) +
         (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)))) * ‖q‖ * S_cov +
      (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) *
        ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q‖ * S_cov := by
  intro C_mix R_conn C_conn e_h S_cov
  have hp : p ≤ J_in := by omega
  have hb_pos : 0 < (b : ℝ) := b.property
  have hbχ_pos : 0 < (bχ : ℝ) := bχ.property
  have hu_pos : 0 < (u : ℝ) := u.property
  have hRann_pos : 0 < (R_ann : ℝ) := R_ann.property
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  have hRconn0 : 0 ≤ R_conn := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) _)
  have hCconn0 : 0 ≤ C_conn := by positivity
  have hScov0 : 0 ≤ S_cov := apply_nonneg _ _
  let b_min : Pos := ⟨min (b : ℝ) (bχ : ℝ), lt_min b.property bχ.property⟩
  have hu_bmin : (u : ℝ) ≤ (b_min : ℝ) := le_min hub hubχ
  have hχ_min : ForcingJet J_in b_min Ω (closedBall c R) χ Cχ := by
    have h1 : ForcingJet J_in bχ Ω (closedBall c R) χ Cχ :=
      ⟨hχ_jet.smooth.mono (subset_univ _), (hχ_jet.smooth.mono (subset_univ _)).of_le (by simp),
        hχ_jet.budget.2.1, fun k hk x _ ↦ hχ_jet.budget.2.2 k (hk.trans (Nat.le_succ _)) x (mem_univ _)⟩
    have hle : (b_min : ℝ) ≤ bχ := min_le_right _ _
    simpa only [max_eq_left ((div_le_one bχ.property).mpr hle), one_pow, one_mul] using
      h1.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hdχ_min : ForcingJet J_in b_min Ω (closedBall c R) (fderiv ℝ χ) (Cχ / (bχ : ℝ)) := by
    have h1 := for_forcingJet_fderiv_le isOpen_univ hχ_jet
    have h2 : ForcingJet J_in bχ Ω (closedBall c R) (fderiv ℝ χ) (Cχ / (bχ : ℝ)) :=
      ⟨h1.smooth.mono (subset_univ _), (h1.smooth.mono (subset_univ _)).of_le (by simp),
        h1.budget.2.1, fun k hk x _ ↦ h1.budget.2.2 k hk x (mem_univ _)⟩
    have hle : (b_min : ℝ) ≤ bχ := min_le_right _ _
    simpa only [max_eq_left ((div_le_one bχ.property).mpr hle), one_pow, one_mul] using
      h2.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hproj_min : ForcingJet J_in b_min Ω (closedBall c R) proj C_proj := by
    have hle : (b_min : ℝ) ≤ b := min_le_left _ _
    simpa only [max_eq_left ((div_le_one b.property).mpr hle), one_pow, one_mul] using
      hproj_jet.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hproj_q : ForcingJet J_in b_min Ω (closedBall c R) (fun x ↦ proj x q) (C_proj * ‖q‖) := by
    have hev := ForcingJet.linear opΩ hball (ContinuousLinearMap.apply ℝ Stress0 q) hproj_min
    refine hev.increase ?_
    have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q‖ ≤ ‖q‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
        (T.le_opNorm q).trans_eq (mul_comm _ _)
    rw [mul_comm C_proj]
    exact mul_le_mul_of_nonneg_right hn hCp0
  let coord : Fin n → X → ℝ := fun i z ↦ h_cov z (axisₛ i)
  let coord_x : X → Fin n → ℝ := fun x i ↦ h_cov ((u : ℝ)⁻¹ • (x - c)) (axisₛ i)
  have he_eq : e_h = primaryRealCovector coord_x := by
    funext x
    unfold e_h primaryRealCovector
    apply (InnerProductSpace.toDual ℝ X).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    have h1 := congrArg (fun L : StrongDual ℝ X ↦ L v) (primaryDerivative_coordinates (h_cov ((u : ℝ)⁻¹ • (x - c))))
    rw [h1]
    simp only [coord_x, map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, EuclideanSpace.basisFun_apply]
  have hcoord_x_fd (i : Fin n) (z : X) :
      fderiv ℝ (fun x ↦ coord_x x i) (c + (u : ℝ) • z) =
        (u : ℝ)⁻¹ • fderiv ℝ (coord i) z := by
    have h1 : HasFDerivAt (fun x : X ↦ (u : ℝ)⁻¹ • (x - c))
        ((u : ℝ)⁻¹ • ContinuousLinearMap.id ℝ X) (c + (u : ℝ) • z) :=
      ((hasFDerivAt_id _).sub_const c).const_smul (u : ℝ)⁻¹
    have hrest : (u : ℝ)⁻¹ • (c + (u : ℝ) • z - c) = z := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ u.property.ne', one_smul]
    have h2 : HasFDerivAt (coord i) (fderiv ℝ (coord i) z) ((u : ℝ)⁻¹ • (c + (u : ℝ) • z - c)) := by
      rw [hrest]
      exact (((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').differentiable (by simp) z).hasFDerivAt
    have hcomp := h2.comp (c + (u : ℝ) • z) h1
    change fderiv ℝ (coord i ∘ fun x : X ↦ (u : ℝ)⁻¹ • (x - c)) (c + (u : ℝ) • z) = _
    rw [hcomp.fderiv]
    ext v; simp
  let g1 : Fin n → X → ℂ := fun i x ↦
    (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress j_st G_map (fun _ ↦ axisₛ i) x (proj x q) : ℂ))
  let f1 : Fin n → X → ℂ := fun i z ↦ (coord i z : ℂ)
  let g2 : Fin n → Fin n → X → ℂ := fun i r x ↦
    (u : ℂ) * ((χ x : ℂ) * (mixedStressCovector j_st
      (InnerProductSpace.toDual ℝ X (axisₛ r)) (InnerProductSpace.toDual ℝ X (axisₛ i)) (proj x q) : ℂ))
  let f2 : Fin n → Fin n → X → ℂ := fun i r z ↦ (fderiv ℝ (coord i) z (axisₛ r) : ℂ)
  let g3 : Fin n → X → ℂ := fun i x ↦
    (u : ℂ) ^ 2 * (mixedStressCovector j_st (fderiv ℝ χ x)
      (InnerProductSpace.toDual ℝ X (axisₛ i)) (proj x q) : ℂ)
  have hfull_eq : (fun z ↦
      (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • z) : ℂ) *
        (homogeneousStress j_st G_map e_h (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q) : ℂ) +
        (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z)
          (proj (c + (u : ℝ) • z) q) : ℂ))) =
      fun z ↦
        (∑ i : Fin n, g1 i (c + (u : ℝ) • z) * f1 i z) +
        (∑ i : Fin n, ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z) +
        (∑ i : Fin n, g3 i (c + (u : ℝ) • z) * f1 i z) := by
    funext z
    have hreg_cx : ∀ i : Fin n, DifferentiableAt ℝ (fun x ↦ coord_x x i) (c + (u : ℝ) • z) := fun i ↦
      (((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp
        (h_cov.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul (u : ℝ)⁻¹))).differentiable (by simp) _)
    have hrest : (u : ℝ)⁻¹ • (c + (u : ℝ) • z - c) = z := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ u.property.ne', one_smul]
    have hhom := homogeneousStress_coordinates j_st G_map coord_x (c + (u : ℝ) • z) hreg_cx (proj (c + (u : ℝ) • z) q)
    rw [← he_eq] at hhom
    have hmix_cut : mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z) (proj (c + (u : ℝ) • z) q) =
        ∑ i : Fin n, coord i z * mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z))
          (InnerProductSpace.toDual ℝ X (axisₛ i)) (proj (c + (u : ℝ) • z) q) := by
      have h1 := congrArg (fun L : StrongDual ℝ X ↦
        mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) L (proj (c + (u : ℝ) • z) q))
        (primaryDerivative_coordinates (h_cov z))
      have hlin_s : ∀ (s : Finset (Fin n)) (a : Fin n → ℝ) (L : Fin n → StrongDual ℝ X),
          mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (∑ i ∈ s, a i • L i) (proj (c + (u : ℝ) • z) q) =
          ∑ i ∈ s, a i * mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (L i) (proj (c + (u : ℝ) • z) q) := by
        intro s a L
        simp only [mixedStressCovector_apply, map_sum, map_smul, smul_eq_mul]
      rw [h1, hlin_s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [coord, EuclideanSpace.basisFun_apply]
    rw [hhom, hmix_cut]
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.property.ne'
    simp only [g1, f1, g2, f2, g3, coord_x, coord, hrest, hcoord_x_fd, smul_apply,
      smul_eq_mul, EuclideanSpace.basisFun_apply, Complex.ofReal_sum, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_inv, Finset.sum_add_distrib]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        field_simp [huc]
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hbmin_le : (b_min : ℝ) ≤ b := min_le_left _ _
  have hconn := geoRef.harmonic_connection opΩ hball hcG hG₀ hbmin_le
  have hax_norm (i : Fin n) : ‖axisₛ i‖ = 1 := by simp [EuclideanSpace.single, PiLp.norm_single]
  have hf1_sm (i : Fin n) : ContDiff ℝ ∞ (f1 i) :=
    Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth')
  have hf2_sm (i r : Fin n) : ContDiff ℝ ∞ (f2 i r) :=
    Complex.ofRealCLM.contDiff.comp
      ((((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const)
  have hf1_bd (i : Fin n) (s : ℕ) (hs : s ≤ l) (y : X) :
      ‖y‖ ^ p * ‖iteratedFDeriv ℝ s (f1 i) y‖ ≤ S_cov := by
    have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      (((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').contDiffAt.of_le (by simp))
      (x := y) (n := s) le_rfl
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).norm_iteratedFDeriv_comp_left
      (h_cov.smooth'.contDiffAt.of_le (by simp)) (x := y) (n := s) le_rfl
    have hn1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
    have hn2 : ‖ContinuousLinearMap.apply ℝ ℝ (axisₛ i)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro L; rw [one_mul]; exact (L.le_opNorm _).trans (by rw [hax_norm i, mul_one])
    have hle : ‖iteratedFDeriv ℝ s (f1 i) y‖ ≤ ‖iteratedFDeriv ℝ s (h_cov : X → StrongDual ℝ X) y‖ :=
      (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hn1)).trans
        (h2.trans (mul_le_of_le_one_left (norm_nonneg _) hn2))
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)).trans
      ((SchwartzMap.le_seminorm ℝ p s h_cov y).trans
        (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
          (x := h_cov) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hp, (hs.trans hl).trans (Nat.le_succ _)⟩))))
  have hf1_bd_M (i : Fin n) (s : ℕ) (hs : s ≤ l) (y : X) :
      ‖y‖ ^ (p + M_ann) * ‖iteratedFDeriv ℝ s (f1 i) y‖ ≤ S_cov := by
    have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      (((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').contDiffAt.of_le (by simp))
      (x := y) (n := s) le_rfl
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).norm_iteratedFDeriv_comp_left
      (h_cov.smooth'.contDiffAt.of_le (by simp)) (x := y) (n := s) le_rfl
    have hn1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
    have hn2 : ‖ContinuousLinearMap.apply ℝ ℝ (axisₛ i)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro L; rw [one_mul]; exact (L.le_opNorm _).trans (by rw [hax_norm i, mul_one])
    have hle : ‖iteratedFDeriv ℝ s (f1 i) y‖ ≤ ‖iteratedFDeriv ℝ s (h_cov : X → StrongDual ℝ X) y‖ :=
      (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hn1)).trans
        (h2.trans (mul_le_of_le_one_left (norm_nonneg _) hn2))
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)).trans
      ((SchwartzMap.le_seminorm ℝ (p + M_ann) s h_cov y).trans
        (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
          (x := h_cov) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hpM, (hs.trans hl).trans (Nat.le_succ _)⟩))))
  have hf2_bd (i r : Fin n) (s : ℕ) (hs : s ≤ l) (y : X) :
      ‖y‖ ^ p * ‖iteratedFDeriv ℝ s (f2 i r) y‖ ≤ S_cov := by
    have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      (((((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply (contDiff_const (c := axisₛ r))).contDiffAt.of_le (by simp))
      (x := y) (n := s) le_rfl
    have hn1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
    have hclm := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := axisₛ r) (n := s) (x := y)
      ((((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt) (by simp)
    rw [norm_iteratedFDeriv_fderiv] at hclm
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).norm_iteratedFDeriv_comp_left
      (h_cov.smooth'.contDiffAt.of_le (by simp)) (x := y) (n := s + 1) le_rfl
    have hn2 : ‖ContinuousLinearMap.apply ℝ ℝ (axisₛ i)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro L; rw [one_mul]; exact (L.le_opNorm _).trans (by rw [hax_norm i, mul_one])
    have hle : ‖iteratedFDeriv ℝ s (f2 i r) y‖ ≤ ‖iteratedFDeriv ℝ (s + 1) (h_cov : X → StrongDual ℝ X) y‖ :=
      (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hn1)).trans
        ((hclm.trans (by rw [hax_norm r, one_mul])).trans
          (h2.trans (mul_le_of_le_one_left (norm_nonneg _) hn2)))
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)).trans
      ((SchwartzMap.le_seminorm ℝ p (s + 1) h_cov y).trans
        (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
          (x := h_cov) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hp, Nat.succ_le_succ (hs.trans hl)⟩))))
  have hg1_jet (i : Fin n) :
      ForcingJet J_in b_min Ω (closedBall c R) (g1 i)
        (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * ‖q‖) := by
    have hc_i := hconn (axisₛ i)
    rw [hax_norm i, mul_one] at hc_i
    have hc_eq : ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J_in * R_conn * (G₀ / (b : ℝ))) =
        C_conn / (b : ℝ) := by dsimp only [C_conn]; ring
    rw [hc_eq] at hc_i
    have hbil := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
      ContinuousLinearMap.norm_id_le hc_i hproj_q
    have hprod := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.mul ℝ ℝ)
      (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _); intro y; simp)
      hχ_min hbil
    have hcm := ForcingJet.linear opΩ hball ((u : ℂ) ^ 2 • Complex.ofRealCLM) hprod
    have hcm_n : ‖(u : ℂ) ^ 2 • Complex.ofRealCLM‖ ≤ (u : ℝ) ^ 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
      intro t; change ‖(u : ℂ) ^ 2 * (t : ℂ)‖ ≤ (u : ℝ) ^ 2 * ‖t‖
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg u.property.le]
    refine ForcingJet.congr opΩ hball (hcm.increase ?_) (fun x _ ↦ by simp [g1, Complex.ofReal_mul])
    calc
      ‖(u : ℂ) ^ 2 • Complex.ofRealCLM‖ *
          ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * (C_conn / (b : ℝ)) * (C_proj * ‖q‖)))
        ≤ (u : ℝ) ^ 2 * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * (C_conn / (b : ℝ)) * (C_proj * ‖q‖))) :=
          mul_le_mul_of_nonneg_right hcm_n (by positivity)
      _ = (u : ℝ) * (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * ‖q‖) := by ring
      _ ≤ 1 * (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * ‖q‖) :=
          mul_le_mul_of_nonneg_right hu1 (by positivity)
      _ = _ := one_mul _
  have hg2_jet (i r : Fin n) :
      ForcingJet J_in b_min Ω (closedBall c R) (g2 i r)
        (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)) * ‖q‖) := by
    let Lir := mixedStressCovector j_st (InnerProductSpace.toDual ℝ X (axisₛ r))
      (InnerProductSpace.toDual ℝ X (axisₛ i))
    have hLir_n : ‖Lir‖ ≤ C_mix := by
      apply ContinuousLinearMap.opNorm_le_bound _ hCmix0
      intro v
      change ‖InnerProductSpace.toDual ℝ X (axisₛ r)
        (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v)‖ ≤ _
      have hr1 : ‖InnerProductSpace.toDual ℝ X (axisₛ r)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hax_norm r]
      have hi1 : ‖InnerProductSpace.toDual ℝ X (axisₛ i)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hax_norm i]
      calc
        ‖InnerProductSpace.toDual ℝ X (axisₛ r)
            (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v)‖
          ≤ ‖InnerProductSpace.toDual ℝ X (axisₛ r)‖ *
              ‖contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v‖ :=
            (InnerProductSpace.toDual ℝ X (axisₛ r)).le_opNorm _
        _ = ‖contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v‖ := by
            rw [hr1, one_mul]
        _ ≤ ‖contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i))‖ * ‖v‖ :=
            (contractionKernelCovectorOperator j_st.toLinearMap _).le_opNorm v
        _ ≤ (C_mix * ‖InnerProductSpace.toDual ℝ X (axisₛ i)‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm _) (norm_nonneg _)
        _ = C_mix * ‖v‖ := by rw [hi1, mul_one]
    have hL := (ForcingJet.linear opΩ hball Lir hproj_q).increase
      (mul_le_mul_of_nonneg_right hLir_n (mul_nonneg hCp0 (norm_nonneg _)))
    have hprod := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.mul ℝ ℝ)
      (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _); intro y; simp)
      hχ_min hL
    have hcm := ForcingJet.linear opΩ hball ((u : ℂ) • Complex.ofRealCLM) hprod
    have hcm_n : ‖(u : ℂ) • Complex.ofRealCLM‖ ≤ (u : ℝ) := by
      apply ContinuousLinearMap.opNorm_le_bound _ u.property.le
      intro t; change ‖(u : ℂ) * (t : ℂ)‖ ≤ (u : ℝ) * ‖t‖
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg u.property.le]
    have hu_le_div : (u : ℝ) ≤ (u : ℝ) / (b : ℝ) :=
      (le_div_iff₀ b.property).mpr (mul_le_of_le_one_right u.property.le hb1)
    refine ForcingJet.congr opΩ hball (hcm.increase ?_) (fun x _ ↦ by simp [g2, Lir, Complex.ofReal_mul])
    calc
      ‖(u : ℂ) • Complex.ofRealCLM‖ * ((2 : ℝ) ^ J_in * Cχ * (C_mix * (C_proj * ‖q‖)))
        ≤ (u : ℝ) * ((2 : ℝ) ^ J_in * Cχ * (C_mix * (C_proj * ‖q‖))) :=
          mul_le_mul_of_nonneg_right hcm_n (by positivity)
      _ ≤ ((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * (C_mix * (C_proj * ‖q‖))) :=
          mul_le_mul_of_nonneg_right hu_le_div (by positivity)
      _ = _ := by ring
  have hg3_jet (i : Fin n) :
      ForcingJet J_in b_min Ω (closedBall c R) (g3 i)
        (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ‖q‖) := by
    let op : StrongDual ℝ X →L[ℝ] (Stress0 →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ Stress0 X ℝ
        |>.flip (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)))
    have hop_norm : ‖op‖ ≤ C_mix := by
      apply ContinuousLinearMap.opNorm_le_bound _ hCmix0
      intro ζ; apply ContinuousLinearMap.opNorm_le_bound _ (by positivity); intro v
      have hi1 : ‖InnerProductSpace.toDual ℝ X (axisₛ i)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hax_norm i]
      change ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v)‖ ≤ _
      calc
        ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v)‖
          ≤ ‖ζ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v‖ :=
            ζ.le_opNorm _
        _ ≤ ‖ζ‖ * (‖contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i))‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((contractionKernelCovectorOperator j_st.toLinearMap _).le_opNorm v) (norm_nonneg _)
        _ ≤ ‖ζ‖ * ((C_mix * ‖InnerProductSpace.toDual ℝ X (axisₛ i)‖) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
        _ = C_mix * ‖ζ‖ * ‖v‖ := by rw [hi1, mul_one]; ring
    have hL := (ForcingJet.linear opΩ hball op hdχ_min).increase
      (mul_le_mul_of_nonneg_right hop_norm (div_nonneg hCχ0 bχ.property.le))
    have hbil := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
      ContinuousLinearMap.norm_id_le hL hproj_q
    have hcm := ForcingJet.linear opΩ hball ((u : ℂ) ^ 2 • Complex.ofRealCLM) hbil
    have hcm_n : ‖(u : ℂ) ^ 2 • Complex.ofRealCLM‖ ≤ (u : ℝ) ^ 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
      intro t; change ‖(u : ℂ) ^ 2 * (t : ℂ)‖ ≤ (u : ℝ) ^ 2 * ‖t‖
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg u.property.le]
    refine ForcingJet.congr opΩ hball (hcm.increase ?_) (fun x _ ↦ by rfl)
    calc
      ‖(u : ℂ) ^ 2 • Complex.ofRealCLM‖ *
          ((2 : ℝ) ^ J_in * (C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖))
        ≤ (u : ℝ) ^ 2 * ((2 : ℝ) ^ J_in * (C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖)) :=
          mul_le_mul_of_nonneg_right hcm_n (by positivity)
      _ = (u : ℝ) * (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ‖q‖) := by ring
      _ ≤ 1 * (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ‖q‖) :=
          mul_le_mul_of_nonneg_right hu1 (by positivity)
      _ = _ := one_mul _
  have hsupp_g1 (i : Fin n) : tsupport (g1 i) ⊆ closedBall c R :=
    closure_minimal (fun x hx ↦ hχ_supp (subset_tsupport χ fun h0 ↦ hx (by simp [g1, h0]))) isClosed_closedBall
  have hsupp_g2 (i r : Fin n) : tsupport (g2 i r) ⊆ closedBall c R :=
    closure_minimal (fun x hx ↦ hχ_supp (subset_tsupport χ fun h0 ↦ hx (by simp [g2, h0]))) isClosed_closedBall
  have hsupp_g3 (i : Fin n) : tsupport (g3 i) ⊆ closedBall c R := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx; by_contra hout; apply hx
    have hzero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hout (hχ_supp h)
    have hfd0 : fderiv ℝ χ x = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    simp [g3, hfd0]
  have hterm_sm (g_fn : X → ℂ) (f_fn : X → ℂ) (hg_s : ContDiffOn ℝ ∞ g_fn Ω)
      (hsg : tsupport g_fn ⊆ closedBall c R) (hf_s : ContDiff ℝ ∞ f_fn) :
      ContDiffAt ℝ ∞ (fun z ↦ g_fn (c + (u : ℝ) • z) * f_fn z) Y := by
    by_cases hit : c + (u : ℝ) • Y ∈ Ω
    · exact ((hg_s.contDiffAt (opΩ.mem_nhds hit)).comp Y
        (contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ)))).mul hf_s.contDiffAt
    · have hoff : c + (u : ℝ) • Y ∉ tsupport g_fn := fun h ↦ hit (hball (hsg h))
      let aff : X → X := fun z ↦ c + (u : ℝ) • z
      have haff_c : Continuous aff := continuous_const.add (continuous_id.const_smul (u : ℝ))
      have hzero := (notMem_tsupport_iff_eventuallyEq.mp hoff).comp_tendsto haff_c.continuousAt
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hzero] with z hz
      have hgz : g_fn (c + (u : ℝ) • z) = 0 := hz
      simp [hgz]
  let S1 : X → ℂ := fun z ↦ ∑ i : Fin n, g1 i (c + (u : ℝ) • z) * f1 i z
  let S2 : X → ℂ := fun z ↦ ∑ i : Fin n, ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z
  let S3 : X → ℂ := fun z ↦ ∑ i : Fin n, g3 i (c + (u : ℝ) • z) * f1 i z
  have hs1 : ContDiffAt ℝ ∞ S1 Y :=
    ContDiffAt.sum fun i _ ↦ hterm_sm (g1 i) (f1 i) (hg1_jet i).smooth (hsupp_g1 i) (hf1_sm i)
  have hs2 : ContDiffAt ℝ ∞ S2 Y :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun r _ ↦
      hterm_sm (g2 i r) (f2 i r) (hg2_jet i r).smooth (hsupp_g2 i r) (hf2_sm i r)
  have hs3 : ContDiffAt ℝ ∞ S3 Y :=
    ContDiffAt.sum fun i _ ↦ hterm_sm (g3 i) (f1 i) (hg3_jet i).smooth (hsupp_g3 i) (hf1_sm i)
  have hs12 : ContDiffAt ℝ ∞ (S1 + S2) Y := hs1.add hs2
  have hfull_eq' : (fun z ↦
      (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • z) : ℂ) *
        (homogeneousStress j_st G_map e_h (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q) : ℂ) +
        (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z)
          (proj (c + (u : ℝ) • z) q) : ℂ))) = S1 + S2 + S3 := hfull_eq
  rw [hfull_eq',
    iteratedFDeriv_add_apply (hs12.of_le (by simp)) (hs3.of_le (by simp)),
    iteratedFDeriv_add_apply (hs1.of_le (by simp)) (hs2.of_le (by simp))]
  have hb1_sum : ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l S1 Y‖ ≤
      ((u : ℝ) / (b : ℝ)) * ((n : ℝ) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)))) *
        ‖q‖ * S_cov := by
    rw [iteratedFDeriv_fun_sum_apply fun i _ ↦
      (hterm_sm (g1 i) (f1 i) (hg1_jet i).smooth (hsupp_g1 i) (hf1_sm i)).of_le (by simp)]
    calc
      ‖Y‖ ^ p * ‖∑ i : Fin n, iteratedFDeriv ℝ l (fun z ↦ g1 i (c + (u : ℝ) • z) * f1 i z) Y‖
        ≤ ∑ i : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ g1 i (c + (u : ℝ) • z) * f1 i z) Y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ i : Fin n, (2 : ℝ) ^ l * (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * ‖q‖) * S_cov :=
          Finset.sum_le_sum fun i _ ↦ dilated_jet_mul_schwartz_le opΩ c hball u.property hu_bmin
            (hg1_jet i).smooth (hg1_jet i).budget.2.1 (hg1_jet i).budget.2.2 (hsupp_g1 i)
            (f1 i) (hf1_sm i) hl hScov0 (hf1_bd i) Y
      _ = _ := by simp [Finset.sum_const]; ring
  have hb2_sum : ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l S2 Y‖ ≤
      ((u : ℝ) / (b : ℝ)) * ((n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)))) *
        ‖q‖ * S_cov := by
    rw [iteratedFDeriv_fun_sum_apply fun i _ ↦
      (ContDiffAt.sum fun r _ ↦ hterm_sm (g2 i r) (f2 i r) (hg2_jet i r).smooth (hsupp_g2 i r) (hf2_sm i r)).of_le (by simp)]
    calc
      ‖Y‖ ^ p * ‖∑ i : Fin n, iteratedFDeriv ℝ l (fun z ↦ ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z) Y‖
        ≤ ∑ i : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z) Y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ i : Fin n, ∑ r : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ g2 i r (c + (u : ℝ) • z) * f2 i r z) Y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [iteratedFDeriv_fun_sum_apply fun r _ ↦
            (hterm_sm (g2 i r) (f2 i r) (hg2_jet i r).smooth (hsupp_g2 i r) (hf2_sm i r)).of_le (by simp)]
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ i : Fin n, ∑ r : Fin n, (2 : ℝ) ^ l * (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)) * ‖q‖) * S_cov :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦
            dilated_jet_mul_schwartz_le opΩ c hball u.property hu_bmin
              (hg2_jet i r).smooth (hg2_jet i r).budget.2.1 (hg2_jet i r).budget.2.2 (hsupp_g2 i r)
              (f2 i r) (hf2_sm i r) hl hScov0 (hf2_bd i r) Y
      _ = _ := by simp [Finset.sum_const]; ring
  have hb3_sum : ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l S3 Y‖ ≤
      (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q‖ * S_cov := by
    by_cases hit : c + (u : ℝ) • Y ∈ tsupport (fderiv ℝ χ)
    · have hdist := hann _ hit
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg u.property.le] at hdist
      have h1Y : (1 : ℝ) ≤ ((u : ℝ) / (R_ann : ℝ)) * ‖Y‖ := by
        rw [div_mul_eq_mul_div, one_le_div R_ann.property]; exact hdist
      have hMY : (1 : ℝ) ≤ ((u : ℝ) / (R_ann : ℝ)) ^ M_ann * ‖Y‖ ^ M_ann := by
        rw [← mul_pow]; exact one_le_pow₀ h1Y
      have hubχ1 : (u : ℝ) / (bχ : ℝ) ≤ 1 := (div_le_one bχ.property).mpr hubχ
      have hsum_M : ‖Y‖ ^ (p + M_ann) * ‖iteratedFDeriv ℝ l S3 Y‖ ≤
          ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q‖ * S_cov := by
        rw [iteratedFDeriv_fun_sum_apply fun i _ ↦
          (hterm_sm (g3 i) (f1 i) (hg3_jet i).smooth (hsupp_g3 i) (hf1_sm i)).of_le (by simp)]
        calc
          ‖Y‖ ^ (p + M_ann) * ‖∑ i : Fin n, iteratedFDeriv ℝ l (fun z ↦ g3 i (c + (u : ℝ) • z) * f1 i z) Y‖
            ≤ ∑ i : Fin n, ‖Y‖ ^ (p + M_ann) * ‖iteratedFDeriv ℝ l (fun z ↦ g3 i (c + (u : ℝ) • z) * f1 i z) Y‖ := by
              rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
          _ ≤ ∑ i : Fin n, (2 : ℝ) ^ l * (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ‖q‖) * S_cov :=
              Finset.sum_le_sum fun i _ ↦ dilated_jet_mul_schwartz_le opΩ c hball u.property hu_bmin
                (hg3_jet i).smooth (hg3_jet i).budget.2.1 (hg3_jet i).budget.2.2 (hsupp_g3 i)
                (f1 i) (hf1_sm i) hl hScov0 (hf1_bd_M i) Y
          _ = ((u : ℝ) / (bχ : ℝ)) * (((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q‖ * S_cov) := by
              simp [Finset.sum_const]; ring
          _ ≤ 1 * (((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q‖ * S_cov) :=
              mul_le_mul_of_nonneg_right hubχ1 (by positivity)
          _ = _ := one_mul _
      calc
        ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l S3 Y‖
          = 1 * (‖Y‖ ^ p * ‖iteratedFDeriv ℝ l S3 Y‖) := (one_mul _).symm
        _ ≤ (((u : ℝ) / (R_ann : ℝ)) ^ M_ann * ‖Y‖ ^ M_ann) * (‖Y‖ ^ p * ‖iteratedFDeriv ℝ l S3 Y‖) :=
            mul_le_mul_of_nonneg_right hMY (by positivity)
        _ = ((u : ℝ) / (R_ann : ℝ)) ^ M_ann * (‖Y‖ ^ (p + M_ann) * ‖iteratedFDeriv ℝ l S3 Y‖) := by
            rw [pow_add]; ring
        _ ≤ ((u : ℝ) / (R_ann : ℝ)) ^ M_ann *
              (((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q‖ * S_cov) :=
            mul_le_mul_of_nonneg_left hsum_M (by positivity)
        _ = _ := by ring
    · have hzero : fderiv ℝ χ =ᶠ[𝓝 (c + (u : ℝ) • Y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hit
      let aff : X → X := fun z ↦ c + (u : ℝ) • z
      have haff_c : Continuous aff := continuous_const.add (continuous_id.const_smul (u : ℝ))
      have hzero_S3 : S3 =ᶠ[𝓝 Y] 0 := by
        filter_upwards [hzero.comp_tendsto haff_c.continuousAt] with z hz
        have hfd : fderiv ℝ χ (c + (u : ℝ) • z) = 0 := hz
        simp [S3, g3, hfd]
      rw [(hzero_S3.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
      positivity
  calc
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l _ Y + iteratedFDeriv ℝ l _ Y + iteratedFDeriv ℝ l _ Y‖
      ≤ (‖Y‖ ^ p * ‖iteratedFDeriv ℝ l _ Y‖ + ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l _ Y‖) +
          ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l _ Y‖ := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
          (pow_nonneg (norm_nonneg _) _)
    _ ≤ _ := by linarith only [hb1_sum, hb2_sum, hb3_sum]

/-! ### Single-Step Delayed Hermite Inverse & Remainder Contraction -/

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
private theorem contDiffAt_neg_six_sum
    {f1 f2 f3 f4 f5 f6 : X → ℂ} {y : X}
    (h1 : ContDiffAt ℝ ∞ f1 y) (h2 : ContDiffAt ℝ ∞ f2 y)
    (h3 : ContDiffAt ℝ ∞ f3 y) (h4 : ContDiffAt ℝ ∞ f4 y)
    (h5 : ContDiffAt ℝ ∞ f5 y) (h6 : ContDiffAt ℝ ∞ f6 y) :
    ContDiffAt ℝ ∞ (fun z ↦ -(((f1 z + f2 z) + (f3 z + f4 z)) + (f5 z + Complex.I * f6 z))) y :=
  (((h1.add h2).add (h3.add h4)).add (h5.add ((contDiffAt_const (c := Complex.I)).mul h6))).neg

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
private theorem norm_iteratedFDeriv_neg_eight_sum_le
    {f1 f2 f3 f4 f5 f6 f7 f8 : X → ℂ} {Y : X} {k : ℕ}
    (h1 : ContDiffAt ℝ ∞ f1 Y) (h2 : ContDiffAt ℝ ∞ f2 Y)
    (h3 : ContDiffAt ℝ ∞ f3 Y) (h4 : ContDiffAt ℝ ∞ f4 Y)
    (h5 : ContDiffAt ℝ ∞ f5 Y) (h6 : ContDiffAt ℝ ∞ f6 Y)
    (h7 : ContDiffAt ℝ ∞ f7 Y) (h8 : ContDiffAt ℝ ∞ f8 Y) :
    ‖iteratedFDeriv ℝ k
      (fun w ↦ -(((f1 w + f2 w) + (f3 w + f4 w)) +
        ((f5 w + f6 w) + (Complex.I * f7 w + Complex.I * f8 w)))) Y‖ ≤
    ‖iteratedFDeriv ℝ k f1 Y‖ + ‖iteratedFDeriv ℝ k f2 Y‖ +
    ‖iteratedFDeriv ℝ k f3 Y‖ + ‖iteratedFDeriv ℝ k f4 Y‖ +
    ‖iteratedFDeriv ℝ k f5 Y‖ + ‖iteratedFDeriv ℝ k f6 Y‖ +
    ‖iteratedFDeriv ℝ k f7 Y‖ + ‖iteratedFDeriv ℝ k f8 Y‖ := by
  have g1 : ContDiffAt ℝ (k : ℕ) f1 Y := h1.of_le (by simp)
  have g2 : ContDiffAt ℝ (k : ℕ) f2 Y := h2.of_le (by simp)
  have g3 : ContDiffAt ℝ (k : ℕ) f3 Y := h3.of_le (by simp)
  have g4 : ContDiffAt ℝ (k : ℕ) f4 Y := h4.of_le (by simp)
  have g5 : ContDiffAt ℝ (k : ℕ) f5 Y := h5.of_le (by simp)
  have g6 : ContDiffAt ℝ (k : ℕ) f6 Y := h6.of_le (by simp)
  have g7 : ContDiffAt ℝ (k : ℕ) f7 Y := h7.of_le (by simp)
  have g8 : ContDiffAt ℝ (k : ℕ) f8 Y := h8.of_le (by simp)
  have gI7 : ContDiffAt ℝ (k : ℕ) (fun w ↦ Complex.I * f7 w) Y :=
    (contDiffAt_const (c := Complex.I)).mul g7
  have gI8 : ContDiffAt ℝ (k : ℕ) (fun w ↦ Complex.I * f8 w) Y :=
    (contDiffAt_const (c := Complex.I)).mul g8
  have h12 : ContDiffAt ℝ (k : ℕ) (f1 + f2) Y := g1.add g2
  have h34 : ContDiffAt ℝ (k : ℕ) (f3 + f4) Y := g3.add g4
  have h14 : ContDiffAt ℝ (k : ℕ) ((f1 + f2) + (f3 + f4)) Y := h12.add h34
  have h56 : ContDiffAt ℝ (k : ℕ) (f5 + f6) Y := g5.add g6
  have h78 : ContDiffAt ℝ (k : ℕ) ((fun w ↦ Complex.I * f7 w) + (fun w ↦ Complex.I * f8 w)) Y :=
    gI7.add gI8
  have h58 : ContDiffAt ℝ (k : ℕ)
      ((f5 + f6) + ((fun w ↦ Complex.I * f7 w) + (fun w ↦ Complex.I * f8 w))) Y :=
    h56.add h78
  have heq :
      (fun w ↦ -(((f1 w + f2 w) + (f3 w + f4 w)) +
        ((f5 w + f6 w) + (Complex.I * f7 w + Complex.I * f8 w)))) =
      -(((f1 + f2) + (f3 + f4)) +
        ((f5 + f6) + ((fun w ↦ Complex.I * f7 w) + (fun w ↦ Complex.I * f8 w)))) := rfl
  rw [heq, iteratedFDeriv_neg_apply, norm_neg,
    iteratedFDeriv_add_apply h14 h58,
    iteratedFDeriv_add_apply h12 h34,
    iteratedFDeriv_add_apply g1 g2,
    iteratedFDeriv_add_apply g3 g4,
    iteratedFDeriv_add_apply h56 h78,
    iteratedFDeriv_add_apply g5 g6,
    iteratedFDeriv_add_apply gI7 gI8]
  have hI7 : ‖iteratedFDeriv ℝ k (fun w ↦ Complex.I * f7 w) Y‖ = ‖iteratedFDeriv ℝ k f7 Y‖ := by
    change ‖iteratedFDeriv ℝ k (fun w ↦ Complex.I • f7 w) Y‖ = _
    rw [iteratedFDeriv_const_smul_apply' g7, norm_smul, Complex.norm_I, one_mul]
  have hI8 : ‖iteratedFDeriv ℝ k (fun w ↦ Complex.I * f8 w) Y‖ = ‖iteratedFDeriv ℝ k f8 Y‖ := by
    change ‖iteratedFDeriv ℝ k (fun w ↦ Complex.I • f8 w) Y‖ = _
    rw [iteratedFDeriv_const_smul_apply' g8, norm_smul, Complex.norm_I, one_mul]
  have n1 := norm_add_le
    (iteratedFDeriv ℝ k f1 Y + iteratedFDeriv ℝ k f2 Y + (iteratedFDeriv ℝ k f3 Y + iteratedFDeriv ℝ k f4 Y))
    (iteratedFDeriv ℝ k f5 Y + iteratedFDeriv ℝ k f6 Y +
      (iteratedFDeriv ℝ k (fun w ↦ Complex.I * f7 w) Y + iteratedFDeriv ℝ k (fun w ↦ Complex.I * f8 w) Y))
  have n2 := norm_add_le (iteratedFDeriv ℝ k f1 Y + iteratedFDeriv ℝ k f2 Y)
    (iteratedFDeriv ℝ k f3 Y + iteratedFDeriv ℝ k f4 Y)
  have n3 := norm_add_le (iteratedFDeriv ℝ k f1 Y) (iteratedFDeriv ℝ k f2 Y)
  have n4 := norm_add_le (iteratedFDeriv ℝ k f3 Y) (iteratedFDeriv ℝ k f4 Y)
  have n5 := norm_add_le (iteratedFDeriv ℝ k f5 Y + iteratedFDeriv ℝ k f6 Y)
    (iteratedFDeriv ℝ k (fun w ↦ Complex.I * f7 w) Y + iteratedFDeriv ℝ k (fun w ↦ Complex.I * f8 w) Y)
  have n6 := norm_add_le (iteratedFDeriv ℝ k f5 Y) (iteratedFDeriv ℝ k f6 Y)
  have n7 := norm_add_le (iteratedFDeriv ℝ k (fun w ↦ Complex.I * f7 w) Y)
    (iteratedFDeriv ℝ k (fun w ↦ Complex.I * f8 w) Y)
  linarith

set_option maxHeartbeats 1200000 in
omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [BoundarylessManifold IM M] [CompactSpace M] in
private theorem slotOrdinaryDoubleKernelRemainder_schwartz
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (hstress : N₁.stress = j_st)
    (j_slot : Fin P.count) (c : X) (t : body (P.sheet j_slot) (P.arity j_slot))
    (u : Pos) {R : ℝ} (hR0 : 0 ≤ R) (hball : closedBall c R ⊆ P.window ∩ chart.target)
    {b : Pos} {Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {J_in : ℕ}
    (geoRef : PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
      (P.window ∩ chart.target) (closedBall c R) b Δ (J_in + 1) cG G₀ R₀ R_B F₀ E₀)
    (hsym_sm : ∀ (q : (N₁.row c).ker) (s : ℝ), |s| ≤ 1 →
      ContDiffOn ℝ ∞ (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 (P.window ∩ chart.target) ∧
      (∀ i, ContDiffOn ℝ ∞ ((P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1 i) (P.window ∩ chart.target)) ∧
      ContDiffOn ℝ ∞ (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2 (P.window ∩ chart.target))
    (χ : X → ℝ) (hχ_sm : ContDiff ℝ ∞ χ) (hχ_comp : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ closedBall c R)
    (A B : SchwartzMap X ℂ) (a b_cov : SchwartzMap X (StrongDual ℝ X)) :
    let evalRem : (N₁.row c).ker → X → ℂ := fun q y ↦
      -P.slotOrdinaryDoubleKernelRemainder j_slot c y t q u A B a b_cov χ
    ∃ nextBal : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
      (∀ y q, nextBal y q = evalRem q y) ∧
      tsupport (nextBal : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport χ ∧
      (∀ q y, c + (u : ℝ) • y ∉ tsupport χ → evalRem q =ᶠ[𝓝 y] 0) ∧
      ∀ (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → (N₁.row c).ker) (M_bd : ℝ), 0 ≤ M_bd →
        (∀ q : (N₁.row c).ker, ∀ z ∈ rect, ∀ y : X,
          ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (evalRem q) y‖ ≤ M_bd * ‖q‖) →
        RegisteredFineReading rect tests nextBal
          (max 1 (Module.finrank ℝ (N₁.row c).ker : ℝ) * M_bd) := by
  intro evalRem
  let met := registeredStressCoordinateMetric n
  have hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_positive n
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  let field := P.original j_slot
  let pt := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hproj_eq : ∀ x, metricKernelProjection (N₁.metric x) (N₁.row x) = proj x := fun x ↦ by
    simp only [proj, met, hmet]
  have hproj_sm : ContDiffOn ℝ ∞ proj Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) N₁.row contDiffOn_const
      (N₁.rowSmooth.mono hΩdom) (fun _ _ ↦ hmet_pos) (fun x hx ↦ N₁.onto x (hΩdom hx))
  have hsym_diff (q' : (N₁.row c).ker) (s : ℝ) :
      DifferentiableAt ℝ (P.slotOrdinaryOffsetSymbols j_slot c t q' s).1 c := by
    let L0 := mixedStressCovector N₁.stress ξ (β 0)
    let L1 := mixedStressCovector N₁.stress ξ (β 1)
    have heq : (P.slotOrdinaryOffsetSymbols j_slot c t q' s).1 =
        fun w ↦ (L0 (proj w q'.val) : ℂ) + (Complex.I * (s : ℂ)) * (L1 (proj w q'.val) : ℂ) := by
      funext w
      simp [MaterialHaarRoom.slotOrdinaryOffsetSymbols, MaterialHaarRoom.slotProjectedOrdinarySymbol,
        L0, L1, hproj_eq, field, pt, ξ, β]
    rw [heq]
    have hsm0 : ContDiffOn ℝ ∞ (fun w ↦ (L0 (proj w q'.val) : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (L0.contDiff.comp_contDiffOn (hproj_sm.clm_apply (contDiffOn_const (c := q'.val))))
    have hsm1 : ContDiffOn ℝ ∞ (fun w ↦ (L1 (proj w q'.val) : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (L1.contDiff.comp_contDiffOn (hproj_sm.clm_apply (contDiffOn_const (c := q'.val))))
    have hsm' := hsm0.add ((contDiffOn_const (c := Complex.I * (s : ℂ))).mul hsm1)
    exact (hsm'.contDiffAt (opΩ.mem_nhds (hball (mem_closedBall_self hR0)))).differentiableAt (by simp)
  have hrem_add (q₁ q₂ : (N₁.row c).ker) (s : ℝ) (f : SchwartzMap X ℂ) (y : X) :
      ordinaryOffsetRemainder u 2 c
        (P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).2.2 f y =
      ordinaryOffsetRemainder u 2 c
        (P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).2.2 f y +
      ordinaryOffsetRemainder u 2 c
        (P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).2.2 f y := by
    have h1 (w : X) :
        (P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).1 w =
          (P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).1 w +
          (P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).1 w := by
      simp only [MaterialHaarRoom.slotOrdinaryOffsetSymbols, MaterialHaarRoom.slotProjectedOrdinarySymbol,
        Submodule.coe_add, map_add, Complex.ofReal_add]; ring
    have h2 (i : Fin n) (w : X) :
        (P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).2.1 i w =
          (P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).2.1 i w +
          (P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).2.1 i w := by
      simp only [MaterialHaarRoom.slotOrdinaryOffsetSymbols, MaterialHaarRoom.slotProjectedOrdinarySymbol,
        Submodule.coe_add, map_add, Complex.ofReal_add]; ring
    have h3 (w : X) :
        (P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).2.2 w =
          (P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).2.2 w +
          (P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).2.2 w := by
      simp only [MaterialHaarRoom.slotOrdinaryOffsetSymbols, Submodule.coe_add, map_add,
        Complex.ofReal_add]; ring
    have hfd : fderiv ℝ (P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).1 c y =
        fderiv ℝ (P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).1 c y +
        fderiv ℝ (P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).1 c y := by
      rw [show (P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).1 =
        fun w ↦ (P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).1 w +
          (P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).1 w from funext h1,
        fderiv_fun_add (hsym_diff q₁ s) (hsym_diff q₂ s), add_apply]
    have hsum :
        ∑ i : Fin n, materialFirstDifference u c ((P.slotOrdinaryOffsetSymbols j_slot c t (q₁ + q₂) s).2.1 i) y *
          fderiv ℝ (f : X → ℂ) y (axisₛ i) =
        (∑ i : Fin n, materialFirstDifference u c ((P.slotOrdinaryOffsetSymbols j_slot c t q₁ s).2.1 i) y *
          fderiv ℝ (f : X → ℂ) y (axisₛ i)) +
        (∑ i : Fin n, materialFirstDifference u c ((P.slotOrdinaryOffsetSymbols j_slot c t q₂ s).2.1 i) y *
          fderiv ℝ (f : X → ℂ) y (axisₛ i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [materialFirstDifference, h2, Complex.real_smul]; ring
    simp only [ordinaryOffsetRemainder, materialSecondDifference, h1, h3, hfd, hsum, Complex.real_smul]
    ring
  have hrem_smul (r : ℝ) (q : (N₁.row c).ker) (s : ℝ) (f : SchwartzMap X ℂ) (y : X) :
      ordinaryOffsetRemainder u 2 c
        (P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).2.2 f y =
      (r : ℂ) * ordinaryOffsetRemainder u 2 c
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2 f y := by
    have h1 (w : X) :
        (P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).1 w =
          (r : ℂ) * (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 w := by
      simp only [MaterialHaarRoom.slotOrdinaryOffsetSymbols, MaterialHaarRoom.slotProjectedOrdinarySymbol,
        Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, Complex.ofReal_mul]; ring
    have h2 (i : Fin n) (w : X) :
        (P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).2.1 i w =
          (r : ℂ) * (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1 i w := by
      simp only [MaterialHaarRoom.slotOrdinaryOffsetSymbols, MaterialHaarRoom.slotProjectedOrdinarySymbol,
        Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, Complex.ofReal_mul]; ring
    have h3 (w : X) :
        (P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).2.2 w =
          (r : ℂ) * (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2 w := by
      simp only [MaterialHaarRoom.slotOrdinaryOffsetSymbols, Submodule.coe_smul_of_tower, map_smul,
        smul_eq_mul, Complex.ofReal_mul]; ring
    have hfd : fderiv ℝ (P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).1 c y =
        (r : ℂ) * fderiv ℝ (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 c y := by
      have hsc : (P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).1 =
          (r : ℂ) • (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 := funext fun w ↦ by
        simpa [Pi.smul_apply, smul_eq_mul] using h1 w
      rw [hsc, fderiv_const_smul (hsym_diff q s), smul_apply, smul_eq_mul]
    have hsum :
        ∑ i : Fin n, materialFirstDifference u c ((P.slotOrdinaryOffsetSymbols j_slot c t (r • q) s).2.1 i) y *
          fderiv ℝ (f : X → ℂ) y (axisₛ i) =
        (r : ℂ) * ∑ i : Fin n, materialFirstDifference u c ((P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1 i) y *
          fderiv ℝ (f : X → ℂ) y (axisₛ i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [materialFirstDifference, h2, Complex.real_smul]; ring
    simp only [ordinaryOffsetRemainder, materialSecondDifference, h1, h3, hfd, hsum, Complex.real_smul]
    ring
  have heval_lin_add (q₁ q₂ : (N₁.row c).ker) (y : X) :
      evalRem (q₁ + q₂) y = evalRem q₁ y + evalRem q₂ y := by
    simp only [evalRem, MaterialHaarRoom.slotOrdinaryDoubleKernelRemainder, hrem_add,
      Submodule.coe_add, map_add, add_sub_add_comm, Complex.ofReal_add]
    ring
  have heval_lin_smul (r : ℝ) (q : (N₁.row c).ker) (y : X) :
      evalRem (r • q) y = (r : ℂ) * evalRem q y := by
    simp only [evalRem, MaterialHaarRoom.slotOrdinaryDoubleKernelRemainder, hrem_smul,
      Submodule.coe_smul_of_tower, map_smul, ← smul_sub, smul_eq_mul, Complex.ofReal_mul]
    ring
  let S_comp : Set X := (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport χ
  have hcompS : IsCompact S_comp := by
    have hpre : S_comp = (fun x : X ↦ (u : ℝ)⁻¹ • (x - c)) '' tsupport χ := by
      ext y
      simp only [S_comp, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hy
        exact ⟨c + (u : ℝ) • y, hy, by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ u.property.ne', one_smul]⟩
      · rintro ⟨x, hx, rfl⟩
        simpa [smul_smul, mul_inv_cancel₀ u.property.ne'] using hx
    rw [hpre]
    exact hχ_comp.image ((continuous_id.sub continuous_const).const_smul (u : ℝ)⁻¹)
  have heval_zero_off (q : (N₁.row c).ker) (y : X) (hy : c + (u : ℝ) • y ∉ tsupport χ) :
      evalRem q =ᶠ[𝓝 y] 0 := by
    have hcont : ContinuousAt (fun z : X ↦ c + (u : ℝ) • z) y :=
      (continuous_const.add (continuous_id.const_smul (u : ℝ))).continuousAt
    have hχz' : ∀ᶠ z in 𝓝 y, χ (c + (u : ℝ) • z) = 0 ∧ fderiv ℝ χ (c + (u : ℝ) • z) = 0 := by
      have hop : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
      filter_upwards [hcont.preimage_mem_nhds (hop.mem_nhds hy)] with z hz
      have hloc : χ =ᶠ[𝓝 (c + (u : ℝ) • z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      exact ⟨hloc.eq_of_nhds, by rw [hloc.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)⟩
    filter_upwards [hχz'] with z ⟨h0, hd0⟩
    simp [evalRem, MaterialHaarRoom.slotOrdinaryDoubleKernelRemainder, h0, hd0]
  have heval_supp (q : (N₁.row c).ker) : tsupport (evalRem q) ⊆ S_comp := by
    apply closure_minimal _ hcompS.isClosed
    intro y hy; by_contra hout
    exact hy (heval_zero_off q y hout).eq_of_nhds
  have heval_sm (q : (N₁.row c).ker) : ContDiff ℝ ∞ (evalRem q) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : c + (u : ℝ) • y ∈ Ω
    · have haff_y : ContDiffAt ℝ ∞ (fun z : X ↦ c + (u : ℝ) • z) y :=
        contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ))
      have hχ_y : ContDiffAt ℝ ∞ (fun z ↦ (χ (c + (u : ℝ) • z) : ℂ)) y :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y (hχ_sm.contDiffAt.comp y haff_y)
      have hdχ_y : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ χ (c + (u : ℝ) • z)) y :=
        (hχ_sm.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt.comp y haff_y
      have hproj_y : ContDiffAt ℝ ∞ (fun z : X ↦ proj (c + (u : ℝ) • z) q.val) y :=
        ContDiffAt.comp (g := fun x : X ↦ proj x q.val) (f := fun z : X ↦ c + (u : ℝ) • z) y
          ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply (contDiffAt_const (c := q.val))) haff_y
      have hrem_y (s : ℝ) (hs : |s| ≤ 1) (f : SchwartzMap X ℂ) :
          ContDiffAt ℝ ∞ (fun z ↦ ordinaryOffsetRemainder u 2 c
            (P.slotOrdinaryOffsetSymbols j_slot c t q s).1
            (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1
            (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2 f z) y := by
        obtain ⟨hs1, hs2, hs3⟩ := hsym_sm q s hs
        unfold ordinaryOffsetRemainder materialFirstDifference materialSecondDifference
        have hA' := (hs1.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun z : X ↦ c + (u : ℝ) • z) y haff_y
        have hD' (i : Fin n) := ((hs2 i).contDiffAt (opΩ.mem_nhds hy)).comp (f := fun z : X ↦ c + (u : ℝ) • z) y haff_y
        have hG' := (hs3.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun z : X ↦ c + (u : ℝ) • z) y haff_y
        refine (contDiffAt_const (c := (u : ℂ))).mul
          (((((contDiffAt_const (c := Complex.I * ((2 : ℝ) : ℂ))).mul
            (((hA'.sub (contDiffAt_const (c := (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 c))).sub
              ((fderiv ℝ (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 c).contDiff.contDiffAt.const_smul (u : ℝ))).const_smul
              (((u : ℝ)⁻¹) ^ 2))).mul f.smooth'.contDiffAt).add
          (ContDiffAt.sum fun i _ ↦
            (((hD' i).sub (contDiffAt_const (c := (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1 i c))).const_smul
              ((u : ℝ)⁻¹)).mul
            (((f.smooth'.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
              (contDiff_const (c := axisₛ i))).contDiffAt))).add
          (hG'.mul f.smooth'.contDiffAt))
      have hcut_y (s : ℝ) : ContDiffAt ℝ ∞ (fun z ↦
          (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 0) (proj (c + (u : ℝ) • z) q.val) : ℂ) +
          Complex.I * (s : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 1) (proj (c + (u : ℝ) • z) q.val) : ℂ)) y := by
        have h1 (i : Fin 2) : ContDiffAt ℝ ∞ (fun z ↦
            (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β i) (proj (c + (u : ℝ) • z) q.val) : ℂ)) y := by
          have hvec : ContDiffAt ℝ ∞ (fun z ↦ contractionKernelCovectorOperator N₁.stress.toLinearMap (β i) (proj (c + (u : ℝ) • z) q.val)) y :=
            (contractionKernelCovectorOperator N₁.stress.toLinearMap (β i)).contDiff.contDiffAt.comp y hproj_y
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (hdχ_y.clm_apply hvec)
        exact (h1 0).add ((contDiffAt_const (c := Complex.I * (s : ℂ))).mul (h1 1))
      have hcomp_y (h_cov : SchwartzMap X (StrongDual ℝ X)) :
          ContDiffAt ℝ ∞ (fun z ↦
            let x := c + (u : ℝ) • z
            let e_h := fun w ↦ (InnerProductSpace.toDual ℝ X).symm (h_cov ((u : ℝ)⁻¹ • (w - c)))
            (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (h_cov z) (proj x q.val - q.val) : ℂ) +
              (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) e_h x (proj x q.val) : ℂ) +
                (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h_cov z) (proj x q.val) : ℂ))) y := by
        let e_h := fun w : X ↦ (InnerProductSpace.toDual ℝ X).symm (h_cov ((u : ℝ)⁻¹ • (w - c)))
        have he_sm : ContDiff ℝ ∞ e_h :=
          (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
            (h_cov.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul (u : ℝ)⁻¹))
        have hhs : ContDiffOn ℝ ∞ (homogeneousStress j_st (F₁ ∘ (chart.symm : X → M)) e_h) Ω :=
          homogeneousStress_smooth j_st _ e_h opΩ geoRef.smooth geoRef.immersion he_sm.contDiffOn
        have hhs' : ContDiffOn ℝ ∞ (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) e_h) Ω := by
          rw [hstress]; exact hhs
        have hterm1 : ContDiffAt ℝ ∞ (fun z ↦
            (mixedStressCovector N₁.stress ξ (h_cov z) (proj (c + (u : ℝ) • z) q.val - q.val) : ℂ)) y := by
          have hop := (contractionKernelCovectorOperator N₁.stress.toLinearMap).contDiff.contDiffAt.comp y h_cov.smooth'.contDiffAt
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp y
            (ξ.contDiff.contDiffAt.comp y (hop.clm_apply (hproj_y.sub (contDiffAt_const (c := q.val)))))
        have hterm2 : ContDiffAt ℝ ∞ (fun z ↦
            (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) e_h (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q.val) : ℂ)) y :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp y
            (((hhs'.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun z : X ↦ c + (u : ℝ) • z) y haff_y).clm_apply hproj_y)
        have hterm3 : ContDiffAt ℝ ∞ (fun z ↦
            (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z) (proj (c + (u : ℝ) • z) q.val) : ℂ)) y := by
          have hop := (contractionKernelCovectorOperator N₁.stress.toLinearMap).contDiff.contDiffAt.comp y h_cov.smooth'.contDiffAt
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (hdχ_y.clm_apply (hop.clm_apply hproj_y))
        exact ((hχ_y.mul (contDiffAt_const (c := Complex.I * 2))).mul hterm1).add
          ((contDiffAt_const (c := (u : ℂ) ^ 2)).mul ((hχ_y.mul hterm2).add hterm3))
      let F1A : X → ℂ := fun z ↦ (χ (c + (u : ℝ) • z) : ℂ) * ordinaryOffsetRemainder u 2 c
        (P.slotOrdinaryOffsetSymbols j_slot c t q 1).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q 1).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t q 1).2.2 A z
      let F1B : X → ℂ := fun z ↦ (χ (c + (u : ℝ) • z) : ℂ) * ordinaryOffsetRemainder u 2 c
        (P.slotOrdinaryOffsetSymbols j_slot c t q (-1)).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q (-1)).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t q (-1)).2.2 B z
      let F2A : X → ℂ := fun z ↦ (u : ℂ) * (A z *
        ((mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 0) (proj (c + (u : ℝ) • z) q.val) : ℂ) +
          Complex.I * ((1 : ℝ) : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 1) (proj (c + (u : ℝ) • z) q.val) : ℂ)))
      let F2B : X → ℂ := fun z ↦ (u : ℂ) * (B z *
        ((mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 0) (proj (c + (u : ℝ) • z) q.val) : ℂ) +
          Complex.I * ((-1 : ℝ) : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 1) (proj (c + (u : ℝ) • z) q.val) : ℂ)))
      let F3a : X → ℂ := fun z ↦
        let x := c + (u : ℝ) • z
        let e_h := fun w ↦ (InnerProductSpace.toDual ℝ X).symm (a ((u : ℝ)⁻¹ • (w - c)))
        (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (a z) (proj x q.val - q.val) : ℂ) +
          (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) e_h x (proj x q.val) : ℂ) +
            (mixedStressCovector N₁.stress (fderiv ℝ χ x) (a z) (proj x q.val) : ℂ))
      let F3b : X → ℂ := fun z ↦
        let x := c + (u : ℝ) • z
        let e_h := fun w ↦ (InnerProductSpace.toDual ℝ X).symm (b_cov ((u : ℝ)⁻¹ • (w - c)))
        (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (b_cov z) (proj x q.val - q.val) : ℂ) +
          (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) e_h x (proj x q.val) : ℂ) +
            (mixedStressCovector N₁.stress (fderiv ℝ χ x) (b_cov z) (proj x q.val) : ℂ))
      have heq_rem : evalRem q = fun z ↦ -(((F1A z + F1B z) + (F2A z + F2B z)) + (F3a z + Complex.I * F3b z)) := by
        funext z
        simp only [evalRem, MaterialHaarRoom.slotOrdinaryDoubleKernelRemainder, F1A, F1B, F2A, F2B,
          F3a, F3b, hproj_eq, field, pt, ξ, β]
        ring
      rw [heq_rem]
      exact contDiffAt_neg_six_sum
        (hχ_y.mul (hrem_y 1 (by norm_num) A))
        (hχ_y.mul (hrem_y (-1) (by norm_num) B))
        ((contDiffAt_const (c := (u : ℂ))).mul (A.smooth'.contDiffAt.mul (hcut_y 1)))
        ((contDiffAt_const (c := (u : ℂ))).mul (B.smooth'.contDiffAt.mul (hcut_y (-1))))
        (hcomp_y a) (hcomp_y b_cov)
    · exact contDiffAt_const.congr_of_eventuallyEq (heval_zero_off q y fun h ↦ hy (hball (hχ_supp h)))
  obtain ⟨nextBal, hnextEq, hnextSupp, hnextRead⟩ :=
    schwartz_and_reading_of_kernel_eval evalRem heval_lin_add heval_lin_smul heval_sm hcompS heval_supp
  exact ⟨nextBal, hnextEq, hnextSupp, heval_zero_off, hnextRead⟩

private def stepRemainderBound (n J_in : ℕ)
    (K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn M_AB M_ab : ℝ) : ℝ :=
  let C_t1 : ℝ := (2 : ℝ) ^ J_in * Cχ * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ J_in * K_sym *
    (2 ^ (J_in + 2) * (2 * M_AB))
  let C_t2 : ℝ := 2 * (2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj) * M_AB
  let C_t3a : ℝ := 4 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
    ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ) * M_ab))))
  let C_t3b1 : ℝ := 2 * (n : ℝ) * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * M_ab)
  let C_t3b2 : ℝ := 2 * (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)) * M_ab)
  let C_t3c : ℝ := 2 * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ((n : ℝ) * M_ab))
  C_t1 + C_t2 + C_t3a + C_t3b1 + C_t3b2 + C_t3c

private theorem stepRemainderBound_nonneg (n J_in : ℕ)
    {K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn M_AB M_ab : ℝ}
    (hKsym0 : 0 ≤ K_sym) (hCp0 : 0 ≤ C_proj) (hMdrift0 : 0 ≤ M_drift)
    (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ) (hCχ0 : 0 ≤ Cχ)
    (hCmix0 : 0 ≤ C_mix) (hCconn0 : 0 ≤ C_conn) (hMAB0 : 0 ≤ M_AB) (hMab0 : 0 ≤ M_ab) :
    0 ≤ stepRemainderBound n J_in K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn M_AB M_ab := by
  unfold stepRemainderBound
  positivity

private theorem stepRemainderBound_scale (n J_in : ℕ)
    (K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn K_AB K_ab s : ℝ) :
    stepRemainderBound n J_in K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn (K_AB * s) (K_ab * s) =
      stepRemainderBound n J_in K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn K_AB K_ab * s := by
  unfold stepRemainderBound
  ring

set_option maxHeartbeats 1200000 in
omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [BoundarylessManifold IM M] [CompactSpace M] in
private theorem slotOrdinaryDoubleKernelRemainder_contraction
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (hstress : N₁.stress = j_st)
    (j_slot : Fin P.count) (c : X) (t : body (P.sheet j_slot) (P.arity j_slot))
    (J_in : ℕ)
    {K_sym C_proj M_drift B_row I_row freq Bβ cG G₀ Cχ M_AB M_ab : ℝ}
    (hKsym0 : 0 ≤ K_sym) (hCp0 : 0 ≤ C_proj) (hMdrift0 : 0 ≤ M_drift)
    (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hCχ0 : 0 ≤ Cχ)
    (_hMAB0 : 0 ≤ M_AB) (_hMab0 : 0 ≤ M_ab)
    (b bχ u : Pos) (hb1 : (b : ℝ) ≤ 1) (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ) (hu1 : (u : ℝ) ≤ 1)
    {R Δ R₀ R_B F₀ E₀ : ℝ} (hR0 : 0 ≤ R) (hball : closedBall c R ⊆ P.window ∩ chart.target)
    (geoRef : PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
      (P.window ∩ chart.target) (closedBall c R) b Δ (J_in + 1) cG G₀ R₀ R_B F₀ E₀)
    (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
    (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
    (hrow_pos : ∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ closedBall c R, (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i N₁.row z‖ ≤ B_row)
    (hinv_row : ∀ z ∈ closedBall c R, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      (N₁.row z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row)
    (hproj_jet : ForcingJet J_in b (P.window ∩ chart.target) (closedBall c R)
      (fun x ↦ metricKernelProjection (registeredStressCoordinateMetric n) (N₁.row x)) C_proj)
    (hdrift_buy : ∀ (b' : Pos) (Ω' K' : Set X) (B' : X → Stress0 →L[ℝ] CriticalEmbedding.E qDim),
      IsOpen Ω' → Convex ℝ K' → K' ⊆ Ω' → (∀ x ∈ Ω', Surjective (B' x)) →
      ContDiffOn ℝ ∞ B' Ω' →
      (∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ K', (b' : ℝ) ^ i * ‖iteratedFDeriv ℝ i B' z‖ ≤ B_row) →
      (∀ z ∈ K', ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
        (B' z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row) →
      ∀ (c' : X), c' ∈ K' → ∀ (d : ℝ), 0 < d → d ≤ (b' : ℝ) →
      ∀ (χ' : X → ℝ) (bχ' : Pos) (Cχ' : ℝ), ForcingJet J_in bχ' univ univ χ' Cχ' → tsupport χ' ⊆ K' →
      ∀ (L : StrongDual ℝ Stress0) (e : X) (a : SchwartzMap X (StrongDual ℝ X)) (w : ℕ),
        let x := fun Y : X ↦ c' + d • Y
        let P := fun z ↦ metricKernelProjection (registeredStressCoordinateMetric n) (B' z)
        let cost := (2 : ℝ) ^ J_in * ((max 1 (d / (bχ' : ℝ))) ^ J_in * Cχ') *
          (‖L‖ * ((2 : ℝ) ^ J_in * M_drift * (d / (b' : ℝ)) * ‖e‖ * ∑ i ∈ Finset.range (J_in + 1),
            (SchwartzMap.seminorm ℝ w i a + SchwartzMap.seminorm ℝ (w + 1) i a)))
        ∀ (q : (B' c').ker) (Y : X) (k : ℕ), k ≤ J_in →
          ‖Y‖ ^ w * ‖iteratedFDeriv ℝ k
            (fun Z ↦ χ' (x Z) * (L (P (x Z) q.val - q.val) * (a Z e))) Y‖ ≤ cost * ‖q.val‖)
    (hsym_info : ∀ (q : (N₁.row c).ker) (s : ℝ), |s| ≤ 1 →
      ContDiffOn ℝ ∞ (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 (P.window ∩ chart.target) ∧
      (∀ i, ContDiffOn ℝ ∞ ((P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1 i) (P.window ∩ chart.target)) ∧
      ContDiffOn ℝ ∞ (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2 (P.window ∩ chart.target) ∧
      OrdinaryOffsetCoefficientPriceOn (closedBall c R) (b : ℝ) J_in (K_sym * ‖q.val‖)
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2)
    (χ : X → ℝ) (hχ_sm : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet (J_in + 1) bχ univ univ χ Cχ)
    (A B : SchwartzMap X ℂ) (a b_cov : SchwartzMap X (StrongDual ℝ X))
    (hA_sup : ∀ S_box ⊆ Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2),
      (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ M_AB)
    (hB_sup : ∀ S_box ⊆ Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2),
      (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ M_AB)
    (ha_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) a ≤ M_ab)
    (hb_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) b_cov ≤ M_ab)
    (M_ann : ℕ) (R_ann : Pos) (hann : ∀ x ∈ tsupport (fderiv ℝ χ), (R_ann : ℝ) ≤ dist x c)
    (rect_out : Finset (ℕ × ℕ)) (hfst : rect_out.sup Prod.fst + max 1 M_ann ≤ J_in)
    (hsnd : rect_out.sup Prod.snd ≤ J_in) :
    let C_mix : ℝ := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let R_conn : ℝ := (2 : ℝ) ^ J_in * G₀ * slowInverseMajorant cG⁻¹ ((2 : ℝ) ^ J_in * G₀ ^ 2) J_in
    let C_conn : ℝ := ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J_in * R_conn * G₀)
    let ratio : ℝ := max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann)
    ∀ (q : (N₁.row c).ker), ∀ z ∈ rect_out, ∀ Y : X,
      ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2
        (fun y ↦ -P.slotOrdinaryDoubleKernelRemainder j_slot c y t q u A B a b_cov χ) Y‖ ≤
        (stepRemainderBound n J_in K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn M_AB M_ab * ratio) * ‖q.val‖ := by
  intro C_mix R_conn C_conn ratio q z hz Y
  let C_t1 : ℝ := (2 : ℝ) ^ J_in * Cχ * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ J_in * K_sym *
    (2 ^ (J_in + 2) * (2 * M_AB))
  let C_t2 : ℝ := 2 * (2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj) * M_AB
  let C_t3a : ℝ := 4 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
    ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ) * M_ab))))
  let C_t3b1 : ℝ := 2 * (n : ℝ) * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * M_ab)
  let C_t3b2 : ℝ := 2 * (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)) * M_ab)
  let C_t3c : ℝ := 2 * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ((n : ℝ) * M_ab))
  let met := registeredStressCoordinateMetric n
  have hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_positive n
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  let field := P.original j_slot
  let pt := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hproj_eq : ∀ x, metricKernelProjection (N₁.metric x) (N₁.row x) = proj x := fun x ↦ by
    simp only [proj, met, hmet]
  have hproj_sm : ContDiffOn ℝ ∞ proj Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) N₁.row contDiffOn_const
      (N₁.rowSmooth.mono hΩdom) (fun _ _ ↦ hmet_pos) (fun x hx ↦ N₁.onto x (hΩdom hx))
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  have hRconn0 : 0 ≤ R_conn := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) _)
  have hCconn0 : 0 ≤ C_conn := by positivity
  have hrat_b : (u : ℝ) / (b : ℝ) ≤ ratio := le_max_left _ _
  have hrat_χ : ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ ratio := le_max_right _ _
  have hrat0 : 0 ≤ ratio := le_trans (div_nonneg u.property.le b.property.le) hrat_b
  have hp1 : z.1 + 1 ≤ J_in :=
    (Nat.add_le_add_left (le_max_left 1 M_ann) z.1).trans
      ((Nat.add_le_add_right (Finset.le_sup (f := Prod.fst) hz) (max 1 M_ann)).trans hfst)
  have hpM : z.1 + M_ann ≤ J_in :=
    (Nat.add_le_add_left (le_max_right 1 M_ann) z.1).trans
      ((Nat.add_le_add_right (Finset.le_sup (f := Prod.fst) hz) (max 1 M_ann)).trans hfst)
  have hp : z.1 ≤ J_in := by omega
  have hl : z.2 ≤ J_in := (Finset.le_sup (f := Prod.snd) hz).trans hsnd
  have hpow_le : ‖Y‖ ^ z.1 ≤ (1 + ‖Y‖) ^ z.1 :=
    pow_le_pow_left₀ (norm_nonneg Y) (by linarith) z.1
  have h2l : (2 : ℝ) ^ z.2 ≤ (2 : ℝ) ^ J_in := pow_le_pow_right₀ (by norm_num) hl
  have hmax1 : max 1 ((u : ℝ) / (bχ : ℝ)) = 1 :=
    max_eq_left ((div_le_one bχ.property).mpr hubχ)
  have hχ_J : ForcingJet J_in bχ univ univ χ Cχ :=
    ⟨hχ_jet.smooth, hχ_jet.smooth.of_le (by simp), hχ_jet.budget.2.1,
      fun k hk x hx ↦ hχ_jet.budget.2.2 k (hk.trans (Nat.le_succ _)) x hx⟩
  let T1A := fun w ↦ (χ (c + (u : ℝ) • w) : ℂ) * ordinaryOffsetRemainder u 2 c
    (P.slotOrdinaryOffsetSymbols j_slot c t q 1).1
    (P.slotOrdinaryOffsetSymbols j_slot c t q 1).2.1
    (P.slotOrdinaryOffsetSymbols j_slot c t q 1).2.2 A w
  let T1B := fun w ↦ (χ (c + (u : ℝ) • w) : ℂ) * ordinaryOffsetRemainder u 2 c
    (P.slotOrdinaryOffsetSymbols j_slot c t q (-1)).1
    (P.slotOrdinaryOffsetSymbols j_slot c t q (-1)).2.1
    (P.slotOrdinaryOffsetSymbols j_slot c t q (-1)).2.2 B w
  let cutFn := fun (s : ℝ) (x : X) ↦
    (mixedStressCovector j_st (fderiv ℝ χ x) (β 0) (proj x q.val) : ℂ) +
      Complex.I * (s : ℂ) * (mixedStressCovector j_st (fderiv ℝ χ x) (β 1) (proj x q.val) : ℂ)
  let T2A := fun w ↦ (u : ℂ) * (A w * cutFn 1 (c + (u : ℝ) • w))
  let T2B := fun w ↦ (u : ℂ) * (B w * cutFn (-1) (c + (u : ℝ) • w))
  let T3_drift := fun (h_c : SchwartzMap X (StrongDual ℝ X)) (w : X) ↦
    (χ (c + (u : ℝ) • w) : ℂ) * (Complex.I * 2) *
      (mixedStressCovector j_st ξ (h_c w) (proj (c + (u : ℝ) • w) q.val - q.val) : ℂ)
  let T3_rest := fun (h_c : SchwartzMap X (StrongDual ℝ X)) (w : X) ↦
    (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • w) : ℂ) *
      (homogeneousStress j_st (F₁ ∘ (chart.symm : X → M))
        (fun x ↦ (InnerProductSpace.toDual ℝ X).symm (h_c ((u : ℝ)⁻¹ • (x - c))))
        (c + (u : ℝ) • w) (proj (c + (u : ℝ) • w) q.val) : ℂ) +
      (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • w)) (h_c w)
        (proj (c + (u : ℝ) • w) q.val) : ℂ))
  have hsplit : (fun y ↦ -P.slotOrdinaryDoubleKernelRemainder j_slot c y t q u A B a b_cov χ) = fun w ↦
      -(((T1A w + T1B w) + (T2A w + T2B w)) +
        ((T3_drift a w + T3_rest a w) +
          (Complex.I * T3_drift b_cov w + Complex.I * T3_rest b_cov w))) := by
    funext w
    simp only [MaterialHaarRoom.slotOrdinaryDoubleKernelRemainder, T1A, T1B, T2A, T2B,
      T3_drift, T3_rest, cutFn, hproj_eq, hstress, field, pt, ξ, β]
    ring
  have hb_T1 : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1A Y‖ + ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1B Y‖ ≤
      C_t1 * ratio * ‖q.val‖ := by
    obtain ⟨hs1p, hs2p, hs3p, hprp⟩ := hsym_info q 1 (by norm_num)
    obtain ⟨hs1n, hs2n, hs3n, hprn⟩ := hsym_info q (-1) (by norm_num)
    have h1 := (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans
      (local_ordinaryOffsetRemainder_cut_bound opΩ c hball u b u.property hub hb1 J_in
        (K_sym * ‖q.val‖) (by positivity) _ _ _ hs1p hs2p hs3p hprp χ bχ Cχ hχ_J hχ_supp A hp hl Y)
    have h2 := (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans
      (local_ordinaryOffsetRemainder_cut_bound opΩ c hball u b u.property hub hb1 J_in
        (K_sym * ‖q.val‖) (by positivity) _ _ _ hs1n hs2n hs3n hprn χ bχ Cχ hχ_J hχ_supp B hp hl Y)
    rw [hmax1, one_pow, one_mul] at h1 h2
    have hu0 : 0 < (u : ℝ) := u.property
    have hb0 : 0 < (b : ℝ) := b.property
    have hrecA0 : 0 ≤ ordinarySchwartzRectangle n J_in A :=
      mul_nonneg (by positivity) (apply_nonneg _ _)
    have hrecB0 : 0 ≤ ordinarySchwartzRectangle n J_in B :=
      mul_nonneg (by positivity) (apply_nonneg _ _)
    have hrecA : ordinarySchwartzRectangle n J_in A ≤ 2 ^ (J_in + 2) * M_AB :=
      mul_le_mul_of_nonneg_left (hA_sup (Finset.Iic (J_in + 2, J_in + 1)) Finset.subset_union_left) (by positivity)
    have hrecB : ordinarySchwartzRectangle n J_in B ≤ 2 ^ (J_in + 2) * M_AB :=
      mul_le_mul_of_nonneg_left (hB_sup (Finset.Iic (J_in + 2, J_in + 1)) Finset.subset_union_left) (by positivity)
    have h1' : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1A Y‖ ≤
        (2 : ℝ) ^ J_in * Cχ * (ratio * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ J_in * (K_sym * ‖q.val‖) *
          (2 ^ (J_in + 2) * M_AB)) :=
      h1.trans (by gcongr)
    have h2' : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1B Y‖ ≤
        (2 : ℝ) ^ J_in * Cχ * (ratio * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ J_in * (K_sym * ‖q.val‖) *
          (2 ^ (J_in + 2) * M_AB)) :=
      h2.trans (by gcongr)
    calc
      ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1A Y‖ + ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1B Y‖
        ≤ _ := add_le_add h1' h2'
      _ = C_t1 * ratio * ‖q.val‖ := by dsimp only [C_t1]; ring
  have hb_T2 : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2A Y‖ + ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2B Y‖ ≤
      C_t2 * ratio * ‖q.val‖ := by
    have h1 := cut_column_eval_bound_annulus (p := z.1) opΩ c hball j_st proj J_in b bχ u hub hubχ
      hCp0 hCχ0 hβ0 hproj_jet χ hχ_supp hχ_jet M_ann R_ann hann β hβ A 1 (by norm_num) q.val hl Y
    have h2 := cut_column_eval_bound_annulus (p := z.1) opΩ c hball j_st proj J_in b bχ u hub hubχ
      hCp0 hCχ0 hβ0 hproj_jet χ hχ_supp hχ_jet M_ann R_ann hann β hβ B (-1) (by norm_num) q.val hl Y
    have hsub_pl : Finset.Iic (z.1 + M_ann, z.2) ⊆
        Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2) :=
      (Finset.Iic_subset_Iic.mpr (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩)).trans Finset.subset_union_left
    have hAs := hA_sup (Finset.Iic (z.1 + M_ann, z.2)) hsub_pl
    have hBs := hB_sup (Finset.Iic (z.1 + M_ann, z.2)) hsub_pl
    have h1' : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2A Y‖ ≤
        ratio * ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
          ‖q.val‖ * M_AB :=
      h1.trans (by gcongr)
    have h2' : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2B Y‖ ≤
        ratio * ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
          ‖q.val‖ * M_AB :=
      h2.trans (by gcongr)
    calc
      ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2A Y‖ + ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2B Y‖
        ≤ _ := add_le_add h1' h2'
      _ = C_t2 * ratio * ‖q.val‖ := by dsimp only [C_t2]; ring
  have hb_T3a (h_c : SchwartzMap X (StrongDual ℝ X))
      (h_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c ≤ M_ab) :
      ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (T3_drift h_c) Y‖ ≤
        (C_t3a / 2) * ratio * ‖q.val‖ := by
    have h1 := complement_drift_eval_bound opΩ c hR0 hball j_st met hmet_pos N₁.row
      (N₁.rowSmooth.mono hΩdom) (fun x hx ↦ N₁.onto x (hΩdom hx)) b bχ u hub hubχ
      hCχ0 hf0 hMdrift0 hrow_pos hinv_row hdrift_buy χ hχ_supp hχ_J ξ hξ h_c q hp1 hl Y
    refine h1.trans ?_
    have h2 : ((u : ℝ) / (b : ℝ)) *
        (2 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
          ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ)))))) * ‖q.val‖ *
        ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c ≤
      ratio * (2 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
          ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ)))))) * ‖q.val‖ * M_ab := by gcongr
    exact h2.trans_eq (by dsimp only [C_t3a]; ring)
  have hb_T3bc (h_c : SchwartzMap X (StrongDual ℝ X))
      (h_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c ≤ M_ab) :
      ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (T3_rest h_c) Y‖ ≤
        ((C_t3b1 + C_t3b2 + C_t3c) / 2) * ratio * ‖q.val‖ := by
    have h1 := complement_stress_and_cut_eval_bound opΩ c hball j_st (F₁ ∘ (chart.symm : X → M))
      proj J_in b bχ u hb1 hub hubχ hu1 hCp0 hCχ0 hcG hG₀ geoRef hproj_jet χ hχ_supp hχ_jet
      M_ann R_ann hann h_c q.val hpM hl Y
    refine h1.trans ?_
    have h2 :
        ((u : ℝ) / (b : ℝ)) *
          ((n : ℝ) * ((2 : ℝ) ^ z.2 * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj))) +
           (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ z.2 * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)))) * ‖q.val‖ *
          ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c +
        (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) *
          ((2 : ℝ) ^ z.2 * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q.val‖ *
          ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c ≤
        ratio *
          ((n : ℝ) * ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj))) +
           (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)))) * ‖q.val‖ * M_ab +
        ratio *
          ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q.val‖ * M_ab := by gcongr
    exact h2.trans_eq (by dsimp only [C_t3b1, C_t3b2, C_t3c]; ring)
  have hsm_piece (g_fn : X → ℂ) (h_in : c + (u : ℝ) • Y ∈ Ω → ContDiffAt ℝ ∞ g_fn Y)
      (h_off : c + (u : ℝ) • Y ∉ tsupport χ → g_fn =ᶠ[𝓝 Y] 0) : ContDiffAt ℝ ∞ g_fn Y := by
    by_cases hy : c + (u : ℝ) • Y ∈ Ω
    · exact h_in hy
    · exact contDiffAt_const.congr_of_eventuallyEq (h_off fun h ↦ hy (hball (hχ_supp h)))
  have hχ0_off (hnot : c + (u : ℝ) • Y ∉ tsupport χ) :
      ∀ᶠ w in 𝓝 Y, χ (c + (u : ℝ) • w) = 0 ∧ fderiv ℝ χ (c + (u : ℝ) • w) = 0 := by
    have hop : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
    filter_upwards [((continuous_const.add (continuous_id.const_smul (u : ℝ))).continuousAt).preimage_mem_nhds
      (hop.mem_nhds hnot)] with w hw
    have hloc : χ =ᶠ[𝓝 (c + (u : ℝ) • w)] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
    exact ⟨hloc.eq_of_nhds, by rw [hloc.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)⟩
  have haff_Y : ContDiffAt ℝ ∞ (fun w : X ↦ c + (u : ℝ) • w) Y :=
    contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ))
  have hχ_Y : ContDiffAt ℝ ∞ (fun w ↦ (χ (c + (u : ℝ) • w) : ℂ)) Y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp Y (hχ_sm.contDiffAt.comp Y haff_Y)
  have hdχ_Y : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ χ (c + (u : ℝ) • w)) Y :=
    (hχ_sm.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt.comp Y haff_Y
  have hsm_T1 (s : ℝ) (hs : |s| ≤ 1) (f : SchwartzMap X ℂ) :
      ContDiffAt ℝ ∞ (fun w ↦ (χ (c + (u : ℝ) • w) : ℂ) * ordinaryOffsetRemainder u 2 c
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2 f w) Y :=
    hsm_piece _ (fun hy ↦ by
      obtain ⟨hs1, hs2, hs3, _⟩ := hsym_info q s hs
      unfold ordinaryOffsetRemainder materialFirstDifference materialSecondDifference
      have hA' := (hs1.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun w : X ↦ c + (u : ℝ) • w) Y haff_Y
      have hD' (i : Fin n) := ((hs2 i).contDiffAt (opΩ.mem_nhds hy)).comp (f := fun w : X ↦ c + (u : ℝ) • w) Y haff_Y
      have hG' := (hs3.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun w : X ↦ c + (u : ℝ) • w) Y haff_Y
      exact hχ_Y.mul ((contDiffAt_const (c := (u : ℂ))).mul
        (((((contDiffAt_const (c := Complex.I * ((2 : ℝ) : ℂ))).mul
          (((hA'.sub (contDiffAt_const (c := (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 c))).sub
            ((fderiv ℝ (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 c).contDiff.contDiffAt.const_smul (u : ℝ))).const_smul
            (((u : ℝ)⁻¹) ^ 2))).mul f.smooth'.contDiffAt).add
        (ContDiffAt.sum fun i _ ↦
          (((hD' i).sub (contDiffAt_const (c := (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1 i c))).const_smul
            ((u : ℝ)⁻¹)).mul
          (((f.smooth'.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
            (contDiff_const (c := axisₛ i))).contDiffAt))).add
        (hG'.mul f.smooth'.contDiffAt))))
      (fun hnot ↦ by filter_upwards [hχ0_off hnot] with w hw; simp [hw.1])
  have hsm_T2 (s : ℝ) (f : SchwartzMap X ℂ) :
      ContDiffAt ℝ ∞ (fun w ↦ (u : ℂ) * (f w * cutFn s (c + (u : ℝ) • w))) Y :=
    hsm_piece _ (fun hy ↦ by
      have hproj_Y : ContDiffAt ℝ ∞ (fun w : X ↦ proj (c + (u : ℝ) • w) q.val) Y :=
        ContDiffAt.comp (g := fun x : X ↦ proj x q.val) (f := fun w : X ↦ c + (u : ℝ) • w) Y
          ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply (contDiffAt_const (c := q.val))) haff_Y
      have h1 (i : Fin 2) : ContDiffAt ℝ ∞ (fun w ↦
          (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • w)) (β i) (proj (c + (u : ℝ) • w) q.val) : ℂ)) Y :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp Y
          (hdχ_Y.clm_apply ((contractionKernelCovectorOperator j_st.toLinearMap (β i)).contDiff.contDiffAt.comp Y hproj_Y))
      exact (contDiffAt_const (c := (u : ℂ))).mul
        (f.smooth'.contDiffAt.mul ((h1 0).add ((contDiffAt_const (c := Complex.I * (s : ℂ))).mul (h1 1)))))
      (fun hnot ↦ by filter_upwards [hχ0_off hnot] with w hw; simp [cutFn, hw.2])
  have hsm_T3d (h_c : SchwartzMap X (StrongDual ℝ X)) : ContDiffAt ℝ ∞ (T3_drift h_c) Y :=
    hsm_piece _ (fun hy ↦ by
      have hproj_Y : ContDiffAt ℝ ∞ (fun w : X ↦ proj (c + (u : ℝ) • w) q.val) Y :=
        ContDiffAt.comp (g := fun x : X ↦ proj x q.val) (f := fun w : X ↦ c + (u : ℝ) • w) Y
          ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply (contDiffAt_const (c := q.val))) haff_Y
      have hop := (contractionKernelCovectorOperator j_st.toLinearMap).contDiff.contDiffAt.comp Y h_c.smooth'.contDiffAt
      exact (hχ_Y.mul (contDiffAt_const (c := Complex.I * 2))).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp Y
          (ξ.contDiff.contDiffAt.comp Y (hop.clm_apply (hproj_Y.sub (contDiffAt_const (c := q.val)))))))
      (fun hnot ↦ by filter_upwards [hχ0_off hnot] with w hw; simp [T3_drift, hw.1])
  have hsm_T3r (h_c : SchwartzMap X (StrongDual ℝ X)) : ContDiffAt ℝ ∞ (T3_rest h_c) Y :=
    hsm_piece _ (fun hy ↦ by
      have hproj_Y : ContDiffAt ℝ ∞ (fun w : X ↦ proj (c + (u : ℝ) • w) q.val) Y :=
        ContDiffAt.comp (g := fun x : X ↦ proj x q.val) (f := fun w : X ↦ c + (u : ℝ) • w) Y
          ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply (contDiffAt_const (c := q.val))) haff_Y
      let e_h := fun w : X ↦ (InnerProductSpace.toDual ℝ X).symm (h_c ((u : ℝ)⁻¹ • (w - c)))
      have he_sm : ContDiff ℝ ∞ e_h :=
        (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
          (h_c.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul (u : ℝ)⁻¹))
      have hhs : ContDiffOn ℝ ∞ (homogeneousStress j_st (F₁ ∘ (chart.symm : X → M)) e_h) Ω :=
        homogeneousStress_smooth j_st _ e_h opΩ geoRef.smooth geoRef.immersion he_sm.contDiffOn
      have hop := (contractionKernelCovectorOperator j_st.toLinearMap).contDiff.contDiffAt.comp Y h_c.smooth'.contDiffAt
      exact (contDiffAt_const (c := (u : ℂ) ^ 2)).mul
        ((hχ_Y.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp Y
          (((hhs.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun w : X ↦ c + (u : ℝ) • w) Y haff_Y).clm_apply hproj_Y))).add
        (Complex.ofRealCLM.contDiff.contDiffAt.comp Y (hdχ_Y.clm_apply (hop.clm_apply hproj_Y)))))
      (fun hnot ↦ by filter_upwards [hχ0_off hnot] with w hw; simp [T3_rest, hw.1, hw.2])
  have htri :
      ‖iteratedFDeriv ℝ z.2 (fun y ↦ -P.slotOrdinaryDoubleKernelRemainder j_slot c y t q u A B a b_cov χ) Y‖ ≤
      ‖iteratedFDeriv ℝ z.2 T1A Y‖ + ‖iteratedFDeriv ℝ z.2 T1B Y‖ +
      ‖iteratedFDeriv ℝ z.2 T2A Y‖ + ‖iteratedFDeriv ℝ z.2 T2B Y‖ +
      ‖iteratedFDeriv ℝ z.2 (T3_drift a) Y‖ + ‖iteratedFDeriv ℝ z.2 (T3_rest a) Y‖ +
      ‖iteratedFDeriv ℝ z.2 (T3_drift b_cov) Y‖ + ‖iteratedFDeriv ℝ z.2 (T3_rest b_cov) Y‖ := by
    rw [hsplit]
    exact norm_iteratedFDeriv_neg_eight_sum_le
      (hsm_T1 1 (by norm_num) A) (hsm_T1 (-1) (by norm_num) B)
      (hsm_T2 1 A) (hsm_T2 (-1) B)
      (hsm_T3d a) (hsm_T3r a) (hsm_T3d b_cov) (hsm_T3r b_cov)
  have hmul_tri := mul_le_mul_of_nonneg_left htri (pow_nonneg (norm_nonneg Y) z.1)
  have h3da := hb_T3a a ha_sup
  have h3db := hb_T3a b_cov hb_sup
  have h3ra := hb_T3bc a ha_sup
  have h3rb := hb_T3bc b_cov hb_sup
  change _ ≤ ((C_t1 + C_t2 + C_t3a + C_t3b1 + C_t3b2 + C_t3c) * ratio) * ‖q.val‖
  linarith

private theorem schwartz_clm_re_im_seminorm_of_eval_bound
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (F : SchwartzMap X (K →L[ℝ] ℂ)) (p l : ℕ) (M_bd : ℝ) (hM0 : 0 ≤ M_bd)
    (hbd : ∀ q : K, ∀ y : X, ‖y‖ ^ p * ‖iteratedFDeriv ℝ l (fun w ↦ F w q) y‖ ≤ M_bd * ‖q‖) :
    let reCLM : (K →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ K :=
      (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
    let imCLM : (K →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ K :=
      (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
    SchwartzMap.seminorm ℝ p l (SchwartzMap.postcompCLM reCLM F) ≤
        max 1 (Module.finrank ℝ K : ℝ) * M_bd ∧
    SchwartzMap.seminorm ℝ p l (SchwartzMap.postcompCLM imCLM F) ≤
        max 1 (Module.finrank ℝ K : ℝ) * M_bd := by
  intro reCLM imCLM
  have hre_norm : ‖reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro q; change ‖(L q).re‖ ≤ ‖L‖ * ‖q‖
    rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (L.le_opNorm q)
  have him_norm : ‖imCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro q; change ‖(L q).im‖ ≤ ‖L‖ * ‖q‖
    rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (L.le_opNorm q)
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let attach_K : Fin (Module.finrank ℝ K) → ℂ →L[ℝ] (K →L[ℝ] ℂ) := fun i ↦
    let dual_i : StrongDual ℝ K := InnerProductSpace.toDual ℝ K (bK i)
    let lin : ℂ →ₗ[ℝ] (K →L[ℝ] ℂ) := {
      toFun := fun w ↦ dual_i.smulRight w
      map_add' := fun w₁ w₂ ↦ by ext q; simp [smul_add]
      map_smul' := fun r w ↦ by ext q; simp [Complex.real_smul]; ring }
    { toLinearMap := lin
      cont := LinearMap.continuous_of_finiteDimensional lin }
  have hF_exp : (F : X → K →L[ℝ] ℂ) = fun w ↦ ∑ i, attach_K i (F w (bK i)) := by
    funext w; ext q
    have hq := (bK.sum_repr' q).symm
    conv_lhs => rw [hq, map_sum]
    simp only [sum_apply, attach_K, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (inner ℝ (bK i) q) • F w (bK i) = (InnerProductSpace.toDual ℝ K (bK i) q) • F w (bK i)
    rw [InnerProductSpace.toDual_apply_apply]
  have hF_sm_i (i : Fin (Module.finrank ℝ K)) : ContDiff ℝ ∞ (fun w ↦ F w (bK i)) :=
    (ContinuousLinearMap.apply ℝ ℂ (bK i)).contDiff.comp F.smooth'
  have hF_op (y : X) :
      ‖y‖ ^ p * ‖iteratedFDeriv ℝ l (F : X → K →L[ℝ] ℂ) y‖ ≤
        max 1 (Module.finrank ℝ K : ℝ) * M_bd := by
    have hF_sum : iteratedFDeriv ℝ l (fun w ↦ ∑ i, attach_K i (F w (bK i))) y =
        ∑ i, iteratedFDeriv ℝ l (fun w ↦ attach_K i (F w (bK i))) y :=
      iteratedFDeriv_fun_sum_apply fun i _ ↦
        ((attach_K i).contDiff.comp (hF_sm_i i)).contDiffAt.of_le (by simp)
    rw [hF_exp, hF_sum]
    calc
      ‖y‖ ^ p * ‖∑ i, iteratedFDeriv ℝ l (fun w ↦ attach_K i (F w (bK i))) y‖
        ≤ ∑ i, ‖y‖ ^ p * ‖iteratedFDeriv ℝ l (fun w ↦ attach_K i (F w (bK i))) y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ _i : Fin (Module.finrank ℝ K), M_bd := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hat_n : ‖attach_K i‖ ≤ 1 := by
            apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            intro w; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w); intro q
            change ‖(inner ℝ (bK i) q) • w‖ ≤ ‖w‖ * ‖q‖
            rw [norm_smul, mul_comm ‖w‖]
            exact mul_le_mul_of_nonneg_right
              ((norm_inner_le_norm (bK i) q).trans (by rw [bK.orthonormal.1 i, one_mul])) (norm_nonneg w)
          have hc := (attach_K i).norm_iteratedFDeriv_comp_left ((hF_sm_i i).contDiffAt.of_le (by simp))
            (x := y) (n := l) le_rfl
          have h1 := hbd (bK i) y
          rw [bK.orthonormal.1 i, mul_one] at h1
          exact (mul_le_mul_of_nonneg_left (hc.trans (mul_le_of_le_one_left (norm_nonneg _) hat_n))
            (pow_nonneg (norm_nonneg _) _)).trans h1
      _ = (Module.finrank ℝ K : ℝ) * M_bd := by simp
      _ ≤ max 1 (Module.finrank ℝ K : ℝ) * M_bd :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hM0
  have hmax0 : 0 ≤ max 1 (Module.finrank ℝ K : ℝ) := zero_le_one.trans (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · apply SchwartzMap.seminorm_le_bound ℝ p l _ (mul_nonneg hmax0 hM0)
    intro y
    have hcomp := reCLM.norm_iteratedFDeriv_comp_left (F.smooth'.contDiffAt.of_le (by simp))
      (x := y) (n := l) le_rfl
    exact (mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) hre_norm))
      (pow_nonneg (norm_nonneg _) _)).trans (hF_op y)
  · apply SchwartzMap.seminorm_le_bound ℝ p l _ (mul_nonneg hmax0 hM0)
    intro y
    have hcomp := imCLM.norm_iteratedFDeriv_comp_left (F.smooth'.contDiffAt.of_le (by simp))
      (x := y) (n := l) le_rfl
    exact (mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) him_norm))
      (pow_nonneg (norm_nonneg _) _)).trans (hF_op y)

private theorem ab_of_kernel_action_abstract
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (hfinrank_K : Module.finrank ℝ K = n)
    (J_in : ℕ) {rect_in : Finset (ℕ × ℕ)} (hrect_sub : Finset.Iic (J_in, J_in + 1) ⊆ rect_in)
    (tests : Fin 2 → K) (src G_act : SchwartzMap X (K →L[ℝ] ℂ))
    (M₀ : StrongDual ℝ X →L[ℝ] StrongDual ℝ K)
    (T_comp : StrongDual ℝ K →L[ℝ] StrongDual ℝ X)
    (B_comp : ℝ) (hBc0 : 0 ≤ B_comp)
    (hT_spec : ∀ r : StrongDual ℝ K, (∀ i : Fin 2, r (tests i) = 0) ↔ M₀ (T_comp r) = r)
    (hT_norm : ∀ r : StrongDual ℝ K, ‖T_comp r‖ ≤ B_comp * ‖r‖)
    (hG_tests : ∀ (i : Fin 2) (y : X), G_act y (tests i) = src y (tests i))
    {V ε M_act : ℝ} (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hMact0 : 0 ≤ M_act)
    (hread : RegisteredFineReading rect_in tests src V)
    (hG_eval : ∀ (z : ℕ × ℕ), z ∈ Finset.Iic (J_in, J_in + 1) → ∀ (q : K) (y : X),
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ G_act w q) y‖ ≤ M_act * ε⁻¹ * V * ‖q‖) :
    let K_ab_val : ℝ := (1 / 2 : ℝ) * B_comp * (1 + max 1 (n : ℝ) * M_act)
    ∃ (a b_cov : SchwartzMap X (StrongDual ℝ X)),
      (∀ y (q : K),
        G_act y q + Complex.I * 2 * ((M₀ (a y) q : ℂ) + Complex.I * (M₀ (b_cov y) q : ℂ)) = src y q) ∧
      (∀ z ∈ Finset.Iic (J_in, J_in + 1),
        SchwartzMap.seminorm ℝ z.1 z.2 a ≤ K_ab_val * ε⁻¹ * V ∧
        SchwartzMap.seminorm ℝ z.1 z.2 b_cov ≤ K_ab_val * ε⁻¹ * V) ∧
      (((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) a ≤
        K_ab_val * ε⁻¹ * V) ∧
      (((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) b_cov ≤
        K_ab_val * ε⁻¹ * V) := by
  intro K_ab_val
  have hV0 : 0 ≤ V := hread.1
  have hεinv0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε_pos.le
  have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε1
  let reCLM : (K →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ K :=
    (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
  let imCLM : (K →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ K :=
    (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
  let er := SchwartzMap.postcompCLM reCLM src - SchwartzMap.postcompCLM reCLM G_act
  let ei := SchwartzMap.postcompCLM imCLM src - SchwartzMap.postcompCLM imCLM G_act
  have her_zero (y : X) (i : Fin 2) : er y (tests i) = 0 := by
    change (src y (tests i)).re - (G_act y (tests i)).re = 0
    rw [hG_tests i y, sub_self]
  have hei_zero (y : X) (i : Fin 2) : ei y (tests i) = 0 := by
    change (src y (tests i)).im - (G_act y (tests i)).im = 0
    rw [hG_tests i y, sub_self]
  let a : SchwartzMap X (StrongDual ℝ X) := (1 / 2 : ℝ) • SchwartzMap.postcompCLM T_comp ei
  let b_cov : SchwartzMap X (StrongDual ℝ X) := (-(1 / 2 : ℝ)) • SchwartzMap.postcompCLM T_comp er
  have hall_solved (y : X) (q : K) :
      G_act y q + Complex.I * 2 * ((M₀ (a y) q : ℂ) + Complex.I * (M₀ (b_cov y) q : ℂ)) = src y q := by
    have hM_a : M₀ (a y) = (1 / 2 : ℝ) • ei y := by
      change M₀ ((1 / 2 : ℝ) • T_comp (ei y)) = _
      rw [map_smul, (hT_spec (ei y)).mp (hei_zero y)]
    have hM_b : M₀ (b_cov y) = (-(1 / 2 : ℝ)) • er y := by
      change M₀ ((-(1 / 2 : ℝ)) • T_comp (er y)) = _
      rw [map_smul, (hT_spec (er y)).mp (her_zero y)]
    have hMaq : M₀ (a y) q = (1 / 2 : ℝ) * ((src y q).im - (G_act y q).im) := by rw [hM_a]; rfl
    have hMbq : M₀ (b_cov y) q = -(1 / 2 : ℝ) * ((src y q).re - (G_act y q).re) := by rw [hM_b]; rfl
    rw [hMaq, hMbq]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] <;>
      ring
  have hre_norm : ‖reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro q; change ‖(L q).re‖ ≤ ‖L‖ * ‖q‖
    rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (L.le_opNorm q)
  have him_norm : ‖imCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro q; change ‖(L q).im‖ ≤ ‖L‖ * ‖q‖
    rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (L.le_opNorm q)
  have hab_box (z : ℕ × ℕ) (hz : z ∈ Finset.Iic (J_in, J_in + 1)) :
      SchwartzMap.seminorm ℝ z.1 z.2 a ≤ K_ab_val * ε⁻¹ * V ∧
      SchwartzMap.seminorm ℝ z.1 z.2 b_cov ≤ K_ab_val * ε⁻¹ * V := by
    have hz_in : z ∈ rect_in := hrect_sub hz
    have hG_sem := schwartz_clm_re_im_seminorm_of_eval_bound G_act z.1 z.2 (M_act * ε⁻¹ * V)
      (by positivity) (hG_eval z hz)
    rw [hfinrank_K] at hG_sem
    have hsrc_re : SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM reCLM src) ≤ 1 * ε⁻¹ * V := by
      have h1 := (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ K))
        (x := SchwartzMap.postcompCLM reCLM src) hz_in).trans hread.2.2.1
      calc
        SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM reCLM src)
          ≤ ‖reCLM‖ * V := h1
        _ ≤ 1 * V := mul_le_mul_of_nonneg_right hre_norm hV0
        _ ≤ 1 * ε⁻¹ * V := by rw [one_mul, one_mul]; exact le_mul_of_one_le_left hV0 hεinv1
    have hsrc_im : SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM imCLM src) ≤ 1 * ε⁻¹ * V := by
      have h1 := (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ K))
        (x := SchwartzMap.postcompCLM imCLM src) hz_in).trans hread.2.2.2
      calc
        SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM imCLM src)
          ≤ ‖imCLM‖ * V := h1
        _ ≤ 1 * V := mul_le_mul_of_nonneg_right him_norm hV0
        _ ≤ 1 * ε⁻¹ * V := by rw [one_mul, one_mul]; exact le_mul_of_one_le_left hV0 hεinv1
    have her_bd : SchwartzMap.seminorm ℝ z.1 z.2 er ≤ (1 + max 1 (n : ℝ) * M_act) * ε⁻¹ * V := by
      have hsub := map_sub_le_add (SchwartzMap.seminorm ℝ z.1 z.2)
        (SchwartzMap.postcompCLM reCLM src) (SchwartzMap.postcompCLM reCLM G_act)
      have hG1 : SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM reCLM G_act) ≤
          max 1 (n : ℝ) * M_act * ε⁻¹ * V := hG_sem.1.trans_eq (by ring)
      linarith
    have hei_bd : SchwartzMap.seminorm ℝ z.1 z.2 ei ≤ (1 + max 1 (n : ℝ) * M_act) * ε⁻¹ * V := by
      have hsub := map_sub_le_add (SchwartzMap.seminorm ℝ z.1 z.2)
        (SchwartzMap.postcompCLM imCLM src) (SchwartzMap.postcompCLM imCLM G_act)
      have hG2 : SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM imCLM G_act) ≤
          max 1 (n : ℝ) * M_act * ε⁻¹ * V := hG_sem.2.trans_eq (by ring)
      linarith
    have hpost (f_s : SchwartzMap X (StrongDual ℝ K)) (c_sc : ℝ) (hc_abs : |c_sc| = 1 / 2)
        (hf_bd : SchwartzMap.seminorm ℝ z.1 z.2 f_s ≤ (1 + max 1 (n : ℝ) * M_act) * ε⁻¹ * V) :
        SchwartzMap.seminorm ℝ z.1 z.2 (c_sc • SchwartzMap.postcompCLM T_comp f_s) ≤ K_ab_val * ε⁻¹ * V := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, hc_abs]
      have hT : SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM T_comp f_s) ≤
          B_comp * SchwartzMap.seminorm ℝ z.1 z.2 f_s := by
        apply SchwartzMap.seminorm_le_bound ℝ z.1 z.2 _ (mul_nonneg hBc0 (apply_nonneg _ _))
        intro y
        have hcomp := T_comp.norm_iteratedFDeriv_comp_left (f_s.smooth'.contDiffAt.of_le (by simp))
          (x := y) (n := z.2) le_rfl
        have hTn : ‖T_comp‖ ≤ B_comp := ContinuousLinearMap.opNorm_le_bound _ hBc0 hT_norm
        calc
          ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (SchwartzMap.postcompCLM T_comp f_s : X → StrongDual ℝ X) y‖
            ≤ ‖y‖ ^ z.1 * (‖T_comp‖ * ‖iteratedFDeriv ℝ z.2 (f_s : X → StrongDual ℝ K) y‖) :=
              mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
          _ = ‖T_comp‖ * (‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (f_s : X → StrongDual ℝ K) y‖) := by ring
          _ ≤ B_comp * SchwartzMap.seminorm ℝ z.1 z.2 f_s :=
              mul_le_mul hTn (SchwartzMap.le_seminorm ℝ z.1 z.2 f_s y) (by positivity) hBc0
      calc
        (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM T_comp f_s)
          ≤ (1 / 2 : ℝ) * (B_comp * ((1 + max 1 (n : ℝ) * M_act) * ε⁻¹ * V)) :=
            mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hf_bd hBc0)) (by norm_num)
        _ = K_ab_val * ε⁻¹ * V := by dsimp only [K_ab_val]; ring
    exact ⟨hpost ei (1 / 2) (by norm_num) hei_bd, hpost er (-(1 / 2)) (by norm_num) her_bd⟩
  have hKab_val0 : 0 ≤ K_ab_val := by dsimp only [K_ab_val]; positivity
  have ha_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) a ≤
      K_ab_val * ε⁻¹ * V :=
    Seminorm.finset_sup_apply_le (by positivity) fun z hz ↦ (hab_box z hz).1
  have hb_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) b_cov ≤
      K_ab_val * ε⁻¹ * V :=
    Seminorm.finset_sup_apply_le (by positivity) fun z hz ↦ (hab_box z hz).2
  exact ⟨a, b_cov, hall_solved, hab_box, ha_sup, hb_sup⟩

private lemma AB_seminorm_box_bounds
    (J_in : ℕ) (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (C_dbl : ℕ → ℕ → ℝ) (hCdbl0 : ∀ k l, 0 ≤ C_dbl k l)
    (B_gram B_left ε V p1 p2 p3 : ℝ)
    (hBg0 : 0 ≤ B_gram) (hBl0 : 0 ≤ B_left) (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hV0 : 0 ≤ V)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hgram : (1 + p1) * (1 + p2) ^ 2 * (1 + (2 * p3)⁻¹) ≤ B_gram)
    (g_rows : Fin 2 → SchwartzMap X ℂ) (A B : SchwartzMap X ℂ)
    (hg_le : ∀ i : Fin 2,
      ((registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in).sup
        (schwartzSeminormFamily ℂ X ℂ)) (g_rows i) ≤ B_left * V)
    (hcost_AB : ∀ k l : ℕ,
      SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
        C_dbl k l * (1 + p1) * (1 + p2) ^ 2 * (1 + (2 * (p3 * ε))⁻¹) *
          ∑ i : Fin 2, ((grid k l).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)) :
    let box_big : Finset (ℕ × ℕ) := Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2)
    let C_dbl_max : ℝ := ∑ z ∈ box_big, C_dbl z.1 z.2
    let K_AB : ℝ := C_dbl_max * B_gram * (2 * B_left)
    (∀ z ∈ box_big, SchwartzMap.seminorm ℂ z.1 z.2 A + SchwartzMap.seminorm ℂ z.1 z.2 B ≤ K_AB * ε⁻¹ * V) ∧
    (∀ S_box ⊆ box_big, (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ K_AB * ε⁻¹ * V) ∧
    (∀ S_box ⊆ box_big, (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ K_AB * ε⁻¹ * V) := by
  classical
  intro box_big C_dbl_max K_AB
  have hCdbl_max0 : 0 ≤ C_dbl_max := Finset.sum_nonneg fun z _ ↦ hCdbl0 z.1 z.2
  have hεinv0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε_pos.le
  have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε1
  have hKAB0 : 0 ≤ K_AB := by positivity
  let rect_in := registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in
  have hgap_inv : 1 + (2 * (p3 * ε))⁻¹ ≤ (1 + (2 * p3)⁻¹) * ε⁻¹ := by
    have heq : (2 * (p3 * ε))⁻¹ = (2 * p3)⁻¹ * ε⁻¹ := by rw [← mul_assoc, mul_inv]
    rw [heq, add_mul, one_mul]
    exact add_le_add hεinv1 le_rfl
  have hfee_le : (1 + p1) * (1 + p2) ^ 2 * (1 + (2 * (p3 * ε))⁻¹) ≤ B_gram * ε⁻¹ := by
    have h10 : 0 ≤ (1 + p1) * (1 + p2) ^ 2 := by positivity
    calc
      (1 + p1) * (1 + p2) ^ 2 * (1 + (2 * (p3 * ε))⁻¹)
        ≤ (1 + p1) * (1 + p2) ^ 2 * ((1 + (2 * p3)⁻¹) * ε⁻¹) := mul_le_mul_of_nonneg_left hgap_inv h10
      _ = ((1 + p1) * (1 + p2) ^ 2 * (1 + (2 * p3)⁻¹)) * ε⁻¹ := by ring
      _ ≤ B_gram * ε⁻¹ := mul_le_mul_of_nonneg_right hgram hεinv0
  have hnn1 : 0 ≤ (1 + p1) * (1 + p2) ^ 2 * (1 + (2 * (p3 * ε))⁻¹) := by positivity
  have hAB_box : ∀ z ∈ box_big,
      SchwartzMap.seminorm ℂ z.1 z.2 A + SchwartzMap.seminorm ℂ z.1 z.2 B ≤ K_AB * ε⁻¹ * V := by
    intro z hz
    have hgrid_sub : grid z.1 z.2 ⊆ rect_in := by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact (Finset.subset_biUnion_of_mem (fun p : ℕ × ℕ ↦ grid p.1 p.2) h1).trans
          (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact (Finset.subset_biUnion_of_mem (fun p : ℕ × ℕ ↦ grid p.1 p.2) h2).trans
          (Finset.subset_union_right.trans Finset.subset_union_left)
    have hsum_g : (∑ i : Fin 2, ((grid z.1 z.2).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)) ≤
        2 * B_left * V := by
      calc
        ∑ i : Fin 2, ((grid z.1 z.2).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)
          ≤ ∑ i : Fin 2, ((rect_in.sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)) :=
            Finset.sum_le_sum fun i _ ↦
              Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun p hp ↦
                Seminorm.le_finset_sup_apply (hgrid_sub hp)
        _ ≤ ∑ _i : Fin 2, B_left * V := Finset.sum_le_sum fun i _ ↦ hg_le i
        _ = 2 * B_left * V := by simp; ring
    have hCdbl_le : C_dbl z.1 z.2 ≤ C_dbl_max :=
      Finset.single_le_sum (fun p _ ↦ hCdbl0 p.1 p.2) hz
    refine (hcost_AB z.1 z.2).trans ?_
    calc
      C_dbl z.1 z.2 * (1 + p1) * (1 + p2) ^ 2 * (1 + (2 * (p3 * ε))⁻¹) *
          ∑ i : Fin 2, ((grid z.1 z.2).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)
        = C_dbl z.1 z.2 * ((1 + p1) * (1 + p2) ^ 2 * (1 + (2 * (p3 * ε))⁻¹)) *
            ∑ i : Fin 2, ((grid z.1 z.2).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i) := by ring
      _ ≤ (C_dbl_max * (B_gram * ε⁻¹)) * (2 * B_left * V) :=
          mul_le_mul (mul_le_mul hCdbl_le hfee_le hnn1 hCdbl_max0) hsum_g
            (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) (by positivity)
      _ = K_AB * ε⁻¹ * V := by dsimp only [K_AB]; ring
  refine ⟨hAB_box, ?_, ?_⟩
  · intro S_box hsub
    exact Seminorm.finset_sup_apply_le (by positivity) fun z hz ↦
      (le_add_of_nonneg_right (apply_nonneg (SchwartzMap.seminorm ℂ z.1 z.2) B)).trans (hAB_box z (hsub hz))
  · intro S_box hsub
    exact Seminorm.finset_sup_apply_le (by positivity) fun z hz ↦
      (le_add_of_nonneg_left (apply_nonneg (SchwartzMap.seminorm ℂ z.1 z.2) A)).trans (hAB_box z (hsub hz))

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [BoundarylessManifold IM M] [CompactSpace M] in
private theorem single_step_AB_bounds
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (C_dbl : ℕ → ℕ → ℝ) (hCdbl0 : ∀ k l, 0 ≤ C_dbl k l)
    (floor cap B_gram B_left : ℝ) (hBg0 : 0 ≤ B_gram) (hBl0 : 0 ≤ B_left) (J_in : ℕ)
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    {ε : ℝ} (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    {B_comp : ℝ}
    (cond : SlotInverseConditioning P j_slot c hc t ε floor cap B_gram B_comp B_left)
    (src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (V : ℝ)
    (hread :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let phys := field.angular.physical pt (field.inside c hc t)
      let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
      RegisteredFineReading (registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in) tests src V)
    (hsolve_dbl :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
      let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
      let gap := 2 * (|spectralMinus (gramCross U) (gramDet U)| * ε)
      ∀ g : Fin 2 → SchwartzMap X ℂ, ∃ A B : SchwartzMap X ℂ,
        (∀ i : Fin 2, ∀ y : X,
          physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
            physicalOrdinaryStressRow 2 (fun a ↦ (starRingEnd ℂ) (pair.1 a i))
              (fun a ↦ (starRingEnd ℂ) (pair.2 a i)) B y = g i y) ∧
        ∀ k l : ℕ, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          C_dbl k l * (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 *
            (1 + gap⁻¹) * ∑ i : Fin 2, ((grid k l).sup (schwartzSeminormFamily ℂ X ℂ)) (g i)) :
    let box_big : Finset (ℕ × ℕ) := Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2)
    let C_dbl_max : ℝ := ∑ z ∈ box_big, C_dbl z.1 z.2
    let K_AB : ℝ := C_dbl_max * B_gram * (2 * B_left)
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    ∃ (A B : SchwartzMap X ℂ),
      (∀ (i : Fin 2) (y : X), P.slotOrdinaryKernelAction j_slot c t 2 A B y (tests i) = src y (tests i)) ∧
      (∀ z ∈ box_big, SchwartzMap.seminorm ℂ z.1 z.2 A + SchwartzMap.seminorm ℂ z.1 z.2 B ≤ K_AB * ε⁻¹ * V) ∧
      (∀ S_box ⊆ box_big, (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ K_AB * ε⁻¹ * V) ∧
      (∀ S_box ⊆ box_big, (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ K_AB * ε⁻¹ * V) := by
  classical
  intro box_big C_dbl_max K_AB field pt phys tests
  let g_rows : Fin 2 → SchwartzMap X ℂ := evalRowAt tests src
  obtain ⟨A, B, heqn_AB, hcost_AB⟩ := hsolve_dbl g_rows
  have hG_at_tests (i : Fin 2) (y : X) :
      P.slotOrdinaryKernelAction j_slot c t 2 A B y (tests i) = src y (tests i) := by
    rw [ordinaryKernelAction_at_left_tests P cond.std j_slot c hc t A B y i]
    exact heqn_AB i y
  have hg_le (i : Fin 2) :
      ((registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in).sup
        (schwartzSeminormFamily ℂ X ℂ)) (g_rows i) ≤ B_left * V := by
    refine (registeredFineReading_evalRowAt hread i).trans ?_
    rw [opNorm_apply_eq]
    exact mul_le_mul_of_nonneg_right (cond.hleft i) hread.1
  let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
    (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
  let U_mat := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
  have hp1 : 0 ≤ ordinaryPrimitiveGramPrice 2 U_mat := by unfold ordinaryPrimitiveGramPrice; positivity
  have hp2 : 0 ≤ ordinaryPhysicalRowPrice 2 U_mat := by unfold ordinaryPhysicalRowPrice; positivity
  obtain ⟨hAB_box, hA_sup, hB_sup⟩ := AB_seminorm_box_bounds J_in grid C_dbl hCdbl0 B_gram B_left ε V
    (ordinaryPrimitiveGramPrice 2 U_mat) (ordinaryPhysicalRowPrice 2 U_mat)
    (|spectralMinus (gramCross U_mat) (gramDet U_mat)|)
    hBg0 hBl0 hε_pos hε1 hread.1 hp1 hp2 (abs_nonneg _) cond.hgram g_rows A B hg_le hcost_AB
  exact ⟨A, B, hG_at_tests, hAB_box, hA_sup, hB_sup⟩

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [BoundarylessManifold IM M] [CompactSpace M] in
private theorem single_step_solve_AB_ab
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (C_dbl : ℕ → ℕ → ℝ) (hCdbl0 : ∀ k l, 0 ≤ C_dbl k l)
    (floor cap B_row I_row freq Bβ B_gram B_comp B_left : ℝ)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (J_in : ℕ)
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (hmet : N₁.metric = (fun _ ↦ registeredStressCoordinateMetric n)) (hstress : N₁.stress = j_st)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    {ε : ℝ} (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    (cond : SlotInverseConditioning P j_slot c hc t ε floor cap B_gram B_comp B_left)
    {ord : ℕ} {t_row : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (b : Pos) (hfit_b : (b : ℝ) ≤ 2 * t_row)
    (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
    (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
    (src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (V : ℝ)
    (hread :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let phys := field.angular.physical pt (field.inside c hc t)
      let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
      let rect_in := registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in
      RegisteredFineReading rect_in tests src V)
    (hsolve_dbl :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
      let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
      let gap := 2 * (|spectralMinus (gramCross U) (gramDet U)| * ε)
      ∀ g : Fin 2 → SchwartzMap X ℂ, ∃ A B : SchwartzMap X ℂ,
        (∀ i : Fin 2, ∀ y : X,
          physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
            physicalOrdinaryStressRow 2 (fun a ↦ (starRingEnd ℂ) (pair.1 a i))
              (fun a ↦ (starRingEnd ℂ) (pair.2 a i)) B y = g i y) ∧
        ∀ k l : ℕ, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          C_dbl k l * (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 *
            (1 + gap⁻¹) * ∑ i : Fin 2, ((grid k l).sup (schwartzSeminormFamily ℂ X ℂ)) (g i)) :
    let C_mix : ℝ := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let C_act : ℝ := 4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) +
      (n : ℝ) * (2 * Bβ * C_mix)
    let box_big : Finset (ℕ × ℕ) := Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2)
    let C_dbl_max : ℝ := ∑ z ∈ box_big, C_dbl z.1 z.2
    let K_AB : ℝ := C_dbl_max * B_gram * (2 * B_left)
    let K_ab : ℝ := (1 / 2 : ℝ) * B_comp * (1 + max 1 (n : ℝ) * C_act * (2 * K_AB))
    let C_prof : ℝ := ((J_in + 2 : ℕ) : ℝ) * (K_AB + 2 * K_ab)
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency pt
    ∃ (A B : SchwartzMap X ℂ) (a b_cov : SchwartzMap X (StrongDual ℝ X)),
      (∀ y (q : (N₁.row c).ker),
        P.slotOrdinaryKernelAction j_slot c t 2 A B y q +
          Complex.I * 2 * ((mixedStressPencil N₁.stress (N₁.row c) ξ (a y) q : ℂ) +
            Complex.I * (mixedStressPencil N₁.stress (N₁.row c) ξ (b_cov y) q : ℂ)) = src y q) ∧
      (∀ S_box ⊆ box_big, (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ K_AB * ε⁻¹ * V) ∧
      (∀ S_box ⊆ box_big, (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ K_AB * ε⁻¹ * V) ∧
      (((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) a ≤ K_ab * ε⁻¹ * V) ∧
      (((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) b_cov ≤ K_ab * ε⁻¹ * V) ∧
      (∀ deg ≤ J_in, RegisteredProfileCosts J_in deg A B a b_cov (C_prof * ε⁻¹ * V)) := by
  classical
  intro C_mix C_act box_big C_dbl_max K_AB K_ab C_prof field pt ξ
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  have hCact0 : 0 ≤ C_act := by positivity
  have hCdbl_max0 : 0 ≤ C_dbl_max := Finset.sum_nonneg fun z _ ↦ hCdbl0 z.1 z.2
  have hKAB0 : 0 ≤ K_AB := by positivity
  have hKab0 : 0 ≤ K_ab := by positivity
  have hV0 : 0 ≤ V := hread.1
  have hεinv0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε_pos.le
  have hfinrank_K : Module.finrank ℝ (N₁.row c).ker = n := by
    have h1 := (P.slotKerEquiv c hc).toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ X = n := finrank_euclideanSpace_fin
    linarith
  obtain ⟨A, B, hG_at_tests, hAB_box, hA_sup, hB_sup⟩ :=
    single_step_AB_bounds grid C_dbl hCdbl0 floor cap B_gram B_left hBg0 hBl0 J_in P j_slot c hc t
      hε_pos hε1 cond src V hread hsolve_dbl
  have hAB_sum :
      ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) A +
      ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) B ≤
        2 * K_AB * ε⁻¹ * V := by
    have h1 := hA_sup (Finset.Iic (J_in + 1, J_in + 2)) Finset.subset_union_right
    have h2 := hB_sup (Finset.Iic (J_in + 1, J_in + 2)) Finset.subset_union_right
    linarith
  have hbd_eval := ordinaryKernelAction_seminorm_le P cond.std j_st hstress hmet j_slot c hc t
    hB0 hI0 hf0 hβ0 paid b hfit_b hξ hβ A B J_in
  obtain ⟨a, b_cov, hall_solved, hab_box_raw, ha_sup_raw, hb_sup_raw⟩ :=
    ab_of_kernel_action_abstract hfinrank_K J_in Finset.subset_union_right
      (fun i ↦ ⟨field.angular.left pt i, (field.angular.physical pt (field.inside c hc t) |>.2.1 i).1⟩)
      src (P.slotOrdinaryKernelAction j_slot c t 2 A B)
      (mixedStressPencil N₁.stress (N₁.row c) ξ) cond.T_comp B_comp hBc0
      cond.hT_spec cond.hT_norm hG_at_tests hε_pos hε1 (by positivity : 0 ≤ C_act * (2 * K_AB))
      hread (fun z hz q y ↦ by
        calc
          ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ (P.slotOrdinaryKernelAction j_slot c t 2 A B w) q) y‖
            ≤ C_act * ‖q.val‖ *
                (((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) A +
                 ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) B) :=
              hbd_eval q z hz y
          _ ≤ C_act * ‖q.val‖ * (2 * K_AB * ε⁻¹ * V) :=
              mul_le_mul_of_nonneg_left hAB_sum (mul_nonneg hCact0 (norm_nonneg q.val))
          _ = (C_act * (2 * K_AB)) * ε⁻¹ * V * ‖q.val‖ := by ring)
  have hKab_eq : (1 / 2 : ℝ) * B_comp * (1 + max 1 (n : ℝ) * (C_act * (2 * K_AB))) = K_ab := by
    dsimp only [K_ab]; ring
  rw [hKab_eq] at hab_box_raw ha_sup_raw hb_sup_raw
  have hprof_out : ∀ deg ≤ J_in, RegisteredProfileCosts J_in deg A B a b_cov (C_prof * ε⁻¹ * V) := by
    intro deg hdeg
    have hrow_l (l : ℕ) (hl : l ≤ J_in + 1) :
        (SchwartzMap.seminorm ℂ deg l A + SchwartzMap.seminorm ℂ deg l B) +
          (SchwartzMap.seminorm ℝ deg l a + SchwartzMap.seminorm ℝ deg l b_cov) ≤
          (K_AB + 2 * K_ab) * ε⁻¹ * V := by
      have hmem_ab : (deg, l) ∈ Finset.Iic (J_in, J_in + 1) :=
        Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hdeg, hl⟩)
      have hmem_big : (deg, l) ∈ box_big :=
        Finset.mem_union_left _ (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨by omega, hl⟩))
      have h1 := hAB_box (deg, l) hmem_big
      have h2 := hab_box_raw (deg, l) hmem_ab
      linarith
    have h1le : (1 : ℝ) ≤ ((J_in + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J_in + 2 by omega)
    have hrow_le_bill (l : ℕ) (hl : l ≤ J_in + 1) :
        (SchwartzMap.seminorm ℂ deg l A + SchwartzMap.seminorm ℂ deg l B) +
          (SchwartzMap.seminorm ℝ deg l a + SchwartzMap.seminorm ℝ deg l b_cov) ≤ C_prof * ε⁻¹ * V := by
      refine (hrow_l l hl).trans ?_
      have heq : C_prof * ε⁻¹ * V = ((J_in + 2 : ℕ) : ℝ) * ((K_AB + 2 * K_ab) * ε⁻¹ * V) := by
        dsimp only [C_prof]; ring
      rw [heq]
      exact le_mul_of_one_le_left (by positivity) h1le
    refine ⟨?_, ?_⟩
    · calc
        ∑ l ∈ Finset.range (J_in + 2),
            ((SchwartzMap.seminorm ℂ deg l A + SchwartzMap.seminorm ℂ deg l B) +
             (SchwartzMap.seminorm ℝ deg l a + SchwartzMap.seminorm ℝ deg l b_cov))
          ≤ ∑ _l ∈ Finset.range (J_in + 2), (K_AB + 2 * K_ab) * ε⁻¹ * V :=
            Finset.sum_le_sum fun l hl ↦ hrow_l l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
        _ = C_prof * ε⁻¹ * V := by simp [C_prof]; ring
    · intro l hl
      have hr := hrow_le_bill l hl
      have hA0 := apply_nonneg (SchwartzMap.seminorm ℂ deg l) A
      have hB0' := apply_nonneg (SchwartzMap.seminorm ℂ deg l) B
      have ha0 := apply_nonneg (SchwartzMap.seminorm ℝ deg l) a
      have hb0 := apply_nonneg (SchwartzMap.seminorm ℝ deg l) b_cov
      exact ⟨hr, by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨A, B, a, b_cov, hall_solved, hA_sup, hB_sup, ha_sup_raw, hb_sup_raw, hprof_out⟩

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [BoundarylessManifold IM M] [CompactSpace M] in
private theorem single_step_hom_link
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (u : Pos) {R : ℝ}
    (χ : X → ℝ) (hχ_sm : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    {κ : Type*} [DecidableEq κ] (l_key : κ) (k_harm : ℤ) (hk_pos : 0 < k_harm)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (center_ph : X)
    (hpulse : (k_harm : ℝ) * (u : ℝ) ^ 2 = 2 * wave l_key)
    (haff : ∀ x ∈ closedBall c R, φ l_key =ᶠ[𝓝 x] fun z ↦
      (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) (z - center_ph))
    (src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (hkept : ∀ y, χ (c + (u : ℝ) • y) • src y = src y)
    (A B : SchwartzMap X ℂ) (a b_cov : SchwartzMap X (StrongDual ℝ X))
    (nextBal : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (hall_solved : ∀ y (q : (N₁.row c).ker),
      let ξ := (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)
      P.slotOrdinaryKernelAction j_slot c t 2 A B y q +
        Complex.I * 2 * ((mixedStressPencil N₁.stress (N₁.row c) ξ (a y) q : ℂ) +
          Complex.I * (mixedStressPencil N₁.stress (N₁.row c) ξ (b_cov y) q : ℂ)) = src y q)
    (hnextEq : ∀ y (q : (N₁.row c).ker),
      nextBal y q = -P.slotOrdinaryDoubleKernelRemainder j_slot c y t q u A B a b_cov χ)
    (heval_zero_off : ∀ (q : (N₁.row c).ker) (y : X), c + (u : ℝ) • y ∉ tsupport χ →
      (fun w ↦ -P.slotOrdinaryDoubleKernelRemainder j_slot c w t q u A B a b_cov χ) =ᶠ[𝓝 y] 0) :
    ∀ y (q : (N₁.row c).ker),
      let x := c + (u : ℝ) • y
      let G_map := F₁ ∘ (chart.symm : X → M)
      let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
      let cov := ordinaryReturnCovectors c u ((P.original j_slot).angular.right
        (c, (P.original j_slot).offset c + P.samplingRadius • t.val)) carrier A B a b_cov
      let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
      (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).1) x kv : ℂ) +
        Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).2) x kv : ℂ) =
        carrier x * (src y q - nextBal y q) := by
  intro y q x G_map carrier cov kv
  by_cases hit : x ∈ tsupport χ
  · have hstr := ordinary_double_kernel_strain_error_general P std j_slot c y hc t q
      u u.property A B a b_cov χ l_key k_harm hk_pos φ wave center_ph hpulse
      (haff x (hχ_supp hit)) (hχ_sm.differentiable (by simp) x)
    rw [hall_solved y q] at hstr
    have hmask : (χ x : ℂ) * src y q = src y q := by
      have h1 := congrArg (fun L : (N₁.row c).ker →L[ℝ] ℂ ↦ L q) (hkept y)
      simpa [Complex.real_smul] using h1
    have hmul : carrier x * (χ x : ℂ) * src y q = carrier x * src y q := by
      rw [mul_assoc, hmask]
    rw [hmul] at hstr
    rw [hnextEq y q, sub_neg_eq_add, mul_add, ← hstr, add_comm (carrier x * src y q), sub_add_cancel]
  · have hχz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hit
    have hsrc0 : src y q = 0 := by
      have h1 := congrArg (fun L : (N₁.row c).ker →L[ℝ] ℂ ↦ L q) (hkept y)
      have hχx : χ (c + (u : ℝ) • y) = 0 := hχz.eq_of_nhds
      rw [hχx] at h1
      simpa using h1.symm
    have hnext0 : nextBal y q = 0 := by
      rw [hnextEq y q]; exact (heval_zero_off q y hit).eq_of_nhds
    have hcov1 : (fun z ↦ χ z • (cov z).1) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hχz] with z hz; simp [hz]
    have hcov2 : (fun z ↦ χ z • (cov z).2) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hχz] with z hz; simp [hz]
    have hh1 : homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).1) x kv = 0 := by
      rw [homogeneousStress_congr_germ N₁.stress G_map hcov1, homogeneousStress_zero]; rfl
    have hh2 : homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).2) x kv = 0 := by
      rw [homogeneousStress_congr_germ N₁.stress G_map hcov2, homogeneousStress_zero]; rfl
    rw [hh1, hh2, hsrc0, hnext0]; simp

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [BoundarylessManifold IM M] [CompactSpace M] in
private theorem single_step_hermite_empty
    (C_prof C_step : ℝ) (hCprof0 : 0 ≤ C_prof) (hCstep0 : 0 ≤ C_step)
    (J_in : ℕ)
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    {ε : ℝ} (hε_pos : 0 < ε) (b u : Pos)
    {R : ℝ} (hRneg : ¬ 0 ≤ R)
    (χ : X → ℝ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    {κ : Type*} [DecidableEq κ] (l_key : κ) (k_harm : ℤ)
    (φ : κ → X → ℝ) (wave : κ → ℝ)
    (src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (V : ℝ) (hV0 : 0 ≤ V)
    (hkept : ∀ y, χ (c + (u : ℝ) • y) • src y = src y) :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    ∃ (A B : SchwartzMap X ℂ) (a b_cov : SchwartzMap X (StrongDual ℝ X))
      (nextBal : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)),
      (tsupport (nextBal : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport χ) ∧
      (∀ y (q : (N₁.row c).ker),
        let x := c + (u : ℝ) • y
        let G_map := F₁ ∘ (chart.symm : X → M)
        let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
        let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier A B a b_cov
        let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
        (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).1) x kv : ℂ) +
          Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).2) x kv : ℂ) =
          carrier x * (src y q - nextBal y q)) ∧
      (∀ deg ≤ J_in, RegisteredProfileCosts J_in deg A B a b_cov (C_prof * ε⁻¹ * V)) ∧
      ∀ (M_ann : ℕ) (R_ann : Pos),
        (∀ x ∈ tsupport (fderiv ℝ χ), (R_ann : ℝ) ≤ dist x c) →
        ∀ (rect_out : Finset (ℕ × ℕ)),
          rect_out.sup Prod.fst + max 1 M_ann ≤ J_in → rect_out.sup Prod.snd ≤ J_in →
          RegisteredFineReading rect_out tests nextBal
            (C_step * max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * ε⁻¹ * V) := by
  intro field pt phys tests
  have hεinv0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε_pos.le
  have hχ0 : ∀ x, χ x = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport fun hx ↦ by
    have := mem_closedBall.mp (hχ_supp hx); linarith [dist_nonneg (x := x) (y := c)]
  have hsrc0 : src = 0 := by
    ext y q
    have hq := congrArg (fun L : (N₁.row c).ker →L[ℝ] ℂ ↦ L q) (hkept y)
    rw [hχ0, zero_smul] at hq
    exact hq.symm
  refine ⟨0, 0, 0, 0, 0, by rw [show ((0 : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) : X → _) = 0 from rfl,
    tsupport_zero]; exact empty_subset _, ?_, ?_, ?_⟩
  · intro y q
    have h0 : (fun z ↦ χ z • (ordinaryReturnCovectors c u (field.angular.right pt)
        (materialIntegerPhase (Finsupp.single l_key k_harm) φ wave) 0 0 0 0 z).1) = fun _ ↦ 0 := by
      funext z; rw [hχ0, zero_smul]
    have h1 : (fun z ↦ χ z • (ordinaryReturnCovectors c u (field.angular.right pt)
        (materialIntegerPhase (Finsupp.single l_key k_harm) φ wave) 0 0 0 0 z).2) = fun _ ↦ 0 := by
      funext z; rw [hχ0, zero_smul]
    dsimp only
    rw [h0, h1, hsrc0, homogeneousStress_zero, homogeneousStress_zero]
    simp only [ContinuousLinearMap.zero_apply, Complex.ofReal_zero, mul_zero, add_zero,
      SchwartzMap.zero_apply, sub_zero]
  · intro deg _
    have hbill0 : 0 ≤ C_prof * ε⁻¹ * V := mul_nonneg (mul_nonneg hCprof0 hεinv0) hV0
    refine ⟨?_, fun l _ ↦ ?_⟩
    · simp only [map_zero, add_zero, Finset.sum_const_zero]; exact hbill0
    · simp only [map_zero, add_zero]; exact ⟨hbill0, hbill0, hbill0, hbill0, hbill0⟩
  · intro M_ann R_ann _ rect_out _ _
    have hrat0 : 0 ≤ max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) :=
      le_trans (div_nonneg u.property.le b.property.le) (le_max_left _ _)
    have hval0 : 0 ≤ C_step * max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * ε⁻¹ * V :=
      mul_nonneg (mul_nonneg (mul_nonneg hCstep0 hrat0) hεinv0) hV0
    refine ⟨hval0, fun j ↦ ?_, ?_, ?_⟩
    · rw [map_zero, map_zero]; exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hval0
    · rw [map_zero, map_zero]; exact hval0
    · rw [map_zero, map_zero]; exact hval0

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [BoundarylessManifold IM M] [CompactSpace M] in
private theorem single_step_hermite_nonempty
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (C_dbl : ℕ → ℕ → ℝ) (hCdbl0 : ∀ k l, 0 ≤ C_dbl k l)
    (floor cap B_row I_row freq Bβ cG G₀ Cχ B_gram B_comp B_left : ℝ)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hCχ0 : 0 ≤ Cχ)
    (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (J_in : ℕ)
    (K_sym C_proj M_drift : ℝ) (hKsym0 : 0 ≤ K_sym) (hCp0 : 0 ≤ C_proj) (hMdrift0 : 0 ≤ M_drift)
    (hproj_fee : ∀ (b : Pos) (Ω K : Set X) (B : X → Stress0 →L[ℝ] CriticalEmbedding.E qDim),
      IsOpen Ω → K ⊆ Ω → (∀ x ∈ Ω, Surjective (B x)) → ContDiffOn ℝ ∞ B Ω →
      (∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ K, (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i B z‖ ≤ B_row) →
      (∀ z ∈ K, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
        (B z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row) →
      ForcingJet J_in b Ω K (fun x ↦ metricKernelProjection (registeredStressCoordinateMetric n) (B x)) C_proj)
    (hdrift_buy : ∀ (b' : Pos) (Ω' K' : Set X) (B' : X → Stress0 →L[ℝ] CriticalEmbedding.E qDim),
      IsOpen Ω' → Convex ℝ K' → K' ⊆ Ω' → (∀ x ∈ Ω', Surjective (B' x)) →
      ContDiffOn ℝ ∞ B' Ω' →
      (∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ K', (b' : ℝ) ^ i * ‖iteratedFDeriv ℝ i B' z‖ ≤ B_row) →
      (∀ z ∈ K', ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
        (B' z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row) →
      ∀ (c' : X), c' ∈ K' → ∀ (d : ℝ), 0 < d → d ≤ (b' : ℝ) →
      ∀ (χ' : X → ℝ) (bχ' : Pos) (Cχ' : ℝ), ForcingJet J_in bχ' univ univ χ' Cχ' → tsupport χ' ⊆ K' →
      ∀ (L : StrongDual ℝ Stress0) (e : X) (a : SchwartzMap X (StrongDual ℝ X)) (w : ℕ),
        let x := fun Y : X ↦ c' + d • Y
        let P := fun z ↦ metricKernelProjection (registeredStressCoordinateMetric n) (B' z)
        let cost := (2 : ℝ) ^ J_in * ((max 1 (d / (bχ' : ℝ))) ^ J_in * Cχ') *
          (‖L‖ * ((2 : ℝ) ^ J_in * M_drift * (d / (b' : ℝ)) * ‖e‖ * ∑ i ∈ Finset.range (J_in + 1),
            (SchwartzMap.seminorm ℝ w i a + SchwartzMap.seminorm ℝ (w + 1) i a)))
        ∀ (q : (B' c').ker) (Y : X) (k : ℕ), k ≤ J_in →
          ‖Y‖ ^ w * ‖iteratedFDeriv ℝ k
            (fun Z ↦ χ' (x Z) * (L (P (x Z) q.val - q.val) * (a Z e))) Y‖ ≤ cost * ‖q.val‖)
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (hmet : N₁.metric = (fun _ ↦ registeredStressCoordinateMetric n)) (hstress : N₁.stress = j_st)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    {ε : ℝ} (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    (cond : SlotInverseConditioning P j_slot c hc t ε floor cap B_gram B_comp B_left)
    {ord : ℕ} {t_row : ℝ} (hord : J_in + 1 ≤ ord)
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (b bχ u : Pos) (hfit_b : (b : ℝ) ≤ 2 * t_row) (hb1 : (b : ℝ) ≤ 1)
    (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ) (hu1 : (u : ℝ) ≤ 1)
    {R Δ R₀ R_B F₀ E₀ : ℝ} (hR0 : 0 ≤ R) (hball : closedBall c R ⊆ P.window ∩ chart.target)
    (geoRef : PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
      (P.window ∩ chart.target) (closedBall c R) b Δ (J_in + 1) cG G₀ R₀ R_B F₀ E₀)
    (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
    (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
    (hsym_info : ∀ (q : (N₁.row c).ker) (s : ℝ), |s| ≤ 1 →
      ContDiffOn ℝ ∞ (P.slotOrdinaryOffsetSymbols j_slot c t q s).1 (P.window ∩ chart.target) ∧
      (∀ i, ContDiffOn ℝ ∞ ((P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1 i) (P.window ∩ chart.target)) ∧
      ContDiffOn ℝ ∞ (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2 (P.window ∩ chart.target) ∧
      OrdinaryOffsetCoefficientPriceOn (closedBall c R) (b : ℝ) J_in (K_sym * ‖q.val‖)
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.1
        (P.slotOrdinaryOffsetSymbols j_slot c t q s).2.2)
    (χ : X → ℝ) (hχ_sm : ContDiff ℝ ∞ χ) (hχ_comp : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet (J_in + 1) bχ univ univ χ Cχ)
    {κ : Type*} [DecidableEq κ] (l_key : κ) (k_harm : ℤ) (hk_pos : 0 < k_harm)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (center_ph : X)
    (hpulse : (k_harm : ℝ) * (u : ℝ) ^ 2 = 2 * wave l_key)
    (haff : ∀ x ∈ closedBall c R, φ l_key =ᶠ[𝓝 x] fun z ↦
      (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) (z - center_ph))
    (src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (V : ℝ)
    (hkept : ∀ y, χ (c + (u : ℝ) • y) • src y = src y)
    (hread :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let phys := field.angular.physical pt (field.inside c hc t)
      let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
      let rect_in := registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in
      RegisteredFineReading rect_in tests src V)
    (hsolve_dbl :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
      let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
      let gap := 2 * (|spectralMinus (gramCross U) (gramDet U)| * ε)
      ∀ g : Fin 2 → SchwartzMap X ℂ, ∃ A B : SchwartzMap X ℂ,
        (∀ i : Fin 2, ∀ y : X,
          physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
            physicalOrdinaryStressRow 2 (fun a ↦ (starRingEnd ℂ) (pair.1 a i))
              (fun a ↦ (starRingEnd ℂ) (pair.2 a i)) B y = g i y) ∧
        ∀ k l : ℕ, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          C_dbl k l * (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 *
            (1 + gap⁻¹) * ∑ i : Fin 2, ((grid k l).sup (schwartzSeminormFamily ℂ X ℂ)) (g i)) :
    let C_mix : ℝ := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let R_conn : ℝ := (2 : ℝ) ^ J_in * G₀ * slowInverseMajorant cG⁻¹ ((2 : ℝ) ^ J_in * G₀ ^ 2) J_in
    let C_conn : ℝ := ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J_in * R_conn * G₀)
    let C_act : ℝ := 4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) +
      (n : ℝ) * (2 * Bβ * C_mix)
    let box_big : Finset (ℕ × ℕ) := Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2)
    let C_dbl_max : ℝ := ∑ z ∈ box_big, C_dbl z.1 z.2
    let K_AB : ℝ := C_dbl_max * B_gram * (2 * B_left)
    let K_ab : ℝ := (1 / 2 : ℝ) * B_comp * (1 + max 1 (n : ℝ) * C_act * (2 * K_AB))
    let C_prof : ℝ := ((J_in + 2 : ℕ) : ℝ) * (K_AB + 2 * K_ab)
    let C_rem : ℝ := stepRemainderBound n J_in K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn K_AB K_ab
    let C_step : ℝ := max 1 (n : ℝ) * C_rem
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    ∃ (A B : SchwartzMap X ℂ) (a b_cov : SchwartzMap X (StrongDual ℝ X))
      (nextBal : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)),
      (tsupport (nextBal : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport χ) ∧
      (∀ y (q : (N₁.row c).ker),
        let x := c + (u : ℝ) • y
        let G_map := F₁ ∘ (chart.symm : X → M)
        let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
        let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier A B a b_cov
        let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
        (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).1) x kv : ℂ) +
          Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).2) x kv : ℂ) =
          carrier x * (src y q - nextBal y q)) ∧
      (∀ deg ≤ J_in, RegisteredProfileCosts J_in deg A B a b_cov (C_prof * ε⁻¹ * V)) ∧
      ∀ (M_ann : ℕ) (R_ann : Pos),
        (∀ x ∈ tsupport (fderiv ℝ χ), (R_ann : ℝ) ≤ dist x c) →
        ∀ (rect_out : Finset (ℕ × ℕ)),
          rect_out.sup Prod.fst + max 1 M_ann ≤ J_in → rect_out.sup Prod.snd ≤ J_in →
          RegisteredFineReading rect_out tests nextBal
            (C_step * max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * ε⁻¹ * V) := by
  classical
  intro C_mix R_conn C_conn C_act box_big C_dbl_max K_AB K_ab C_prof C_rem C_step field pt phys tests
  let met := registeredStressCoordinateMetric n
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  have hRconn0 : 0 ≤ R_conn := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) _)
  have hCconn0 : 0 ≤ C_conn := by positivity
  have hCact0 : 0 ≤ C_act := by positivity
  have hCdbl_max0 : 0 ≤ C_dbl_max := Finset.sum_nonneg fun z _ ↦ hCdbl0 z.1 z.2
  have hKAB0 : 0 ≤ K_AB := by positivity
  have hKab0 : 0 ≤ K_ab := by positivity
  have hCrem0 : 0 ≤ C_rem :=
    stepRemainderBound_nonneg n J_in hKsym0 hCp0 hMdrift0 hf0 hβ0 hCχ0 hCmix0 hCconn0 hKAB0 hKab0
  have hV0 : 0 ≤ V := hread.1
  have hεinv0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε_pos.le
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  have hKwin : closedBall c R ⊆ P.window := hball.trans inter_subset_left
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hfinrank_K : Module.finrank ℝ (N₁.row c).ker = n := by
    have h1 := (P.slotKerEquiv c hc).toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ X = n := finrank_euclideanSpace_fin
    linarith
  obtain ⟨_, hder_w, _⟩ := paid.2 b hfit_b (closedBall c R) hKwin
  have hb_pos : 0 < (b : ℝ) := b.property
  have hrow_pos : ∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ closedBall c R,
      (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i N₁.row z‖ ≤ B_row := by
    intro i hi1 hiJ z hz
    cases i with
    | zero => omega
    | succ m =>
      have hm : m ≤ ord := by omega
      have hd := hder_w.2 m hm z hz
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖
          = (b : ℝ) * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (by positivity) zero_le_one
        _ = B_row := one_mul _
  have hinv_row : ∀ z ∈ closedBall c R, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      (N₁.row z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row := by
    intro z hz
    refine ⟨metricRowRightInverse met (N₁.row z), ?_, (paid.1 z (hKwin hz)).2.2.1⟩
    exact ContinuousLinearMap.ext fun w ↦ (paid.1 z (hKwin hz)).2.1 w
  have hproj_jet : ForcingJet J_in b Ω (closedBall c R) proj C_proj :=
    hproj_fee b Ω (closedBall c R) N₁.row opΩ hball (fun x hx ↦ N₁.onto x (hΩdom hx))
      (N₁.rowSmooth.mono hΩdom) hrow_pos hinv_row
  obtain ⟨A, B, a, b_cov, hall_solved, hA_sup, hB_sup, ha_sup, hb_sup, hprof_out⟩ :=
    single_step_solve_AB_ab j_st grid C_dbl hCdbl0 floor cap B_row I_row freq Bβ B_gram B_comp B_left
      hB0 hI0 hf0 hβ0 hBg0 hBc0 hBl0 J_in
      P hmet hstress j_slot c hc t hε_pos hε1 cond paid b hfit_b hξ hβ src V hread hsolve_dbl
  obtain ⟨nextBal, hnextEq, hnextSupp, heval_zero_off, hnextRead⟩ :=
    slotOrdinaryDoubleKernelRemainder_schwartz j_st P hmet hstress j_slot c t u hR0 hball geoRef
      (fun q s hs ↦ let h := hsym_info q s hs; ⟨h.1, h.2.1, h.2.2.1⟩) χ hχ_sm hχ_comp hχ_supp A B a b_cov
  have hlink := single_step_hom_link P cond.std j_slot c hc t u χ hχ_sm hχ_supp l_key k_harm hk_pos
    φ wave center_ph hpulse haff src hkept A B a b_cov nextBal hall_solved hnextEq heval_zero_off
  refine ⟨A, B, a, b_cov, nextBal, hnextSupp, hlink, hprof_out, ?_⟩
  intro M_ann R_ann hann rect_out hfst hsnd
  let ratio : ℝ := max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann)
  have hrat0 : 0 ≤ ratio := le_trans (div_nonneg u.property.le b.property.le) (le_max_left _ _)
  let M_eval : ℝ := C_rem * ratio * ε⁻¹ * V
  have hMeval0 : 0 ≤ M_eval := mul_nonneg (mul_nonneg (mul_nonneg hCrem0 hrat0) hεinv0) hV0
  have hcontr := slotOrdinaryDoubleKernelRemainder_contraction j_st P hmet hstress j_slot c t J_in
    hKsym0 hCp0 hMdrift0 hf0 hβ0 hcG hG₀ hCχ0 (mul_nonneg hKAB0 (mul_nonneg hεinv0 hV0))
    (mul_nonneg hKab0 (mul_nonneg hεinv0 hV0)) b bχ u hb1 hub hubχ hu1 hR0 hball geoRef hξ hβ
    hrow_pos hinv_row hproj_jet hdrift_buy hsym_info χ hχ_sm hχ_supp hχ_jet A B a b_cov
    (fun S hS ↦ (hA_sup S hS).trans_eq (mul_assoc _ _ _))
    (fun S hS ↦ (hB_sup S hS).trans_eq (mul_assoc _ _ _))
    (ha_sup.trans_eq (mul_assoc _ _ _)) (hb_sup.trans_eq (mul_assoc _ _ _))
    M_ann R_ann hann rect_out hfst hsnd
  have hsc := stepRemainderBound_scale n J_in K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn K_AB K_ab (ε⁻¹ * V)
  have hread_fin := hnextRead rect_out tests M_eval hMeval0 (fun q z hz Y ↦
    (hcontr q z hz Y).trans_eq (by
      change (stepRemainderBound n J_in K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn
        (K_AB * (ε⁻¹ * V)) (K_ab * (ε⁻¹ * V)) * ratio) * ‖q.val‖ = M_eval * ‖q.val‖
      rw [hsc]
      dsimp only [M_eval, C_rem]
      ring))
  rw [hfinrank_K] at hread_fin
  refine hread_fin.increase (le_of_eq ?_)
  dsimp only [M_eval, C_step, ratio]
  ring

omit [BoundarylessManifold IM M] [CompactSpace M] in
/-- **Deliverable 1A (`exists_single_step_hermite_solver`)**:
Fixes pre-state `(grid, C_prof, C_step)` depending ONLY on `(n, floor, cap, B_row, I_row, freq, Bβ,
cG, G₀, Cχ, B_gram, B_comp, B_left, J_in)` (NEVER on `h`, `(r, p)`, or the slot!).
Given ANY gate-invariant `src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)` satisfying
`RegisteredFineReading (registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in) tests src V`,
constructs `(A, B, a, b, nextBal)` satisfying:
1. Exact general-`k` hom-link identity (`ordinary_double_kernel_strain_error_general`),
2. Compact support `tsupport nextBal ⊆ (fun y ↦ c + u • y)⁻¹' tsupport χ`,
3. `RegisteredProfileCosts J_in deg A B a b (C_prof * ε⁻¹ * V)` for all `deg ≤ J_in`,
4. Contraction `RegisteredFineReading rect_out tests nextBal (C_step * max (u/b) (u/bχ) * ε⁻¹ * V)`
   for EVERY rectangle `rect_out` with `rect_out.sup Prod.fst + 1 ≤ J_in` and `rect_out.sup Prod.snd ≤ J_in`! -/
theorem exists_single_step_hermite_solver
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (floor cap B_row I_row freq Bβ cG G₀ Cχ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap : 0 ≤ cap)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hCχ0 : 0 ≤ Cχ)
    (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left) :
    let dbl := exists_slot_double_rows_rectangle (n := n) (M := M) (qFrame := qDim) (Vg := Stress0)
      floor cap hfloor hcap
    let grid : ℕ → ℕ → Finset (ℕ × ℕ) := dbl.choose
    ∀ (J_in : ℕ), 1 ≤ J_in →
    ∃ C_prof C_step : ℝ, 0 ≤ C_prof ∧ 0 ≤ C_step ∧
      ∀ {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc),
        N₁.metric = (fun _ ↦ registeredStressCoordinateMetric n) → N₁.stress = j_st →
        ∀ (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
          (t : body (P.sheet j_slot) (P.arity j_slot))
          {ε : ℝ}, 0 < ε → ε ≤ 1 →
        SlotInverseConditioning P j_slot c hc t ε floor cap B_gram B_comp B_left →
        ∀ {ord : ℕ} {t_row : ℝ}, J_in + 1 ≤ ord →
        PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row →
        ∀ (b bχ u : Pos), (b : ℝ) ≤ 2 * t_row → (b : ℝ) ≤ 1 →
        (u : ℝ) ≤ b → (u : ℝ) ≤ bχ → (u : ℝ) ≤ 1 →
        ∀ {R Δ R₀ R_B F₀ E₀ : ℝ}, closedBall c R ⊆ P.window ∩ chart.target →
        PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R) b Δ (J_in + 1) cG G₀ R₀ R_B F₀ E₀ →
        ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq →
        ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ →
        ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport χ ⊆ closedBall c R →
        ForcingJet (J_in + 1) bχ univ univ χ Cχ →
        ∀ {κ : Type*} [DecidableEq κ] (l_key : κ) (k_harm : ℤ), 0 < k_harm →
        ∀ (φ : κ → X → ℝ) (wave : κ → ℝ) (center_ph : X),
        (k_harm : ℝ) * (u : ℝ) ^ 2 = 2 * wave l_key →
        (∀ x ∈ closedBall c R, φ l_key =ᶠ[𝓝 x] fun z ↦
          (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) (z - center_ph)) →
        ∀ (src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (V : ℝ),
        (∀ y, χ (c + (u : ℝ) • y) • src y = src y) →
        let field := P.original j_slot
        let pt := (c, field.offset c + P.samplingRadius • t.val)
        let phys := field.angular.physical pt (field.inside c hc t)
        let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
        let rect_in := registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in
        RegisteredFineReading rect_in tests src V →
        ∃ (A B : SchwartzMap X ℂ) (a b_cov : SchwartzMap X (StrongDual ℝ X))
          (nextBal : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)),
          (tsupport (nextBal : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport χ) ∧
          (∀ y (q : (N₁.row c).ker),
            let x := c + (u : ℝ) • y
            let G_map := F₁ ∘ (chart.symm : X → M)
            let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
            let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier A B a b_cov
            let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
            (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).1) x kv : ℂ) +
              Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).2) x kv : ℂ) =
              carrier x * (src y q - nextBal y q)) ∧
          (∀ deg ≤ J_in, RegisteredProfileCosts J_in deg A B a b_cov (C_prof * ε⁻¹ * V)) ∧
          ∀ (M_ann : ℕ) (R_ann : Pos),
            (∀ x ∈ tsupport (fderiv ℝ χ), (R_ann : ℝ) ≤ dist x c) →
            ∀ (rect_out : Finset (ℕ × ℕ)),
              rect_out.sup Prod.fst + max 1 M_ann ≤ J_in → rect_out.sup Prod.snd ≤ J_in →
              RegisteredFineReading rect_out tests nextBal
                (C_step * max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * ε⁻¹ * V) := by
  classical
  intro dbl grid J_in hJ1
  let C_dbl : ℕ → ℕ → ℝ := dbl.choose_spec.choose
  have hCdbl0 : ∀ k l, 0 ≤ C_dbl k l := dbl.choose_spec.choose_spec.1
  let met := registeredStressCoordinateMetric n
  have hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_positive n
  obtain ⟨K_sym, hKsym0, hsym_price⟩ := exists_ordinary_offset_symbols_local_price (M := M)
    j_st J_in B_row I_row freq Bβ cG G₀ hB0 hf0 hβ0 hcG hG₀
  obtain ⟨C_proj, hCp0, hproj_fee⟩ := exists_metricKernelProjection_field_jet_price (n := n)
    (S := Stress0) (W := CriticalEmbedding.E qDim) met hmet_pos I_row B_row J_in
  obtain ⟨M_drift, hMdrift0, hdrift_buy⟩ := exists_physicalHermite_cut_complement_projection_price
    (n := n) (S := Stress0) (Q := CriticalEmbedding.E qDim) met hmet_pos I_row B_row J_in hJ1
  let C_mix : ℝ := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
  have hCmix0 : 0 ≤ C_mix := norm_nonneg (contractionKernelCovectorOperator j_st.toLinearMap)
  let R_conn : ℝ := (2 : ℝ) ^ J_in * G₀ * slowInverseMajorant cG⁻¹ ((2 : ℝ) ^ J_in * G₀ ^ 2) J_in
  have hRconn0 : 0 ≤ R_conn := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) _)
  let C_conn : ℝ := ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J_in * R_conn * G₀)
  have hCconn0 : 0 ≤ C_conn := by positivity
  let C_act : ℝ := 4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) +
    (n : ℝ) * (2 * Bβ * C_mix)
  have hCact0 : 0 ≤ C_act := by positivity
  let box_big : Finset (ℕ × ℕ) := Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2)
  let C_dbl_max : ℝ := ∑ z ∈ box_big, C_dbl z.1 z.2
  have hCdbl_max0 : 0 ≤ C_dbl_max := Finset.sum_nonneg fun z _ ↦ hCdbl0 z.1 z.2
  let K_AB : ℝ := C_dbl_max * B_gram * (2 * B_left)
  have hKAB0 : 0 ≤ K_AB := by positivity
  let K_ab : ℝ := (1 / 2 : ℝ) * B_comp * (1 + max 1 (n : ℝ) * C_act * (2 * K_AB))
  have hKab0 : 0 ≤ K_ab := by positivity
  let C_prof : ℝ := ((J_in + 2 : ℕ) : ℝ) * (K_AB + 2 * K_ab)
  have hCprof0 : 0 ≤ C_prof := by positivity
  let C_rem : ℝ := stepRemainderBound n J_in K_sym C_proj M_drift freq Bβ Cχ C_mix C_conn K_AB K_ab
  have hCrem0 : 0 ≤ C_rem :=
    stepRemainderBound_nonneg n J_in hKsym0 hCp0 hMdrift0 hf0 hβ0 hCχ0 hCmix0 hCconn0 hKAB0 hKab0
  let C_step : ℝ := max 1 (n : ℝ) * C_rem
  have hCstep0 : 0 ≤ C_step := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hCrem0
  refine ⟨C_prof, C_step, hCprof0, hCstep0, ?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P hmet hstress j_slot c hc t ε hε_pos hε1 cond ord t_row hord
    paid b bχ u hfit_b hb1 hub hubχ hu1 R Δ R₀ R_B F₀ E₀ hball geoRef hξ hβ χ hχ_sm hχ_comp
    hχ_supp hχ_jet κ _ l_key k_harm hk_pos φ wave center_ph hpulse haff src V hkept
    field pt phys tests rect_in hread
  by_cases hR0 : 0 ≤ R
  · exact single_step_hermite_nonempty j_st grid C_dbl hCdbl0 floor cap B_row I_row freq Bβ cG G₀ Cχ
      B_gram B_comp B_left hB0 hI0 hf0 hβ0 hcG hG₀ hCχ0 hBg0 hBc0 hBl0 J_in K_sym C_proj M_drift
      hKsym0 hCp0 hMdrift0 hproj_fee hdrift_buy P hmet hstress j_slot c hc t hε_pos hε1 cond hord
      paid b bχ u hfit_b hb1 hub hubχ hu1 hR0 hball geoRef hξ hβ
      (hsym_price P j_slot c t hmet hstress hord paid b hfit_b hb1 hball geoRef hξ hβ)
      χ hχ_sm hχ_comp hχ_supp hχ_jet l_key k_harm hk_pos φ wave center_ph hpulse haff src V hkept
      hread (dbl.choose_spec.choose_spec.2 P j_slot c hc t hε_pos cond.hsep cond.hgauss)
  · exact single_step_hermite_empty C_prof C_step hCprof0 hCstep0 J_in P j_slot c hc t hε_pos b u
      hR0 χ hχ_supp l_key k_harm φ wave src V hread.1 hkept

/-! ### Deliverable 1B: Seed Construction from Raw Folded Rows & Finite Delayed Hermite Iteration -/

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- Constructs `seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)` directly from raw folded source
rows `(R, I)` supported inside `tsupport mask ⊆ O_dom ⊆ closedBall c R_ball ⊆ P.window ∩ chart.target`,
proving:
1. `seed y q = ((R x (proj x q.val) : ℂ) + I * (I x (proj x q.val) : ℂ)) / 2`,
2. `mask (c + u • y) = 0 → seed y = 0`,
3. `RegisteredFineReading rect tests seed (C_seed * M_ext * h^(-2 * η_exp))` whenever
   `∀ y ∈ tsupport mask, dist y c ≤ H * √2 * u * h^(-β_exp)` and `(rect.sup Prod.fst : ℝ) * β_exp ≤ 2 * η_exp`! -/
theorem exists_seed_from_folded_rows
    (B_row I_row H : ℝ) (_hB0 : 0 ≤ B_row) (hH1 : 1 ≤ H)
    (rect : Finset (ℕ × ℕ)) :
    let P_ord := rect.sup Prod.fst
    let L_ord := rect.sup Prod.snd
    ∃ C_seed : ℝ, 0 ≤ C_seed ∧
      ∀ {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc),
        N₁.metric = (fun _ ↦ registeredStressCoordinateMetric n) →
        ∀ (c : X), c ∈ P.window →
        ∀ {ord : ℕ} {t_row : ℝ}, L_ord ≤ ord →
        PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row →
        ∀ (b u : Pos), (b : ℝ) ≤ 2 * t_row → (b : ℝ) ≤ 1 → (u : ℝ) ≤ b →
        ∀ {R_ball : ℝ}, closedBall c R_ball ⊆ P.window ∩ chart.target →
        ∀ {O_dom : Set X}, IsOpen O_dom → O_dom ⊆ P.window ∩ chart.target →
        ∀ (mask : X → ℝ), tsupport mask ⊆ closedBall c R_ball →
        tsupport mask ⊆ O_dom →
        ∀ (R_row I_row_f : X → StrongDual ℝ Stress0),
        ContDiffOn ℝ ∞ R_row (P.window ∩ chart.target) →
        ContDiffOn ℝ ∞ I_row_f (P.window ∩ chart.target) →
        (∀ x, mask x = 0 → R_row x = 0 ∧ I_row_f x = 0) →
        ∀ {M_ext : ℝ}, 0 ≤ M_ext →
        ForcingJet L_ord u O_dom (tsupport mask) R_row M_ext →
        ForcingJet L_ord u O_dom (tsupport mask) I_row_f M_ext →
        ∀ {h β_exp η_exp : ℝ}, 0 < h → h ≤ 1 → 0 ≤ β_exp →
        (∀ x ∈ tsupport mask, dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-β_exp)) →
        (P_ord : ℝ) * β_exp ≤ 2 * η_exp →
        ∀ (tests : Fin 2 → (N₁.row c).ker),
        ∃ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
          (∀ y (q : (N₁.row c).ker),
            let x := c + (u : ℝ) • y
            let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
            seed y q = ((R_row x kv : ℂ) + Complex.I * (I_row_f x kv : ℂ)) / 2) ∧
          (∀ y, mask (c + (u : ℝ) • y) = 0 → seed y = 0) ∧
          RegisteredFineReading rect tests seed (C_seed * M_ext * h ^ (-(2 : ℝ) * η_exp)) := by
  classical
  intro P_ord L_ord
  let met := registeredStressCoordinateMetric n
  have hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_positive n
  obtain ⟨C_proj, hCp0, hproj_fee⟩ := exists_metricKernelProjection_field_jet_price (n := n)
    (S := Stress0) (W := CriticalEmbedding.E qDim) met hmet_pos I_row B_row L_ord
  have hH2_1 : 1 ≤ H * Real.sqrt 2 := by
    have hsq : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact one_le_mul_of_one_le_of_one_le hH1 hsq
  let C_seed : ℝ := max 1 (n : ℝ) * ((H * Real.sqrt 2) ^ P_ord * ((2 : ℝ) ^ L_ord * C_proj))
  refine ⟨C_seed, by positivity, ?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P hmet c hc ord t_row hord paid b u hfit hb1 hub
    R_ball hball O_dom opO hO_sub mask hmask_supp hmask_O R_row I_row_f hRsm hIsm hmaskZero
    M_ext hM0 hRjet hIjet h β_exp η_exp hh hh1 hβ0 hmoment hbeta_eta tests
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  have hKwin : closedBall c R_ball ⊆ P.window := hball.trans inter_subset_left
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hproj_eq : ∀ x, metricKernelProjection (N₁.metric x) (N₁.row x) = proj x := fun x ↦ by
    simp only [proj, met, hmet]
  have hproj_sm : ContDiffOn ℝ ∞ proj Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) N₁.row contDiffOn_const
      (N₁.rowSmooth.mono hΩdom) (fun _ _ ↦ hmet_pos) (fun x hx ↦ N₁.onto x (hΩdom hx))
  have hfinrank_K : Module.finrank ℝ (N₁.row c).ker = n := by
    have h1 := (P.slotKerEquiv c hc).toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ X = n := finrank_euclideanSpace_fin
    linarith
  obtain ⟨_, hder_w, _⟩ := paid.2 b hfit (closedBall c R_ball) hKwin
  have hrow_pos : ∀ i, 1 ≤ i → i ≤ L_ord → ∀ z ∈ closedBall c R_ball,
      (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i N₁.row z‖ ≤ B_row := by
    intro i hi1 hiL z hz
    cases i with
    | zero => omega
    | succ m =>
      have hm : m ≤ ord := by omega
      have hd := hder_w.2 m hm z hz
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖
          = (b : ℝ) * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (mul_nonneg (pow_nonneg b.property.le m) (norm_nonneg _)) zero_le_one
        _ = B_row := one_mul _
  have hinv_row : ∀ z ∈ closedBall c R_ball, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      (N₁.row z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row := by
    intro z hz
    refine ⟨metricRowRightInverse met (N₁.row z), ?_, (paid.1 z (hKwin hz)).2.2.1⟩
    exact ContinuousLinearMap.ext fun w ↦ (paid.1 z (hKwin hz)).2.1 w
  have hproj_jet_b : ForcingJet L_ord b Ω (closedBall c R_ball) proj C_proj :=
    hproj_fee b Ω (closedBall c R_ball) N₁.row opΩ hball (fun x hx ↦ N₁.onto x (hΩdom hx))
      (N₁.rowSmooth.mono hΩdom) hrow_pos hinv_row
  have hproj_jet_u : ForcingJet L_ord u O_dom (tsupport mask) proj C_proj := by
    simpa only [max_eq_left ((div_le_one b.property).mpr hub), one_pow, one_mul] using
      hproj_jet_b.change_width (v := u) le_rfl hO_sub hmask_supp
  let evalSeed : (N₁.row c).ker → X → ℂ := fun q y ↦
    let x := c + (u : ℝ) • y
    ((R_row x (proj x q.val) : ℂ) + Complex.I * (I_row_f x (proj x q.val) : ℂ)) / 2
  have hlin_add (q₁ q₂ : (N₁.row c).ker) (y : X) : evalSeed (q₁ + q₂) y = evalSeed q₁ y + evalSeed q₂ y := by
    simp only [evalSeed, Submodule.coe_add, map_add, Complex.ofReal_add]; ring
  have hlin_smul (a : ℝ) (q : (N₁.row c).ker) (y : X) : evalSeed (a • q) y = (a : ℂ) * evalSeed q y := by
    simp only [evalSeed, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, Complex.ofReal_mul]; ring
  have hzero_off (q : (N₁.row c).ker) (y : X) (hy : c + (u : ℝ) • y ∉ tsupport mask) :
      evalSeed q =ᶠ[𝓝 y] 0 := by
    have hop : IsOpen (tsupport mask)ᶜ := (isClosed_tsupport mask).isOpen_compl
    filter_upwards [((continuous_const.add (continuous_id.const_smul (u : ℝ))).continuousAt).preimage_mem_nhds
      (hop.mem_nhds hy)] with z hz
    have hm0 : mask (c + (u : ℝ) • z) = 0 := image_eq_zero_of_notMem_tsupport hz
    obtain ⟨h1, h2⟩ := hmaskZero _ hm0
    simp [evalSeed, h1, h2]
  have hsm_eval (q : (N₁.row c).ker) : ContDiff ℝ ∞ (evalSeed q) := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : c + (u : ℝ) • y ∈ Ω
    · have haff : ContDiffAt ℝ ∞ (fun z : X ↦ c + (u : ℝ) • z) y :=
        contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ))
      have hpr0 : ContDiffAt ℝ ∞ (fun x : X ↦ proj x q.val) (c + (u : ℝ) • y) :=
        (hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply (contDiffAt_const (c := q.val))
      have hpr : ContDiffAt ℝ ∞ (fun z : X ↦ proj (c + (u : ℝ) • z) q.val) y :=
        ContDiffAt.comp (g := fun x : X ↦ proj x q.val) (f := fun z : X ↦ c + (u : ℝ) • z) y hpr0 haff
      have hR' := Complex.ofRealCLM.contDiff.contDiffAt.comp y (((hRsm.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun z : X ↦ c + (u : ℝ) • z) y haff).clm_apply hpr)
      have hI' := Complex.ofRealCLM.contDiff.contDiffAt.comp y (((hIsm.contDiffAt (opΩ.mem_nhds hy)).comp (f := fun z : X ↦ c + (u : ℝ) • z) y haff).clm_apply hpr)
      exact (hR'.add (contDiffAt_const.mul hI')).div_const 2
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero_off q y fun h ↦ hy (hball (hmask_supp h)))
  let S_comp : Set X := (fun y ↦ c + (u : ℝ) • y) ⁻¹' closedBall c R_ball
  have hcompS : IsCompact S_comp := by
    have hpre : S_comp = closedBall (0 : X) (R_ball / (u : ℝ)) := by
      ext y
      simp only [S_comp, Set.mem_preimage, mem_closedBall, dist_self_add_left, dist_zero_right,
        norm_smul, Real.norm_of_nonneg u.property.le]
      rw [le_div_iff₀ u.property, mul_comm]
    rw [hpre]
    exact isCompact_closedBall (0 : X) (R_ball / (u : ℝ))
  have hsupp_eval (q : (N₁.row c).ker) : tsupport (evalSeed q) ⊆ S_comp := by
    apply closure_minimal _ hcompS.isClosed
    intro y hy; by_contra hout
    exact hy (hzero_off q y fun hm ↦ hout (hmask_supp hm)).eq_of_nhds
  obtain ⟨seed, hseedEq, _, hseedRead⟩ :=
    schwartz_and_reading_of_kernel_eval evalSeed hlin_add hlin_smul hsm_eval hcompS hsupp_eval
  have hseedEq' : ∀ y (q : (N₁.row c).ker),
      seed y q = ((R_row (c + (u : ℝ) • y) (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) +
        Complex.I * (I_row_f (c + (u : ℝ) • y) (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ)) / 2 := by
    intro y q; rw [hseedEq y q]; simp only [evalSeed, hproj_eq]
  have hseedZero : ∀ y, mask (c + (u : ℝ) • y) = 0 → seed y = 0 := by
    intro y hy; ext q; rw [hseedEq y q]
    obtain ⟨h1, h2⟩ := hmaskZero _ hy
    simp [evalSeed, h1, h2]
  let M_eval : ℝ := (H * Real.sqrt 2) ^ P_ord * ((2 : ℝ) ^ L_ord * C_proj) * M_ext * h ^ (-(2 : ℝ) * η_exp)
  have hread := hseedRead rect tests M_eval (by positivity) (by
    intro q z hz Y
    by_cases hit : c + (u : ℝ) • Y ∈ tsupport mask
    · have hY_O : c + (u : ℝ) • Y ∈ O_dom := hmask_O hit
      have hp : z.1 ≤ P_ord := Finset.le_sup (f := Prod.fst) hz
      have hl : z.2 ≤ L_ord := Finset.le_sup (f := Prod.snd) hz
      have hY_norm : ‖Y‖ ≤ H * Real.sqrt 2 * h ^ (-β_exp) := by
        have hm := hmoment (c + (u : ℝ) • Y) hit
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg u.property.le] at hm
        have h1 : (u : ℝ) * ‖Y‖ ≤ (u : ℝ) * (H * Real.sqrt 2 * h ^ (-β_exp)) := by linarith
        exact le_of_mul_le_mul_left h1 u.property
      have hYp : ‖Y‖ ^ z.1 ≤ (H * Real.sqrt 2) ^ P_ord * h ^ (-(2 : ℝ) * η_exp) := by
        calc
          ‖Y‖ ^ z.1 ≤ (H * Real.sqrt 2 * h ^ (-β_exp)) ^ z.1 :=
            pow_le_pow_left₀ (norm_nonneg _) hY_norm z.1
          _ = (H * Real.sqrt 2) ^ z.1 * h ^ (-((z.1 : ℝ) * β_exp)) := by
            rw [mul_pow, ← Real.rpow_mul_natCast hh.le]; congr 2; ring
          _ ≤ (H * Real.sqrt 2) ^ P_ord * h ^ (-(2 : ℝ) * η_exp) := by
            refine mul_le_mul (pow_le_pow_right₀ hH2_1 hp) ?_ (Real.rpow_nonneg hh.le _) (by positivity)
            refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
            have h1 : (z.1 : ℝ) * β_exp ≤ (P_ord : ℝ) * β_exp :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hβ0
            linarith
      have hproj_q : ForcingJet L_ord u O_dom (tsupport mask) (fun x ↦ proj x q.val) (C_proj * ‖q.val‖) := by
        have hev := ForcingJet.linear opO hmask_O (ContinuousLinearMap.apply ℝ Stress0 q.val) hproj_jet_u
        refine hev.increase ?_
        have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q.val‖ ≤ ‖q.val‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
            (T.le_opNorm q.val).trans_eq (mul_comm _ _)
        rw [mul_comm C_proj]; exact mul_le_mul_of_nonneg_right hn hCp0
      have hR_eval := ForcingJet.bilinear opO hmask_O (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
        ContinuousLinearMap.norm_id_le hRjet hproj_q
      have hI_eval := ForcingJet.bilinear opO hmask_O (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
        ContinuousLinearMap.norm_id_le hIjet hproj_q
      let F_x := fun x : X ↦ ((R_row x (proj x q.val) : ℂ) + Complex.I * (I_row_f x (proj x q.val) : ℂ)) / 2
      have hF_jet : ForcingJet L_ord u O_dom (tsupport mask) F_x ((2 : ℝ) ^ L_ord * C_proj * M_ext * ‖q.val‖) := by
        have h1 := (ForcingJet.linear opO hmask_O Complex.ofRealCLM hR_eval).increase
          (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp))
        have h2 := (ForcingJet.linear opO hmask_O (Complex.I • Complex.ofRealCLM) hI_eval).increase
          (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
            change ‖Complex.I * (t : ℂ)‖ ≤ 1 * ‖t‖
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, one_mul]))
        have hsum := ForcingJet.add opO hmask_O h1 h2
        have hdiv := ForcingJet.linear opO hmask_O (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ) hsum
        have hdn : ‖(((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)‖ ≤ 1 / 2 := by
          apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
          intro w; change ‖(((1 / 2 : ℝ) : ℂ)) * w‖ ≤ (1 / 2 : ℝ) * ‖w‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        refine ForcingJet.congr opO hmask_O (hdiv.increase ?_) (fun x _ ↦ by simp [F_x, div_eq_inv_mul])
        calc
          ‖(((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)‖ *
              ((2 : ℝ) ^ L_ord * M_ext * (C_proj * ‖q.val‖) + (2 : ℝ) ^ L_ord * M_ext * (C_proj * ‖q.val‖))
            ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ L_ord * M_ext * (C_proj * ‖q.val‖) + (2 : ℝ) ^ L_ord * M_ext * (C_proj * ‖q.val‖)) :=
              mul_le_mul_of_nonneg_right hdn (by positivity)
          _ = (2 : ℝ) ^ L_ord * C_proj * M_ext * ‖q.val‖ := by ring
      have hev_eq : evalSeed q = fun w ↦ F_x (c + (u : ℝ) • w) := rfl
      rw [hev_eq, local_dilatedJet opO F_x hF_jet.smooth c u u.property.le z.2 Y hY_O]
      have hd_bd := hF_jet.budget.2.2 z.2 hl (c + (u : ℝ) • Y) hit
      calc
        ‖Y‖ ^ z.1 * ((u : ℝ) ^ z.2 * ‖iteratedFDeriv ℝ z.2 F_x (c + (u : ℝ) • Y)‖)
          ≤ ((H * Real.sqrt 2) ^ P_ord * h ^ (-(2 : ℝ) * η_exp)) * ((2 : ℝ) ^ L_ord * C_proj * M_ext * ‖q.val‖) :=
            mul_le_mul hYp hd_bd (mul_nonneg (pow_nonneg u.property.le _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg hh.le _))
        _ = M_eval * ‖q.val‖ := by dsimp only [M_eval]; ring
    · rw [((hzero_off q Y hit).iteratedFDeriv ℝ z.2).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
      positivity)
  rw [hfinrank_K] at hread
  refine ⟨seed, hseedEq', hseedZero, hread.increase (le_of_eq ?_)⟩
  dsimp only [M_eval, C_seed]; ring

omit [BoundarylessManifold IM M] [CompactSpace M] in
/-- **Deliverable 1C (`exists_finite_delayed_hermite_iteration`)**:
Assembles the complete finite delayed Hermite iteration `(seed, inc, balance, A, B, a_cov, b_cov)`
across ALL `m : Fin (depth + 1)` directly from `exists_single_step_hermite_solver` +
`exists_seed_from_folded_rows` using single-step injection `inc := fun k ↦ if k = 0 then seed else 0`:
- `B_tail₁ = 0` and `B_tail₂ = 0` (since `2 ≤ depth`!),
- ALL delayed-Hermite hypotheses (`hseedSum`, `hbal0`, `hseedEq`, `hprefZero`, `hbalOut`, `hlink`,
  `hinject`, `hvisit`, `hprof`, `htail₁`, `htail₂`) are PROVED,
- ALL constants `(cost_d, feed_d, C_prof_max)` are strictly **pre-state**! -/
theorem exists_finite_delayed_hermite_iteration
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (stage depth N_ord M_ann G_ord : ℕ) (hdepth : 2 ≤ depth)
    (hN7 : 7 ≤ N_ord) (hMN : M_ann ≤ N_ord) (hG1 : 1 ≤ G_ord)
    (floor cap B_row I_row freq Bβ cG G₀ Cχ B_gram B_comp B_left H C_ratio : ℝ)
    (hfloor : 0 < floor) (hcap : 0 ≤ cap)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hCχ0 : 0 ≤ Cχ)
    (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hH1 : 1 ≤ H) (hCrat0 : 0 ≤ C_ratio) :
    let dbl := exists_slot_double_rows_rectangle (n := n) (M := M) (qFrame := qDim) (Vg := Stress0)
      floor cap hfloor hcap
    let grid : ℕ → ℕ → Finset (ℕ × ℕ) := dbl.choose
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    ∃ (cost_d feed_d : Fin (depth + 1) → ℝ) (C_prof_max : ℝ),
      (∀ m, 0 ≤ cost_d m) ∧ (∀ m, 0 ≤ feed_d m) ∧ 0 ≤ C_prof_max ∧
      ∀ (par : PhysicalFeedbackParameters n stage)
        {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc),
        N₁.metric = (fun _ ↦ registeredStressCoordinateMetric n) → N₁.stress = j_st →
        ∀ (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
          (t : body (P.sheet j_slot) (P.arity j_slot))
          {h : ℝ}, 0 < h → h ≤ 1 →
        SlotInverseConditioning P j_slot c hc t (h ^ par.η) floor cap B_gram B_comp B_left →
        ∀ {ord : ℕ} {t_row : ℝ}, hgrade 0 + 1 ≤ ord →
        PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row →
        ∀ (b bχ u R_ann : Pos), (b : ℝ) ≤ 2 * t_row → (b : ℝ) ≤ 1 →
        (u : ℝ) ≤ b → (u : ℝ) ≤ bχ → (u : ℝ) ≤ 1 →
        (u : ℝ) / (b : ℝ) ≤ C_ratio * h ^ (7 * (blockExponent stage / 5120)) →
        ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ C_ratio * h ^ (7 * (blockExponent stage / 5120)) →
        ∀ {R_ball Δ R₀ R_B F₀ E₀ : ℝ}, closedBall c R_ball ⊆ P.window ∩ chart.target →
        PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R_ball) b Δ (hgrade 0 + 1) cG G₀ R₀ R_B F₀ E₀ →
        ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq →
        ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ →
        ∀ (gate : ℕ → X → ℝ),
        (∀ m, ContDiff ℝ ∞ (gate m)) →
        (∀ m, HasCompactSupport (gate m)) →
        (∀ m, tsupport (gate m) ⊆ closedBall c R_ball) →
        (∀ m, ∀ x ∈ tsupport (gate m), gate (m + 1) x = 1) →
        (∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ univ univ (gate m.val) Cχ) →
        (∀ m : Fin (depth + 1), ∀ x ∈ tsupport (fderiv ℝ (gate m.val)), (R_ann : ℝ) ≤ dist x c) →
        ∀ {O_dom : Set X}, IsOpen O_dom → O_dom ⊆ P.window ∩ chart.target →
        ∀ (mask : X → ℝ), tsupport mask ⊆ closedBall c R_ball →
        tsupport mask ⊆ O_dom →
        (∀ m, ∀ x ∈ tsupport mask, gate m x = 1) →
        ∀ (R_row I_row_f : X → StrongDual ℝ Stress0),
        ContDiffOn ℝ ∞ R_row (P.window ∩ chart.target) →
        ContDiffOn ℝ ∞ I_row_f (P.window ∩ chart.target) →
        (∀ x, mask x = 0 → R_row x = 0 ∧ I_row_f x = 0) →
        ∀ {M_ext : ℝ}, 0 ≤ M_ext →
        ForcingJet ((rect ⟨2, by omega⟩).sup Prod.snd) u O_dom (tsupport mask) R_row M_ext →
        ForcingJet ((rect ⟨2, by omega⟩).sup Prod.snd) u O_dom (tsupport mask) I_row_f M_ext →
        ∀ {β_seed : ℝ}, 0 ≤ β_seed →
        (∀ x ∈ tsupport mask, dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-β_seed)) →
        (((rect ⟨2, by omega⟩).sup Prod.fst : ℕ) : ℝ) * β_seed ≤ 2 * par.η →
        ∀ {κ : Type*} [DecidableEq κ] (l_key : κ) (k_harm : ℤ), 0 < k_harm →
        ∀ (φ : κ → X → ℝ) (wave : κ → ℝ) (center_ph : X),
        (k_harm : ℝ) * (u : ℝ) ^ 2 = 2 * wave l_key →
        (∀ x ∈ closedBall c R_ball, φ l_key =ᶠ[𝓝 x] fun z ↦
          (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) (z - center_ph)) →
        let field := P.original j_slot
        let pt := (c, field.offset c + P.samplingRadius • t.val)
        let phys := field.angular.physical pt (field.inside c hc t)
        let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
        let G_map := F₁ ∘ (chart.symm : X → M)
        let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
        let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
        let feed_M := fun m : Fin (depth + 1) ↦ feed_d m * M_ext
        let unit_M := registeredTerminalDrive cost_d feed_M
        ∃ (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (balance : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (A B : Fin (depth + 1) → SchwartzMap X ℂ)
          (a_cov b_cov : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X)),
          let pref := fun m : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix inc m.val
          seed = ∑ m ∈ Finset.range (depth + 1), inc m ∧
          balance 0 = 0 ∧
          inc (depth - 1) = 0 ∧
          inc depth = 0 ∧
          (∀ y (q : (N₁.row c).ker), seed y q =
            ((R_row (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) : ℂ) +
              Complex.I * (I_row_f (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) : ℂ)) / 2) ∧
          (∀ y, mask (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0) ∧
          (∀ m : Fin (depth + 1),
            tsupport (balance m.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
              (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val)) ∧
          (∀ m : Fin (depth + 1), ∀ y (q : (N₁.row c).ker),
            let x := c + (u : ℝ) • y
            let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier (A m) (B m) (a_cov m) (b_cov m)
            let kv := proj x q.val
            (homogeneousStress N₁.stress G_map (fun z ↦ gate m.val z • (cov z).1) x kv : ℂ) +
              Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ gate m.val z • (cov z).2) x kv : ℂ) =
              carrier x * (balance m.castSucc y q + (pref m.succ y q - pref m.castSucc y q) - balance m.succ y q)) ∧
          (∀ m : Fin (depth + 1),
            RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
              (feed_M m * h ^ (registeredTerminalDriveExponent par m.val))) ∧
          (∀ m : Fin (depth + 1), ∀ value : ℝ,
            RegisteredFineReading (rect m.castSucc) tests (balance m.castSucc + (pref m.succ - pref m.castSucc)) value →
            RegisteredFineReading (rect m.succ) tests (balance m.succ)
              (cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value)) ∧
          (∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
            RegisteredProfileCosts (hgrade m.val) deg (A m) (B m) (a_cov m) (b_cov m)
              (C_prof_max * (unit_M m.val + feed_M m) * h ^ (-(3 : ℝ) * par.η))) := by
  classical
  intro dbl grid hgrade rect
  obtain ⟨_, hcap_ord, hstep_ord⟩ :=
    registered_primary_orders grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1)
  have hge_G (s : ℕ) (hs : s ≤ depth + 1) : G_ord ≤ hgrade s := by
    have hmono : Monotone (registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord) := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      have hst := (registered_primary_orders grid (registeredPrimarySectionSlots grid) N_ord G_ord (k + 1)).2.2 0 (Nat.succ_pos k)
      have h1 : registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord k + 1 ≤
          registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (k + 1) := by
        simpa using hst.2.2.2
      omega
    have h0 := hmono (Nat.zero_le (depth + 1 - s))
    simpa [hgrade, registeredPrimaryOrder] using h0
  have hgrade_ge1 (m : Fin (depth + 1)) : 1 ≤ hgrade m.val := hG1.trans (hge_G m.val (by omega))
  have hstep_all := exists_single_step_hermite_solver (M := M) j_st floor cap B_row I_row freq Bβ
    cG G₀ Cχ B_gram B_comp B_left hfloor hcap hB0 hI0 hf0 hβ0 hcG hG₀ hCχ0 hBg0 hBc0 hBl0
  choose C_prof_fn C_step_fn hCp_nn hCs_nn hsolve_step using fun m : Fin (depth + 1) ↦
    hstep_all (hgrade m.val) (hgrade_ge1 m)
  obtain ⟨C_seed, hCseed0, hseed_make⟩ := exists_seed_from_folded_rows (n := n) (M := M)
    B_row I_row H hB0 hH1 (rect ⟨2, by omega⟩)
  let cost_d : Fin (depth + 1) → ℝ := fun m ↦ C_step_fn m * C_ratio
  let feed_d : Fin (depth + 1) → ℝ := fun m ↦ if m.val = 2 then C_seed else 0
  let C_prof_max : ℝ := ∑ m : Fin (depth + 1), C_prof_fn m
  have hnc : ∀ m, 0 ≤ cost_d m := fun m ↦ mul_nonneg (hCs_nn m) hCrat0
  have hnf : ∀ m, 0 ≤ feed_d m := fun m ↦ by dsimp only [feed_d]; split_ifs <;> [exact hCseed0; exact le_rfl]
  have hCpmax0 : 0 ≤ C_prof_max := Finset.sum_nonneg fun m _ ↦ hCp_nn m
  refine ⟨cost_d, feed_d, C_prof_max, hnc, hnf, hCpmax0, ?_⟩
  intro par Host law body F₁ chart σ₁ N₁ yc P hmet hstress j_slot c hc t h hh hh1 cond ord t_row hord
    paid b bχ u R_ann hfit_b hb1 hub hubχ hu1 hrat_b hrat_χ R_ball Δ R₀ R_B F₀ E₀ hball geoRef hξ hβ
    gate hgateReg hgateComp hgateSupp hgateNested hgateJet hgateAnn O_dom opO hO_sub mask hmask_supp hmask_O
    hgateFlat R_row I_row_f hRsm hIsm hmaskZero M_ext hM0 hRjet hIjet β_seed hβs0 hmoment hbeta_eta
    κ _ l_key k_harm hk_pos φ wave center_ph hpulse haff
    field pt phys tests G_map carrier proj feed_M unit_M
  have hL2_ord : (rect ⟨2, by omega⟩).sup Prod.snd ≤ ord := by
    have hst1 := hstep_ord 1 (by omega)
    have hreq2 : rect ⟨2, by omega⟩ =
        registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade 2) := by
      dsimp only [rect, registeredPrimaryRectangles, hgrade]
    rw [hreq2]
    exact (hst1.2.1.trans (hcap_ord 1)).trans (Nat.le_of_succ_le hord)
  obtain ⟨seed, hseedEq, hseedZero, hseedRead⟩ := hseed_make P hmet c hc hL2_ord paid b u hfit_b hb1 hub
    hball opO hO_sub mask hmask_supp hmask_O R_row I_row_f hRsm hIsm hmaskZero hM0 hRjet hIjet
    hh hh1 hβs0 hmoment hbeta_eta tests
  let inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) := fun k ↦ if k = 0 then seed else 0
  have hseedSum : seed = ∑ m ∈ Finset.range (depth + 1), inc m := by
    have h0 : 0 ∈ Finset.range (depth + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0]
    · simp [inc]
    · intro k _ hk; simp [inc, hk]
    · intro h0'; exact absurd h0 h0'
  have hinc_tail1 : inc (depth - 1) = 0 := by simp [inc, show depth - 1 ≠ 0 by omega]
  have hinc_tail2 : inc depth = 0 := by simp [inc, show depth ≠ 0 by omega]
  let pref : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) :=
    fun m ↦ registeredDelayedPrefix inc m.val
  have hdelta_eq (m : Fin (depth + 1)) : pref m.succ - pref m.castSucc = if m.val = 2 then seed else 0 := by
    change registeredDelayedPrefix inc (m.val + 1) - registeredDelayedPrefix inc m.val = _
    rw [registered_delayed_prefix_step inc m.val]
    by_cases hm : m.val = 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, ite_eq_left_iff.mpr fun h ↦ absurd hm h]; simp [inc, hm]
    · by_cases h2 : 2 ≤ m.val
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        simp [inc, show m.val - 2 ≠ 0 by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  have hprefZero : ∀ y, mask (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0 := by
    intro y hy m
    change (∑ k ∈ Finset.range (m.val - 2), inc k) y = 0
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    dsimp only [inc]; split_ifs
    · exact hseedZero y hy
    · rfl
  have hinject : ∀ m : Fin (depth + 1),
      RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
        (feed_M m * h ^ (registeredTerminalDriveExponent par m.val)) := by
    intro m
    rw [hdelta_eq m]
    by_cases hm : m.val = 2
    · have hm_eq : m.castSucc = ⟨2, by omega⟩ := Fin.ext hm
      have hexp : registeredTerminalDriveExponent par m.val = -(2 : ℝ) * par.η := by
        unfold registeredTerminalDriveExponent; rw [hm]; simp
      have hfm : feed_M m = C_seed * M_ext := by simp [feed_M, feed_d, hm]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hm_eq, hexp, hfm]
      exact hseedRead
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have hfm0 : feed_M m = 0 := by simp [feed_M, feed_d, hm]
      rw [hfm0, zero_mul]
      refine ⟨le_rfl, fun j ↦ ?_, ?_, ?_⟩ <;> · rw [map_zero, map_zero, mul_zero]
  have hε_pos : 0 < h ^ par.η := Real.rpow_pos_of_pos hh _
  have hε1 : h ^ par.η ≤ 1 := Real.rpow_le_one hh.le hh1 par.eta_pos.le
  have hεinv_eq : (h ^ par.η)⁻¹ = h ^ (-par.η) := (Real.rpow_neg hh.le par.η).symm
  have hratio_le : max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) ≤
      C_ratio * h ^ (7 * (blockExponent stage / 5120)) := max_le hrat_b hrat_χ
  have hdrive_all := registered_terminal_driven_balance par cost_d feed_M hnc
    (fun m ↦ mul_nonneg (hnf m) hM0)
  have hunit_nn : ∀ i, 0 ≤ unit_M i := hdrive_all.1
  let rate := registeredTerminalDriveExponent par
  let StepData (k : ℕ) (hk : k ≤ depth + 1) : Type _ :=
    { dat :
        (Fin (k + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) ×
        (Fin k → SchwartzMap X ℂ) ×
        (Fin k → SchwartzMap X ℂ) ×
        (Fin k → SchwartzMap X (StrongDual ℝ X)) ×
        (Fin k → SchwartzMap X (StrongDual ℝ X)) //
      let bal := dat.1
      let A_k := dat.2.1
      let B_k := dat.2.2.1
      let a_k := dat.2.2.2.1
      let b_k := dat.2.2.2.2
      bal 0 = 0 ∧
      (∀ i : Fin (k + 1), RegisteredFineReading (rect ⟨i.val, by omega⟩) tests (bal i)
        (unit_M i.val * h ^ (rate i.val))) ∧
      (∀ i : Fin k,
        tsupport (bal i.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
          (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate i.val)) ∧
      (∀ i : Fin k, ∀ y (q : (N₁.row c).ker),
        let x := c + (u : ℝ) • y
        let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier (A_k i) (B_k i) (a_k i) (b_k i)
        let kv := proj x q.val
        (homogeneousStress N₁.stress G_map (fun z ↦ gate i.val z • (cov z).1) x kv : ℂ) +
          Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ gate i.val z • (cov z).2) x kv : ℂ) =
          carrier x * (bal i.castSucc y q +
            (pref (⟨i.val, by omega⟩ : Fin (depth + 1)).succ y q -
              pref (⟨i.val, by omega⟩ : Fin (depth + 1)).castSucc y q) - bal i.succ y q)) ∧
      (∀ i : Fin k, ∀ value : ℝ,
        RegisteredFineReading (rect (⟨i.val, by omega⟩ : Fin (depth + 1)).castSucc) tests
          (bal i.castSucc +
            (pref (⟨i.val, by omega⟩ : Fin (depth + 1)).succ -
              pref (⟨i.val, by omega⟩ : Fin (depth + 1)).castSucc)) value →
        RegisteredFineReading (rect (⟨i.val, by omega⟩ : Fin (depth + 1)).succ) tests (bal i.succ)
          (cost_d ⟨i.val, by omega⟩ * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value)) ∧
      (∀ i : Fin k, ∀ deg ≤ hgrade i.val,
        RegisteredProfileCosts (hgrade i.val) deg (A_k i) (B_k i) (a_k i) (b_k i)
          (C_prof_max * (unit_M i.val + feed_M ⟨i.val, by omega⟩) * h ^ (-(3 : ℝ) * par.η))) }
  have hbuild : ∀ (k : ℕ) (hk : k ≤ depth + 1), Nonempty (StepData k hk) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨⟨(fun _ ↦ 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0), rfl, ?_, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
      intro i
      have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
      have hu0 : unit_M i.val = 0 := by rw [hi0]; rfl
      rw [hu0, zero_mul]
      refine ⟨le_rfl, fun j ↦ ?_, ?_, ?_⟩ <;> · rw [map_zero, map_zero, mul_zero]
    | succ k ih =>
      intro hk
      obtain ⟨⟨⟨bal, A_k, B_k, a_k, b_k⟩, hbal0_k, hbalRead_k, hsupp_k, hlink_k, hvisit_k, hprof_k⟩⟩ :=
        ih (by omega)
      dsimp only at hbal0_k hbalRead_k hsupp_k hlink_k hvisit_k hprof_k
      let m : Fin (depth + 1) := ⟨k, by omega⟩
      let src_m := bal (Fin.last k) + (pref m.succ - pref m.castSucc)
      have hkept_m : ∀ y, gate k (c + (u : ℝ) • y) • src_m y = src_m y := by
        intro y
        have hbal_kept : gate k (c + (u : ℝ) • y) • bal (Fin.last k) y = bal (Fin.last k) y := by
          cases k with
          | zero =>
            ext q
            change (gate 0 (c + (u : ℝ) • y) • bal 0 y) q = (bal 0 y) q
            rw [hbal0_k]; simp
          | succ k' =>
            have hlast : (Fin.last (k' + 1) : Fin (k' + 1 + 1)) = (Fin.last k').succ := rfl
            rw [hlast]
            by_cases hit : c + (u : ℝ) • y ∈ tsupport (gate k')
            · rw [hgateNested k' _ hit, one_smul]
            · have hnot : y ∉ tsupport (bal (Fin.last k').succ : X → (N₁.row c).ker →L[ℝ] ℂ) :=
                fun hm ↦ hit (hsupp_k (Fin.last k') hm)
              have hz0 : (bal (Fin.last k').succ : X → (N₁.row c).ker →L[ℝ] ℂ) y = 0 :=
                image_eq_zero_of_notMem_tsupport hnot
              ext q
              rw [hz0]; simp
        have hpref_kept (i_p : Fin (depth + 1 + 1)) : gate k (c + (u : ℝ) • y) • pref i_p y = pref i_p y := by
          by_cases hit : c + (u : ℝ) • y ∈ tsupport mask
          · rw [hgateFlat k _ hit, one_smul]
          · have hmz : mask (c + (u : ℝ) • y) = 0 := image_eq_zero_of_notMem_tsupport hit
            ext q; simp [hprefZero y hmz i_p]
        change gate k (c + (u : ℝ) • y) • (bal (Fin.last k) y + (pref m.succ y - pref m.castSucc y)) =
          bal (Fin.last k) y + (pref m.succ y - pref m.castSucc y)
        rw [smul_add, smul_sub, hbal_kept, hpref_kept m.succ, hpref_kept m.castSucc]
      let V_in : ℝ := (unit_M k + feed_M m) * h ^ (rate k)
      have hsrc_read : RegisteredFineReading (rect m.castSucc) tests src_m V_in := by
        have h1 : RegisteredFineReading (rect m.castSucc) tests (bal (Fin.last k)) (unit_M k * h ^ (rate k)) :=
          hbalRead_k (Fin.last k)
        have h2 : RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
            (feed_M m * h ^ (rate k)) := hinject m
        exact (h1.terminal_add h2).increase (le_of_eq (by dsimp only [V_in]; ring))
      have hord_m : hgrade k + 1 ≤ ord := (Nat.succ_le_succ (hcap_ord k)).trans hord
      have hgeo_m : PhysicalSourceRowGeometry j_st σ₁ G_map N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R_ball) b Δ (hgrade k + 1) cG G₀ R₀ R_B F₀ E₀ :=
        { smooth := geoRef.smooth
          immersion := geoRef.immersion
          gram := geoRef.gram
          position := fun j hj ↦ geoRef.position j (hj.trans (Nat.succ_le_succ (hcap_ord k)))
          frameSmooth := geoRef.frameSmooth
          strengthSmooth := geoRef.strengthSmooth
          components := geoRef.components
          reading := geoRef.reading
          onto := geoRef.onto
          rowSmooth := geoRef.rowSmooth
          rows := fun d hd1 hd ↦ geoRef.rows d hd1 (hd.trans (Nat.succ_le_succ (hcap_ord k)))
          inverse := geoRef.inverse
          normal := geoRef.normal
          frameJets := fun j hj ↦ geoRef.frameJets j (hj.trans (Nat.succ_le_succ (hcap_ord k))) }
      have hrect_eq_m : rect m.castSucc =
          registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade k) := by
        dsimp only [rect, registeredPrimaryRectangles, hgrade, m]; rfl
      let V_opt : ℝ := sInf {v : ℝ | RegisteredFineReading (rect m.castSucc) tests src_m v}
      obtain ⟨hVopt_read, hVopt_le⟩ := registeredFineReading_sInf hsrc_read
      have hVopt_le_in : V_opt ≤ V_in := hVopt_le V_in hsrc_read
      obtain ⟨A_m, B_m, a_m, b_m, nextBal, hnextSupp, hnextLink, hnextProf, hnextRead⟩ :=
        hsolve_step m P hmet hstress j_slot c hc t hε_pos hε1 cond hord_m paid b bχ u hfit_b hb1
          hub hubχ hu1 hball hgeo_m hξ hβ (gate k) (hgateReg k) (hgateComp k) (hgateSupp k)
          (hgateJet m) l_key k_harm hk_pos φ wave center_ph hpulse haff src_m V_opt hkept_m
          (hrect_eq_m ▸ hVopt_read)
      have hfit_succ : (rect m.succ).sup Prod.fst + max 1 M_ann ≤ hgrade k ∧ (rect m.succ).sup Prod.snd ≤ hgrade k := by
        have hst := hstep_ord k (by omega)
        have hreq_eq : rect m.succ = registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade (k + 1)) := by
          dsimp only [rect, registeredPrimaryRectangles, hgrade, m]; rfl
        rw [hreq_eq]
        dsimp only [hgrade] at hst ⊢
        exact ⟨by have h1 := hst.1; omega, hst.2.1⟩
      have hvisit_m : ∀ value : ℝ,
          RegisteredFineReading (rect m.castSucc) tests src_m value →
          RegisteredFineReading (rect m.succ) tests nextBal
            (cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value) := by
        intro value hval
        have hraw := hnextRead M_ann R_ann (hgateAnn m) (rect m.succ) hfit_succ.1 hfit_succ.2
        refine hraw.increase ?_
        rw [hεinv_eq]
        have hv_le : V_opt ≤ value := hVopt_le value hval
        have hmul1 : C_step_fn m * max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * h ^ (-par.η) ≤
            C_step_fn m * (C_ratio * h ^ (7 * (blockExponent stage / 5120))) * h ^ (-par.η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le (hCs_nn m)) (Real.rpow_nonneg hh.le _)
        have hmul2 : 0 ≤ C_step_fn m * (C_ratio * h ^ (7 * (blockExponent stage / 5120))) * h ^ (-par.η) := by
          have h1 := hCs_nn m; positivity
        calc
          C_step_fn m * max ((u : ℝ) / (b : ℝ)) (((u : ℝ) / (R_ann : ℝ)) ^ M_ann) * h ^ (-par.η) * V_opt
            ≤ C_step_fn m * (C_ratio * h ^ (7 * (blockExponent stage / 5120))) * h ^ (-par.η) * value :=
              mul_le_mul hmul1 hv_le hVopt_read.1 hmul2
          _ = cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value := by
              dsimp only [cost_d]; ring
      have hbal_next_read : RegisteredFineReading (rect ⟨k + 1, by omega⟩) tests nextBal
          (unit_M (k + 1) * h ^ (rate (k + 1))) := by
        have h1 := hvisit_m V_in hsrc_read
        have hunit_step : unit_M (k + 1) = cost_d m * (unit_M k + feed_M m) := by
          change (if hi : k < depth + 1 then cost_d ⟨k, hi⟩ * (unit_M k + feed_M ⟨k, hi⟩) else 0) = _
          simp only [show k < depth + 1 by omega, ↓reduceDIte]; rfl
        have hrate_step : rate (k + 1) ≤ -par.η + 7 * (blockExponent stage / 5120) + rate k := by
          have hmarg : par.η ≤ physicalFeedbackMargin stage / 4 :=
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
              par.determinant_loss
          have he : par.η ≤ 7 * (blockExponent stage / 5120) := by
            unfold physicalFeedbackMargin at hmarg; linarith [blockExponent_pos stage]
          have hlo : ((k + 1 - 2 : ℕ) : ℝ) ≤ ((k - 2 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hmul := mul_le_mul_of_nonneg_right hlo (par.eta_pos.le.trans he)
          unfold rate registeredTerminalDriveExponent
          push_cast at hmul ⊢
          linarith
        refine h1.increase ?_
        rw [hunit_step]
        have hre : cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * V_in =
            cost_d m * (unit_M k + feed_M m) * h ^ (-par.η + 7 * (blockExponent stage / 5120) + rate k) := by
          dsimp only [V_in]
          rw [Real.rpow_add hh, Real.rpow_add hh]; ring
        rw [hre]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 hrate_step)
          (mul_nonneg (hnc m) (add_nonneg (hunit_nn k) (mul_nonneg (hnf m) hM0)))
      have hprof_m : ∀ deg ≤ hgrade k, RegisteredProfileCosts (hgrade k) deg A_m B_m a_m b_m
          (C_prof_max * (unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η)) := by
        intro deg hdeg
        refine (hnextProf deg hdeg).mono ?_
        rw [hεinv_eq]
        have hCp_le : C_prof_fn m ≤ C_prof_max := Finset.single_le_sum (fun i _ ↦ hCp_nn i) (Finset.mem_univ m)
        have hexp_3 : -(3 : ℝ) * par.η ≤ -par.η + rate k := by
          have hmarg : par.η ≤ physicalFeedbackMargin stage / 4 :=
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
              par.determinant_loss
          have he : par.η ≤ 7 * (blockExponent stage / 5120) := by
            unfold physicalFeedbackMargin at hmarg; linarith [blockExponent_pos stage]
          have hhi : (k : ℝ) ≤ ((k - 2 + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have h1 := mul_le_mul_of_nonneg_right hhi par.eta_pos.le
          have h2 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (k - 2))
          unfold rate registeredTerminalDriveExponent
          push_cast at h1 h2 ⊢; linarith
        have hpow_le : h ^ (-par.η) * V_in ≤ (unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η) := by
          dsimp only [V_in]
          rw [mul_left_comm, ← Real.rpow_add hh]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 hexp_3)
            (add_nonneg (hunit_nn k) (mul_nonneg (hnf m) hM0))
        calc
          C_prof_fn m * h ^ (-par.η) * V_opt
            ≤ C_prof_max * (h ^ (-par.η) * V_in) := by
              rw [mul_assoc]
              exact mul_le_mul hCp_le (mul_le_mul_of_nonneg_left hVopt_le_in (Real.rpow_nonneg hh.le _))
                (mul_nonneg (Real.rpow_nonneg hh.le _) hVopt_read.1) hCpmax0
          _ ≤ C_prof_max * ((unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η)) :=
              mul_le_mul_of_nonneg_left hpow_le hCpmax0
          _ = _ := by ring
      refine ⟨⟨(Fin.snoc (α := fun _ ↦ SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) bal nextBal,
          Fin.snoc (α := fun _ ↦ SchwartzMap X ℂ) A_k A_m,
          Fin.snoc (α := fun _ ↦ SchwartzMap X ℂ) B_k B_m,
          Fin.snoc (α := fun _ ↦ SchwartzMap X (StrongDual ℝ X)) a_k a_m,
          Fin.snoc (α := fun _ ↦ SchwartzMap X (StrongDual ℝ X)) b_k b_m),
        ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · change Fin.snoc (α := fun _ ↦ SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) bal nextBal (0 : Fin (k + 1)).castSucc = 0
        rw [Fin.snoc_castSucc]; exact hbal0_k
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last, Fin.val_last] using hbal_next_read
        · intro j; simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hbalRead_k j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.succ_last, Fin.snoc_last, Fin.val_last] using hnextSupp
        · intro j
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          simpa only [h1, Fin.snoc_castSucc, Fin.val_castSucc] using hsupp_k j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro y q
          have hsrc_yq : (src_m y) q = (bal (Fin.last k) y) q + ((pref m.succ y) q - (pref m.castSucc y) q) := rfl
          have h := hnextLink y q
          rw [hsrc_yq] at h
          simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.val_last] using h
        · intro j y q
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          simpa only [h1, Fin.snoc_castSucc, Fin.val_castSucc] using hlink_k j y q
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro value hval
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.val_last] at hval ⊢
          exact hvisit_m value hval
        · intro j value hval
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          simp only [h1, Fin.snoc_castSucc, Fin.val_castSucc] at hval ⊢
          exact hvisit_k j value hval
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro deg hdeg
          simp only [Fin.snoc_last, Fin.val_last] at hdeg ⊢
          exact hprof_m deg hdeg
        · intro j deg hdeg
          simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hdeg ⊢
          exact hprof_k j deg hdeg
  obtain ⟨⟨⟨bal, A_all, B_all, a_all, b_all⟩, hbal0, _, hsupp, hlink, hvisit, hprof⟩⟩ :=
    hbuild (depth + 1) le_rfl
  exact ⟨seed, inc, bal, A_all, B_all, a_all, b_all, hseedSum, hbal0, hinc_tail1, hinc_tail2,
    hseedEq, hprefZero, hsupp, hlink, hinject, hvisit, hprof⟩

end Section3DelayedHermiteStepSolver

end CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
end
