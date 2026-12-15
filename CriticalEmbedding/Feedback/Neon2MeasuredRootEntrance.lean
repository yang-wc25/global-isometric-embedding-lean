import CriticalEmbedding.Feedback.MeasuredRadialFailure
import CriticalEmbedding.Convergence.PhysicalEntryScale
import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Endpoint.ManifoldCases
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Reference.H2Approximation
import CriticalEmbedding.Convergence.PhysicalInitialClass

/-!
# Unconditional Measured Radial Root Entrance to `CriticalEmbedding.PrescribedMetricTarget`

This module provides a **100% unconditional, lightweight** (zero `TerminalSampledShape.lean`
dependency!) root entrance directly into `CriticalEmbedding.PrescribedMetricTarget.{u}`:

1. `unconditional_finiteEmbeddingEntrance`: For every `n ≥ 8` and every compact `T2` smooth
   `n`-manifold `(M, g)` (in any universe `u`), constructs a protected height projection `R`,
   positive margins `(cb, db)`, and for every `BufferedScalarAtlas ι n M`, `μ > 0`, `h > 0`,
   a smooth closed embedding `Fstar : M → E (criticalDim n)` with `‖chartHistoryTensor g μ Fstar‖ ≤ h`
   and `heightMargins (R ∘ Fstar) riemannianEDist cb db`.
2. `quarticBlockPrices_book16`: Shows that choosing `K = fee = fun _ _ => 4` yields the exact
   `16`-book block inequalities `4 * 16 ≤ velocityPrice` and
   `4 * 16 + 2 ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ comparisonPrice` consumed directly by
   `Neon2UnifiedFourthClosure.physicalQuarticPacketSolve_of_twoTier_unified_closure`.
3. `exists_unconditional_measured_radial_execution`: Combines `exists_unit_bufferedScalarAtlas`,
   `exists_measured_grid_execution`, `measured_radial_packet_failure`, and
   `exists_radius_physicalBlockEntrance` to unconditionally install `(Fstar, s, μ = 1)` and produce
   `MeasuredRadialExecution` for ANY pre-state `(orders, request, common, β)`.
4. `prescribedMetricTarget_of_measured_radial_packet_solve`: Reduces the full universe-polymorphic
   `CriticalEmbedding.PrescribedMetricTarget.{u}` to constructing `PhysicalQuarticPacketSolve` at a
   single first positive failure state `(r, p)` (`0 < r`, `p.amplitude ≤ common r`, divided Hessian
   `offer (1/2) 1`, standard `16`-book) for any pre-state choice of `(orders, common, β, centers, windows)`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) rootEntranceFormSeminorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

private abbrev rootMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rootMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rootMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] rootMapNorm rootMapSeminorm rootMapSpace

private abbrev rootMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rootMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := rootMapNorm A B
  infer_instance

attribute [local instance 2300] rootMapOpNorm rootMapTopology

private abbrev rootLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] rootLinearSeminorm

private abbrev rootSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] rootSecondSeminorm

@[reducible] private local instance (priority := 2500) rootEntranceRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

universe u v

local notation "Pos" => {x : ℝ // 0 < x}

set_option linter.style.haveILetI false in
/-- Unconditional finite-embedding entrance for all `n ≥ 8`, requiring zero `TerminalSampledShape`. -/
theorem unconditional_finiteEmbeddingEntrance {n : ℕ} (hn : 8 ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (R : E (criticalDim n) →L[ℝ] E (2 * n + 1)) (cb db κ : ℝ), 0 < cb ∧ 0 < db ∧ 0 < κ ∧
      ∀ {idx : Type v} [Fintype idx] (A : BufferedScalarAtlas idx n M) (μ h : ℝ), 0 < μ → 0 < h →
      ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧
        IsClosedEmbedding F ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
        (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ, E n)) F x v v) ∧
        (∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h) ∧
        Draft.heightMargins (R ∘ F) (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let k := 2 * n + 1
  let pad := criticalDim n - (k + k)
  have room : k + k ≤ criticalDim n := by
    have hm := Nat.mul_le_mul_left n (show 9 ≤ n + 1 by omega)
    dsimp [k, criticalDim]
    omega
  let J : E ((k + k) + pad) ≃ₗᵢ[ℝ] E (criticalDim n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (show (k + k) + pad = criticalDim n by dsimp [pad]; omega))
  let L := J.toLinearIsometry.comp (graphLeft (k + k) pad)
  let R := (graphHeight k k).comp
    ((graphHorizontal (k + k) pad).comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have read (z : E (k + k)) : R (L z) = graphHeight k k z := by
    change graphHeight k k (graphHorizontal (k + k) pad (J.symm (J (graphLeft (k + k) pad z)))) = _
    simp
  obtain ⟨b, hb, embed, imm⟩ := heightExists_of_compact (n := n) (M := M)
  obtain ⟨κ, hκ, lower⟩ := exists_uniform_immersion_gram_lower g b hb imm
  obtain ⟨cb, db, margins⟩ := exists_heightMargins_of_injective_immersion g b
    (hb.of_le (by simp)) embed.injective imm
  obtain ⟨δ, hδ, g₁, first, _⟩ := exists_reserved_height_metric g b hb
  obtain ⟨t, ht, g₂, second, _⟩ := exists_reserved_height_metric g₁ b hb
  let P : M → E k := fun x ↦ t • b x
  have smoothP : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E k) ∞ P :=
    ((t • ContinuousLinearMap.id ℝ (E k)).contMDiff (n := ∞)).comp hb
  have immP (x : M) : Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E k) P x) := by
    intro v w hvw
    change mvfderiv 𝓘(ℝ, E n) (fun y ↦ t • b y) x v = mvfderiv 𝓘(ℝ, E n) (fun y ↦ t • b y) x w at hvw
    rw [mvfderiv_const_scale b t hb x] at hvw
    exact imm x ((smul_right_inj ht.ne').mp hvw)
  have gramP (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
      inducedMetric (I := 𝓘(ℝ, E n)) P x v v = t ^ 2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v v := by
    change inner ℝ (mvfderiv 𝓘(ℝ, E n) (fun y ↦ t • b y) x v)
        (mvfderiv 𝓘(ℝ, E n) (fun y ↦ t • b y) x v) =
      t ^ 2 * inner ℝ (mvfderiv 𝓘(ℝ, E n) b x v) (mvfderiv 𝓘(ℝ, E n) b x v)
    rw [mvfderiv_const_scale b t hb x, smul_apply,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  obtain ⟨ρ, C, hρ, _, correct⟩ := exists_fixed_metric_correction_scheme_of_dimension
    (show n + 2 ≤ k by dsimp [k]; omega) g₂
  have close (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
      |g₂.inner x v v - g₂.inner x v v| ≤ ρ * g₂.inner x v v := by
    rw [sub_self, abs_zero]
    apply mul_nonneg hρ.le
    by_cases hv : v = 0
    · simp [hv]
    · exact (g₂.pos x v hv).le
  refine ⟨R, δ * cb, δ * db, δ ^ 2 * κ, mul_pos hδ margins.1, mul_pos hδ margins.2.1,
    mul_pos (sq_pos_of_pos hδ) hκ, ?_⟩
  intro idx _ A μ h hμ hh
  obtain ⟨B, hB, price⟩ := exists_initial_physical_metric_price A g
  let η := h / B ^ 2
  have hη : 0 < η := div_pos hh (sq_pos_of_pos hB)
  obtain ⟨Q, hQ, hQi, _, error, _⟩ := correct g₂.inner ⟨fun x ↦ ⟨g₂.symm x⟩, g₂.contMDiff⟩ close
    P smoothP immP 1 zero_le_one (η * μ ^ 2) (mul_pos hη (sq_pos_of_pos hμ))
  let G := referenceGraph Q b δ
  have smoothG := contMDiff_referenceGraph hQ hb δ
  have smoothF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (L ∘ G) :=
    L.toContinuousLinearMap.contMDiff.comp smoothG
  have fullGram (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
      inducedMetric (I := 𝓘(ℝ, E n)) (L ∘ G) x v v =
        inducedMetric (I := 𝓘(ℝ, E n)) Q x v v + δ ^ 2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v v := by
    rw [inducedMetric_linear_isometry L (smoothG.mdifferentiableAt (by simp))]
    exact inducedMetric_referenceGraph (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) δ v v
  refine ⟨L ∘ G, smoothF, smoothF.continuous.isClosedEmbedding
    (L.injective.comp (injective_referenceGraph Q embed.injective hδ.ne')), ?_, ?_, ?_, ?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry L (smoothG.mdifferentiableAt (by simp))
      (injective_mfderiv_referenceGraph (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) (hQi x) δ)
  · intro x v
    rw [fullGram, mul_assoc]
    have nonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ, E n)) Q x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ, E n) Q x v) (mvfderiv 𝓘(ℝ, E n) Q x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_left (lower x v) (sq_nonneg δ)).trans (le_add_of_nonneg_left nonneg)
  · apply price _ μ η h hη.le hh.le (le_of_eq (div_mul_cancel₀ _ (sq_pos_of_pos hB).ne'))
    intro x v
    have gramNonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ, E n)) b x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ, E n) b x v) (mvfderiv 𝓘(ℝ, E n) b x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have order : g₂.inner x v v ≤ g.inner x v v := by
      rw [second, first]
      linarith [mul_nonneg (sq_nonneg δ) gramNonneg, mul_nonneg (sq_nonneg t) gramNonneg]
    have err := (error x v).trans
      (mul_le_mul_of_nonneg_left order (mul_nonneg hη.le (sq_nonneg μ)))
    rw [one_pow, one_mul, gramP x v, second x v v, first x v v] at err
    change |(g.inner x v v - inducedMetric (I := 𝓘(ℝ, E n)) (L ∘ G) x v v) / μ ^ 2| ≤ η * g.inner x v v
    rw [fullGram, abs_div, abs_of_pos (sq_pos_of_pos hμ)]
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).mpr
    rw [abs_le] at err ⊢
    constructor <;> linarith only [err.1, err.2]
  · have same : R ∘ (L ∘ G) = graphHeight k k ∘ G := funext fun x ↦ read (G x)
    rw [same]
    exact (heightMargins_referenceGraph Q margins hδ).1

/-- Standard `16`-book prices (`K = fee = fun _ _ => 4`) deliver the exact block velocity
and comparison bounds consumed by `Neon2UnifiedFourthClosure`. -/
theorem quarticBlockPrices_book16 {n : ℕ} {idx : Type v} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype idx]
    {A : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks A}
    (hprices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (fun _ ↦ (4 : ℝ≥0)) (fun _ ↦ (4 : ℝ≥0)))
      (fun _ ↦ quarticBlockVelocityPrice (fun _ ↦ (4 : ℝ≥0)))) (r : ℕ) :
    4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
    4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
      ((blocks.block r).comparisonPrice : ℝ) := by
  have hr := hprices r
  have hr1 := hprices (r + 1)
  have hsum4 : (∑ _i : Fin 4, (4 : ℝ≥0)) = 16 := by
    simp
    norm_num
  constructor
  · rw [hr.2.2.2]
    unfold quarticBlockVelocityPrice
    rw [hsum4]
    push_cast
    exact le_rfl
  · rw [hr.2.2.1, hr1.1]
    unfold quarticBlockComparisonPrice
    rw [hsum4]
    push_cast
    exact le_rfl

/-- **Unconditional `MeasuredRadialExecution` installer** for every `n ≥ 8` and every
compact `T2` smooth `n`-manifold `(M, g)` in any universe `u` (zero `TerminalSampledShape`),
retaining the closed-embedding, immersion, uniform Gram lower bound, and positive-order
reference-row bounds of `Fstar`. -/
theorem exists_unconditional_measured_radial_execution {n : ℕ} (hn : 8 ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M) (guard : ℝ) (hg : 0 < guard)
      (initial : ℝ) (κ : ℝ), 0 < initial ∧ 0 < κ ∧ (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
      ∀ (orders : ℕ → ℕ), ∃ firstCap : ℝ, 0 < firstCap ∧
      ∀ (K fee : ℕ → Fin 4 → ℝ≥0), 0 < (fee 0 1 : ℝ) →
      ∃ blocks : PhysicalTransferBlocks atlas,
        QuarticBlockPrices blocks
          (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
            (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (max (orders r) (blocks.block (r + 1)).grade)) ∧
        ∀ (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
          request 0 ≤ measuredExitCap atlas blocks 0 →
          common 0 ≤ initial → common 1 ≤ firstCap →
          (hβ0 : ∀ r, 0 ≤ β r) → (hβfine : ∀ r, 2 * β r ≤ blockExponent r / 4096) →
          ∃ (Fstar : M → E (criticalDim n)) (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
            (s : Pos),
            IsClosedEmbedding Fstar ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) Fstar x)) ∧
            (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ, E n)) Fstar x v v) ∧
            (∀ (c : I → E n) i, ∀ z ∈ atlas.observationSet c s i, ∀ j,
              1 ≤ j → j ≤ max (blocks.block 1).grade (max 1 (orders 1) + 1) →
              ‖iteratedFDeriv ℝ (j + 1)
                (nativePosition (Fstar ∘ ((atlas.chart i).symm : E n → M)) (c i) s) z‖ ≤ 1 / 2) ∧
            MeasuredRadialExecution atlas guard hg orders K fee blocks request common β
              req pos hβ0 hβfine
              g Fstar smooth s 1 zero_lt_one le_rfl := by
  obtain ⟨I, atlas, hcut⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  obtain ⟨R, cb, db, κ, hcb, hdb, hκ, selectF⟩ := unconditional_finiteEmbeddingEntrance.{u, u} hn g
  obtain ⟨_, _, selectReserve⟩ := exists_measured_grid_execution g atlas hcut
  obtain ⟨reserve, hres, _, _, selectBlocks⟩ := selectReserve R hcb hdb
  obtain ⟨initial, hinit, selectFirstCap⟩ := measured_radial_packet_failure atlas reserve hres
  refine ⟨I, atlas, reserve, hres, initial, κ, hinit, hκ, hcut, ?_⟩
  intro orders
  obtain ⟨firstCap, hfirstCap, toRadial⟩ := selectFirstCap orders
  refine ⟨firstCap, hfirstCap, ?_⟩
  intro K fee hfee01
  obtain ⟨blocks, hprices, hobs, toGrid⟩ := selectBlocks reserve hres le_rfl K fee orders
  refine ⟨blocks, hprices, hobs, ?_⟩
  intro request common β req pos hreq0 hcom0 hcom1 hβ0 hβfine
  let G : ℕ := max (blocks.block 1).grade (max 1 (orders 1) + 1)
  have hG1 : (blocks.block 1).grade ≤ G := le_max_left _ _
  have hGord : max 1 (orders 1) + 1 ≤ G := le_max_right _ _
  let J : ℕ := max (blocks.block 0).grade (G + 1)
  have hJ0 : (blocks.block 0).grade ≤ J := le_max_left _ _
  have hJG : G + 1 ≤ J := le_max_right _ _
  let ε : Pos := ⟨(fee 0 1 : ℝ), hfee01⟩
  let paid := nativeFirstGridBudget atlas blocks request common reserve hres
  let h := installedQuarticAmplitude atlas blocks paid reserve hres
  let spec := nativeFirstGridBudget_entrance atlas blocks request common req pos reserve hres
  let fdp : Pos := firstDemandPrice atlas (blocks.block 1).grade ε ⟨h, spec.1⟩
  let h₀ : ℝ := min (min h (1 / 2)) ((fdp : ℝ) * h)
  have hh₀ : 0 < h₀ := lt_min (lt_min spec.1 (by norm_num)) (mul_pos fdp.property spec.1)
  have hh₀1 : h₀ < 1 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hh₀_le_h : h₀ ≤ h := (min_le_left _ _).trans (min_le_left _ _)
  have hh₀_le_half : h₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hh₀_le_fdp : h₀ ≤ (fdp : ℝ) * h := min_le_right _ _
  obtain ⟨Fstar, smooth, hEmb, hImm, hGram, zeroOrder, hmargins⟩ :=
    selectF atlas 1 h₀ zero_lt_one hh₀
  obtain ⟨δ, hδ, hδ1, _, hEntry⟩ := exists_radius_physicalBlockEntrance atlas blocks.block
    g Fstar smooth 1 h₀ zero_lt_one hh₀ hh₀1 (fun _ ↦ h₀) 1 le_rfl J hJ0 zeroOrder 1 zero_lt_one
  let s : Pos := ⟨δ, hδ⟩
  have hs1 : (s : ℝ) ≤ 1 := hδ1
  have hrows : ∀ c : I → E n, ∃ _hs : (s : ℝ) ≤ 1,
      ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ) * 1) Fstar (atlas.nativeCharts c s i)) z‖ ≤ h := by
    intro c
    refine ⟨hs1, fun i z hz k hk ↦ ?_⟩
    exact ((hEntry s le_rfl c hs1).tensor i z hz k (hk.trans (by omega))).trans hh₀_le_h
  have hzero : ∀ (c : I → E n) i, ∀ z ∈ atlas.observationSet c s i,
      ‖chartHistoryTensor g ((s : ℝ) * 1) Fstar (atlas.nativeCharts c s i) z‖ ≤ (fdp : ℝ) * h := by
    intro c i z hz
    have h0 := (hEntry s le_rfl c hs1).tensor i z hz 0 (Nat.zero_le J)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans hh₀_le_fdp
  have hgrid : MeasuredGridExecution g atlas blocks K fee reserve hres request common β req pos Fstar s 1 :=
    toGrid request common β req pos hreq0 hβ0 hβfine G hG1 ε le_rfl Fstar smooth s 1
      zero_lt_one le_rfl hrows hzero hmargins
  have hposRows : ∀ (c : I → E n) i, ∀ z ∈ atlas.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j + 1) (nativePosition (Fstar ∘ ((atlas.chart i).symm : E n → M)) (c i) s) z‖ ≤ 1 / 2 := by
    intro c i z hz j hj1 hjG
    have hr := (hEntry s le_rfl c hs1).referencePosition i z hz (j + 1) (by omega) (by omega)
    rw [div_one] at hr
    exact hr.trans hh₀_le_half
  refine ⟨Fstar, smooth, s, hEmb, hImm, hGram, hposRows, ?_⟩
  exact toRadial K fee blocks hprices request common β req pos hcom0 hcom1 hβ0 hβfine
    g Fstar smooth s 1 zero_lt_one le_rfl hgrid G hGord hposRows

/-- **Direct Root Reduction to `CriticalEmbedding.PrescribedMetricTarget.{u}`** (retaining the
FULL reached-state, standard-class, low-jet guard, uniform-cap, short-immersion, and divided-Hessian
invariants from `MeasuredRadialExecution` and `unconditional_finiteEmbeddingEntrance`!). -/
theorem prescribedMetricTarget_of_measured_radial_packet_solve (n₀ : ℕ)
    (hsolve :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M],
      ∀ (g : Draft.Metric n M) (I : Finset M) (atlas : BufferedScalarAtlas I n M)
        (guard : ℝ) (hg : 0 < guard) (κ : ℝ) (hκ : 0 < κ),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∃ (orders : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          (∀ r, (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
            (blocks.block r).ε = blockExponent r / 2048) →
          (∀ r, 4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              ((blocks.block r).comparisonPrice : ℝ)) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (orders r) (blocks.block (r + 1)).grade)) →
          ∃ (common β : ℕ → ℝ) (_hpos : ∀ r, 0 < common r)
            (hβ0 : ∀ r, 0 ≤ β r) (hβfine : ∀ r, 2 * β r ≤ blockExponent r / 4096)
            (c : I → E n) (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
            ∀ (Fstar : M → E (criticalDim n))
              (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
              (s : Pos) (hs : (s : ℝ) ≤ 1) (r : ℕ)
              (p : PhysicalIterationState (n := n) (M := M)),
              IsClosedEmbedding Fstar →
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) Fstar x)) →
              (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ, E n)) Fstar x v v) →
              (∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ j,
                1 ≤ j → j ≤ max (blocks.block 1).grade (max 1 (orders 1) + 1) →
                ‖iteratedFDeriv ℝ (j + 1)
                  (nativePosition (Fstar ∘ ((atlas.chart i).symm : E n → M)) (c i) s) z‖ ≤ 1 / 2) →
              0 < r →
              PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r p →
              ‖p.low atlas c s‖ < guard →
              p.amplitude ≤ common r →
              (∃ (analytic : ℕ → ℝ), (∀ k, 0 < analytic k ∧ analytic k ≤ common k) ∧
                p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
                ∃ (h0 : ℝ) (hh0 : 0 < h0) (hh01 : h0 < 1),
                  (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β
                    (finiteExitCap atlas blocks analytic guard hg) guard).Reached
                    (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β)
                    (PhysicalIterationState.first h0 hh0 hh01) r p) →
              let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
              let b := p.width * p.amplitude ^ (blocks.block r).ε
              let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar smooth
                1 zero_lt_one le_rfl r (β r) (hβ0 r) (hβfine r) p windows.phase windows.wavelength
              (Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
                ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
                  let current := (site.scale : ℝ)⁻¹ •
                    (site.reference ∘ ((site.chart i).symm : E n → M))
                  let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                  ForcingJet (orders r) ell (site.chart i).target (site.obs i) Hessian
                    (1 / 2 + 2 + 1 + max 0 1) ∧
                  ∀ j, j + 1 ≤ orders r →
                    ForcingJet j ell (site.chart i).target (site.obs i)
                      (fderiv ℝ Hessian) (1 / 2 + 2 + 1) ∧
                    ∀ (center : E n) (body : Set (E n)) (radius : ℝ),
                      (ell : ℝ) ≤ radius →
                      (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                      (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                      ForcingJet (j + 1) ell (site.chart i).target body
                        (Hessian - fun _ ↦ Hessian center) ((1 / 2 + 2 + 1) * radius)) →
              PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r (β r) p) :
    PrescribedMetricTarget.{u} := by
  apply prescribedMetricTarget_iff_connected_tail.{u}.mpr
  refine ⟨max 8 n₀, ?_⟩
  intro n hn M _ _ _ _ _ _ _ g
  have h8 : 8 ≤ n := (le_max_left 8 n₀).trans hn
  obtain ⟨I, atlas, guard, hg, initial, κ, hinit, hκ, hcut, step1⟩ :=
    exists_unconditional_measured_radial_execution.{u} h8 g
  obtain ⟨orders, hblocks⟩ := hsolve n hn M g I atlas guard hg κ hκ hcut
  obtain ⟨firstCap, hfirstCap, step2⟩ := step1 orders
  let K4 : ℕ → Fin 4 → ℝ≥0 := fun _ _ ↦ 4
  have hfee01 : 0 < (K4 0 1 : ℝ) := by norm_num [K4]
  obtain ⟨blocks, hprices, hobs, step3⟩ := step2 K4 K4 hfee01
  have hblockShape : ∀ r, (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
      (blocks.block r).ε = blockExponent r / 2048 :=
    fun r ↦ ⟨(hprices r).1, (hprices r).2.1⟩
  have hbook16 : ∀ r, 4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        ((blocks.block r).comparisonPrice : ℝ) :=
    fun r ↦ quarticBlockPrices_book16 hprices r
  obtain ⟨common, β, hpos, hβ0, hβfine, c, windows, hpacket⟩ := hblocks blocks hblockShape hbook16 hobs
  let common' : ℕ → ℝ := fun r ↦ min (common r) (min initial firstCap)
  have hpos' : ∀ r, 0 < common' r := fun r ↦ lt_min (hpos r) (lt_min hinit hfirstCap)
  let request : ℕ → ℝ := fun r ↦ min (common' r) (measuredExitCap atlas blocks r)
  have hreq : ∀ r, 0 < request r := fun r ↦ lt_min (hpos' r) (measuredExitCap_pos atlas blocks r)
  have hreq0 : request 0 ≤ measuredExitCap atlas blocks 0 := min_le_right _ _
  have hcom0 : common' 0 ≤ initial := (min_le_right _ _).trans (min_le_left _ _)
  have hcom1 : common' 1 ≤ firstCap := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Fstar, smooth, s, hEmb, hImm, hGram, hposRows, hrad⟩ :=
    step3 request common' β hreq hpos' hreq0 hcom0 hcom1 hβ0 hβfine
  by_contra hno
  unfold MeasuredRadialExecution at hrad
  let paid := nativeFirstGridBudget atlas blocks request common' guard hg
  let h := installedQuarticAmplitude atlas blocks paid guard hg
  let spec := nativeFirstGridBudget_entrance atlas blocks request common' hreq hpos' guard hg
  obtain ⟨hs, hwin⟩ := hrad c
  obtain ⟨first, W, _, _, _, _, hradTail⟩ := hwin windows
  have hpaidBounds : ∀ r, 0 < paid r ∧ paid r ≤ paid r :=
    fun r ↦ ⟨(nativeFirstGridBudget_bounds atlas blocks request common' hreq hpos' guard hg r).1, le_rfl⟩
  have hh0 : h ≤ paid 0 :=
    spec.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 0).trans (min_le_left _ _))
  have hh1 : h ≤ paid 1 :=
    spec.2.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 1).trans (min_le_left _ _))
  obtain ⟨adjusted, hadjBounds, _, _, _, _, hfail⟩ := hradTail paid hpaidBounds hh0 hh1
  obtain ⟨r, p, hrpos, helig, hreached, _, _, hampCom', _, hnotSolve, _, hoffer, _⟩ := hfail hno
  have hampCom : p.amplitude ≤ common r := hampCom'.trans (min_le_left _ _)
  have hstd : PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r p := helig.2.1
  have hlow : ‖p.low atlas c s‖ < guard := helig.2.2.2.2
  let clipped : ℕ → ℝ := fun k ↦ min (min (adjusted k) (common' k)) h
  have hclipPos : ∀ k, 0 < clipped k ∧ clipped k ≤ common k := fun k ↦
    ⟨lt_min (lt_min (hadjBounds k).1 (hpos' k)) spec.1,
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  have hreachPack : ∃ (analytic : ℕ → ℝ), (∀ k, 0 < analytic k ∧ analytic k ≤ common k) ∧
      p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
      ∃ (h0 : ℝ) (hh0 : 0 < h0) (hh01 : h0 < 1),
        (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β
          (finiteExitCap atlas blocks analytic guard hg) guard).Reached
          (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β)
          (PhysicalIterationState.first h0 hh0 hh01) r p :=
    ⟨clipped, hclipPos, helig.2.2.2.1, h, spec.1, spec.2.1, hreached⟩
  have hofferHalf :
      let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
      let b := p.width * p.amplitude ^ (blocks.block r).ε
      let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar smooth
        1 zero_lt_one le_rfl r (β r) (hβ0 r) (hβfine r) p windows.phase windows.wavelength
      Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
        ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
          let current := (site.scale : ℝ)⁻¹ •
            (site.reference ∘ ((site.chart i).symm : E n → M))
          let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
          ForcingJet (orders r) ell (site.chart i).target (site.obs i) Hessian
            (1 / 2 + 2 + 1 + max 0 1) ∧
          ∀ j, j + 1 ≤ orders r →
            ForcingJet j ell (site.chart i).target (site.obs i)
              (fderiv ℝ Hessian) (1 / 2 + 2 + 1) ∧
            ∀ (center : E n) (body : Set (E n)) (radius : ℝ),
              (ell : ℝ) ≤ radius →
              (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
              (∀ y ∈ body, ‖y - center‖ ≤ radius) →
              ForcingJet (j + 1) ell (site.chart i).target body
                (Hessian - fun _ ↦ Hessian center) ((1 / 2 + 2 + 1) * radius) := by
    simpa only [inv_one] using hoffer
  exact hnotSolve (hpacket Fstar smooth s hs r p hEmb hImm hGram (hposRows c) hrpos
    hstd hlow hampCom hreachPack hofferHalf)

#print axioms unconditional_finiteEmbeddingEntrance
#print axioms quarticBlockPrices_book16
#print axioms exists_unconditional_measured_radial_execution
#print axioms prescribedMetricTarget_of_measured_radial_packet_solve

end CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance
