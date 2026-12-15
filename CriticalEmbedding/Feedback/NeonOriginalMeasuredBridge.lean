import CriticalEmbedding.Feedback.MeasuredRadialFailure
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.H2Approximation
import CriticalEmbedding.Convergence.PhysicalEntryScale

/-!
# Original metric to measured radial failure dichotomy on the same installation

Connect an arbitrary smooth Riemannian metric `g` on a compact smooth Hausdorff
`n`-manifold `M` (for `8 ≤ n`, hence for every dimension above the absolute
endpoint threshold) directly to `MeasuredGridExecution` and
`MeasuredRadialExecution` on the exact same installation `(blocks, Fstar, s, μ)`
and exact same least failed positive state `(r, p)`.

The quantifier order is strictly legal throughout:
1. Dimension threshold `8 ≤ n` -> manifold `M` and prescribed metric `g`.
2. Unit buffered scalar atlas `atlas`, height readout `R`, margins `(cb, db)`,
   Gram floor `κ`, height price, and reserve.
3. Guard `0 < guard ≤ reserve` -> `initial` -> forcing-Hessian orders `order`
   and source orders `sourceOrder` -> `firstCap` -> slot prices `(K, fee)` ->
   block family `blocks`.
4. Pre-chosen positive schedules `(request, common)`, slope `0 < μ ≤ 1`, and
   radius cap `0 < upper` -> aligned schedules `(request', common')` and a
   single smooth closed embedding `Fstar` with common scale `s ≤ min upper 1`
   satisfying the slope-independent divided curvature table.
5. Every admissible exponent schedule `β` then shares both
   `MeasuredGridExecution` and `MeasuredRadialExecution`, yielding either
   `∃ F, PrescribedMetricWitness g F` or a least failed positive state `(r, p)`
   with `¬ PhysicalQuarticPacketSolve` and slope-independent forcing Hessian
   jets through `order r` on the full smoothing buffer.
-/

noncomputable section

open Set Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open Convergence Installation Correction.Phase1 Convergence.Smoothing Reference

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance neonBridgeFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

@[reducible] private local instance neonBridgeFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

private abbrev neonBridgeMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonBridgeMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonBridgeMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] neonBridgeMapNorm neonBridgeMapSeminorm neonBridgeMapSpace

private abbrev neonBridgeMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonBridgeMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := neonBridgeMapNorm A B
  infer_instance

attribute [local instance 2300] neonBridgeMapOpNorm neonBridgeMapTopology

private abbrev neonBridgeLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] neonBridgeLinearSeminorm

private abbrev neonBridgeSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] neonBridgeSecondSeminorm

universe u v

variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

@[reducible] private local instance (priority := 2500) neonBridgeRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- Canonical material window family carried by any buffered scalar atlas,
using the closed partition supports and zero nominal phases. -/
def canonicalFeedbackMaterialWindows [Fintype idx] (atlas : BufferedScalarAtlas idx n M) :
    FeedbackMaterialWindows atlas (ℕ ⊕ ℕ) where
  geometry := ⟨fun i ↦ tsupport (atlas.part i), fun _ ↦ isClosed_tsupport _, atlas.subordinate⟩
  phase := fun _ _ _ ↦ 0
  wavelength := fun _ _ ↦ 0

private theorem criticalDim_room_of_eight {d : ℕ} (hd : 8 ≤ d) :
    (2 * d + 1) + (2 * d + 1) ≤ criticalDim d := by
  have hm := Nat.mul_le_mul_left d (show 9 ≤ d + 1 by omega)
  dsimp only [criticalDim]
  omega

/-- Low-dependency finite embedding entrance from `8 ≤ n` and `g`, producing
the protected height readout, margins, and uniform Gram floor before any atlas,
and realizing an arbitrary zeroth-order history-tensor accuracy on any atlas. -/
private theorem finite_embedding_entrance_of_dim (hn : 8 ≤ n) (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (R : CriticalEmbedding.E (criticalDim n) →L[ℝ] CriticalEmbedding.E (2 * n + 1))
      (cb db κ : ℝ), 0 < cb ∧ 0 < db ∧ 0 < κ ∧
      ∀ {Jidx : Type v} [Fintype Jidx] (A : BufferedScalarAtlas Jidx n M) (μ h : ℝ),
      0 < μ → 0 < h →
      ∃ F : M → CriticalEmbedding.E (criticalDim n),
        ContMDiff IM IY ∞ F ∧
        IsClosedEmbedding F ∧
        (∀ x, Function.Injective (mfderiv IM IY F x)) ∧
        (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := IM) F x v v) ∧
        (∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h) ∧
        Draft.heightMargins (R ∘ F) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let k := 2 * n + 1
  let pad := criticalDim n - (k + k)
  have room : k + k ≤ criticalDim n := criticalDim_room_of_eight hn
  let J : CriticalEmbedding.E ((k + k) + pad) ≃ₗᵢ[ℝ] CriticalEmbedding.E (criticalDim n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (show (k + k) + pad = criticalDim n by dsimp only [pad]; omega))
  let L := J.toLinearIsometry.comp (graphLeft (k + k) pad)
  let R := (graphHeight k k).comp
    ((graphHorizontal (k + k) pad).comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have read (z : CriticalEmbedding.E (k + k)) : R (L z) = graphHeight k k z := by
    change graphHeight k k (graphHorizontal (k + k) pad (J.symm (J (graphLeft (k + k) pad z)))) = _
    simp
  obtain ⟨b, hb, embed, imm⟩ := heightExists_of_compact (n := n) (M := M)
  obtain ⟨κ, hκ, lower⟩ := exists_uniform_immersion_gram_lower g b hb imm
  obtain ⟨cb, db, margins⟩ :=
    exists_heightMargins_of_injective_immersion g b (hb.of_le (by simp)) embed.injective imm
  obtain ⟨δ, hδ, g₁, first, _⟩ := exists_reserved_height_metric g b hb
  obtain ⟨t, ht, g₂, second, _⟩ := exists_reserved_height_metric g₁ b hb
  let P : M → CriticalEmbedding.E k := fun x ↦ t • b x
  have smoothP : ContMDiff IM 𝓘(ℝ, CriticalEmbedding.E k) ∞ P :=
    ((t • ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)).contMDiff (n := ∞)).comp hb
  have immP (x : M) : Function.Injective (mfderiv IM 𝓘(ℝ, CriticalEmbedding.E k) P x) := by
    intro v w hvw
    change mvfderiv IM (fun y ↦ t • b y) x v = mvfderiv IM (fun y ↦ t • b y) x w at hvw
    rw [mvfderiv_const_scale b t hb x] at hvw
    exact imm x ((smul_right_inj ht.ne').mp hvw)
  have gramP (x : M) (v : TangentSpace IM x) :
      inducedMetric (I := IM) P x v v = t ^ 2 * inducedMetric (I := IM) b x v v := by
    change inner ℝ (mvfderiv IM (fun y ↦ t • b y) x v) (mvfderiv IM (fun y ↦ t • b y) x v) =
      t ^ 2 * inner ℝ (mvfderiv IM b x v) (mvfderiv IM b x v)
    rw [mvfderiv_const_scale b t hb x, smul_apply,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  obtain ⟨ρ, _, hρ, _, correct⟩ := exists_fixed_metric_correction_scheme_of_dimension
    (show n + 2 ≤ k by dsimp only [k]; omega) g₂
  have close (x : M) (v : TangentSpace IM x) :
      |g₂.inner x v v - g₂.inner x v v| ≤ ρ * g₂.inner x v v := by
    rw [sub_self, abs_zero]
    apply mul_nonneg hρ.le
    by_cases hv : v = 0
    · simp [hv]
    · exact (g₂.pos x v hv).le
  refine ⟨R, δ * cb, δ * db, δ ^ 2 * κ, mul_pos hδ margins.1, mul_pos hδ margins.2.1,
    mul_pos (sq_pos_of_pos hδ) hκ, ?_⟩
  intro Jidx _ A μ h hμ hh
  obtain ⟨B, hB, price⟩ := exists_initial_physical_metric_price A g
  let η := h / B ^ 2
  have hη : 0 < η := div_pos hh (sq_pos_of_pos hB)
  obtain ⟨Q, hQ, hQi, _, error, _⟩ := correct g₂.inner ⟨fun x ↦ ⟨g₂.symm x⟩, g₂.contMDiff⟩ close
    P smoothP immP 1 zero_le_one (η * μ ^ 2) (mul_pos hη (sq_pos_of_pos hμ))
  let G := referenceGraph Q b δ
  have smoothG := contMDiff_referenceGraph hQ hb δ
  have smoothF : ContMDiff IM IY ∞ (L ∘ G) :=
    L.toContinuousLinearMap.contMDiff.comp smoothG
  have fullGram (x : M) (v : TangentSpace IM x) :
      inducedMetric (I := IM) (L ∘ G) x v v =
        inducedMetric (I := IM) Q x v v + δ ^ 2 * inducedMetric (I := IM) b x v v := by
    rw [inducedMetric_linear_isometry L (smoothG.mdifferentiableAt (by simp))]
    exact inducedMetric_referenceGraph
      (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) δ v v
  refine ⟨L ∘ G, smoothF, smoothF.continuous.isClosedEmbedding
    (L.injective.comp (injective_referenceGraph Q embed.injective hδ.ne')), ?_, ?_, ?_, ?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry L (smoothG.mdifferentiableAt (by simp))
      (injective_mfderiv_referenceGraph
        (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) (hQi x) δ)
  · intro x v
    rw [fullGram, mul_assoc]
    have nonneg : 0 ≤ inducedMetric (I := IM) Q x v v := by
      change 0 ≤ inner ℝ (mvfderiv IM Q x v) (mvfderiv IM Q x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_left (lower x v) (sq_nonneg δ)).trans (le_add_of_nonneg_left nonneg)
  · apply price _ μ η h hη.le hh.le (le_of_eq (div_mul_cancel₀ _ (sq_pos_of_pos hB).ne'))
    intro x v
    have gramNonneg : 0 ≤ inducedMetric (I := IM) b x v v := by
      change 0 ≤ inner ℝ (mvfderiv IM b x v) (mvfderiv IM b x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have order : g₂.inner x v v ≤ g.inner x v v := by
      rw [second, first]
      linarith [mul_nonneg (sq_nonneg δ) gramNonneg, mul_nonneg (sq_nonneg t) gramNonneg]
    have err := (error x v).trans
      (mul_le_mul_of_nonneg_left order (mul_nonneg hη.le (sq_nonneg μ)))
    rw [one_pow, one_mul, gramP x v, second x v v, first x v v] at err
    change |(g.inner x v v - inducedMetric (I := IM) (L ∘ G) x v v) / μ ^ 2| ≤ η * g.inner x v v
    rw [fullGram, abs_div, abs_of_pos (sq_pos_of_pos hμ)]
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).mpr
    rw [abs_le] at err ⊢
    constructor <;> linarith only [err.1, err.2]
  · have same : R ∘ (L ∘ G) = graphHeight k k ∘ G := funext fun x ↦ read (G x)
    rw [same]
    exact (heightMargins_referenceGraph Q margins hδ).1

/-- Clamp only slot `0` of a positive request schedule to meet the measured exit cap. -/
private theorem clamp_request_aligned (request : ℕ → ℝ) (req : ∀ r, 0 < request r)
    {cap0 : ℝ} (hcap0 : 0 < cap0) :
    let request' : ℕ → ℝ := fun r ↦ match r with | 0 => min (request 0) cap0 | r + 1 => request (r + 1)
    (∀ r, 0 < request' r) ∧ (∀ r, request' r ≤ request r) ∧
      request' 0 ≤ cap0 ∧ ∀ r, 0 < r → request' r = request r := by
  intro request'
  refine ⟨?_, ?_, min_le_right _ _, ?_⟩
  · intro r
    cases r with
    | zero => exact lt_min (req 0) hcap0
    | succ r => exact req (r + 1)
  · intro r
    cases r with
    | zero => exact min_le_left _ _
    | succ r => exact le_rfl
  · intro r hr
    cases r with
    | zero => exact (Nat.lt_irrefl 0 hr).elim
    | succ r => rfl

/-- Clamp only slots `0` and `1` of a positive common schedule to meet `initial` and `firstCap`. -/
private theorem clamp_common_aligned (common : ℕ → ℝ) (pos : ∀ r, 0 < common r)
    {cap0 cap1 : ℝ} (h0 : 0 < cap0) (h1 : 0 < cap1) :
    let common' : ℕ → ℝ := fun r ↦
      match r with
      | 0 => min (common 0) cap0
      | 1 => min (common 1) cap1
      | r + 2 => common (r + 2)
    (∀ r, 0 < common' r) ∧ (∀ r, common' r ≤ common r) ∧
      common' 0 ≤ cap0 ∧ common' 1 ≤ cap1 := by
  intro common'
  refine ⟨?_, ?_, min_le_right _ _, min_le_right _ _⟩
  · intro r
    match r with
    | 0 => exact lt_min (pos 0) h0
    | 1 => exact lt_min (pos 1) h1
    | r + 2 => exact pos (r + 2)
  · intro r
    match r with
    | 0 => exact min_le_left _ _
    | 1 => exact min_le_left _ _
    | r + 2 => exact le_rfl

omit [T2Space M] [CompactSpace M] in
/-- Scale a smooth installed map with small zeroth-order chart history tensor
to obtain all four required finite tables simultaneously at one positive scale `s`:
ordinary history jets up to `G₁`, fine zeroth-order demand value, unscaled position
rows `≤ 1/2` up to `G₂`, and slope-independent divided curvature rows `≤ 1/2`. -/
private theorem scaled_installation_tables [Fintype idx]
    (atlas : BufferedScalarAtlas idx n M) (g : Draft.Metric n M)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
    {μ h zeroCap upper : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hh : 0 < h) (hzero : 0 < zeroCap) (hupper : 0 < upper)
    (G₁ G₂ : ℕ)
    (zeroOrder : ∀ i, ∀ z ∈ tsupport (atlas.cutoff i),
      ‖chartHistoryTensor g μ Fstar (atlas.chart i) z‖ ≤ min (min h zeroCap) (1 / 2)) :
    ∃ s : Pos, (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
      (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ G₁,
        ‖iteratedFDeriv ℝ k
          (chartHistoryTensor g ((s : ℝ) * μ) Fstar (atlas.nativeCharts c s i)) z‖ ≤ h) ∧
      (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ atlas.observationSet c s i,
        ‖chartHistoryTensor g ((s : ℝ) * μ) Fstar (atlas.nativeCharts c s i) z‖ ≤ zeroCap) ∧
      (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ atlas.observationSet c s i,
        ∀ j, 1 ≤ j → j ≤ G₂ →
          ‖iteratedFDeriv ℝ (j + 1)
            (nativePosition (Fstar ∘ ((atlas.chart i).symm : CriticalEmbedding.E n → M))
              (c i) s) z‖ ≤ 1 / 2) ∧
      (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ atlas.observationSet c s i,
        ∀ k, k + 1 ≤ G₂ →
          ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2)
            (nativePosition (Fstar ∘ ((atlas.chart i).symm : CriticalEmbedding.E n → M))
              (c i) s) z‖ ≤ 1 / 2) := by
  let h₀ := min (min h zeroCap) (1 / 2)
  have hh₀ : 0 < h₀ := lt_min (lt_min hh hzero) (by norm_num)
  have hh₀_h : h₀ ≤ h := (min_le_left _ _).trans (min_le_left _ _)
  have hh₀_zero : h₀ ≤ zeroCap := (min_le_left _ _).trans (min_le_right _ _)
  have hh₀_half : h₀ ≤ 1 / 2 := min_le_right _ _
  let m := max G₁ (G₂ + 1)
  obtain ⟨δ, hδ, hδ₁, table⟩ :=
    exists_initial_native_original_tables atlas g Fstar smooth hμ hh₀ zeroOrder m
  let s : Pos := ⟨min upper δ, lt_min hupper hδ⟩
  have hs_upper : (s : ℝ) ≤ upper := min_le_left _ _
  have hs_δ : (s : ℝ) ≤ δ := min_le_right _ _
  have hs₁ : (s : ℝ) ≤ 1 := hs_δ.trans hδ₁
  have phys (c : idx → CriticalEmbedding.E n) (i : idx) (z : CriticalEmbedding.E n)
      (hz : z ∈ atlas.observationSet c s i) : c i + (s : ℝ) • z ∈ tsupport (atlas.cutoff i) := by
    change z ∈ tsupport (nativeOuterCutoff (atlas.cutoff i) (c i) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  refine ⟨s, hs_upper, hs₁, ?_, ?_, ?_, ?_⟩
  · intro c i z hz k hk
    have hphys := phys c i z hz
    rw [physicalMultiplier_nativeHistory_jet g Fstar μ (atlas.chart i) (atlas.smoothChart i)
      (c i) s (atlas.supportCutoff i hphys) k]
    exact ((table i (c i) s hs_δ z hphys).1 k (hk.trans (le_max_left _ _))).trans hh₀_h
  · intro c i z hz
    have hphys := phys c i z hz
    rw [physicalMultiplier_nativeHistory g Fstar μ (atlas.chart i) (atlas.smoothChart i)
      (c i) s (atlas.supportCutoff i hphys)]
    exact (zeroOrder i _ hphys).trans hh₀_zero
  · intro c i z hz j hj₁ hj₂
    have hphys := phys c i z hz
    have hdiv := (table i (c i) s hs_δ z hphys).2 (j + 1) (by omega)
      ((Nat.add_le_add_right hj₂ 1).trans (le_max_right _ _))
    have hmul := (div_le_iff₀ hμ).mp hdiv
    exact hmul.trans ((mul_le_of_le_one_right hh₀.le hμ₁).trans hh₀_half)
  · intro c i z hz k hk
    have hphys := phys c i z hz
    have hdiv := (table i (c i) s hs_δ z hphys).2 (k + 2) (by omega)
      ((show k + 2 ≤ G₂ + 1 by omega).trans (le_max_right _ _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ), inv_mul_eq_div]
    exact hdiv.trans hh₀_half

/-- A uniform divided-curvature bound `≤ 1/2` discharges the sharper `offer 0 0`
hypothesis in `MeasuredRadialExecution`, removing all `μ⁻¹` dependence. -/
private theorem divided_curvature_zero_zero_allowance {k : ℕ} {v : ℝ} (hv : v ≤ 1 / 2) :
    v ≤ (0 : ℝ) + 1 + (if k = 0 then (0 : ℝ) else 1) := by
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte]
    linarith only [hv]
  · simp only [h0, ↓reduceIte]
    linarith only [hv]

omit [T2Space M] [CompactSpace M] in
/-- The native first-grid budget itself is always an admissible tail schedule. -/
private theorem paid_is_admissible_tail [Fintype idx]
    (atlas : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks atlas)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) :
    let paid := nativeFirstGridBudget atlas blocks request common guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    (∀ r, 0 < paid r ∧ paid r ≤ paid r) ∧ h ≤ paid 0 ∧ h ≤ paid 1 := by
  intro paid h
  have hbounds := nativeFirstGridBudget_bounds atlas blocks request common req pos guard hg
  have hspec := nativeFirstGridBudget_entrance atlas blocks request common req pos guard hg
  refine ⟨fun r ↦ ⟨(hbounds r).1, le_rfl⟩, ?_, ?_⟩
  · exact hspec.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 0).trans (min_le_left _ _))
  · exact hspec.2.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 1).trans (min_le_left _ _))

/-- Atlas-parametric bridge: for any unit buffered scalar atlas on a compact
smooth Hausdorff `n`-manifold (`8 ≤ n`) with prescribed metric `g`, construct
the protected height readout, reserve, blocks, and a single installed smooth
closed embedding `(Fstar, s)` realizing both `MeasuredGridExecution` and
`MeasuredRadialExecution` for every aligned positive schedule and every
admissible exponent schedule `β`. -/
theorem atlas_measured_grid_and_radial_execution [Fintype idx]
    (hn : 8 ≤ n) (g : Draft.Metric n M)
    (atlas : BufferedScalarAtlas idx n M) (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) :
    ∃ (R : CriticalEmbedding.E (criticalDim n) →L[ℝ] CriticalEmbedding.E (2 * n + 1))
      (cb db κ price reserve : ℝ),
      0 < cb ∧ 0 < db ∧ 0 < κ ∧ 0 < price ∧ 0 < reserve ∧
      (‖R‖ * price) * reserve < cb ∧ 2 * ((‖R‖ * price) * reserve) < db ∧
      ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
      ∃ initial : ℝ, 0 < initial ∧
      ∀ (order sourceOrder : ℕ → ℕ),
      ∃ firstCap : ℝ, 0 < firstCap ∧
      ∀ (K fee : ℕ → Fin 4 → ℝ≥0), 0 < (fee 0 1 : ℝ) →
      ∃ blocks : PhysicalTransferBlocks atlas,
        QuarticBlockPrices blocks
          (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
            (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
      ∀ (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
        request 0 ≤ measuredExitCap atlas blocks 0 →
        common 0 ≤ initial → common 1 ≤ firstCap →
      ∀ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper →
      ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
        (s : Pos),
        (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
        IsClosedEmbedding Fstar ∧
        (∀ x, Function.Injective (mfderiv IM IY Fstar x)) ∧
        (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := IM) Fstar x v v) ∧
        (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
         Draft.heightMargins (R ∘ Fstar) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db) ∧
        (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ atlas.observationSet c s i,
          ∀ k ≤ max 1 (order 1),
            ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2)
              (nativePosition (Fstar ∘ ((atlas.chart i).symm : CriticalEmbedding.E n → M))
                (c i) s) z‖ ≤ 1 / 2) ∧
        ∀ (β : ℕ → ℝ) (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2 * β r ≤ blockExponent r / 4096),
          MeasuredGridExecution g atlas blocks K fee guard hg request common β req pos Fstar s μ ∧
          MeasuredRadialExecution atlas guard hg order K fee blocks request common β req pos
            nonneg fine g Fstar smooth s μ hμ hμ₁ := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨R, cb, db, κ, hcb, hdb, hκ, entrance⟩ := finite_embedding_entrance_of_dim.{u, v} hn g
  obtain ⟨price, hprice, buyGrid⟩ := exists_measured_grid_execution g atlas cut
  obtain ⟨reserve, hres, hchord, hgap, atGuard⟩ := buyGrid R hcb hdb
  refine ⟨R, cb, db, κ, price, reserve, hcb, hdb, hκ, hprice, hres, hchord, hgap, ?_⟩
  intro guard hg inside
  obtain ⟨initial, hinit, atOrder⟩ := measured_radial_packet_failure atlas guard hg
  refine ⟨initial, hinit, ?_⟩
  intro order sourceOrder
  obtain ⟨firstCap, hfirst, atBlocksRadial⟩ := atOrder order
  refine ⟨firstCap, hfirst, ?_⟩
  intro K fee hfee
  obtain ⟨blocks, prices, sourceObs, runGrid⟩ := atGuard guard hg inside K fee sourceOrder
  refine ⟨blocks, prices, sourceObs, ?_⟩
  intro request common req pos hreq0 hcomm0 hcomm1 μ hμ hμ₁ upper hupper
  let ε : Pos := ⟨(fee 0 1 : ℝ), hfee⟩
  let paid := nativeFirstGridBudget atlas blocks request common guard hg
  let h := installedQuarticAmplitude atlas blocks paid guard hg
  let spec := nativeFirstGridBudget_entrance atlas blocks request common req pos guard hg
  let zeroCap := (firstDemandPrice atlas (blocks.block 1).grade ε ⟨h, spec.1⟩ : ℝ) * h
  have hzeroCap : 0 < zeroCap :=
    mul_pos (firstDemandPrice atlas (blocks.block 1).grade ε ⟨h, spec.1⟩).property spec.1
  let h₀ := min (min h zeroCap) (1 / 2)
  have hh₀ : 0 < h₀ := lt_min (lt_min spec.1 hzeroCap) (by norm_num)
  obtain ⟨Fstar, smooth, closed, imm, gram, zeroOrder, margins⟩ := entrance atlas μ h₀ hμ hh₀
  let G₁ := (blocks.block 1).grade
  let G₂ := max 1 (order 1) + 1
  obtain ⟨s, hs_upper, hs₁, hrows, hzero, hposRows, hdivRows⟩ :=
    scaled_installation_tables atlas g Fstar smooth hμ hμ₁ spec.1 hzeroCap hupper G₁ G₂ zeroOrder
  refine ⟨Fstar, smooth, s, hs_upper, hs₁, closed, imm, gram, margins, ?_, ?_⟩
  · intro c i z hz k hk
    exact hdivRows c i z hz k (Nat.add_le_add_right hk 1)
  · intro β nonneg fine
    have hgrid :
        MeasuredGridExecution g atlas blocks K fee guard hg request common β req pos Fstar s μ :=
      runGrid request common β req pos hreq0 nonneg fine G₁ le_rfl ε le_rfl Fstar smooth s μ hμ hμ₁
        (fun c ↦ ⟨hs₁, hrows c⟩) hzero margins
    have hradial :
        MeasuredRadialExecution atlas guard hg order K fee blocks request common β req pos
          nonneg fine g Fstar smooth s μ hμ hμ₁ :=
      atBlocksRadial K fee blocks prices request common β req pos hcomm0 hcomm1 nonneg fine
        g Fstar smooth s μ hμ hμ₁ hgrid G₂ le_rfl hposRows
    exact ⟨hgrid, hradial⟩

/-- Main Cluster I bridge starting directly from `(hn : 8 ≤ n)` and any smooth
Riemannian metric `g` on a compact smooth Hausdorff `n`-manifold `M` (with no
externally supplied atlas or cap assumptions on `request` and `common`):
elects a unit buffered scalar atlas, height readout, margins, reserve, blocks,
aligned schedules `(request', common') ≤ (request, common)`, and one installed
smooth closed embedding `(Fstar, s)` realizing both `MeasuredGridExecution` and
`MeasuredRadialExecution` on the very same installation. -/
theorem original_metric_measured_radial_dichotomy (hn : 8 ≤ n) (g : Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (R : CriticalEmbedding.E (criticalDim n) →L[ℝ] CriticalEmbedding.E (2 * n + 1))
      (cb db κ price reserve : ℝ),
      0 < cb ∧ 0 < db ∧ 0 < κ ∧ 0 < price ∧ 0 < reserve ∧
      (‖R‖ * price) * reserve < cb ∧ 2 * ((‖R‖ * price) * reserve) < db ∧
      ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
      ∃ initial : ℝ, 0 < initial ∧
      ∀ (order sourceOrder : ℕ → ℕ),
      ∃ firstCap : ℝ, 0 < firstCap ∧
      ∀ (K fee : ℕ → Fin 4 → ℝ≥0), 0 < (fee 0 1 : ℝ) →
      ∃ blocks : PhysicalTransferBlocks atlas,
        QuarticBlockPrices blocks
          (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
            (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
      ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
      ∃ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
        (∀ r, request' r ≤ request r) ∧ (∀ r, common' r ≤ common r) ∧
        (∀ r, 0 < r → request' r = request r) ∧
        request' 0 ≤ measuredExitCap atlas blocks 0 ∧
        common' 0 ≤ initial ∧ common' 1 ≤ firstCap ∧
      ∀ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper →
      ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
        (s : Pos),
        (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
        IsClosedEmbedding Fstar ∧
        (∀ x, Function.Injective (mfderiv IM IY Fstar x)) ∧
        (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := IM) Fstar x v v) ∧
        (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
         Draft.heightMargins (R ∘ Fstar) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db) ∧
        (∀ (c : I → CriticalEmbedding.E n) i, ∀ z ∈ atlas.observationSet c s i,
          ∀ k ≤ max 1 (order 1),
            ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2)
              (nativePosition (Fstar ∘ ((atlas.chart i).symm : CriticalEmbedding.E n → M))
                (c i) s) z‖ ≤ 1 / 2) ∧
        ∀ (β : ℕ → ℝ) (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2 * β r ≤ blockExponent r / 4096),
          MeasuredGridExecution g atlas blocks K fee guard hg request' common' β req' pos'
            Fstar s μ ∧
          MeasuredRadialExecution atlas guard hg order K fee blocks request' common' β req' pos'
            nonneg fine g Fstar smooth s μ hμ hμ₁ := by
  obtain ⟨I, atlas, cut⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  obtain ⟨R, cb, db, κ, price, reserve, hcb, hdb, hκ, hprice, hres, hchord, hgap, atGuard⟩ :=
    atlas_measured_grid_and_radial_execution hn g atlas cut
  refine ⟨I, atlas, cut, R, cb, db, κ, price, reserve, hcb, hdb, hκ, hprice, hres, hchord, hgap, ?_⟩
  intro guard hg inside
  obtain ⟨initial, hinit, atOrder⟩ := atGuard guard hg inside
  refine ⟨initial, hinit, ?_⟩
  intro order sourceOrder
  obtain ⟨firstCap, hfirst, atPrices⟩ := atOrder order sourceOrder
  refine ⟨firstCap, hfirst, ?_⟩
  intro K fee hfee
  obtain ⟨blocks, prices, sourceObs, atSchedules⟩ := atPrices K fee hfee
  refine ⟨blocks, prices, sourceObs, ?_⟩
  intro request common req pos
  obtain ⟨req', hreq_le, hreq0, hreq_pos⟩ :=
    clamp_request_aligned request req (measuredExitCap_pos atlas blocks 0)
  obtain ⟨pos', hcomm_le, hcomm0, hcomm1⟩ :=
    clamp_common_aligned common pos hinit hfirst
  let request' : ℕ → ℝ := fun r ↦
    match r with
    | 0 => min (request 0) (measuredExitCap atlas blocks 0)
    | r + 1 => request (r + 1)
  let common' : ℕ → ℝ := fun r ↦
    match r with
    | 0 => min (common 0) initial
    | 1 => min (common 1) firstCap
    | r + 2 => common (r + 2)
  exact ⟨request', common', req', pos', hreq_le, hcomm_le, hreq_pos, hreq0, hcomm0, hcomm1,
    atSchedules request' common' req' pos' hreq0 hcomm0 hcomm1⟩

/-- Same-state radial failure dichotomy corollary (for every chart center family `c`,
every material window family `windows`, and every admissible tail schedule `tail`):
either `g` admits a global smooth isometric embedding `PrescribedMetricWitness g F`,
or at a single least failed positive state `(r, p)` on the clipped grid we have
`p.amplitude ≤ request r`, `p.amplitude ≤ common r`, `¬ PhysicalQuarticPacketSolve`,
and slope-independent forcing Hessian jets (constant `3`) through `order r` on the
full smoothing buffer `b`. -/
theorem original_metric_same_state_radial_failure_dichotomy
    (hn : 8 ≤ n) (g : Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (reserve : ℝ), 0 < reserve ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), 0 < (fee 0 1 : ℝ) →
    ∃ blocks : PhysicalTransferBlocks atlas,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, CorrectionSourceObservation atlas (blocks.block r)
        (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
    ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
    ∃ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
      (∀ r, request' r ≤ request r) ∧ (∀ r, common' r ≤ common r) ∧
    ∀ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper →
    ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
      (s : Pos), (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
    ∀ (β : ℕ → ℝ) (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2 * β r ≤ blockExponent r / 4096),
      (∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) ∨
      let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
      let h := installedQuarticAmplitude atlas blocks paid guard hg
      let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
      let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
      let σ := (s : ℝ) * μ
      ∀ (c : I → CriticalEmbedding.E n), ∃ hs : (s : ℝ) ≤ 1,
      ∀ (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
        let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar σ β
        let weights := ExecutedQuarticWeights atlas c s hs blocks.block g Fstar σ K fee β
        ∃ (first : PhysicalIterationState (n := n) (M := M)) (W : Fin 4 → QuarticWeight n M),
          PricedQuarticWeights atlas c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
          PricedPacketFamily atlas c s hs blocks.block g Fstar σ 0 (β 0) start
            (QuarticPacketFamily.ofWeights W) ∧
          start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
          ∀ (tail : ℕ → ℝ), (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
            ∃ adjusted : ℕ → ℝ, (∀ r, 0 < adjusted r ∧ adjusted r ≤ tail r) ∧
            (∀ r, r ≤ 1 → adjusted r = tail r) ∧
            let clipped := fun r ↦ min (min (adjusted r) (common' r)) h
            let cap := finiteExitCap atlas blocks clipped guard hg
            let sys := finiteExitSystem atlas c s hs blocks.block g Fstar σ β cap guard
            let trace := prescribedFirstEdge packet start first
            let eligible := fun r (p : PhysicalIterationState (n := n) (M := M)) ↦
              sys.Reached trace start r p ∧ sys.standard r p ∧
              p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
            sys.raw 0 start first ∧
            passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
            sys.Reached weights start 1 first ∧
            ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
              (finiteExitSystem atlas c s hs blocks.block g Fstar σ β
                (finiteExitCap atlas blocks adjusted guard hg) guard).Reached packet start r p ∧
              p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
              ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p ∧
              (∀ i, 0 < i → i < r → ∀ x, eligible i x →
                PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) ∧
              let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
              let b := p.width * p.amplitude ^ (blocks.block r).ε
              Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
              let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
                smooth μ hμ hμ₁ r (β r) (nonneg r) (fine r) p windows.phase windows.wavelength
              ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
                let current := (site.scale : ℝ)⁻¹ •
                  (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
                let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
                ∀ j, j + 1 ≤ order r →
                  ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
                  ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n))
                    (radius : ℝ), (ell : ℝ) ≤ radius →
                    (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                    (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                    ForcingJet (j + 1) ell (site.chart i).target body
                      (Hessian - fun _ ↦ Hessian center) (3 * radius) := by
  classical
  obtain ⟨I, atlas, cut, _, _, _, _, _, reserve, _, _, _, _, hres, _, _, atGuard⟩ :=
    original_metric_measured_radial_dichotomy hn g
  refine ⟨I, atlas, cut, reserve, hres, ?_⟩
  intro guard hg inside order sourceOrder K fee hfee
  obtain ⟨_, _, atOrder⟩ := atGuard guard hg inside
  obtain ⟨_, _, atPrices⟩ := atOrder order sourceOrder
  obtain ⟨blocks, prices, sourceObs, atSchedules⟩ := atPrices K fee hfee
  refine ⟨blocks, prices, sourceObs, ?_⟩
  intro request common req pos
  obtain ⟨request', common', req', pos', hreq_le, hcomm_le, _, _, _, _, atSlope⟩ :=
    atSchedules request common req pos
  refine ⟨request', common', req', pos', hreq_le, hcomm_le, ?_⟩
  intro μ hμ hμ₁ upper hupper
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, _, _, _, _, hdiv, atBeta⟩ := atSlope μ hμ hμ₁ upper hupper
  refine ⟨Fstar, smooth, s, hs_upper, hs₁, ?_⟩
  intro β nonneg fine
  by_cases hWitness : ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F
  · exact Or.inl hWitness
  · right
    have hrad := (atBeta β nonneg fine).2
    intro paid h spec start σ c
    obtain ⟨hs, atWin⟩ := hrad c
    refine ⟨hs, ?_⟩
    intro windows packet weights
    obtain ⟨first, W, hW, hP, hMove, _, atTail⟩ := atWin windows
    refine ⟨first, W, hW, hP, hMove, ?_⟩
    intro tail htail ht0 ht1
    obtain ⟨adjusted, hadj, hret, hraw, hpass, hreachW, hfail⟩ := atTail tail htail ht0 ht1
    refine ⟨adjusted, hadj, hret, ?_⟩
    intro clipped cap sys trace eligible
    obtain ⟨r, p, hrpos, helig, hreachP, hreachAdj, hampReq', hampComm', hampH, hnoSolve, hmin,
      _, hsharper⟩ := hfail hWitness
    refine ⟨hraw, hpass, hreachW, r, p, hrpos, helig, hreachP, hreachAdj,
      hampReq'.trans (hreq_le r), hampComm'.trans (hcomm_le r), hampH, hnoSolve, hmin, ?_⟩
    have hcurv : ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ max 1 (order 1),
        ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2)
          (nativePosition (Fstar ∘ ((atlas.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤
          (0 : ℝ) + 1 + (if k = 0 then (0 : ℝ) else 1) :=
      fun i z hz k hk ↦ divided_curvature_zero_zero_allowance (hdiv c i z hz k hk)
    obtain ⟨hd1, hd2, hb1, hjets⟩ := hsharper 0 0 le_rfl hcurv
    have hc1 : (0 : ℝ) + 2 + 1 + max 0 (0 : ℝ) = 3 := by norm_num
    have hc2 : (0 : ℝ) + 2 + 1 = 3 := by norm_num
    refine ⟨hd1, hd2, hb1, ?_⟩
    intro site i ell hell current Hessian
    obtain ⟨hH, hDeriv⟩ := hjets i ell hell
    rw [hc1] at hH
    refine ⟨hH, ?_⟩
    intro j hj
    obtain ⟨hdH, hDiff⟩ := hDeriv j hj
    rw [hc2] at hdH
    refine ⟨hdH, ?_⟩
    intro center body radius hrad' hseg hball
    have hD := hDiff center body radius hrad' hseg hball
    rwa [hc2] at hD

/-- One-shot instantiated dichotomy corollary (fixing `c = 0`, `windows = canonical`,
`tail = paid`, `μ = 1`, `upper = 1`, and `guard = reserve`): for every pre-chosen
`(order, sourceOrder, K, fee, request, common, β)`, either `g` has a global smooth
isometric embedding `PrescribedMetricWitness g F`, or there exists a concrete least
failed positive state `(r, p)` on the same installation with `p.amplitude ≤ request r`,
`p.amplitude ≤ common r`, `¬ PhysicalQuarticPacketSolve`, and forcing Hessian jets
through `order r` on the full smoothing buffer `b` with universal constant `3`. -/
theorem original_metric_instantiated_radial_failure_dichotomy
    (hn : 8 ≤ n) (g : Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (guard : ℝ) (hg : 0 < guard),
    ∀ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), 0 < (fee 0 1 : ℝ) →
    ∀ (request common β : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
      ∀ (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2 * β r ≤ blockExponent r / 4096),
      (∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) ∨
      ∃ (blocks : PhysicalTransferBlocks atlas)
        (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
        (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
        (s : Pos) (hs : (s : ℝ) ≤ 1),
        QuarticBlockPrices blocks
          (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
            (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
        let c : I → CriticalEmbedding.E n := fun _ ↦ 0
        let windows := canonicalFeedbackMaterialWindows atlas
        let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
        let h := installedQuarticAmplitude atlas blocks paid guard hg
        let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
        let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
        let σ := (s : ℝ) * 1
        let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar σ β
        ∃ (first : PhysicalIterationState (n := n) (M := M)) (W : Fin 4 → QuarticWeight n M)
          (adjusted : ℕ → ℝ),
          (∀ r, 0 < adjusted r ∧ adjusted r ≤ paid r) ∧
          (∀ r, r ≤ 1 → adjusted r = paid r) ∧
          PricedQuarticWeights atlas c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
          PricedPacketFamily atlas c s hs blocks.block g Fstar σ 0 (β 0) start
            (QuarticPacketFamily.ofWeights W) ∧
          start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
          let clipped := fun r ↦ min (min (adjusted r) (common' r)) h
          let cap := finiteExitCap atlas blocks clipped guard hg
          let sys := finiteExitSystem atlas c s hs blocks.block g Fstar σ β cap guard
          let trace := prescribedFirstEdge packet start first
          let eligible := fun r (p : PhysicalIterationState (n := n) (M := M)) ↦
            sys.Reached trace start r p ∧ sys.standard r p ∧
            p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
          ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
            (finiteExitSystem atlas c s hs blocks.block g Fstar σ β
              (finiteExitCap atlas blocks adjusted guard hg) guard).Reached packet start r p ∧
            p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
            ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p ∧
            (∀ i, 0 < i → i < r → ∀ x, eligible i x →
              PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) ∧
            let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
            let b := p.width * p.amplitude ^ (blocks.block r).ε
            Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
            let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
              smooth 1 zero_lt_one le_rfl r (β r) (nonneg r) (fine r) p
              windows.phase windows.wavelength
            ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
              let current := (site.scale : ℝ)⁻¹ •
                (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
              let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
              ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
              ∀ j, j + 1 ≤ order r →
                ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
                ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n))
                  (radius : ℝ), (ell : ℝ) ≤ radius →
                  (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                  (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                  ForcingJet (j + 1) ell (site.chart i).target body
                    (Hessian - fun _ ↦ Hessian center) (3 * radius) := by
  obtain ⟨I, atlas, cut, reserve, hres, atGuard⟩ :=
    original_metric_same_state_radial_failure_dichotomy hn g
  refine ⟨I, atlas, cut, reserve, hres, ?_⟩
  intro order sourceOrder K fee hfee request common β req pos nonneg fine
  obtain ⟨blocks, prices, sourceObs, atSchedules⟩ :=
    atGuard reserve hres le_rfl order sourceOrder K fee hfee
  obtain ⟨request', common', req', pos', _, _, atSlope⟩ := atSchedules request common req pos
  obtain ⟨Fstar, smooth, s, _, _, atBeta⟩ := atSlope 1 zero_lt_one le_rfl 1 zero_lt_one
  rcases atBeta β nonneg fine with hWitness | hFail
  · exact Or.inl hWitness
  · right
    obtain ⟨hs, atWin⟩ := hFail (fun _ ↦ 0)
    obtain ⟨first, W, hW, hP, hMove, atTail⟩ := atWin (canonicalFeedbackMaterialWindows atlas)
    obtain ⟨htail, ht0, ht1⟩ :=
      paid_is_admissible_tail atlas blocks request' common' req' pos' reserve hres
    obtain ⟨adjusted, hadj, hret, _, _, _, r, p, hrpos, helig, hreachP, hreachAdj,
      hampReq, hampComm, hampH, hnoSolve, hmin, hd1, hd2, hb1, hjets⟩ :=
      atTail _ htail ht0 ht1
    exact ⟨blocks, request', common', req', pos', Fstar, smooth, s, hs, prices, sourceObs,
      first, W, adjusted, hadj, hret, hW, hP, hMove, r, p, hrpos, helig, hreachP, hreachAdj,
      hampReq, hampComm, hampH, hnoSolve, hmin, hd1, hd2, hb1, hjets⟩

#print axioms canonicalFeedbackMaterialWindows
#print axioms atlas_measured_grid_and_radial_execution
#print axioms original_metric_measured_radial_dichotomy
#print axioms original_metric_same_state_radial_failure_dichotomy
#print axioms original_metric_instantiated_radial_failure_dichotomy

end CriticalEmbedding.Endpoint
end
