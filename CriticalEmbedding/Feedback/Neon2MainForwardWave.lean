import CriticalEmbedding.Feedback.Neon2MainRoomMarkPath
import CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
import CriticalEmbedding.Feedback.Neon2RootGeometryToHermite

/-!
# Zero-`H₂` Exact Forward Outer Wave & Envelope-Difference Transfers (`Neon2MainForwardWave`)

Pure zero-`Coefficients/` module completely eliminating `μ⁻¹ • ShapeResponse.rawHessian G` (and
therefore `H₂` at `stage = 0`!) from the entire transport-primary pipeline:

1. **Section 1 — Zero-`H₂` Raw-Hessian & Normal-Synthesis `ForcingJet` Helpers**:
   - `rawHessian_forcingJet_of_firstArray`: produces **undivided**
     `ForcingJet N ell Ω Z (ShapeResponse.rawHessian localG) (max L 1)` directly from
     `PhysicalAnalyticState` + `FirstArrayOrderAt ... (N + 1)` at **ALL `stage ≥ 0`** (including
     `stage = 0`!).
   - `normalSynthesisMap_jet_of_normalMeanChart`: produces pure Stage-A/B
     `ForcingJet N b Ω Z (normalSynthesisMap D.stress site.slope localG D.frame (fun _ => id)) E_syn`
     directly from `∀ x ∈ Z, ‖D.row x‖ ≤ B₀` via `PhysicalRowReading.eq_material` +
     `PhysicalSourceRowGeometry.normalSynthesisMap_jet` (ZERO `H₂`, ZERO `μ⁻¹`!).
2. **Section 2 — Exact Forward Outer Wave (`FixedGaussianMaterial`) & Exact `sourceProjection`**:
   - `exists_stageA_double_pad_cutoff`: pure Stage-A nested pads `(R_pad, η₁, η₂)` with `η₁ = 1` on
     an open ball containing `tsupport χ`, `η₂ = 1` on `tsupport η₁`, and `tsupport η₂ ⊆ closedBall 0 R_pad`.
   - `exists_exact_outer_fixedGaussianMaterial`: constructs an actual `B_outer : FixedGaussianMaterial site`
     with the **EXACT same** `(source, center, width, frequency, cutoff, body)` as `B = U.material`,
     whose local fields are literally `θ • V false` and `θ • V true` everywhere on `E n`, and whose
     `sourceProjection` on `O` equals **identically**
     `θ * (μ⁻¹ * incrementsCoordinateMetricVariation G (V false)) + 2 * cutoffStress j θ C`
     (ZERO `H₀`, ZERO `H₂`, ZERO `universal_transport_sourceProjection_jet`!).
3. **Section 3 — Universal Raw-Hessian Coefficient Price & Phase-Free Slow-Envelope Difference**:
   - `universal_marked_material_buffer_jet_price_of_raw`: pure Stage-A coefficient price `W_u`
     using ONLY undivided `ShapeResponse.rawHessian G` (via `tangent_and_constant_stress_jets_of_raw`
     and `room_markedReceiverRow_separated`).
   - `vector_taylor_jet_at_offset`: clean public `oneWidth` Taylor remainder `ForcingJet` at offset `y`.
   - `exists_outer_minus_taylor_envelope_jet`: extracts the exact phase-free slow difference
     `envelope • (B_outer.realShape - B.realShape)` (and `imagShape`) from
     `nativeTaylor_material_error_expansion` and bounds its `ForcingJet N oneWidth univ {y}` by
     `C_env * M_fs * (d / b) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom` for ALL `N ≤ Q_ord`, `P_mom : ℕ`,
     and ALL `y : E n`!
4. **Section 4 — Three Transfers from `B = U.material` to `B_outer`**:
   - `outerWave_hermitian_diff_jet`: `WeightedJetBound J_out d` on
     `scaledGaussianHermitianTensor B_outer c - scaledGaussianHermitianTensor B c` supported in `B.body`.
   - `outerWave_observed_native_bound`: `NativePacketBound` at `g + 1 ≤ Q_ord` via `SampledGaussianMaterial`
     and `spatialPrimary_observed_native`.
   - `outerWave_attenuated_native_velocity`: `(1 + dist x center / d) ^ (-P_mom)`-attenuated
     `fullIntegerVelocityOperators` jets via `sampled_gaussian_native_velocity`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Manifold IsManifold Bundle Matrix MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal RealInnerProductSpace ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainForwardWave

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private lemma eucl_sum_apply {𝕜 I α : Type*} [RCLike 𝕜] [Fintype I]
    (s : Finset α) (f : α → EuclideanSpace 𝕜 I) (i : I) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma norm_iteratedFDeriv_clm_apply_const {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : E₁ → E₂ →L[ℝ] E₃} {v : E₂} {x : E₁} {m : ℕ} (hf : ContDiffAt ℝ m f x) :
    ‖iteratedFDeriv ℝ m (fun y => f y v) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ m f x‖ := by
  let ev : (E₂ →L[ℝ] E₃) →L[ℝ] E₃ := ContinuousLinearMap.apply ℝ E₃ v
  have h1 := ev.norm_iteratedFDeriv_comp_left hf le_rfl
  have hEvLe : ‖ev‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun T =>
    (T.le_opNorm v).trans_eq (mul_comm _ _)
  exact h1.trans (mul_le_mul_of_nonneg_right hEvLe (norm_nonneg _))

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainRoomMarkPath
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite

private local instance fwDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance fwDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance fwFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance fwFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "oneWidth" => (⟨1, one_pos⟩ : Pos)
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Zero-`H₂` Raw-Hessian & Normal-Synthesis `ForcingJet` Helpers -/

section RawHessianAndSynthesis

variable {«ι» M : Type*} {n k : ℕ} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)

/-- **Zero-`H₂` Undivided `rawHessian` `ForcingJet` at ALL `stage ≥ 0` (including `stage = 0`!)**:
Directly upgrades `PhysicalAnalyticState` + `FirstArrayOrderAt ... (N + 1)` into
`ForcingJet N ell Ω Z (ShapeResponse.rawHessian localG) (max L 1)` with pure Stage-B bound `max L 1`
(ZERO `μ⁻¹`, ZERO `H₂`!). -/
theorem rawHessian_forcingJet_of_firstArray
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : Pos} (hs : (s : ℝ) ≤ 1)
    {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {F : M → Y}
    {μ L α ρ : ℝ} {r N : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (hAnalytic : PhysicalAnalyticState A c s B g F μ L α ρ r p)
    (hFirstArr :
      let w := p.width * p.amplitude ^ (B r).ε
      let σ := (s : ℝ) * μ
      let D₀ := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
      ∀ i z, z ∈ A.observationSet c s i →
        ∀ j : ℕ, 2 ≤ j → j ≤ N + 1 →
          w ^ (j - 1) * ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B r).grade w μ F p.position D₀ i) z‖ ≤ 1)
    (i : «ι») (Ω Z : Set X) (opΩ : IsOpen Ω) (hZ : Z ⊆ Ω) (hΩ : Ω ⊆ A.observationSet c s i)
    (ell : Pos) (hWindow : (ell : ℝ) ≤ p.width * p.amplitude ^ (B r).ε) :
    let b := p.width * p.amplitude ^ (B r).ε
    let σ := (s : ℝ) * μ
    let D₀ := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade b G.part G.chart G.cutoff p.position D₀
    let Fbar := installedPosition F Q.1 σ
    let globalG := (s : ℝ)⁻¹ • Fbar
    let localG := globalG ∘ ((G.chart i).symm : X → M)
    ForcingJet N ell Ω Z (ShapeResponse.rawHessian localG) (max L 1) := by
  intro b σ D₀ G Q Fbar globalG localG
  let centered := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have tables := hAnalytic.native_tables hs
  have hpair : Q = smoothedCorrectionPair (B r).grade ((s : ℝ) * b)
      A.part A.chart A.cutoff p.position D₀ :=
    smoothedCorrectionPair_eq_physical A c s (B r).grade hb p.position D₀
  have hSmG : ContDiffOn ℝ ∞ localG Ω := fun z hz =>
    (nativeReferenceMap_smooth A c s Fbar tables.1 i z (hΩ hz)).contDiffWithinAt
  have hSmH : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian localG) Ω :=
    (hSmG.fderiv_of_isOpen opΩ (m := ∞) (by simp)).fderiv_of_isOpen opΩ (by simp)
  have hb1 : b ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
      (Real.rpow_le_one p.positive.le p.small.le (B r).ε_pos.le)
  have he1 : (ell : ℝ) ≤ 1 := hWindow.trans hb1
  refine ⟨hSmH, hSmH.of_le (by simp), le_trans zero_le_one (le_max_right L 1), ?_⟩
  intro m hm z hz
  have hNormEq : ‖iteratedFDeriv ℝ m (ShapeResponse.rawHessian localG) z‖ =
      ‖iteratedFDeriv ℝ (m + 2) centered z‖ := by
    simp only [ShapeResponse.rawHessian, norm_iteratedFDeriv_fderiv]
    rw [show localG = nativeReferenceMap A c s Fbar i from rfl,
      nativeReferenceMap_eq_centered_jet A c s Fbar tables.1 i z (hΩ (hZ hz)) (m + 1 + 1) (by omega)]
  rw [hNormEq]
  by_cases hlow : m + 1 ≤ 2
  · have hL := (tables.2.2 i z (hΩ (hZ hz))).2.1 (m + 1) hlow
    rw [norm_iteratedFDeriv_fderiv] at hL
    have hPow1 : (ell : ℝ) ^ m ≤ 1 := pow_le_one₀ ell.property.le he1
    exact ((mul_le_of_le_one_left (norm_nonneg _) hPow1).trans hL).trans (le_max_left L 1)
  · have hArrEq : physicalComparisonFirstArray A c s (B r).grade b μ F p.position D₀ i = fderiv ℝ centered := by
      dsimp only [physicalComparisonFirstArray, centered, Fbar]
      rw [hpair]
    have hHi := hFirstArr i z (hΩ (hZ hz)) (m + 1) (by omega) (Nat.add_le_add_right hm 1)
    rw [hArrEq, norm_iteratedFDeriv_fderiv] at hHi
    have hSub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hSub] at hHi
    have hPow : (ell : ℝ) ^ m ≤ b ^ m := pow_le_pow_left₀ ell.property.le hWindow m
    exact ((mul_le_mul_of_nonneg_right hPow (norm_nonneg _)).trans hHi).trans (le_max_right L 1)

/-- **Zero-`H₂` `normalSynthesisMap` `ForcingJet` from `NormalMeanChart`**:
Uses `PhysicalRowReading.eq_material` (`D.row x = physicalMaterialShapeRow ... x`) +
`PhysicalSourceRowGeometry.normalSynthesisMap_jet` with `B₀` bounding `‖D.row x‖` (ZERO `H₂`, ZERO `μ⁻¹`!). -/
theorem normalSynthesisMap_jet_of_normalMeanChart
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (B₀ R₀ R_B F₀ E₀ : ℝ)
    (hB₀ : 0 ≤ B₀) (hR₀ : 0 ≤ R₀) (hRB : 0 ≤ R_B) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) :
    ∃ E_syn : ℝ, 0 ≤ E_syn ∧
      ∀ (site : MixedPhysicalSite Reg «ι» n M) (i : «ι») (b : Pos), (b : ℝ) ≤ 1 →
      ∀ (cG G₀ : ℝ) («D» : NormalMeanChart S k site.G (site.chart i) site.slope)
        (hDj : «D».stress = j) (Ω Z : Set X),
        IsOpen Ω → Z ⊆ Ω → Ω ⊆ «D».domain →
        let localG := site.G ∘ ((site.chart i).symm : X → M)
        PhysicalSourceRowGeometry j site.slope localG «D».frame
          (fun _ => ContinuousLinearMap.id ℝ (E k)) Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
        (∀ x ∈ Z, ‖«D».row x‖ ≤ B₀) →
        ForcingJet N b Ω Z (normalSynthesisMap j site.slope localG «D».frame
          (fun _ => ContinuousLinearMap.id ℝ (E k))) E_syn := by
  obtain ⟨E_syn, hEsyn0, hPay⟩ :=
    PhysicalSourceRowGeometry.normalSynthesisMap_jet (k := k) j N B₀ R₀ R_B F₀ E₀ hB₀ hR₀ hRB hF₀ hE₀
  refine ⟨E_syn, hEsyn0, ?_⟩
  intro site i b hb1 cG G₀ «D» hDj Ω Z opΩ hZ hΩdom localG hGeo hRowBd
  subst hDj
  refine hPay b hb1 site.slope cG G₀ localG «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
    Ω Z opΩ hZ hGeo fun x hx => ?_
  have hRowEq : «D».row x = physicalMaterialShapeRow «D».stress site.slope localG «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) x := by
    refine PhysicalRowReading.eq_material (B := «D».row) ?_ (hGeo.smooth.contDiffAt (opΩ.mem_nhds (hZ hx)))
    intro a b'
    simpa only [ContinuousLinearMap.comp_id, nativeSecondFormArray, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, PolarGap.firstJetNormal, localG] using «D».shape x (hΩdom (hZ hx)) a b'
  rw [← hRowEq]
  exact hRowBd x hx

end RawHessianAndSynthesis

/-! ## Section 2: Exact Forward Outer Wave (`FixedGaussianMaterial`) & Exact `sourceProjection` -/

section ExactOuterWave

variable {n k : ℕ} {M «ι» : Type*} {S : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Pure Stage-A nested smooth pads `(R_pad, η₁, η₂)` around `tsupport χ`:
`tsupport χ ⊆ ball 0 (R_pad / 4)`, `η₁ = 1` on `ball 0 (R_pad / 4)` (open!),
`tsupport η₁ ⊆ closedBall 0 (R_pad / 2)`, `η₂ = 1` on `tsupport η₁`, and
`tsupport η₂ ⊆ closedBall 0 R_pad`. -/
theorem exists_stageA_double_pad_cutoff (χ : X → ℝ) (compactχ : HasCompactSupport χ) :
    ∃ R_pad : ℝ, 0 < R_pad ∧ ∃ η₁ η₂ : X → ℝ,
      ContDiff ℝ ∞ η₁ ∧ HasCompactSupport η₁ ∧
      ContDiff ℝ ∞ η₂ ∧ HasCompactSupport η₂ ∧
      tsupport χ ⊆ ball (0 : X) (R_pad / 4) ∧
      (∀ y ∈ ball (0 : X) (R_pad / 4), η₁ y = 1) ∧
      tsupport η₁ ⊆ closedBall (0 : X) (R_pad / 2) ∧
      (∀ y ∈ tsupport η₁, η₂ y = 1) ∧
      tsupport η₂ ⊆ closedBall (0 : X) R_pad := by
  obtain ⟨R, hRsub⟩ := compactχ.isBounded.subset_ball (0 : X)
  let R_pad : ℝ := max 4 (4 * max 1 R)
  have hRpadPos : 0 < R_pad := by dsimp only [R_pad]; positivity
  have hSub1 : closure (ball (0 : X) (R_pad / 4)) ⊆ ball (0 : X) (R_pad / 2) := fun y hy => by
    have h1 := mem_closedBall.mp (closure_ball_subset_closedBall hy)
    rw [mem_ball]; linarith only [h1, hRpadPos]
  obtain ⟨η₁, hη₁Sm, _, hη₁Supp, hη₁One⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_ball isClosed_closure hSub1
  have hTsupp1 : tsupport η₁ ⊆ closedBall (0 : X) (R_pad / 2) := by
    rw [tsupport, hη₁Supp]; exact closure_ball_subset_closedBall
  have hComp1 : HasCompactSupport η₁ :=
    (isCompact_closedBall (0 : X) (R_pad / 2)).of_isClosed_subset (isClosed_tsupport η₁) hTsupp1
  have hSub2 : closedBall (0 : X) (R_pad / 2) ⊆ ball (0 : X) R_pad := fun y hy => by
    have h1 := mem_closedBall.mp hy
    rw [mem_ball]; linarith only [h1, hRpadPos]
  obtain ⟨η₂, hη₂Sm, _, hη₂Supp, hη₂One⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_ball isClosed_closedBall hSub2
  have hTsupp2 : tsupport η₂ ⊆ closedBall (0 : X) R_pad := by
    rw [tsupport, hη₂Supp]; exact closure_ball_subset_closedBall
  have hComp2 : HasCompactSupport η₂ :=
    (isCompact_closedBall (0 : X) R_pad).of_isClosed_subset (isClosed_tsupport η₂) hTsupp2
  have hChiIn : tsupport χ ⊆ ball (0 : X) (R_pad / 4) := fun y hy => by
    have h1 : dist y 0 < R := hRsub hy
    have h2 : R ≤ max 1 R := le_max_right 1 R
    have h3 : 4 * max 1 R ≤ R_pad := le_max_right 4 _
    rw [mem_ball]; linarith only [h1, h2, h3]
  refine ⟨R_pad, hRpadPos, η₁, η₂, hη₁Sm, hComp1, hη₂Sm, hComp2, hChiIn,
    fun y hy => (hη₁One y).mp (subset_closure hy), hTsupp1,
    fun y hy => (hη₂One y).mp (hTsupp1 hy), hTsupp2⟩

private lemma primaryCutoffBody_subset_closedBall_fw {η : X → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hTsupp : tsupport η ⊆ closedBall (0 : X) R) (z : X) (d cut : Pos) :
    primaryCutoffBody (fun y => η ((cut : ℝ) • y)) z d ⊆ closedBall z ((d : ℝ) / (cut : ℝ) * R) := by
  intro x hx
  rw [primaryCutoffBody_offset] at hx
  have hSub : tsupport (fun y : X => η ((cut : ℝ) • y)) ⊆ closedBall (0 : X) (R / (cut : ℝ)) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have hIn : (cut : ℝ) • y ∈ closedBall (0 : X) R := hTsupp (subset_tsupport η (Function.mem_support.mp hy))
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg cut.property.le] at hIn
    rw [mem_closedBall, dist_zero_right, le_div_iff₀' cut.property]
    exact hIn
  have hOff := hSub hx
  rw [mem_closedBall, dist_zero_right] at hOff
  change ‖(d : ℝ)⁻¹ • (x - z)‖ ≤ R / (cut : ℝ) at hOff
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le)] at hOff
  rw [mem_closedBall, dist_eq_norm]
  have hMul := mul_le_mul_of_nonneg_left hOff d.property.le
  rw [← mul_assoc, mul_inv_cancel₀ d.property.ne', one_mul] at hMul
  exact hMul.trans_eq (by ring)

private lemma reconstructedPosition_congr_nhds
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) («G» : X → Y) (C₁ C₂ : X → X)
    (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k) {x : X} (hEq : C₁ =ᶠ[𝓝 x] C₂) :
    reconstructedPosition j μ «G» C₁ frame str x = reconstructedPosition j μ «G» C₂ frame str x := by
  have hAt : C₁ x = C₂ x := hEq.eq_of_nhds
  have hDer : fderiv ℝ C₁ x = fderiv ℝ C₂ x := hEq.fderiv_eq
  have hForm : packetLeviCivitaForm «G» C₁ x = packetLeviCivitaForm «G» C₂ x := by
    ext u v
    change inner ℝ (fderiv ℝ C₁ x u) v + inner ℝ (fderiv ℝ C₁ x v) u -
        2 * inner ℝ (primaryChristoffel «G» x u v) (C₁ x) =
      inner ℝ (fderiv ℝ C₂ x u) v + inner ℝ (fderiv ℝ C₂ x v) u -
        2 * inner ℝ (primaryChristoffel «G» x u v) (C₂ x)
    rw [hAt, hDer]
  have hStress : homogeneousStress j «G» C₁ x = homogeneousStress j «G» C₂ x := by
    change (1 / 2 : ℝ) • integerFeedbackStressRead j (packetLeviCivitaForm «G» C₁ x) =
      (1 / 2 : ℝ) • integerFeedbackStressRead j (packetLeviCivitaForm «G» C₂ x)
    rw [hForm]
  have hCoeff : reconstructedCoefficient j μ «G» C₁ frame str x =
      reconstructedCoefficient j μ «G» C₂ frame str x := by
    change metricRowCoefficient _ _ (homogeneousStress j «G» C₁ x) =
      metricRowCoefficient _ _ (homogeneousStress j «G» C₂ x)
    rw [hStress]
  change freeGramRightInverse (fderiv ℝ «G» x) (μ • C₁ x) +
      frame x (str x ((InnerProductSpace.toDual ℝ (E k)).symm (reconstructedCoefficient j μ «G» C₁ frame str x))) =
    freeGramRightInverse (fderiv ℝ «G» x) (μ • C₂ x) +
      frame x (str x ((InnerProductSpace.toDual ℝ (E k)).symm (reconstructedCoefficient j μ «G» C₂ frame str x)))
  rw [hAt, hCoeff]

private lemma gaussian_position_smul_cutoff (ξ : StrongDual ℝ X) (a b : X → Y) (c : X → ℝ)
    (z : X) (d : ℝ) (x : X) :
    GaussianPrimary.realPosition ξ (fun y => c y • a y) (fun y => c y • b y) z d x =
      c (GaussianPrimary.offset z d x) • GaussianPrimary.realPosition ξ a b z d x ∧
    GaussianPrimary.imagPosition ξ (fun y => c y • a y) (fun y => c y • b y) z d x =
      c (GaussianPrimary.offset z d x) • GaussianPrimary.imagPosition ξ a b z d x := by
  have hAmp (f : X → Y) :
      GaussianPrimary.positionAmplitude (fun y => c y • f y) z d x =
        c (GaussianPrimary.offset z d x) • GaussianPrimary.positionAmplitude f z d x := by
    simp only [GaussianPrimary.positionAmplitude, smul_smul]; congr 1; ring
  constructor
  · ext l
    rw [PiLp.smul_apply, smul_eq_mul]
    change (Complex.exp (((GaussianPrimary.phase ξ z x / d ^ 2 : ℝ) : ℂ) * Complex.I) *
        ((GaussianPrimary.positionAmplitude (fun y => c y • a y) z d x l : ℂ) +
          Complex.I * (GaussianPrimary.positionAmplitude (fun y => c y • b y) z d x l : ℂ))).re =
      c (GaussianPrimary.offset z d x) *
        (Complex.exp (((GaussianPrimary.phase ξ z x / d ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((GaussianPrimary.positionAmplitude a z d x l : ℂ) +
            Complex.I * (GaussianPrimary.positionAmplitude b z d x l : ℂ))).re
    rw [hAmp a, hAmp b]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have hFactor : Complex.exp (((GaussianPrimary.phase ξ z x / d ^ 2 : ℝ) : ℂ) * Complex.I) *
        ((c (GaussianPrimary.offset z d x) : ℂ) * (GaussianPrimary.positionAmplitude a z d x l : ℂ) +
          Complex.I * ((c (GaussianPrimary.offset z d x) : ℂ) * (GaussianPrimary.positionAmplitude b z d x l : ℂ))) =
        (c (GaussianPrimary.offset z d x) : ℂ) * (Complex.exp (((GaussianPrimary.phase ξ z x / d ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((GaussianPrimary.positionAmplitude a z d x l : ℂ) +
            Complex.I * (GaussianPrimary.positionAmplitude b z d x l : ℂ))) := by ring
    rw [hFactor, Complex.mul_re]
    simp
  · ext l
    rw [PiLp.smul_apply, smul_eq_mul]
    change (Complex.exp (((GaussianPrimary.phase ξ z x / d ^ 2 : ℝ) : ℂ) * Complex.I) *
        ((GaussianPrimary.positionAmplitude (fun y => c y • a y) z d x l : ℂ) +
          Complex.I * (GaussianPrimary.positionAmplitude (fun y => c y • b y) z d x l : ℂ))).im =
      c (GaussianPrimary.offset z d x) *
        (Complex.exp (((GaussianPrimary.phase ξ z x / d ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((GaussianPrimary.positionAmplitude a z d x l : ℂ) +
            Complex.I * (GaussianPrimary.positionAmplitude b z d x l : ℂ))).im
    rw [hAmp a, hAmp b]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have hFactor : Complex.exp (((GaussianPrimary.phase ξ z x / d ^ 2 : ℝ) : ℂ) * Complex.I) *
        ((c (GaussianPrimary.offset z d x) : ℂ) * (GaussianPrimary.positionAmplitude a z d x l : ℂ) +
          Complex.I * ((c (GaussianPrimary.offset z d x) : ℂ) * (GaussianPrimary.positionAmplitude b z d x l : ℂ))) =
        (c (GaussianPrimary.offset z d x) : ℂ) * (Complex.exp (((GaussianPrimary.phase ξ z x / d ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((GaussianPrimary.positionAmplitude a z d x l : ℂ) +
            Complex.I * (GaussianPrimary.positionAmplitude b z d x l : ℂ))) := by ring
    rw [hFactor, Complex.mul_im]
    simp

/-- **Exact Forward Outer Wave `FixedGaussianMaterial` & Zero-`H₀` `sourceProjection`**:
Constructs an actual `B_outer : FixedGaussianMaterial site` with:
- Exact same `(source, center, width, frequency, cutoff, body)` as `U.material`,
- Exact local fields `B_outer.nativeReal = θ • V false` and `B_outer.nativeImag = θ • V true` on ALL of `E n`,
- Exact `sourceProjection` identity on `O` equal to `hOuterRaw` (ZERO `H₀`, ZERO `H₂`!). -/
theorem exists_exact_outer_fixedGaussianMaterial
    (site : MixedPhysicalSite Reg «ι» n M) (s₀ : «ι») (hm : 0 < site.slope)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (α : ℝ)
    (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k)
    (O : Set X) (opO : IsOpen O) (hOtarget : O ⊆ (site.chart s₀).target)
    (hOwin : (site.chart s₀).symm '' O ⊆ site.window s₀)
    (hShape : PhysicalShapeRowSource site.slope α
      ((site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart s₀).symm : X → M))) frame str O)
    (hImm : ∀ x ∈ O, Function.Injective (fderiv ℝ ((site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart s₀).symm : X → M))) x))
    (hFrameSm : ContDiffOn ℝ ∞ frame O) (hStrSm : ContDiffOn ℝ ∞ str O)
    (hNormal : ∀ x ∈ O, ∀ v : E k,
      frame x (str x v) ∈ (LinearMap.range (fderiv ℝ ((site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart s₀).symm : X → M))) x).toLinearMap)ᗮ)
    (H : Matrix (Fin n) (Fin n) ℂ) (hSymm : H.transpose = H)
    (hPos : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X)
    (vs : List (Fin n → MvPolynomial (Fin n) ℂ))
    (χ η₁ η₂ : X → ℝ) (R_pad : ℝ) (hRpad : 0 < R_pad)
    (hχSm : ContDiff ℝ ∞ χ) (hχComp : HasCompactSupport χ)
    (hη₁Sm : ContDiff ℝ ∞ η₁) (hη₂Sm : ContDiff ℝ ∞ η₂) (hη₂Comp : HasCompactSupport η₂)
    (hChiBall : tsupport χ ⊆ ball (0 : X) (R_pad / 4))
    (hη₁Ball : ∀ y ∈ ball (0 : X) (R_pad / 4), η₁ y = 1)
    (hη₁Tsupp : tsupport η₁ ⊆ closedBall (0 : X) (R_pad / 2))
    (hη₂One : ∀ y ∈ tsupport η₁, η₂ y = 1)
    (hη₂Tsupp : tsupport η₂ ⊆ closedBall (0 : X) R_pad)
    (z : X) (d cut : Pos)
    (hBallO : closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O) :
    let «G» := (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart s₀).symm : X → M))
    let θ := observationCut χ z d (cut : ℝ)
    let V := fun im => reconstructedPosition j site.slope «G»
      (covectorChannel im (pulledPrimary H hSymm hPos ξ z d vs)) frame str
    ∃ B_outer : FixedGaussianMaterial site,
      B_outer.source = s₀ ∧ B_outer.center = z ∧ B_outer.width = d ∧
      B_outer.frequency = ξ ∧ B_outer.cutoff = (fun y => χ ((cut : ℝ) • y)) ∧
      B_outer.nativeReal = (fun x => θ x • V false x) ∧
      B_outer.nativeImag = (fun x => θ x • V true x) ∧
      ∀ x ∈ O, ∀ u w : X,
        B_outer.spatialSite.sourceProjection site.reference site.σ u w x =
          θ x * (site.slope⁻¹ * incrementsCoordinateMetricVariation «G» (V false) x u w) +
          2 * cutoffStress j θ (covectorChannel false (pulledPrimary H hSymm hPos ξ z d vs)) x
            (j.symm (symmetricSquareProduct X u w)) := by
  intro «G» θ V
  have hPad1Sub : primaryCutoffBody (fun y => η₁ ((cut : ℝ) • y)) z d ⊆ O :=
    (primaryCutoffBody_subset_closedBall_fw (by positivity) hη₁Tsupp z d cut).trans
      ((closedBall_subset_closedBall (by nlinarith [div_pos d.property cut.property, hRpad])).trans hBallO)
  have hPad2Sub : primaryCutoffBody (fun y => η₂ ((cut : ℝ) • y)) z d ⊆ O :=
    (primaryCutoffBody_subset_closedBall_fw hRpad.le hη₂Tsupp z d cut).trans hBallO
  have hChiTsupp : tsupport χ ⊆ closedBall (0 : X) R_pad := fun y hy =>
    hη₂Tsupp (subset_tsupport η₂ (by
      have h1 : y ∈ tsupport η₁ := subset_tsupport η₁ (by rw [Function.mem_support, hη₁Ball y (hChiBall hy)]; exact one_ne_zero)
      rw [Function.mem_support, hη₂One y h1]; exact one_ne_zero))
  have hChiSub : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ O :=
    (primaryCutoffBody_subset_closedBall_fw hRpad.le hChiTsupp z d cut).trans hBallO
  obtain ⟨D_pad, hDs, hDc, hDw, hDf, hDcut, _, _, hDreal, hDimag⟩ :=
    exists_finitePrimary_reconstructed_material site s₀ j site.slope α hm.ne' «G» frame str O opO
      hShape hImm hFrameSm hStrSm hNormal H hSymm hPos ξ vs η₁ η₂ hη₁Sm hη₂Sm hη₂Comp hη₂One
      (cut : ℝ) cut.property.ne' z d hPad1Sub (hPad2Sub.trans hOtarget) ((Set.image_mono hPad2Sub).trans hOwin)
  let B_outer : FixedGaussianMaterial site :=
    { source := s₀
      center := z
      width := d
      frequency := ξ
      cutoff := fun y => χ ((cut : ℝ) • y)
      regular := hχSm.comp (contDiff_id.const_smul (cut : ℝ))
      compact := hχComp.comp_smul cut.property.ne'
      cosine := D_pad.cosine
      sine := D_pad.sine
      cosine_regular := D_pad.cosine_regular
      sine_regular := D_pad.sine_regular
      target := hChiSub.trans hOtarget
      window := (Set.image_mono hChiSub).trans hOwin }
  have hShapeRel (im : Bool) :
      (if im then B_outer.imagShape else B_outer.realShape) =
        fun y => χ ((cut : ℝ) • y) • (if im then D_pad.imagShape y else D_pad.realShape y) := by
    funext y
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change χ ((cut : ℝ) • y) • D_pad.cosine y = χ ((cut : ℝ) • y) • (D_pad.cutoff y • D_pad.cosine y)
      by_cases h0 : χ ((cut : ℝ) • y) = 0
      · simp [h0]
      · have hIn1 : (cut : ℝ) • y ∈ tsupport η₁ :=
          subset_tsupport η₁ (by rw [Function.mem_support, hη₁Ball _ (hChiBall (subset_tsupport χ h0))]; exact one_ne_zero)
        rw [hDcut]
        simp [hη₂One _ hIn1]
    · simp only [↓reduceIte]
      change χ ((cut : ℝ) • y) • D_pad.sine y = χ ((cut : ℝ) • y) • (D_pad.cutoff y • D_pad.sine y)
      by_cases h0 : χ ((cut : ℝ) • y) = 0
      · simp [h0]
      · have hIn1 : (cut : ℝ) • y ∈ tsupport η₁ :=
          subset_tsupport η₁ (by rw [Function.mem_support, hη₁Ball _ (hChiBall (subset_tsupport χ h0))]; exact one_ne_zero)
        rw [hDcut]
        simp [hη₂One _ hIn1]
  have hNativeEq (im : Bool) : (if im then B_outer.nativeImag else B_outer.nativeReal) =
      fun x => θ x • V im x := by
    funext x
    have hCutPull : (if im then B_outer.nativeImag x else B_outer.nativeReal x) =
        θ x • (if im then D_pad.nativeImag x else D_pad.nativeReal x) := by
      have hR := hShapeRel false
      have hI := hShapeRel true
      simp only [Bool.false_eq_true, ↓reduceIte] at hR hI
      cases im
      · change GaussianPrimary.realPosition ξ B_outer.realShape B_outer.imagShape z d x =
          χ ((cut : ℝ) • GaussianPrimary.offset z d x) •
            GaussianPrimary.realPosition D_pad.frequency D_pad.realShape D_pad.imagShape D_pad.center D_pad.width x
        rw [hDf, hDc, hDw, hR, hI]
        exact (gaussian_position_smul_cutoff ξ D_pad.realShape D_pad.imagShape
          (fun y => χ ((cut : ℝ) • y)) z d x).1
      · change GaussianPrimary.imagPosition ξ B_outer.realShape B_outer.imagShape z d x =
          χ ((cut : ℝ) • GaussianPrimary.offset z d x) •
            GaussianPrimary.imagPosition D_pad.frequency D_pad.realShape D_pad.imagShape D_pad.center D_pad.width x
        rw [hDf, hDc, hDw, hR, hI]
        exact (gaussian_position_smul_cutoff ξ D_pad.realShape D_pad.imagShape
          (fun y => χ ((cut : ℝ) • y)) z d x).2
    have hIfApp : (if im then B_outer.nativeImag else B_outer.nativeReal) x =
        if im then B_outer.nativeImag x else B_outer.nativeReal x := by cases im <;> rfl
    rw [hIfApp, hCutPull]
    by_cases hθ0 : θ x = 0
    · simp [hθ0]
    · have hMemBall : dist ((cut : ℝ) • primaryOffset z d x) 0 < R_pad / 4 :=
        Metric.mem_ball.mp (hChiBall (subset_tsupport χ hθ0))
      let ε_ball : ℝ := (R_pad / 4 - dist ((cut : ℝ) • primaryOffset z d x) 0) * (d : ℝ) / (cut : ℝ)
      have hεPos : 0 < ε_ball := by
        dsimp only [ε_ball]
        exact div_pos (mul_pos (sub_pos.mpr hMemBall) d.property) cut.property
      have hEv1 : (fun y : X => η₁ ((cut : ℝ) • primaryOffset z d y)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
        rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
        refine ⟨ε_ball, hεPos, fun y hy => hη₁Ball _ (Metric.mem_ball.mpr ?_)⟩
        have hDistOff : dist ((cut : ℝ) • primaryOffset z d y) ((cut : ℝ) • primaryOffset z d x) =
            ((cut : ℝ) / (d : ℝ)) * dist y x := by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg cut.property.le]
          change (cut : ℝ) * ‖(d : ℝ)⁻¹ • (y - z) - (d : ℝ)⁻¹ • (x - z)‖ = _
          rw [← smul_sub, show (y - z) - (x - z) = y - x by abel, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr d.property.le), div_eq_mul_inv, mul_assoc]
        have hStep : ((cut : ℝ) / (d : ℝ)) * dist y x < R_pad / 4 - dist ((cut : ℝ) • primaryOffset z d x) 0 := by
          have h1 := mul_lt_mul_of_pos_left hy (div_pos cut.property d.property)
          have h2 : ((cut : ℝ) / (d : ℝ)) * ε_ball = R_pad / 4 - dist ((cut : ℝ) • primaryOffset z d x) 0 := by
            dsimp only [ε_ball]; field_simp [cut.property.ne', d.property.ne']
          linarith only [h1, h2]
        linarith only [dist_triangle ((cut : ℝ) • primaryOffset z d y) ((cut : ℝ) • primaryOffset z d x) 0,
          hDistOff, hStep]
      have hGerm : (fun y : X => η₁ ((cut : ℝ) • primaryOffset z d y) •
          covectorChannel im (pulledPrimary H hSymm hPos ξ z d vs) y) =ᶠ[𝓝 x]
          covectorChannel im (pulledPrimary H hSymm hPos ξ z d vs) :=
        hEv1.mono fun y hy => by dsimp only at hy ⊢; rw [hy, one_smul]
      cases im
      · simp only [Bool.false_eq_true, ↓reduceIte, hDreal]
        congr 1
        exact reconstructedPosition_congr_nhds j site.slope «G» _ _ frame str hGerm
      · simp only [↓reduceIte, hDimag]
        congr 1
        exact reconstructedPosition_congr_nhds j site.slope «G» _ _ frame str hGerm
  have hNatRe : B_outer.nativeReal = fun x => θ x • V false x := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using hNativeEq false
  have hNatIm : B_outer.nativeImag = fun x => θ x • V true x := by
    simpa only [↓reduceIte] using hNativeEq true
  refine ⟨B_outer, rfl, rfl, rfl, rfl, rfl, hNatRe, hNatIm, ?_⟩
  intro x hxO u w
  let C := covectorChannel false (pulledPrimary H hSymm hPos ξ z d vs)
  have hCsm : ContDiffOn ℝ ∞ C O := (covectorChannel_smooth false _ (pulledPrimary_smooth H hSymm hPos ξ z d vs)).contDiffOn
  have hθsm : ContDiffOn ℝ ∞ θ O := (observationCut_smooth χ hχSm z d cut).contDiffOn
  have hRawDiff : DifferentiableAt ℝ (site.reference ∘ ((site.chart s₀).symm : X → M)) x :=
    (((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart s₀) _ _))).contDiffOn x (hOtarget hxO)).contDiffAt
      ((site.chart s₀).open_target.mem_nhds (hOtarget hxO))).differentiableAt (by simp)
  have hGdiff : DifferentiableAt ℝ «G» x := (hShape.regular x hxO).differentiableAt (by simp)
  have hScaleD : fderiv ℝ (site.reference ∘ ((site.chart s₀).symm : X → M)) x =
      (site.scale : ℝ) • fderiv ℝ «G» x := by
    rw [show fderiv ℝ «G» x = (site.scale : ℝ)⁻¹ • fderiv ℝ (site.reference ∘ ((site.chart s₀).symm : X → M)) x from
      (hRawDiff.hasFDerivAt.const_smul _).fderiv, smul_smul, mul_inv_cancel₀ site.scale.property.ne', one_smul]
  have hNatProj := primaryGaussianProjection_metric B_outer.spatialSite site.reference site.smooth site.σ x u w (hOtarget hxO)
  have hBdiff : DifferentiableAt ℝ B_outer.spatialSite.localReal x :=
    B_outer.spatialSite.local_smooth.1.differentiable (by simp) x
  have hProjG : B_outer.spatialSite.sourceProjection site.reference site.σ u w x =
      site.slope⁻¹ * incrementsCoordinateMetricVariation «G» B_outer.nativeReal x u w := by
    rw [hNatProj]
    change site.σ⁻¹ * incrementsCoordinateMetricVariation (site.reference ∘ ((site.chart s₀).symm : X → M))
        B_outer.spatialSite.localReal x u w = _
    rw [show incrementsCoordinateMetricVariation (site.reference ∘ ((site.chart s₀).symm : X → M))
          B_outer.spatialSite.localReal x u w = _ from
        (increments_inducedMetric_hasDerivAt _ _ x u w hRawDiff hBdiff).deriv,
      show incrementsCoordinateMetricVariation «G» B_outer.nativeReal x u w = _ from
        (increments_inducedMetric_hasDerivAt _ _ x u w hGdiff hBdiff).deriv, hScaleD]
    change site.σ⁻¹ * _ = _
    have hσEq : site.σ = (site.scale : ℝ) * site.slope := rfl
    rw [hσEq]
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    field_simp [site.scale.property.ne', hm.ne']
  let T := reconstructedPosition j site.slope «G» (fun y => θ y • C y) frame str
  have hTdiff : DifferentiableAt ℝ T x :=
    ((original_primary_metric_projection j site.slope α hm.ne' «G» (fun y => θ y • C y) frame str opO
      hShape hImm (hθsm.smul hCsm) hFrameSm hStrSm hNormal).1.contDiffAt (opO.mem_nhds hxO)).differentiableAt (by simp)
  have hOuterDiff : DifferentiableAt ℝ (fun y => θ y • V false y) x := by rwa [← hNatRe]
  have hSplit : incrementsCoordinateMetricVariation «G» (fun y => θ y • V false y) x u w =
      incrementsCoordinateMetricVariation «G» T x u w +
        incrementsCoordinateMetricVariation «G» (fun y => θ y • V false y - T y) x u w := by
    rw [show incrementsCoordinateMetricVariation «G» (fun y => θ y • V false y) x u w = _ from
        (increments_inducedMetric_hasDerivAt «G» _ x u w hGdiff hOuterDiff).deriv,
      show incrementsCoordinateMetricVariation «G» T x u w = _ from
        (increments_inducedMetric_hasDerivAt «G» T x u w hGdiff hTdiff).deriv,
      show incrementsCoordinateMetricVariation «G» (fun y => θ y • V false y - T y) x u w = _ from
        (increments_inducedMetric_hasDerivAt «G» _ x u w hGdiff (hOuterDiff.sub hTdiff)).deriv,
      fderiv_sub hOuterDiff hTdiff]
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right]
    ring
  have hCut := cut_primary_metric_variation j site.slope α hm.ne' «G» frame str θ C O opO hShape hImm
    hθsm hCsm hFrameSm hStrSm hNormal x hxO u w
  have hAnn := reconstructed_cutoff_outer_strain j site.slope α hm.ne' «G» frame str O opO hShape hImm
    hFrameSm hStrSm hNormal θ C hθsm hCsm x hxO u w
  change incrementsCoordinateMetricVariation «G» T x u w = _ at hCut
  change incrementsCoordinateMetricVariation «G» (fun y => θ y • V false y - T y) x u w = _ at hAnn
  rw [hProjG, hNatRe, hSplit, hCut, hAnn, map_sub]
  dsimp only [C, V, primaryMetricVariation]
  field_simp [hm.ne']
  ring

end ExactOuterWave

/-! ## Section 3: Universal Raw-Hessian Coefficient Price & Phase-Free Slow-Envelope Difference -/

section SlowEnvelopeDifference

variable {n k : ℕ} {M «ι» : Type*} {S τ : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]

local notation "X" => E n
local notation "Y" => E (criticalDim n)

/-- **Pure Stage-A Universal Raw-Hessian Coefficient Price (`universal_marked_material_buffer_jet_price_of_raw`)**:
Uses ONLY **undivided** `ForcingJet N b O O (ShapeResponse.rawHessian G) H₀` + `normalSynthesisMap`
`ForcingJet N b O O ... E₀` (ZERO `μ⁻¹`, ZERO `H₂`!), scaling linearly with `M_fs ≥ 1`! -/
theorem universal_marked_material_buffer_jet_price_of_raw
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N D₀ : ℕ) (M_H c_pd M_ξ : ℝ) (hc : 0 < c_pd)
    (cG G₀ H₀ E₀ : ℝ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) (hE₀ : 0 ≤ E₀) :
    let cap := n * (D₀ + 1)
    let Bx := Fin n → Fin (cap + 1)
    ∃ W_u : ℝ, 0 ≤ W_u ∧
      ∀ (b : Pos) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k) (O : Set X),
        IsOpen O →
      ∀ R₀ R_B F₀ E₁ : ℝ,
        PhysicalSourceRowGeometry j μ «G» frame strength O O b b N cG G₀ R₀ R_B F₀ E₁ →
        ForcingJet N b O O (ShapeResponse.rawHessian «G») H₀ →
        ForcingJet N b O O (normalSynthesisMap j μ «G» frame strength) E₀ →
      ∀ {P : Type*} (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
        (col : P → Fin n → MvPolynomial (Fin n) ℂ) (p : P),
        (H p).transpose = H p →
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ →
      ∀ (M_fs : ℝ), 0 ≤ M_fs →
        (∀ l : Fin n, (col p l).totalDegree ≤ D₀ ∧ polyCutNorm D₀ (col p l) ≤ M_fs) →
      ∀ (s : Fin 3) (t : Bx) (ri : Bool),
        ForcingJet N b O O
          (fun y => (WithLp.toLp 2 (fun a => primaryQuadrature ri
            ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s (p, y)).coeff
              (boundedMomentExponent cap t))) : Y))
          (M_fs * W_u) := by
  classical
  intro cap Bx
  let P_hx := HessVec n × StrongDual ℝ X
  let W_hx : Set P_hx := omegaHess n ×ˢ Set.univ
  let K_hx : Set P_hx := compactHessXi n M_H c_pd M_ξ
  have hWhxOpen : IsOpen W_hx := (isOpen_omegaHess n).prod isOpen_univ
  have hKhxComp : IsCompact K_hx := isCompact_compactHessXi n M_H c_pd M_ξ
  have hKhxSub : K_hx ⊆ W_hx := compactHessXi_subset_omegaHess n hc
  let H_sym (q : P_hx) : Matrix (Fin n) (Fin n) ℂ := hessVecToSymMatrix q.1
  have hHsymSm (r c : Fin n) : ContDiffOn ℝ ∞ (fun q : P_hx => H_sym q r c) W_hx := by
    have h1 : ContDiff ℝ ∞ (fun q : P_hx => q.1 (r, c)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (r, c) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun q : P_hx => q.1 (c, r)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (c, r) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp contDiff_fst
    exact ((h1.add h2).div_const 2).contDiffOn
  have hRootSm := (nativeRoot_material_entries H_sym W_hx hHsymSm
    (fun q _ => hessVecToSymMatrix_transpose q.1) (fun q hq => hq.1)).1
  have hWhSm := whitenedHessian_material_entries H_sym W_hx hHsymSm
    (fun q _ => hessVecToSymMatrix_transpose q.1) (fun q hq => hq.1)
  let phi_a (t : Bx) (ri : Bool) (q : P_hx) : CutSpace n D₀ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((primaryQuadrature ri).toLinearMap.comp
        (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
          (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym q)))).restrictScalars ℝ |>.comp
          ((Submodule.subtype _).comp (cutSpaceEquiv n D₀).toLinearMap |>.restrictScalars ℝ)))
  have hPhiASm (t : Bx) (ri : Bool) : ContDiffOn ℝ ∞ (phi_a t ri) W_hx := by
    apply contDiffOn_clm_apply.mpr; intro v
    have hReb := rebasePolynomial_smooth W_hx (D₀ + 1) (fun q => normalizedPhysicalMatrix (H_sym q))
      (fun _ => (cutSpaceEquiv n D₀ v).val) (fun r c => contDiffOn_const.mul (hRootSm r c))
      (SmoothCoefficientsOn.const _) (boundedMomentExponent cap t)
    exact (primaryQuadrature ri).contDiff.comp_contDiffOn hReb
  let phi_cov (s : Fin 3) (t : Bx) (ri : Bool) (i : Fin n) (q : P_hx) : CutSpace n D₀ →L[ℝ] StrongDual ℝ S :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v =>
          LinearMap.toContinuousLinearMap
            (((primaryQuadrature ri).toLinearMap.comp
              (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
                (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym q)))).restrictScalars ℝ)).comp
              (roomLowerStressRead j (H_sym q) q.2 (fun l => if l = i then (cutSpaceEquiv n D₀ v).val else 0) s))
        map_add' := fun v₁ v₂ => by
          ext w
          let L_ext : MvPolynomial (Fin n) ℂ →ₗ[ℝ] ℝ :=
            (primaryQuadrature ri).toLinearMap.comp
              (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
                (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym q)))).restrictScalars ℝ)
          change L_ext (roomLowerStressRead j (H_sym q) q.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ (v₁ + v₂)).val else 0) s w) =
            L_ext (roomLowerStressRead j (H_sym q) q.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ v₁).val else 0) s w) +
            L_ext (roomLowerStressRead j (H_sym q) q.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ v₂).val else 0) s w)
          rw [← map_add]; congr 1
          have hAddV : (cutSpaceEquiv n D₀ (v₁ + v₂)).val =
              (cutSpaceEquiv n D₀ v₁).val + (cutSpaceEquiv n D₀ v₂).val := by
            rw [map_add, Submodule.coe_add]
          have hEnvAdd (m : ℝ) (Hm : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) (p₁ p₂ : MvPolynomial (Fin n) ℂ) :
              PrimaryGaussianTransport.envelopeRow m Hm l (p₁ + p₂) =
                PrimaryGaussianTransport.envelopeRow m Hm l p₁ + PrimaryGaussianTransport.envelopeRow m Hm l p₂ := by
            simp only [PrimaryGaussianTransport.envelopeRow, map_add, mul_add]; ring
          have hEnv0 (l : Fin n) : PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) l 0 = 0 := by
            simp [PrimaryGaussianTransport.envelopeRow]
          let T₀ := physicalStressArrays j (fun _ : X => (0 : Y)) (fun _ (_ : Unit) => w) q.2
          fin_cases s
          · change MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ (v₁ + v₂)).val else 0) =
              MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ v₁).val else 0) +
              MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ v₂).val else 0)
            simp only [hAddV, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_add]
          · change ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym q)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) l (if x = i then (cutSpaceEquiv n D₀ (v₁ + v₂)).val else 0) =
              ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym q)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) l (if x = i then (cutSpaceEquiv n D₀ v₁).val else 0) +
              ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym q)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) l (if x = i then (cutSpaceEquiv n D₀ v₂).val else 0)
            simp only [hAddV, apply_ite (PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) _),
              hEnv0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hEnvAdd, mul_add, Finset.sum_add_distrib]
          · change (0 : MvPolynomial (Fin n) ℂ) = 0 + 0
            simp only [add_zero]
        map_smul' := fun c v => by
          ext w
          let L_ext : MvPolynomial (Fin n) ℂ →ₗ[ℝ] ℝ :=
            (primaryQuadrature ri).toLinearMap.comp
              (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
                (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym q)))).restrictScalars ℝ)
          change L_ext (roomLowerStressRead j (H_sym q) q.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ (c • v)).val else 0) s w) =
            c • L_ext (roomLowerStressRead j (H_sym q) q.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ v).val else 0) s w)
          rw [← map_smul]; congr 1
          have hC : (cutSpaceEquiv n D₀ (c • v)).val = (c : ℂ) • (cutSpaceEquiv n D₀ v).val := by
            rw [← Complex.coe_smul c v, map_smul, Submodule.coe_smul_of_tower]
          have hSmulR (p' : MvPolynomial (Fin n) ℂ) : c • p' = (c : ℂ) • p' :=
            (IsScalarTower.algebraMap_smul ℂ c p').symm
          have hEnv (m : ℝ) (Hm : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) (p' : MvPolynomial (Fin n) ℂ) :
              PrimaryGaussianTransport.envelopeRow m Hm l ((c : ℂ) • p') =
                (c : ℂ) • PrimaryGaussianTransport.envelopeRow m Hm l p' := by
            simp only [PrimaryGaussianTransport.envelopeRow, smul_eq_C_mul, pderiv_C_mul]; ring
          have hEnv0 (l : Fin n) : PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) l 0 = 0 := by
            simp [PrimaryGaussianTransport.envelopeRow]
          let T₀ := physicalStressArrays j (fun _ : X => (0 : Y)) (fun _ (_ : Unit) => w) q.2
          fin_cases s
          · change MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ (c • v)).val else 0) =
              c • (MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ v).val else 0))
            simp only [hC, hSmulR, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_C_mul]
            ring
          · change ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym q)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) l (if x = i then (cutSpaceEquiv n D₀ (c • v)).val else 0) =
              c • ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym q)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) l (if x = i then (cutSpaceEquiv n D₀ v).val else 0)
            simp only [hC, hSmulR, apply_ite (PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) _),
              hEnv0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hEnv, mul_smul_comm, ← Finset.smul_sum]
          · change (0 : MvPolynomial (Fin n) ℂ) = c • 0
            simp only [smul_zero] }
  have hPhiCovSm (s : Fin 3) (t : Bx) (ri : Bool) (i : Fin n) : ContDiffOn ℝ ∞ (phi_cov s t ri i) W_hx := by
    apply contDiffOn_clm_apply.mpr; intro v
    apply contDiffOn_clm_apply.mpr; intro w
    have hReb := rebasePolynomial_smooth W_hx (D₀ + 1) (fun q => normalizedPhysicalMatrix (H_sym q))
      (fun q => roomLowerStressRead j (H_sym q) q.2 (fun l => if l = i then (cutSpaceEquiv n D₀ v).val else 0) s w)
      (fun r c => contDiffOn_const.mul (hRootSm r c)) ?_ (boundedMomentExponent cap t)
    · exact (primaryQuadrature ri).contDiff.comp_contDiffOn hReb
    · let rowW := fun (_ : X) (_ : Unit) => w
      have hCar (l : Fin n) : ContDiffOn ℝ ∞ (fun q : P_hx => physicalKernelSymbol j rowW q.2 0 () l) W_hx :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_snd.clm_apply contDiffOn_const)
      have hDir (l r : Fin n) : ContDiffOn ℝ ∞ (fun q : P_hx =>
          directionChange (nativeRoot (H_sym q))
            (fun q' => physicalKernelSymbol j rowW (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ q')) 0)
            r () l) W_hx :=
        ContDiffOn.sum fun q' _ => (Complex.ofRealCLM.contDiff.comp_contDiffOn (hRootSm r q')).mul contDiffOn_const
      have hC1 (l : Fin n) : SmoothCoefficientsOn W_hx
          (fun q : P_hx => (MvPolynomial.C (physicalKernelSymbol j rowW q.2 0 () l) : MvPolynomial (Fin n) ℂ)) := by
        simpa only [smul_eq_C_mul, mul_one] using
          SmoothCoefficientsOn.scale (hCar l) (SmoothCoefficientsOn.const (1 : MvPolynomial (Fin n) ℂ))
      have hD1 (l r : Fin n) : SmoothCoefficientsOn W_hx
          (fun q : P_hx => (MvPolynomial.C (directionChange (nativeRoot (H_sym q))
            (fun q' => physicalKernelSymbol j rowW (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ q')) 0)
            r () l) : MvPolynomial (Fin n) ℂ)) := by
        simpa only [smul_eq_C_mul, mul_one] using
          SmoothCoefficientsOn.scale (hDir l r) (SmoothCoefficientsOn.const (1 : MvPolynomial (Fin n) ℂ))
      fin_cases s
      · change SmoothCoefficientsOn W_hx (fun q : P_hx => MvPolynomial.C Complex.I *
          ∑ l : Fin n, MvPolynomial.C (physicalKernelSymbol j rowW q.2 0 () l) *
            (if l = i then (cutSpaceEquiv n D₀ v).val else 0))
        exact (SmoothCoefficientsOn.const _).mul (SmoothCoefficientsOn.sum Finset.univ _ fun l _ =>
          (hC1 l).mul (SmoothCoefficientsOn.const _))
      · change SmoothCoefficientsOn W_hx (fun q : P_hx =>
          ∑ r : Fin n, ∑ l : Fin n,
            MvPolynomial.C (directionChange (nativeRoot (H_sym q))
              (fun q' => physicalKernelSymbol j rowW (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ q')) 0)
              r () l) *
            PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym q)) r
              (if l = i then (cutSpaceEquiv n D₀ v).val else 0))
        exact SmoothCoefficientsOn.sum Finset.univ _ fun r _ =>
          SmoothCoefficientsOn.sum Finset.univ _ fun l _ =>
            (hD1 l r).mul
              (materialEnvelope_regular W_hx (fun q => whitenedHessian (H_sym q)) _ hWhSm
                (SmoothCoefficientsOn.const _) r)
      · change SmoothCoefficientsOn W_hx (fun _ : P_hx => (0 : MvPolynomial (Fin n) ℂ))
        exact SmoothCoefficientsOn.const 0
  have hSupA (p_idx : Bx × Bool) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K_hx, ‖phi_a p_idx.1 p_idx.2 q‖ ≤ B := by
    by_cases hne : K_hx.Nonempty
    · obtain ⟨q₀, _, hMax⟩ := hKhxComp.exists_isMaxOn hne ((hPhiASm p_idx.1 p_idx.2).continuousOn.mono hKhxSub).norm
      exact ⟨‖phi_a p_idx.1 p_idx.2 q₀‖, norm_nonneg _, fun q hq => hMax hq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun q hq => by rw [hne] at hq; exact hq.elim⟩
  have hSupCov (p_idx : (Fin 3 × Bx) × (Bool × Fin n)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K_hx, ‖phi_cov p_idx.1.1 p_idx.1.2 p_idx.2.1 p_idx.2.2 q‖ ≤ B := by
    by_cases hne : K_hx.Nonempty
    · let instN : NormedAddCommGroup (CutSpace n D₀ →L[ℝ] StrongDual ℝ S) := inferInstance
      have hCont : ContinuousOn (fun q => ‖phi_cov p_idx.1.1 p_idx.1.2 p_idx.2.1 p_idx.2.2 q‖) K_hx :=
        (@continuous_norm (CutSpace n D₀ →L[ℝ] StrongDual ℝ S)
          instN.toSeminormedAddCommGroup.toSeminormedAddGroup).comp_continuousOn
          ((hPhiCovSm p_idx.1.1 p_idx.1.2 p_idx.2.1 p_idx.2.2).continuousOn.mono hKhxSub)
      obtain ⟨q₀, _, hMax⟩ := hKhxComp.exists_isMaxOn hne hCont
      exact ⟨‖phi_cov p_idx.1.1 p_idx.1.2 p_idx.2.1 p_idx.2.2 q₀‖, norm_nonneg _, fun q hq => hMax hq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun q hq => by rw [hne] at hq; exact hq.elim⟩
  choose Ba hBa0 hBaBd using hSupA
  choose Bc hBc0 hBcBd using hSupCov
  let B_a : ℝ := ∑ p_idx : Bx × Bool, Ba p_idx
  let B_cov : ℝ := ∑ p_idx : (Fin 3 × Bx) × (Bool × Fin n), Bc p_idx
  have hBaNN : 0 ≤ B_a := Finset.sum_nonneg fun p_idx _ => hBa0 p_idx
  have hBcovNN : 0 ≤ B_cov := Finset.sum_nonneg fun p_idx _ => hBc0 p_idx
  obtain ⟨R_tan, C_chr, hRtan0, hCchr0, hGeoTan⟩ :=
    PhysicalSourceRowGeometry.tangent_and_constant_stress_jets_of_raw (k := k) j N cG G₀ H₀ hcG hG₀ hH₀
  let B_gvec : ℝ := (2 : ℝ) ^ N * E₀ * C_chr + R_tan
  let W_u : ℝ := (n : ℝ) * max (B_a * B_gvec) (E₀ * B_cov)
  refine ⟨W_u, by dsimp only [W_u, B_gvec]; positivity, ?_⟩
  intro b μ hμ hμ1 «G» frame strength O opO R₀ R_B F₀ E₁ hGeo hHess hSyn
    P H ξ col p hSymm hHX M_fs hMfs hColDeg s t ri
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let q_hx : P_hx := (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p)
  have hHq : H_sym q_hx = H p := hessVecToSymMatrix_of_symm (H p) hSymm
  have hBaLe : ‖phi_a t ri q_hx‖ ≤ B_a :=
    (hBaBd (t, ri) q_hx hHX).trans (Finset.single_le_sum (fun u _ => hBa0 u) (Finset.mem_univ (t, ri)))
  have hBcLe (i : Fin n) : ‖phi_cov s t ri i q_hx‖ ≤ B_cov :=
    (hBcBd ((s, t), (ri, i)) q_hx hHX).trans
      (Finset.single_le_sum (fun u _ => hBc0 u) (Finset.mem_univ ((s, t), (ri, i))))
  let colVec (i : Fin n) : CutSpace n D₀ :=
    (cutSpaceEquiv n D₀).symm ⟨col p i, (mem_restrictTotalDegree _ _ _).mpr (hColDeg i).1⟩
  have hColNorm (i : Fin n) : ‖colVec i‖ ≤ M_fs := (hColDeg i).2
  have hColVal (i : Fin n) : (cutSpaceEquiv n D₀ (colVec i)).val = col p i := by
    simp [colVec]
  obtain ⟨hTanJet, hChrJet⟩ := hGeoTan b μ hμ hμ1 «G» frame strength O O opO Subset.rfl R₀ R_B F₀ E₁ hGeo hHess
  by_cases hs2 : s.val = 2
  · have hGvec (i : Fin n) : ForcingJet N b O O
        (fun x => normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
          μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i)) B_gvec := by
      have he1 : ‖e₀ i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
      have hC1 : ForcingJet N b O O (homogeneousStress j «G» (fun _ => e₀ i)) C_chr := by
        simpa only [he1, mul_one] using hChrJet (e₀ i)
      have hN1 := ForcingJet.bilinear opO Subset.rfl (ContinuousLinearMap.id ℝ (StrongDual ℝ S →L[ℝ] Y))
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
          rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => T.le_opNorm v)
        hSyn hC1
      let evI : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y (e₀ i)
      have hEvNorm : ‖evI‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
        simpa only [evI, ContinuousLinearMap.apply_apply, he1, mul_one, one_mul] using T.le_opNorm (e₀ i)
      have hT1 := (ForcingJet.linear opO Subset.rfl evI hTanJet).increase
        ((mul_le_mul_of_nonneg_right hEvNorm hRtan0).trans_eq (one_mul _))
      have hT2 : ForcingJet N b O O (fun x => μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i)) R_tan :=
        ForcingJet.congr opO Subset.rfl
          ((ForcingJet.scale opO Subset.rfl μ hT1).increase
            (show |μ| * R_tan ≤ R_tan by rw [abs_of_pos hμ]; exact mul_le_of_le_one_left hRtan0 hμ1))
          (fun _ _ => rfl)
      exact ForcingJet.add opO Subset.rfl hN1 hT2
    have hTerm (i : Fin n) : ForcingJet N b O O
        (fun x => phi_a t ri q_hx (colVec i) •
          (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
            μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i)))
        (M_fs * (B_a * B_gvec)) := by
      have hSc := ForcingJet.scale opO Subset.rfl (phi_a t ri q_hx (colVec i)) (hGvec i)
      refine hSc.increase ?_
      have hCoeffBd : |phi_a t ri q_hx (colVec i)| ≤ M_fs * B_a := by
        rw [← Real.norm_eq_abs]
        calc
          ‖phi_a t ri q_hx (colVec i)‖ ≤ ‖phi_a t ri q_hx‖ * ‖colVec i‖ := (phi_a t ri q_hx).le_opNorm _
          _ ≤ B_a * M_fs := mul_le_mul hBaLe (hColNorm i) (norm_nonneg _) hBaNN
          _ = M_fs * B_a := mul_comm _ _
      calc
        |phi_a t ri q_hx (colVec i)| * B_gvec ≤ (M_fs * B_a) * B_gvec :=
          mul_le_mul_of_nonneg_right hCoeffBd (by dsimp only [B_gvec]; positivity)
        _ = M_fs * (B_a * B_gvec) := by ring
    have hSum := ForcingJet.sum opO Subset.rfl (Finset.univ : Finset (Fin n)) _ _ (fun i _ => hTerm i)
    refine (ForcingJet.congr opO Subset.rfl hSum fun x _ => ?_).increase ?_
    · rw [room_markedReceiverRow_separated basis j μ «G» frame strength H ξ col D₀ p s
        (boundedMomentExponent cap t) (primaryQuadrature ri) x, if_pos hs2]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine congrArg (· • (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
        μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))) ?_
      dsimp only [phi_a]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.coe_subtype, LinearEquiv.coe_coe, hColVal i, hHq]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [W_u]
      calc
        (n : ℝ) * (M_fs * (B_a * B_gvec)) = M_fs * ((n : ℝ) * (B_a * B_gvec)) := by ring
        _ ≤ M_fs * ((n : ℝ) * max (B_a * B_gvec) (E₀ * B_cov)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg n)) hMfs
  · let cov_tot : StrongDual ℝ S := ∑ i : Fin n, phi_cov s t ri i q_hx (colVec i)
    have hCovNorm : ‖cov_tot‖ ≤ (n : ℝ) * (M_fs * B_cov) := by
      calc
        ‖cov_tot‖ ≤ ∑ i : Fin n, ‖phi_cov s t ri i q_hx (colVec i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, M_fs * B_cov := Finset.sum_le_sum fun i _ => by
            calc
              ‖phi_cov s t ri i q_hx (colVec i)‖ ≤ ‖phi_cov s t ri i q_hx‖ * ‖colVec i‖ :=
                (phi_cov s t ri i q_hx).le_opNorm _
              _ ≤ B_cov * M_fs := mul_le_mul (hBcLe i) (hColNorm i) (norm_nonneg _) hBcovNN
              _ = M_fs * B_cov := mul_comm _ _
        _ = (n : ℝ) * (M_fs * B_cov) := by simp [nsmul_eq_mul]
    have hLin : ForcingJet N b O O (fun x => normalSynthesisMap j μ «G» frame strength x cov_tot)
        ((n : ℝ) * (M_fs * B_cov) * E₀) := by
      have hEvSm : ContDiffOn ℝ ∞ (fun x => normalSynthesisMap j μ «G» frame strength x cov_tot) O :=
        hSyn.smooth.clm_apply contDiffOn_const
      refine ⟨hEvSm, hEvSm.of_le (by simp), by positivity, fun m hm x hx => ?_⟩
      have hCdiff : ContDiffAt ℝ m (normalSynthesisMap j μ «G» frame strength) x :=
        (hSyn.smooth.contDiffAt (opO.mem_nhds hx)).of_le (by simp)
      have hOp : ‖iteratedFDeriv ℝ m (fun y => normalSynthesisMap j μ «G» frame strength y cov_tot) x‖ ≤
          ‖cov_tot‖ * ‖iteratedFDeriv ℝ m (normalSynthesisMap j μ «G» frame strength) x‖ :=
        norm_iteratedFDeriv_clm_apply_const hCdiff
      calc
        (b : ℝ) ^ m * ‖iteratedFDeriv ℝ m (fun y => normalSynthesisMap j μ «G» frame strength y cov_tot) x‖
            ≤ (b : ℝ) ^ m * (‖cov_tot‖ * ‖iteratedFDeriv ℝ m (normalSynthesisMap j μ «G» frame strength) x‖) :=
              mul_le_mul_of_nonneg_left hOp (pow_nonneg b.property.le m)
        _ = ‖cov_tot‖ * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ m (normalSynthesisMap j μ «G» frame strength) x‖) := by ring
        _ ≤ ((n : ℝ) * (M_fs * B_cov)) * E₀ :=
              mul_le_mul hCovNorm (hSyn.budget.2.2 m hm x hx)
                (mul_nonneg (pow_nonneg b.property.le m) (norm_nonneg _))
                (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hMfs hBcovNN))
    refine (ForcingJet.congr opO Subset.rfl hLin fun x _ => ?_).increase ?_
    · rw [room_markedReceiverRow_separated basis j μ «G» frame strength H ξ col D₀ p s
        (boundedMomentExponent cap t) (primaryQuadrature ri) x, if_neg hs2]
      change normalSynthesisMap j μ «G» frame strength x _ = normalSynthesisMap j μ «G» frame strength x cov_tot
      congr 1; ext w
      have hCovEval : cov_tot w = ∑ i : Fin n,
          (primaryQuadrature ri) ((rebasePolynomial (D₀ + 1) (normalizedPhysicalMatrix (H p))
            (roomLowerStressRead j (H p) (ξ p) (fun l => if l = i then col p i else 0) s w)).coeff
            (boundedMomentExponent cap t)) := by
        dsimp only [cov_tot]
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (primaryQuadrature ri) ((rebasePolynomial (D₀ + 1) (normalizedPhysicalMatrix (H_sym q_hx))
            (roomLowerStressRead j (H_sym q_hx) (ξ p)
              (fun l => if l = i then (cutSpaceEquiv n D₀ (colVec i)).val else 0) s w)).coeff
            (boundedMomentExponent cap t)) = _
        rw [hHq, hColVal i]
      rw [hCovEval]
      change (primaryQuadrature ri) ((rebasePolynomial (D₀ + 1) (normalizedPhysicalMatrix (H p))
          (roomLowerStressRead j (H p) (ξ p) (col p) s w)).coeff (boundedMomentExponent cap t)) = _
      have hLinSum : roomLowerStressRead j (H p) (ξ p) (col p) s w =
          ∑ i : Fin n, roomLowerStressRead j (H p) (ξ p) (fun l => if l = i then col p i else 0) s w := by
        let T₀ := physicalStressArrays j (fun _ : X => (0 : Y)) (fun _ (_ : Unit) => w) (ξ p)
        fin_cases s
        · change MvPolynomial.C Complex.I * ∑ i : Fin n, MvPolynomial.C (T₀.carrier 0 () i) * col p i =
            ∑ i : Fin n, MvPolynomial.C Complex.I * ∑ l : Fin n, MvPolynomial.C (T₀.carrier 0 () l) *
              (if l = i then col p i else 0)
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hli; simp [hli]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · change ∑ l : Fin n, ∑ i : Fin n,
              MvPolynomial.C (directionChange (nativeRoot (H p)) (fun t => T₀.direction t 0) l () i) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H p)) l (col p i) =
            ∑ i : Fin n, ∑ l : Fin n, ∑ r : Fin n,
              MvPolynomial.C (directionChange (nativeRoot (H p)) (fun t => T₀.direction t 0) l () r) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H p)) l
                  (if r = i then col p i else 0)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro r _ hri
            rw [if_neg hri]
            simp [PrimaryGaussianTransport.envelopeRow]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · exact (hs2 rfl).elim
      rw [hLinSum]
      have hRebSum (s' : Finset (Fin n)) (g : Fin n → MvPolynomial (Fin n) ℂ) :
          rebasePolynomial (D₀ + 1) (normalizedPhysicalMatrix (H p)) (∑ i ∈ s', g i) =
            ∑ i ∈ s', rebasePolynomial (D₀ + 1) (normalizedPhysicalMatrix (H p)) (g i) := by
        exact map_sum (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H p))) g s'
      rw [hRebSum, MvPolynomial.coeff_sum, map_sum]
    · dsimp only [W_u]
      calc
        (n : ℝ) * (M_fs * B_cov) * E₀ = M_fs * ((n : ℝ) * (E₀ * B_cov)) := by ring
        _ ≤ M_fs * ((n : ℝ) * max (B_a * B_gvec) (E₀ * B_cov)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg n)) hMfs

/-- Clean public `oneWidth` Taylor remainder `ForcingJet` at offset `y : E n`:
if `ForcingJet (Q + 1) b O seg f W`, then `w ↦ f (z + d • w) - frechetTaylor f Q z (d • w)`
has `ForcingJet Q oneWidth ((z + d • ·) ⁻¹' O) {y}` bounded by
`W * (d / b) ^ (Q + 1) * (1 + ‖y‖) ^ (Q + 1)`. -/
theorem vector_taylor_jet_at_offset (f : X → Y) (b d : Pos) (Q : ℕ) {O : Set X}
    (opO : IsOpen O) (z y : X) (W : ℝ)
    (hSeg : segment ℝ z (z + (d : ℝ) • y) ⊆ O)
    (hPaid : ForcingJet (Q + 1) b O (segment ℝ z (z + (d : ℝ) • y)) f W) :
    let O_off := (fun w : X => z + (d : ℝ) • w) ⁻¹' O
    ForcingJet Q oneWidth O_off {y}
      (fun w => f (z + (d : ℝ) • w) - frechetTaylor f Q z ((d : ℝ) • w))
      (W * ((d : ℝ) / (b : ℝ)) ^ (Q + 1) * (1 + ‖y‖) ^ (Q + 1)) := by
  intro O_off
  let L : X →L[ℝ] X := (d : ℝ) • ContinuousLinearMap.id ℝ X
  have hAff : ContDiff ℝ ∞ (fun w : X => z + (d : ℝ) • w) :=
    contDiff_const.add (contDiff_id.const_smul (d : ℝ))
  have hPoly : ContDiff ℝ ∞ (frechetTaylor f Q z) := by
    unfold frechetTaylor
    exact ContDiff.sum fun m _ =>
      ((iteratedFDeriv ℝ m f z).contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)).const_smul _
  have hSm : ContDiffOn ℝ ∞ (fun w => f (z + (d : ℝ) • w) - frechetTaylor f Q z ((d : ℝ) • w)) O_off :=
    (hPaid.smooth.comp hAff.contDiffOn (fun _ hw => hw)).sub (hPoly.comp (contDiff_id.const_smul (d : ℝ))).contDiffOn
  have hW0 : 0 ≤ W := hPaid.budget.2.1
  have hd0 : 0 ≤ (d : ℝ) := d.property.le
  have hb0 : 0 ≤ (b : ℝ) := b.property.le
  have hBnd0 : 0 ≤ W * ((d : ℝ) / (b : ℝ)) ^ (Q + 1) * (1 + ‖y‖) ^ (Q + 1) := by positivity
  refine ⟨hSm, hSm.of_le (by simp), hBnd0, ?_⟩
  intro m hm w hw
  rw [mem_singleton_iff.mp hw]
  change (1 : ℝ) ^ m * ‖iteratedFDeriv ℝ m (fun u => f (z + (d : ℝ) • u) - frechetTaylor f Q z ((d : ℝ) • u)) y‖ ≤ _
  rw [one_pow, one_mul]
  let shifted : X → Y := fun v => f (z + v) - frechetTaylor f Q z v
  have hCompEq : (fun u => f (z + (d : ℝ) • u) - frechetTaylor f Q z ((d : ℝ) • u)) = shifted ∘ L := rfl
  have hShiftAt : ContDiffAt ℝ m shifted (L y) := by
    have hMem : z + (d : ℝ) • y ∈ O := hSeg (right_mem_segment ℝ z _)
    have hF : ContDiffAt ℝ ∞ (fun v => f (z + v)) ((d : ℝ) • y) :=
      (hPaid.smooth.contDiffAt (opO.mem_nhds hMem)).comp _ (contDiffAt_const.add contDiffAt_id)
    exact (hF.sub (hPoly.contDiffAt)).of_le (by simp)
  have hCompL : iteratedFDeriv ℝ m (shifted ∘ L) y =
      (iteratedFDeriv ℝ m shifted (L y)).compContinuousLinearMap (fun _ : Fin m => L) := by
    obtain ⟨nbhd, nearby, reg⟩ := hShiftAt.contDiffOn (m := (m : ℕ∞ω)) le_rfl (by simp)
    obtain ⟨O', hO', openO', pointO'⟩ := _root_.mem_nhds_iff.mp nearby
    have openU : IsOpen (L ⁻¹' O') := openO'.preimage L.continuous
    have pointU : y ∈ L ⁻¹' O' := pointO'
    have chain := L.iteratedFDerivWithin_comp_right (reg.mono hO') openO'.uniqueDiffOn
      openU.uniqueDiffOn pointU (i := m) le_rfl
    rwa [iteratedFDerivWithin_of_isOpen m openU pointU,
      iteratedFDerivWithin_of_isOpen m openO' pointO'] at chain
  rw [hCompEq, hCompL]
  have hLnorm : ‖L‖ ≤ (d : ℝ) := ContinuousLinearMap.opNorm_le_bound _ d.property.le fun v => by
    change ‖(d : ℝ) • v‖ ≤ (d : ℝ) * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg d.property.le]
  have hCompLe : ‖(iteratedFDeriv ℝ m shifted (L y)).compContinuousLinearMap (fun _ : Fin m => L)‖ ≤
      (d : ℝ) ^ m * ‖iteratedFDeriv ℝ m shifted ((d : ℝ) • y)‖ := by
    have h1 := (iteratedFDeriv ℝ m shifted (L y)).norm_compContinuousLinearMap_le (fun _ : Fin m => L)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg L) hLnorm m) (norm_nonneg _)).trans_eq
      (mul_comm _ _))
  have hTrack (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z + t • ((d : ℝ) • y) ∈ segment ℝ z (z + (d : ℝ) • y) := by
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
    rw [sub_smul, one_smul, smul_add]; abel
  have hTay := primaryTaylor_scaled_coefficient opO hPaid.smooth Q m hm z y (d : ℝ) (W / (b : ℝ) ^ (Q + 1))
    d.property.le (fun t ht => hSeg (hTrack t ht)) (fun t ht =>
      (le_div_iff₀ (pow_pos b.property _)).mpr
        ((mul_comm _ _).le.trans (hPaid.budget.2.2 (Q + 1) le_rfl _ (hTrack t ht))))
  have hPow1 : ‖y‖ ^ (Q - m + 1) ≤ (1 + ‖y‖) ^ (Q + 1) :=
    (pow_le_pow_left₀ (norm_nonneg y) (by linarith : ‖y‖ ≤ 1 + ‖y‖) (Q - m + 1)).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by omega))
  calc
    ‖(iteratedFDeriv ℝ m shifted (L y)).compContinuousLinearMap (fun _ : Fin m => L)‖
        ≤ (d : ℝ) ^ m * ‖iteratedFDeriv ℝ m shifted ((d : ℝ) • y)‖ := hCompLe
    _ ≤ W / (b : ℝ) ^ (Q + 1) * (d : ℝ) ^ (Q + 1) * ‖y‖ ^ (Q - m + 1) / ((Q - m).factorial : ℝ) := hTay
    _ ≤ W / (b : ℝ) ^ (Q + 1) * (d : ℝ) ^ (Q + 1) * ‖y‖ ^ (Q - m + 1) :=
        div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (Q - m))
    _ = W * ((d : ℝ) / (b : ℝ)) ^ (Q + 1) * ‖y‖ ^ (Q - m + 1) := by rw [div_pow]; ring
    _ ≤ W * ((d : ℝ) / (b : ℝ)) ^ (Q + 1) * (1 + ‖y‖) ^ (Q + 1) :=
        mul_le_mul_of_nonneg_left hPow1 (by positivity)

private lemma primaryCarrier_factor_zero (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (z : X) (d : Pos) (y : X) :
    let x := z + (d : ℝ) • y
    primaryCarrier H ξ z (d : ℝ) x =
      Complex.exp (((GaussianPrimary.phase ξ z x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) *
        primaryCarrier H 0 0 1 y := by
  intro x
  rw [primaryCarrier_eq_exp, primaryCarrier_eq_exp, ← Complex.exp_add]
  congr 1
  have hOff1 : primaryOffset z (d : ℝ) x = y := by
    simp [x, primaryOffset, smul_smul, d.property.ne']
  have hOff2 : primaryOffset (0 : X) 1 y = y := by
    simp [primaryOffset]
  rw [hOff1, hOff2]
  simp only [ContinuousLinearMap.zero_apply, Complex.ofReal_zero, zero_div, zero_add, GaussianPrimary.phase,
    Complex.ofReal_div, Complex.ofReal_pow, mul_add]
  have hxSub : x - z = (d : ℝ) • y := by dsimp only [x]; abel
  rw [hxSub]
  ring

private lemma fixedGaussianMaterial_complex_pair_eq (site : MixedPhysicalSite Reg «ι» n M)
    (B : FixedGaussianMaterial site) (y : X) (a : Fin (criticalDim n)) :
    let x := B.center + (B.width : ℝ) • y
    ((B.nativeReal x a : ℂ) + Complex.I * (B.nativeImag x a : ℂ)) =
      Complex.exp (((GaussianPrimary.phase B.frequency B.center x / (B.width : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) *
        (((B.width : ℝ) ^ 2 : ℂ) *
          ((GaussianPrimary.envelope y * B.realShape y a : ℂ) +
            Complex.I * (GaussianPrimary.envelope y * B.imagShape y a : ℂ))) := by
  intro x
  have hOff : GaussianPrimary.offset B.center (B.width : ℝ) x = y :=
    GaussianPrimary.offset_centered B.width.property.ne' B.center y
  let w : ℂ := Complex.exp (((GaussianPrimary.phase B.frequency B.center x / (B.width : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) *
    ((GaussianPrimary.positionAmplitude B.realShape B.center B.width x a : ℂ) +
      Complex.I * (GaussianPrimary.positionAmplitude B.imagShape B.center B.width x a : ℂ))
  have hReIm : ((w.re : ℂ) + Complex.I * (w.im : ℂ)) = w := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  change (w.re : ℂ) + Complex.I * (w.im : ℂ) = _
  rw [hReIm]
  dsimp only [w]
  simp only [GaussianPrimary.positionAmplitude, hOff, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_pow]
  ring

/-- **Crown-Jewel Phase-Free Slow-Envelope Difference Bound (`exists_outer_minus_taylor_envelope_jet`)**:
For ANY `N ≤ Q_ord` and ANY `P_mom : ℕ`, delivers ONE pure Stage-A constant `C_env ≥ 0`
(ZERO `H₂`, ZERO `μ⁻¹`!) such that for EVERY `(B_outer, B_A)` and EVERY `y : E n`:
`ForcingJet N oneWidth univ {y} (envelope • B_outer.realShape - envelope • B_A.realShape)`
(and `imagShape`) is bounded by `C_env * M_fs * (d / b) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom`! -/
theorem exists_outer_minus_taylor_envelope_jet
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (S_ord D₀ Q_ord N P_mom : ℕ) (hNQ : N ≤ Q_ord)
    (M_H c_pd M_ξ : ℝ) (hc : 0 < c_pd)
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (cG G₀ H₀ E₀ : ℝ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) (hE₀ : 0 ≤ E₀) :
    ∃ C_env : ℝ, 0 ≤ C_env ∧
      ∀ (site : MixedPhysicalSite Reg «ι» n M) (i : «ι») (hm : 0 < site.slope) (hμ1 : site.slope ≤ 1)
        (b d cut : Pos) (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ (b : ℝ)) (hcut1 : (cut : ℝ) ≤ 1)
        (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k) (O : Set X) (opO : IsOpen O),
        let «G» := (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart i).symm : X → M))
      ∀ R₀ R_B F₀ E₁ : ℝ,
        PhysicalSourceRowGeometry j site.slope «G» frame str O O b b (Q_ord + 1) cG G₀ R₀ R_B F₀ E₁ →
        ForcingJet (Q_ord + 1) b O O (ShapeResponse.rawHessian «G») H₀ →
        ForcingJet (Q_ord + 1) b O O (normalSynthesisMap j site.slope «G» frame str) E₀ →
      ∀ {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
        (K Ω : Set P₀) (T : NativeMaterialBuffer K Ω)
        (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ X)
        (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
        (z : P₀ → X) (buf weight : P₀ → ℝ) (p : P₀) (hp : p ∈ K),
        buf p = (b : ℝ) → (hSymm : (H p).transpose = H p) →
        (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ) →
      ∀ (M_fs : ℝ), 0 ≤ M_fs →
        (∀ u : Fin fs.length, ∀ l : Fin n,
          ((fs.get u p) l).totalDegree ≤ D₀ ∧ polyCutNorm D₀ ((fs.get u p) l) ≤ M_fs) →
      ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
        fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs →
        (∀ u : Fin vs.length, ∀ l : Fin n, (vs.get u l).totalDegree ≤ D₀) →
      have hPos : (phaseImaginaryWeight (H p)).PosDef := by
        have hMem := compactHessXi_subset_omegaHess n hc hHX
        simpa only [omegaHess, mem_ofPred_eq, hessVecToSymMatrix_of_symm (H p) hSymm] using hMem.1
      let U := Fin fs.length × Fin 3
      let cap := n * (D₀ + 1)
      let rows := fun (u : U) a => markedReceiverRow basis j site.slope «G» frame str H ξ (fs.get u.1) D₀ a u.2
      let grade := fun u : U => positiveGrade fs u.1
      let shift := fun u : U => u.2.val
      ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n cap Q_ord))) (ℝ × P₀) n,
        A.mark = globalNativeTaylorMark Q_ord cap T rows z grade buf weight ξ H →
        A.cutoff = χ → A.coordinate = frozenCoordinate →
        A.grade = nativeSlotGrade (n := n) cap Q_ord shift →
        A.powers = nativeSlotPowers (J := U) cap Q_ord →
      ∀ target : primaryCutoffBody (fun y => A.cutoff ((cut : ℝ) • y)) (z p) d ⊆ (site.chart i).target,
      ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((cut : ℝ) • y)) (z p) d ⊆ site.window i,
      let B_A := A.material site i ((d : ℝ) / buf p, p) (z p) d cut target window
      ∀ B_outer : FixedGaussianMaterial site,
        B_outer.source = i → B_outer.center = z p → B_outer.width = d →
        B_outer.frequency = ξ p → B_outer.cutoff = (fun y => χ ((cut : ℝ) • y)) →
        B_outer.nativeReal = (fun x => observationCut χ (z p) d (cut : ℝ) x •
          reconstructedPosition j site.slope «G»
            (covectorChannel false (pulledPrimary (H p) hSymm hPos (ξ p) (z p) d vs)) frame str x) →
        B_outer.nativeImag = (fun x => observationCut χ (z p) d (cut : ℝ) x •
          reconstructedPosition j site.slope «G»
            (covectorChannel true (pulledPrimary (H p) hSymm hPos (ξ p) (z p) d vs)) frame str x) →
        (∀ y ∈ tsupport (fun w => χ ((cut : ℝ) • w)), segment ℝ (z p) (z p + (d : ℝ) • y) ⊆ O) →
      ∀ y : X,
        ForcingJet N oneWidth univ {y}
          (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B_A.realShape w)
          (C_env * M_fs * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
        ForcingJet N oneWidth univ {y}
          (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B_A.imagShape w)
          (C_env * M_fs * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) := by
  classical
  let cap := n * (D₀ + 1)
  let Bx := Fin n → Fin (cap + 1)
  obtain ⟨W_u, hWu0, hRowsRaw⟩ := universal_marked_material_buffer_jet_price_of_raw (k := k)
    basis j (Q_ord + 1) D₀ M_H c_pd M_ξ hc cG G₀ H₀ E₀ hcG hG₀ hH₀ hE₀
  choose A_slow hAslow0 hSlowKern using fun t : Bx =>
    exists_primaryTaylor_cut_carrier_moment
      (compactHessXi n M_H c_pd M_ξ) (isCompact_compactHessXi n M_H c_pd M_ξ)
      (fun q => hessVecToSymMatrix q.1) (fun _ => (0 : StrongDual ℝ X))
      (fun a l => ((((EuclideanSpace.proj (𝕜 := ℂ) (a, l) : HessVec n →L[ℂ] ℂ).continuous.comp continuous_fst).add
        (((EuclideanSpace.proj (𝕜 := ℂ) (l, a) : HessVec n →L[ℂ] ℂ).continuous.comp continuous_fst))).div_const 2).continuousOn)
      continuousOn_const
      (fun q _ => hessVecToSymMatrix_transpose q.1)
      (fun q hq => (compactHessXi_subset_omegaHess n hc hq).1)
      χ compactχ smoothχ (fun i => (t i).val) N (P_mom + Q_ord + 1)
  let C_env : ℝ := ∑ _u : Fin (S_ord + 1) × Fin 3, ∑ t : Bx, 2 * ((2 : ℝ) ^ N * A_slow t * W_u)
  have hCenv0 : 0 ≤ C_env := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun t _ => by
    have h1 := hAslow0 t; positivity
  refine ⟨C_env, hCenv0, ?_⟩
  intro site i hm hμ1 b d cut hb1 hdb hcut1 frame str O opO «G» R₀ R_B F₀ E₁ hGeo hHess hSyn
    P₀ _ _ _ K Ω T H ξ fs hLen z buf weight p hp hBuf hSymm hHX M_fs hMfs hDegNorm vs hSame hVsDeg
    hPos U cap' rows grade shift A hMark hCut hCoord hGrade hPow target window B_A B_outer
    hBoSrc hBoCtr hBoW hBoFreq hBoCut hBoRe hBoIm hSegIn y
  have hDenPos : 0 < (1 + ‖y‖) ^ P_mom := pow_pos (by positivity) P_mom
  have hd0 : 0 ≤ (d : ℝ) := d.property.le
  have hb0 : 0 ≤ (b : ℝ) := b.property.le
  have hBound0 : 0 ≤ C_env * M_fs * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom := by positivity
  have hSmDiff (im : Bool) : ContDiff ℝ ∞ (fun w : X =>
      GaussianPrimary.envelope w • (if im then B_outer.imagShape w else B_outer.realShape w) -
      GaussianPrimary.envelope w • (if im then B_A.imagShape w else B_A.realShape w)) := by
    cases im
    · exact (GaussianPrimary.envelope_smooth.smul B_outer.smooth_shapes.1).sub
        (GaussianPrimary.envelope_smooth.smul B_A.smooth_shapes.1)
    · exact (GaussianPrimary.envelope_smooth.smul B_outer.smooth_shapes.2).sub
        (GaussianPrimary.envelope_smooth.smul B_A.smooth_shapes.2)
  -- Case 1: `y ∉ tsupport (fun w => χ ((cut : ℝ) • w))`: BOTH shapes vanish identically near `y`!
  by_cases hySupp : y ∈ tsupport (fun w => χ ((cut : ℝ) • w))
  · -- Case 2: `y ∈ tsupport (fun w => χ ((cut : ℝ) • w))` ⇒ `segment [z p, z p + d • y] ⊆ O`!
    have hSegY : segment ℝ (z p) (z p + (d : ℝ) • y) ⊆ O := hSegIn y hySupp
    let O_off : Set X := (fun w : X => z p + (d : ℝ) • w) ⁻¹' O
    have opOff : IsOpen O_off := opO.preimage (continuous_const.add (continuous_id.const_smul (d : ℝ)))
    have hyOff : y ∈ O_off := hSegY (right_mem_segment ℝ (z p) _)
    let coeff := fun (u : U) (t : Bx) a x => (rows u a (p, x)).coeff (boundedMomentExponent cap t)
    let rowV := fun (u : U) (t : Bx) (ri : Bool) x =>
      (WithLp.toLp 2 (fun a => primaryQuadrature ri (coeff u t a x)) : Y)
    have hRowJet (u : U) (t : Bx) (ri : Bool) : ForcingJet (Q_ord + 1) b O O (rowV u t ri) (M_fs * W_u) :=
      hRowsRaw b site.slope hm hμ1 «G» frame str O opO R₀ R_B F₀ E₁ hGeo hHess hSyn
        H ξ (fs.get u.1) p hSymm hHX M_fs hMfs (hDegNorm u.1) u.2 t ri
    have hRegCoeff (u : U) (t : Bx) (a : Fin (criticalDim n)) : ContDiffAt ℝ ∞ (coeff u t a) (z p) := by
      have hzO : z p ∈ O := hSegY (left_mem_segment ℝ (z p) _)
      let pr : Y →L[ℝ] ℝ := EuclideanSpace.proj a
      have hR := Complex.ofRealCLM.contDiff.comp_contDiffOn (pr.contDiff.comp_contDiffOn (hRowJet u t false).smooth)
      have hI := Complex.ofRealCLM.contDiff.comp_contDiffOn (pr.contDiff.comp_contDiffOn (hRowJet u t true).smooth)
      have hAll : ContDiffOn ℝ ∞ (coeff u t a) O :=
        (hR.add ((contDiffOn_const (c := Complex.I)).mul hI)).congr fun x _ => by
          change coeff u t a x = ((coeff u t a x).re : ℂ) + Complex.I * ((coeff u t a x).im : ℂ)
          rw [mul_comm Complex.I, Complex.re_add_im]
      exact hAll.contDiffAt (opO.mem_nhds hzO)
    -- Pointwise complex identity on `O_off` from `nativeTaylor_material_error_expansion`!
    have hExp := nativeTaylor_material_error_expansion basis j site.slope «G» frame str H ξ fs D₀ Q_ord
      T z buf weight p hp hSymm hPos (by rw [hBuf]; exact b.property) d cut vs hSame hVsDeg site i
      hRegCoeff A hMark hCoord hGrade hPow target window
    let h_rat : ℝ := (d : ℝ) / (b : ℝ)
    have hRat0 : 0 ≤ h_rat := div_nonneg d.property.le b.property.le
    have hRat1 : h_rat ≤ 1 := (div_le_one b.property).mpr hdb
    have hd1 : (d : ℝ) ≤ 1 := hdb.trans hb1
    let mass' (u : U) : ℝ := h_rat ^ grade u * (d : ℝ) ^ shift u
    have hMass'0 (u : U) : 0 ≤ mass' u := mul_nonneg (pow_nonneg hRat0 _) (pow_nonneg d.property.le _)
    have hMass'1 (u : U) : mass' u ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ hRat0 hRat1) (pow_nonneg d.property.le _) (pow_le_one₀ d.property.le hd1)
    let slowK (t : Bx) (w : X) : ℂ :=
      primaryCarrier (H p) 0 0 1 w * primaryTaylor_cutMonomial χ (fun l => (t l).val) ((cut : ℝ), w)
    let remV (u : U) (t : Bx) (ri : Bool) (w : X) : Y :=
      rowV u t ri (z p + (d : ℝ) • w) - frechetTaylor (rowV u t ri) Q_ord (z p) ((d : ℝ) • w)
    let termOff (u : U) (t : Bx) (ci ri : Bool) (w : X) : Y :=
      mass' u • (primaryQuadrature ci (slowK t w) • remV u t ri w)
    have hIdOn (im : Bool) (w : X) :
        GaussianPrimary.envelope w • (if im then B_outer.imagShape w else B_outer.realShape w) -
          GaussianPrimary.envelope w • (if im then B_A.imagShape w else B_A.realShape w) =
        ∑ u : U, ∑ t : Bx,
          if im then termOff u t false true w + termOff u t true false w
          else termOff u t false false w - termOff u t true true w := by
      let x := z p + (d : ℝ) • w
      have hBAfreq : B_A.frequency = ξ p := by
        change (A.mark ((d : ℝ) / buf p, p)).frequency = ξ p
        rw [hMark]
        exact (T.extend_germ ξ (T.includes hp)).eq_of_nhds
      have hBAc : B_A.center = z p := rfl
      have hBAw : B_A.width = d := rfl
      have hReEx := congrFun (hExp false) x
      have hImEx := congrFun (hExp true) x
      simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply] at hReEx hImEx
      have hReEq : B_A.nativeReal x - B_outer.nativeReal x =
          -(∑ u : U, ∑ t : Bx,
            (nativeMarkedProductTerm (coeff u t)
              (fun x' => primaryCarrier (H p) (ξ p) (z p) d x' *
                primaryTaylor_cutMonomial A.cutoff (fun l => (t l).val) ((cut : ℝ), primaryOffset (z p) d x'))
              ((d : ℝ) ^ 2 * (((d : ℝ) / buf p) ^ grade u * (d : ℝ) ^ shift u)) Q_ord (z p) false false x -
            nativeMarkedProductTerm (coeff u t)
              (fun x' => primaryCarrier (H p) (ξ p) (z p) d x' *
                primaryTaylor_cutMonomial A.cutoff (fun l => (t l).val) ((cut : ℝ), primaryOffset (z p) d x'))
              ((d : ℝ) ^ 2 * (((d : ℝ) / buf p) ^ grade u * (d : ℝ) ^ shift u)) Q_ord (z p) true true x)) := by
        rw [hBoRe]
        change B_A.spatialSite.localReal x - _ = _
        simpa only [B_A, coeff, grade, shift, hCut, observationCut] using hReEx
      have hImEq : B_A.nativeImag x - B_outer.nativeImag x =
          -(∑ u : U, ∑ t : Bx,
            (nativeMarkedProductTerm (coeff u t)
              (fun x' => primaryCarrier (H p) (ξ p) (z p) d x' *
                primaryTaylor_cutMonomial A.cutoff (fun l => (t l).val) ((cut : ℝ), primaryOffset (z p) d x'))
              ((d : ℝ) ^ 2 * (((d : ℝ) / buf p) ^ grade u * (d : ℝ) ^ shift u)) Q_ord (z p) false true x +
            nativeMarkedProductTerm (coeff u t)
              (fun x' => primaryCarrier (H p) (ξ p) (z p) d x' *
                primaryTaylor_cutMonomial A.cutoff (fun l => (t l).val) ((cut : ℝ), primaryOffset (z p) d x'))
              ((d : ℝ) ^ 2 * (((d : ℝ) / buf p) ^ grade u * (d : ℝ) ^ shift u)) Q_ord (z p) true false x)) := by
        rw [hBoIm]
        change B_A.spatialSite.localImag x - _ = _
        simpa only [B_A, coeff, grade, shift, hCut, observationCut] using hImEx
      have hOscNe : Complex.exp (((GaussianPrimary.phase (ξ p) (z p) x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((d : ℝ) ^ 2 : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr d.property.ne'))
      have hOffX : primaryOffset (z p) d x = w := by
        simp [x, primaryOffset, smul_smul, d.property.ne']
      have hPairEq (a : Fin (criticalDim n)) :
          ((GaussianPrimary.envelope w * (B_outer.realShape w a - B_A.realShape w a) : ℂ) +
            Complex.I * (GaussianPrimary.envelope w * (B_outer.imagShape w a - B_A.imagShape w a) : ℂ)) =
          ∑ u : U, ∑ t : Bx,
            ((mass' u : ℂ) * slowK t w) *
              ((remV u t false w a : ℂ) + Complex.I * (remV u t true w a : ℂ)) := by
        apply mul_left_cancel₀ hOscNe
        have hLhs :
            (Complex.exp (((GaussianPrimary.phase (ξ p) (z p) x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) * ((d : ℝ) ^ 2 : ℂ)) *
              ((GaussianPrimary.envelope w * (B_outer.realShape w a - B_A.realShape w a) : ℂ) +
                Complex.I * (GaussianPrimary.envelope w * (B_outer.imagShape w a - B_A.imagShape w a) : ℂ)) =
            (((B_outer.nativeReal x a - B_A.nativeReal x a : ℝ) : ℂ) +
              Complex.I * ((B_outer.nativeImag x a - B_A.nativeImag x a : ℝ) : ℂ)) := by
          have h1 := fixedGaussianMaterial_complex_pair_eq site B_outer w a
          have h2 := fixedGaussianMaterial_complex_pair_eq site B_A w a
          rw [hBoCtr, hBoW, hBoFreq] at h1
          rw [hBAc, hBAw, hBAfreq] at h2
          calc
            _ = Complex.exp (((GaussianPrimary.phase (ξ p) (z p) x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) *
                  (((d : ℝ) ^ 2 : ℂ) * ((GaussianPrimary.envelope w * B_outer.realShape w a : ℂ) +
                    Complex.I * (GaussianPrimary.envelope w * B_outer.imagShape w a : ℂ))) -
                Complex.exp (((GaussianPrimary.phase (ξ p) (z p) x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) *
                  (((d : ℝ) ^ 2 : ℂ) * ((GaussianPrimary.envelope w * B_A.realShape w a : ℂ) +
                    Complex.I * (GaussianPrimary.envelope w * B_A.imagShape w a : ℂ))) := by ring
            _ = ((B_outer.nativeReal x a : ℂ) + Complex.I * (B_outer.nativeImag x a : ℂ)) -
                ((B_A.nativeReal x a : ℂ) + Complex.I * (B_A.nativeImag x a : ℂ)) := by rw [← h1, ← h2]
            _ = _ := by push_cast; ring
        rw [hLhs]
        have hSubRe : B_outer.nativeReal x a - B_A.nativeReal x a = -(B_A.nativeReal x a - B_outer.nativeReal x a) := by ring
        have hSubIm : B_outer.nativeImag x a - B_A.nativeImag x a = -(B_A.nativeImag x a - B_outer.nativeImag x a) := by ring
        rw [hSubRe, hSubIm]
        have hRcoord := congrArg (fun v : Y => v a) hReEq
        have hIcoord := congrArg (fun v : Y => v a) hImEq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, eucl_sum_apply] at hRcoord hIcoord
        rw [hRcoord, hIcoord]
        simp only [neg_neg, Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hTermEval (ci ri : Bool) :
            nativeMarkedProductTerm (coeff u t)
              (fun x' => primaryCarrier (H p) (ξ p) (z p) d x' *
                primaryTaylor_cutMonomial A.cutoff (fun l => (t l).val) ((cut : ℝ), primaryOffset (z p) d x'))
              ((d : ℝ) ^ 2 * (((d : ℝ) / buf p) ^ grade u * (d : ℝ) ^ shift u)) Q_ord (z p) ci ri x a =
            ((d : ℝ) ^ 2 * mass' u) *
              (primaryQuadrature ci (Complex.exp (((GaussianPrimary.phase (ξ p) (z p) x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) *
                slowK t w) * remV u t ri w a) := by
          dsimp only [nativeMarkedProductTerm]
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBuf, hCut, hOffX]
          have hFac := primaryCarrier_factor_zero (H p) (ξ p) (z p) d w
          change ((d : ℝ) ^ 2 * mass' u) * (primaryQuadrature ci (primaryCarrier (H p) (ξ p) (z p) (d : ℝ) x *
              primaryTaylor_cutMonomial χ (fun l => (t l).val) ((cut : ℝ), w)) *
              (rowV u t ri x a - frechetTaylor (rowV u t ri) Q_ord (z p) (x - z p) a)) = _
          have hxSub : x - z p = (d : ℝ) • w := by dsimp only [x]; abel
          rw [hFac, hxSub]
          dsimp only [x, slowK, remV]
          simp only [PiLp.sub_apply, mul_assoc]
        rw [hTermEval false false, hTermEval true true, hTermEval false true, hTermEval true false]
        let z₁ : ℂ := Complex.exp (((GaussianPrimary.phase (ξ p) (z p) x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) * slowK t w
        let z₂ : ℂ := (remV u t false w a : ℂ) + Complex.I * (remV u t true w a : ℂ)
        change (((((d : ℝ) ^ 2 * mass' u) * (z₁.re * remV u t false w a) : ℝ) : ℂ) -
            ((((d : ℝ) ^ 2 * mass' u) * (z₁.im * remV u t true w a) : ℝ) : ℂ)) +
            Complex.I * (((((d : ℝ) ^ 2 * mass' u) * (z₁.re * remV u t true w a) : ℝ) : ℂ) +
              ((((d : ℝ) ^ 2 * mass' u) * (z₁.im * remV u t false w a) : ℝ) : ℂ)) =
          (Complex.exp (((GaussianPrimary.phase (ξ p) (z p) x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) * ((d : ℝ) ^ 2 : ℂ)) *
            (((mass' u : ℂ) * slowK t w) * z₂)
        have hEq1 : (Complex.exp (((GaussianPrimary.phase (ξ p) (z p) x / (d : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) * ((d : ℝ) ^ 2 : ℂ)) *
            (((mass' u : ℂ) * slowK t w) * z₂) = (((d : ℝ) ^ 2 * mass' u : ℝ) : ℂ) * (z₁ * z₂) := by
          dsimp only [z₁]; push_cast; ring
        rw [hEq1]
        apply Complex.ext <;> simp only [z₂, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im] <;> ring
      ext a
      have hP := hPairEq a
      cases im
      · have hRe := congrArg Complex.re hP
        simp only [Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          eucl_sum_apply, termOff] at hRe ⊢
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.re_sum,
          Complex.add_im, Complex.sub_im, Complex.mul_im, one_mul, zero_add] at hRe
        rw [← mul_sub, hRe]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
        simp only [primaryQuadrature, Bool.false_eq_true, ↓reduceIte, Complex.reCLM_apply, Complex.imCLM_apply]
        ring
      · have hIm := congrArg Complex.im hP
        simp only [↓reduceIte, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          eucl_sum_apply, termOff] at hIm ⊢
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, zero_add, add_zero,
          Complex.im_sum, Complex.add_re, Complex.sub_re, Complex.mul_re, sub_zero] at hIm
        rw [← mul_sub, hIm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
        simp only [primaryQuadrature, Bool.false_eq_true, ↓reduceIte, Complex.reCLM_apply, Complex.imCLM_apply]
        ring
    -- Bound each `termOff u t ci ri` on `O_off` at `{y}` via `hSlowKern` + `vector_taylor_jet_at_offset`!
    have hTermJet (u : U) (t : Bx) (ci ri : Bool) :
        ForcingJet N oneWidth O_off {y} (termOff u t ci ri)
          ((2 : ℝ) ^ N * A_slow t * W_u * M_fs * h_rat ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) := by
      have hSKraw := hSlowKern t (WithLp.toLp 2 (fun rc => H p rc.1 rc.2), ξ p) hHX 0 y oneWidth oneWidth
        le_rfl (by norm_num) (cut : ℝ) ⟨cut.property.le, hcut1⟩
      have hOff0 : primaryOffset (0 : X) oneWidth = id := by
        funext w; simp [primaryOffset]
      have hSKraw' : ForcingJet N oneWidth univ {y}
          (fun w => primaryCarrier (H p) 0 0 1 w * primaryTaylor_cutMonomial χ (fun l => (t l).val) ((cut : ℝ), w))
          (A_slow t / (1 + ‖y‖) ^ (P_mom + Q_ord + 1)) := by
        simpa only [hessVecToSymMatrix_of_symm (H p) hSymm, hOff0, id_eq] using hSKraw
      have hSK1 : ForcingJet N oneWidth O_off {y} (fun w => primaryQuadrature ci (slowK t w))
          (A_slow t / (1 + ‖y‖) ^ (P_mom + Q_ord + 1)) := by
        have hLin := ForcingJet.linear isOpen_univ (subset_univ {y}) (primaryQuadrature ci) hSKraw'
        have hNormQ : ‖primaryQuadrature ci‖ ≤ 1 := by
          cases ci <;>
          · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c' => ?_
            rw [one_mul, Real.norm_eq_abs]
            first | exact Complex.abs_re_le_norm c' | exact Complex.abs_im_le_norm c'
        have h1 := hLin.increase ((mul_le_mul_of_nonneg_right hNormQ (by have := hAslow0 t; positivity)).trans_eq (one_mul _))
        exact ⟨h1.smooth.mono (subset_univ _), h1.budget.1.mono (subset_univ _), h1.budget.2⟩
      have hRowSeg : ForcingJet (Q_ord + 1) b O (segment ℝ (z p) (z p + (d : ℝ) • y)) (rowV u t ri) (M_fs * W_u) :=
        ⟨(hRowJet u t ri).smooth, (hRowJet u t ri).budget.1, (hRowJet u t ri).budget.2.1,
          fun m hm x hx => (hRowJet u t ri).budget.2.2 m hm x (hSegY hx)⟩
      have hRemQ := vector_taylor_jet_at_offset (rowV u t ri) b d Q_ord opO (z p) y (M_fs * W_u) hSegY hRowSeg
      have hRemN : ForcingJet N oneWidth O_off {y} (remV u t ri)
          (M_fs * W_u * h_rat ^ (Q_ord + 1) * (1 + ‖y‖) ^ (Q_ord + 1)) :=
        ⟨hRemQ.smooth, hRemQ.budget.1.of_le (by exact_mod_cast hNQ), hRemQ.budget.2.1,
          fun m hm w hw => hRemQ.budget.2.2 m (hm.trans hNQ) w hw⟩
      have hProd := ForcingJet.product opOff (singleton_subset_iff.mpr hyOff) hSK1 hRemN
      have hSc := ForcingJet.scale opOff (singleton_subset_iff.mpr hyOff) (mass' u) hProd
      refine hSc.increase ?_
      have hDen1 : 0 < (1 + ‖y‖) ^ (Q_ord + 1) := pow_pos (by positivity) _
      have hPowAdd : (1 + ‖y‖) ^ (P_mom + Q_ord + 1) = (1 + ‖y‖) ^ P_mom * (1 + ‖y‖) ^ (Q_ord + 1) := by
        rw [← pow_add, Nat.add_assoc]
      rw [abs_of_nonneg (hMass'0 u)]
      have hCancel : (2 : ℝ) ^ N * (A_slow t / (1 + ‖y‖) ^ (P_mom + Q_ord + 1)) *
          (M_fs * W_u * h_rat ^ (Q_ord + 1) * (1 + ‖y‖) ^ (Q_ord + 1)) =
          (2 : ℝ) ^ N * A_slow t * W_u * M_fs * h_rat ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom := by
        rw [hPowAdd]; field_simp [hDenPos.ne', hDen1.ne']
      rw [hCancel]
      exact mul_le_of_le_one_left (by have := hAslow0 t; positivity) (hMass'1 u)
    have hPair (im : Bool) : ForcingJet N oneWidth univ {y}
        (fun w => GaussianPrimary.envelope w • (if im then B_outer.imagShape w else B_outer.realShape w) -
          GaussianPrimary.envelope w • (if im then B_A.imagShape w else B_A.realShape w))
        (C_env * M_fs * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) := by
      have hSumLoc := ForcingJet.sum opOff (singleton_subset_iff.mpr hyOff) (Finset.univ : Finset U)
        (fun u w => ∑ t : Bx, if im then termOff u t false true w + termOff u t true false w
          else termOff u t false false w - termOff u t true true w)
        (fun _ => ∑ t : Bx, 2 * ((2 : ℝ) ^ N * A_slow t * W_u * M_fs * h_rat ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))
        (fun u _ => ForcingJet.sum opOff (singleton_subset_iff.mpr hyOff) (Finset.univ : Finset Bx) _ _ fun t _ => by
          cases im
          · exact (ForcingJet.sub opOff (singleton_subset_iff.mpr hyOff)
              (hTermJet u t false false) (hTermJet u t true true)).increase (le_of_eq (by ring))
          · exact (ForcingJet.add opOff (singleton_subset_iff.mpr hyOff)
              (hTermJet u t false true) (hTermJet u t true false)).increase (le_of_eq (by ring)))
      have hSumEq : (∑ _u : U, ∑ t : Bx,
          2 * ((2 : ℝ) ^ N * A_slow t * W_u * M_fs * h_rat ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom)) =
          C_env * M_fs * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom := by
        have hEquiv : U ≃ Fin (S_ord + 1) × Fin 3 := (finCongr hLen).prodCongr (Equiv.refl _)
        rw [Fintype.sum_equiv hEquiv
          (fun _ : U => ∑ t : Bx, 2 * ((2 : ℝ) ^ N * A_slow t * W_u * M_fs * h_rat ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))
          (fun _ : Fin (S_ord + 1) × Fin 3 => ∑ t : Bx, 2 * ((2 : ℝ) ^ N * A_slow t * W_u * M_fs * h_rat ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))
          (fun _ => rfl)]
        dsimp only [C_env, h_rat]
        simp only [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hSumEq] at hSumLoc
      refine ⟨(hSmDiff im).contDiffOn, (hSmDiff im).contDiffOn.of_le (by simp), hBound0, ?_⟩
      intro m hm w hw
      rw [mem_singleton_iff.mp hw]
      have hFn : (fun w => GaussianPrimary.envelope w • (if im then B_outer.imagShape w else B_outer.realShape w) -
          GaussianPrimary.envelope w • (if im then B_A.imagShape w else B_A.realShape w)) =
          fun w => ∑ u : U, ∑ t : Bx, if im then termOff u t false true w + termOff u t true false w
            else termOff u t false false w - termOff u t true true w := funext (hIdOn im)
      rw [hFn]
      exact hSumLoc.budget.2.2 m hm y (mem_singleton y)
    exact ⟨by simpa only [Bool.false_eq_true, ↓reduceIte] using hPair false,
      by simpa only [↓reduceIte] using hPair true⟩
  · -- Outside `tsupport (fun w => χ ((cut : ℝ) • w))`: identically `0` on `𝓝 y`!
    have hZero (im : Bool) : ForcingJet N oneWidth univ {y}
        (fun w => GaussianPrimary.envelope w • (if im then B_outer.imagShape w else B_outer.realShape w) -
          GaussianPrimary.envelope w • (if im then B_A.imagShape w else B_A.realShape w))
        (C_env * M_fs * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) := by
      refine ⟨(hSmDiff im).contDiffOn, (hSmDiff im).contDiffOn.of_le (by simp), hBound0, ?_⟩
      intro m _ w hw
      rw [mem_singleton_iff.mp hw]
      have hEv0 : (fun u : X => GaussianPrimary.envelope u • (if im then B_outer.imagShape u else B_outer.realShape u) -
          GaussianPrimary.envelope u • (if im then B_A.imagShape u else B_A.realShape u)) =ᶠ[𝓝 y] (fun _ => (0 : Y)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hySupp] with u hu
        have hBAc : B_A.cutoff = fun w => χ ((cut : ℝ) • w) := by
          change (fun w => A.cutoff ((cut : ℝ) • w)) = _; rw [hCut]
        cases im <;> simp [FixedGaussianMaterial.realShape, FixedGaussianMaterial.imagShape, hBoCut, hBAc, hu]
      rw [(hEv0.iteratedFDeriv ℝ m).eq_of_nhds]
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_zero] using hBound0
      · rw [iteratedFDeriv_const_of_ne hm0, Pi.zero_apply, norm_zero, mul_zero]
        exact hBound0
    exact ⟨by simpa only [Bool.false_eq_true, ↓reduceIte] using hZero false,
      by simpa only [↓reduceIte] using hZero true⟩

end SlowEnvelopeDifference

/-! ## Section 4: Three Transfers from `B = U.material` to `B_outer` -/

section OuterWaveTransfers

variable {n : ℕ} {M «ι» : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

private lemma envelope_realRow_eq (ξ : StrongDual ℝ X) (a b : X → Y) (d : ℝ) (y u : X)
    (ha : DifferentiableAt ℝ a y) :
    GaussianPrimary.envelope y • GaussianPrimary.realRow ξ a b d y u =
      d • fderiv ℝ (fun t => GaussianPrimary.envelope t • a t) y u -
        ξ u • (GaussianPrimary.envelope y • b y) := by
  have h1 : fderiv ℝ (fun t => GaussianPrimary.envelope t • a t) y u =
      GaussianPrimary.envelope y • GaussianPrimary.envelopeRow a y u := by
    rw [fderiv_fun_smul (GaussianPrimary.envelope_smooth.differentiable (by simp) y) ha]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, GaussianPrimary.envelope_derivative]
    unfold GaussianPrimary.envelopeRow
    module
  rw [h1]
  unfold GaussianPrimary.realRow
  module

private lemma envelope_imagRow_eq (ξ : StrongDual ℝ X) (a b : X → Y) (d : ℝ) (y u : X)
    (hb : DifferentiableAt ℝ b y) :
    GaussianPrimary.envelope y • GaussianPrimary.imagRow ξ a b d y u =
      d • fderiv ℝ (fun t => GaussianPrimary.envelope t • b t) y u +
        ξ u • (GaussianPrimary.envelope y • a y) := by
  have h1 : fderiv ℝ (fun t => GaussianPrimary.envelope t • b t) y u =
      GaussianPrimary.envelope y • GaussianPrimary.envelopeRow b y u := by
    rw [fderiv_fun_smul (GaussianPrimary.envelope_smooth.differentiable (by simp) y) hb]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, GaussianPrimary.envelope_derivative]
    unfold GaussianPrimary.envelopeRow
    module
  rw [h1]
  unfold GaussianPrimary.imagRow
  module

private lemma scaledGaussianHermitianTensor_chart_eval
    (site : MixedPhysicalSite Reg «ι» n M) (B : FixedGaussianMaterial site) (c : ℝ)
    {x : X} (hx : x ∈ B.chart.target) (u v : X) :
    let y := GaussianPrimary.offset B.center (B.width : ℝ) x
    let Are := fun t w => (B.width : ℝ) • fderiv ℝ (fun s => GaussianPrimary.envelope s • B.realShape s) t w -
      B.frequency w • (GaussianPrimary.envelope t • B.imagShape t)
    let Aim := fun t w => (B.width : ℝ) • fderiv ℝ (fun s => GaussianPrimary.envelope s • B.imagShape s) t w +
      B.frequency w • (GaussianPrimary.envelope t • B.realShape t)
    chartTensorField B.chart (scaledGaussianHermitianTensor B c) x u v =
      c ^ 2 * ((1 / 2 : ℝ) * (inner ℝ (Are y u) (Are y v) + inner ℝ (Aim y u) (Aim y v))) := by
  intro y Are Aim
  have hChartAtlas : B.chart ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart B.source) _ _
  have hReSm : ContMDiff IM IY ∞ (c • B.onManifold B.nativeReal) :=
    (show ContDiff ℝ ∞ (fun v : Y => c • v) from contDiff_id.const_smul c).contMDiff.comp B.real_spec.1
  have hImSm : ContMDiff IM IY ∞ (c • B.onManifold B.nativeImag) :=
    (show ContDiff ℝ ∞ (fun v : Y => c • v) from contDiff_id.const_smul c).contMDiff.comp B.imag_spec.1
  have hReEq : (c • B.onManifold B.nativeReal) ∘ (B.chart.symm : X → M) =ᶠ[𝓝 x] (c • B.nativeReal) := by
    filter_upwards [B.real_spec.2.2 x hx] with t ht
    exact congrArg (c • ·) ht
  have hImEq : (c • B.onManifold B.nativeImag) ∘ (B.chart.symm : X → M) =ᶠ[𝓝 x] (c • B.nativeImag) := by
    filter_upwards [B.imag_spec.2.2 x hx] with t ht
    exact congrArg (c • ·) ht
  have hVRe (w : X) :
      actualVelocity (I := IM) (c • B.onManifold B.nativeReal) (B.chart.symm x) (inverseChartTangent B.chart x w) =
        c • fderiv ℝ B.nativeReal x w :=
    (fderiv_chart_repr_apply _ B.chart hChartAtlas hx (hReSm.contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
      (by rw [hReEq.fderiv_eq, fderiv_const_smul (B.native_regular.1.contDiffAt.differentiableAt (by simp))]; rfl)
  have hVIm (w : X) :
      actualVelocity (I := IM) (c • B.onManifold B.nativeImag) (B.chart.symm x) (inverseChartTangent B.chart x w) =
        c • fderiv ℝ B.nativeImag x w :=
    (fderiv_chart_repr_apply _ B.chart hChartAtlas hx (hImSm.contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
      (by rw [hImEq.fderiv_eq, fderiv_const_smul (B.native_regular.2.contDiffAt.differentiableAt (by simp))]; rfl)
  have hxEq : B.center + (B.width : ℝ) • y = x := by
    dsimp only [y, GaussianPrimary.offset]
    rw [smul_smul, mul_inv_cancel₀ B.width.property.ne', one_smul, add_sub_cancel]
  have hHerm := GaussianPrimary.actual_hermitian B.frequency B.realShape B.imagShape
    B.width.property.ne' B.center y u v
    (B.smooth_shapes.1.contDiffAt.differentiableAt (by simp))
    (B.smooth_shapes.2.contDiffAt.differentiableAt (by simp))
  dsimp only at hHerm
  rw [hxEq] at hHerm
  change (1 / 2 : ℝ) *
      (inner ℝ (actualVelocity (I := IM) (c • B.onManifold B.nativeReal) (B.chart.symm x) (inverseChartTangent B.chart x u))
               (actualVelocity (I := IM) (c • B.onManifold B.nativeReal) (B.chart.symm x) (inverseChartTangent B.chart x v)) +
       inner ℝ (actualVelocity (I := IM) (c • B.onManifold B.nativeImag) (B.chart.symm x) (inverseChartTangent B.chart x u))
               (actualVelocity (I := IM) (c • B.onManifold B.nativeImag) (B.chart.symm x) (inverseChartTangent B.chart x v))) = _
  rw [hVRe u, hVRe v, hVIm u, hVIm v, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right]
  have hPull : (1 / 2 : ℝ) * (c * (c * inner ℝ (fderiv ℝ B.nativeReal x u) (fderiv ℝ B.nativeReal x v)) +
      c * (c * inner ℝ (fderiv ℝ B.nativeImag x u) (fderiv ℝ B.nativeImag x v))) =
      c ^ 2 * ((1 / 2 : ℝ) * (inner ℝ (fderiv ℝ B.nativeReal x u) (fderiv ℝ B.nativeReal x v) +
        inner ℝ (fderiv ℝ B.nativeImag x u) (fderiv ℝ B.nativeImag x v))) := by ring
  rw [hPull, show B.nativeReal = GaussianPrimary.realPosition B.frequency B.realShape B.imagShape B.center B.width from rfl,
    show B.nativeImag = GaussianPrimary.imagPosition B.frequency B.realShape B.imagShape B.center B.width from rfl,
    hHerm]
  unfold GaussianPrimary.kernel
  rw [← GaussianPrimary.envelope_sq]
  have hR1 := envelope_realRow_eq B.frequency B.realShape B.imagShape B.width y u
    (B.smooth_shapes.1.contDiffAt.differentiableAt (by simp))
  have hR2 := envelope_realRow_eq B.frequency B.realShape B.imagShape B.width y v
    (B.smooth_shapes.1.contDiffAt.differentiableAt (by simp))
  have hI1 := envelope_imagRow_eq B.frequency B.realShape B.imagShape B.width y u
    (B.smooth_shapes.2.contDiffAt.differentiableAt (by simp))
  have hI2 := envelope_imagRow_eq B.frequency B.realShape B.imagShape B.width y v
    (B.smooth_shapes.2.contDiffAt.differentiableAt (by simp))
  dsimp only [Are, Aim]
  rw [← hR1, ← hR2, ← hI1, ← hI2]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

private lemma forcingJet_pull_offset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (z : X) (d : Pos) {f : X → V} {C : ℝ}
    (hf : ForcingJet J oneWidth univ univ f C) :
    WeightedJetBound J d univ (fun x => f (GaussianPrimary.offset z (d : ℝ) x)) C := by
  refine ⟨hf.budget.2.1, fun k hk x _ => ?_⟩
  let L : X →L[ℝ] X := (d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  have hEq : (fun u => f (GaussianPrimary.offset z (d : ℝ) u)) =
      fun u => f (-((d : ℝ)⁻¹ • z) + L u) := by
    funext u; congr 1
    change (d : ℝ)⁻¹ • (u - z) = -((d : ℝ)⁻¹ • z) + (d : ℝ)⁻¹ • u
    rw [smul_sub, sub_eq_add_neg, add_comm]
  rw [hEq, material_affine_slice_jet f (contDiffOn_univ.mp hf.smooth) (-((d : ℝ)⁻¹ • z)) L x k]
  have hLnorm : ‖L‖ ≤ (d : ℝ)⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr d.property.le) fun v => by
    change ‖(d : ℝ)⁻¹ • v‖ ≤ (d : ℝ)⁻¹ * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le)]
  have hOp := (iteratedFDeriv ℝ k f (-((d : ℝ)⁻¹ • z) + L x)).norm_compContinuousLinearMap_le (fun _ : Fin k => L)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hOp
  have hBd := hf.budget.2.2 k hk (-((d : ℝ)⁻¹ • z) + L x) (mem_univ _)
  rw [one_pow, one_mul] at hBd
  calc
    (d : ℝ) ^ k * ‖(iteratedFDeriv ℝ k f _).compContinuousLinearMap (fun _ => L)‖
        ≤ (d : ℝ) ^ k * (‖iteratedFDeriv ℝ k f _‖ * ‖L‖ ^ k) :=
          mul_le_mul_of_nonneg_left hOp (pow_nonneg d.property.le k)
    _ ≤ (d : ℝ) ^ k * (C * ((d : ℝ)⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hBd (pow_le_pow_left₀ (norm_nonneg L) hLnorm k)
            (pow_nonneg (norm_nonneg L) k) hf.budget.2.1) (pow_nonneg d.property.le k)
    _ = C := by rw [inv_pow]; field_simp [d.property.ne']

/-- **Transfer 1: Hermitian Metric Difference `scaledGaussianHermitianTensor B_outer c - scaledGaussianHermitianTensor B c`**:
If `envelope • B.shape` has `ForcingJet (J_out + 1) oneWidth univ univ ... P_B` and
`envelope • (B_outer.shape - B.shape)` has `ForcingJet (J_out + 1) oneWidth univ univ ... E_diff`,
then the global tensor difference has support in `B.chart.symm '' B.body` and `WeightedJetBound J_out d`
bounded by `c ^ 2 * (n ^ 2 * (2 ^ J_out * (1 + M_ξ) ^ 2 * (2 * P_B + E_diff) * E_diff))`! -/
theorem outerWave_hermitian_diff_jet
    (site : MixedPhysicalSite Reg «ι» n M) (B B_outer : FixedGaussianMaterial site)
    (hSrc : B_outer.source = B.source) (hCtr : B_outer.center = B.center)
    (hW : B_outer.width = B.width) (hFreq : B_outer.frequency = B.frequency)
    (hCut : B_outer.cutoff = B.cutoff) (hd1 : (B.width : ℝ) ≤ 1)
    (M_ξ : ℝ) (hFreqBd : ‖B.frequency‖ ≤ M_ξ)
    (J_out : ℕ) (P_B E_diff : ℝ) (hPB : 0 ≤ P_B) (hEdiff : 0 ≤ E_diff)
    (hBRe : ForcingJet (J_out + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.realShape y) P_B)
    (hBIm : ForcingJet (J_out + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.imagShape y) P_B)
    (hDRe : ForcingJet (J_out + 1) oneWidth univ univ
      (fun y => GaussianPrimary.envelope y • B_outer.realShape y - GaussianPrimary.envelope y • B.realShape y) E_diff)
    (hDIm : ForcingJet (J_out + 1) oneWidth univ univ
      (fun y => GaussianPrimary.envelope y • B_outer.imagShape y - GaussianPrimary.envelope y • B.imagShape y) E_diff)
    (c : ℝ) :
    let ΔH : Tensor := scaledGaussianHermitianTensor B_outer c - scaledGaussianHermitianTensor B c
    closure {x : M | ΔH x ≠ 0} ⊆ B.chart.symm '' B.body ∧
    ContDiffOn ℝ ∞ (chartTensorField B.chart ΔH) B.chart.target ∧
    WeightedJetBound J_out B.width B.chart.target (chartTensorField B.chart ΔH)
      (c ^ 2 * ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_out * (1 + M_ξ) ^ 2 * (2 * P_B + E_diff) * E_diff))) := by
  intro ΔH
  have hMξ0 : 0 ≤ M_ξ := (norm_nonneg _).trans hFreqBd
  have hChartEq : B_outer.chart = B.chart := congrArg site.chart hSrc
  have hBodyEq : B_outer.body = B.body := by
    dsimp only [FixedGaussianMaterial.body]; rw [hCut, hCtr, hW]
  have hAtlas : B.chart ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart B.source) _ _
  have hSuppOf (B' : FixedGaussianMaterial site) :
      closure {x : M | scaledGaussianHermitianTensor B' c x ≠ 0} ⊆ B'.chart.symm '' B'.body := by
    refine closure_minimal ?_ B'.closedBody
    intro x hx; by_contra hNot; apply hx
    have hReZ : (c • B'.onManifold B'.nativeReal) =ᶠ[𝓝 x] (fun _ : M => (0 : Y)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hNot (B'.real_spec.2.1 h))] with q hq; simp [hq]
    have hImZ : (c • B'.onManifold B'.nativeImag) =ᶠ[𝓝 x] (fun _ : M => (0 : Y)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hNot (B'.imag_spec.2.1 h))] with q hq; simp [hq]
    ext v₁ v₂
    change (1 / 2 : ℝ) * (inner ℝ (mfderiv IM IY (c • B'.onManifold B'.nativeReal) x v₁)
        (mfderiv IM IY (c • B'.onManifold B'.nativeReal) x v₂) +
      inner ℝ (mfderiv IM IY (c • B'.onManifold B'.nativeImag) x v₁)
        (mfderiv IM IY (c • B'.onManifold B'.nativeImag) x v₂)) = 0
    rw [hReZ.mfderiv_eq, hImZ.mfderiv_eq]
    simp only [mfderiv_const, ContinuousLinearMap.zero_apply]
    change (1 / 2 : ℝ) * (inner ℝ (0 : Y) (0 : Y) + inner ℝ (0 : Y) (0 : Y)) = 0
    simp
  have hSupp : closure {x : M | ΔH x ≠ 0} ⊆ B.chart.symm '' B.body := by
    refine closure_minimal ?_ B.closedBody
    intro x hx
    by_cases h1 : scaledGaussianHermitianTensor B_outer c x ≠ 0
    · have hMem := hSuppOf B_outer (subset_closure h1)
      rwa [hChartEq, hBodyEq] at hMem
    · push_neg at h1
      have h2 : scaledGaussianHermitianTensor B c x ≠ 0 := by
        intro h2; apply hx; change scaledGaussianHermitianTensor B_outer c x - scaledGaussianHermitianTensor B c x = 0
        rw [h1, h2]; ext v₁ v₂; simp
      exact hSuppOf B (subset_closure h2)
  have hSmEach (B' : FixedGaussianMaterial site) :
      ContDiffOn ℝ ∞ (chartTensorField B.chart (scaledGaussianHermitianTensor B' c)) B.chart.target := by
    change ContDiffOn ℝ ∞ (chartTensorField B.chart ((1 / 2 : ℝ) •
      (inducedMetric (I := IM) (c • B'.onManifold B'.nativeReal) +
       inducedMetric (I := IM) (c • B'.onManifold B'.nativeImag)))) B.chart.target
    rw [chartTensorField_smul, chartTensorField_add]
    have h1 : ContMDiff IM IY ∞ (c • B'.onManifold B'.nativeReal) :=
      (show ContDiff ℝ ∞ (fun v : Y => c • v) from contDiff_id.const_smul c).contMDiff.comp B'.real_spec.1
    have h2 : ContMDiff IM IY ∞ (c • B'.onManifold B'.nativeImag) :=
      (show ContDiff ℝ ∞ (fun v : Y => c • v) from contDiff_id.const_smul c).contMDiff.comp B'.imag_spec.1
    exact (((h1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hAtlas)).contDiffOn.fderiv_of_isOpen
      B.chart.open_target (m := ∞) (by simp) |> nativeGram_contDiffOn).congr (fun z hz => by
        ext u v
        have hU : actualVelocity (I := IM) (c • B'.onManifold B'.nativeReal) (B.chart.symm z) (inverseChartTangent B.chart z u) =
            fderiv ℝ ((c • B'.onManifold B'.nativeReal) ∘ (B.chart.symm : X → M)) z u :=
          (fderiv_chart_repr_apply _ B.chart hAtlas hz (h1.contMDiffAt.mdifferentiableAt (by simp)) u).symm
        have hV : actualVelocity (I := IM) (c • B'.onManifold B'.nativeReal) (B.chart.symm z) (inverseChartTangent B.chart z v) =
            fderiv ℝ ((c • B'.onManifold B'.nativeReal) ∘ (B.chart.symm : X → M)) z v :=
          (fderiv_chart_repr_apply _ B.chart hAtlas hz (h1.contMDiffAt.mdifferentiableAt (by simp)) v).symm
        change inner ℝ (actualVelocity (I := IM) (c • B'.onManifold B'.nativeReal) (B.chart.symm z) (inverseChartTangent B.chart z u))
          (actualVelocity (I := IM) (c • B'.onManifold B'.nativeReal) (B.chart.symm z) (inverseChartTangent B.chart z v)) = _
        rw [hU, hV]; rfl)).add
      ((((h2.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hAtlas)).contDiffOn.fderiv_of_isOpen
        B.chart.open_target (m := ∞) (by simp) |> nativeGram_contDiffOn).congr (fun z hz => by
          ext u v
          have hU : actualVelocity (I := IM) (c • B'.onManifold B'.nativeImag) (B.chart.symm z) (inverseChartTangent B.chart z u) =
              fderiv ℝ ((c • B'.onManifold B'.nativeImag) ∘ (B.chart.symm : X → M)) z u :=
            (fderiv_chart_repr_apply _ B.chart hAtlas hz (h2.contMDiffAt.mdifferentiableAt (by simp)) u).symm
          have hV : actualVelocity (I := IM) (c • B'.onManifold B'.nativeImag) (B.chart.symm z) (inverseChartTangent B.chart z v) =
              fderiv ℝ ((c • B'.onManifold B'.nativeImag) ∘ (B.chart.symm : X → M)) z v :=
            (fderiv_chart_repr_apply _ B.chart hAtlas hz (h2.contMDiffAt.mdifferentiableAt (by simp)) v).symm
          change inner ℝ (actualVelocity (I := IM) (c • B'.onManifold B'.nativeImag) (B.chart.symm z) (inverseChartTangent B.chart z u))
            (actualVelocity (I := IM) (c • B'.onManifold B'.nativeImag) (B.chart.symm z) (inverseChartTangent B.chart z v)) = _
          rw [hU, hV]; rfl))) |>.const_smul (1 / 2 : ℝ)
  have hSmDiff : ContDiffOn ℝ ∞ (chartTensorField B.chart ΔH) B.chart.target :=
    ((hSmEach B_outer).sub (hSmEach B)).congr fun _ _ => rfl
  -- Build unit-vector row `ForcingJet J_out oneWidth univ univ` for `A_B`, `ΔA`, and `A_outer`
  let rowJetOf {fRe fIm : X → Y} {P : ℝ} (hRe : ForcingJet (J_out + 1) oneWidth univ univ fRe P)
      (hIm : ForcingJet (J_out + 1) oneWidth univ univ fIm P) (u : X) (hu1 : ‖u‖ ≤ 1) :
      ForcingJet J_out oneWidth univ univ (fun t => (B.width : ℝ) • fderiv ℝ fRe t u - B.frequency u • fIm t) ((1 + M_ξ) * P) ∧
      ForcingJet J_out oneWidth univ univ (fun t => (B.width : ℝ) • fderiv ℝ fIm t u + B.frequency u • fRe t) ((1 + M_ξ) * P) := by
    have hP0 := hRe.budget.2.1
    let evU : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y u
    have hEvNorm : ‖evU‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T =>
      (T.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg T) hu1) |>.trans_eq (one_mul _).symm
    have hDer (f : X → Y) (hf : ForcingJet (J_out + 1) oneWidth univ univ f P) :
        ForcingJet J_out oneWidth univ univ (fun t => (B.width : ℝ) • fderiv ℝ f t u) P := by
      have hdF : ForcingJet J_out oneWidth univ univ (fderiv ℝ f) P :=
        ForcingJet.derivative isOpen_univ hf.smooth hP0 fun k hk t ht => by
          simpa only [one_pow, one_mul] using hf.budget.2.2 (k + 1) (Nat.add_le_add_right hk 1) t ht
      have hEv := (ForcingJet.linear isOpen_univ Subset.rfl evU hdF).increase
        ((mul_le_mul_of_nonneg_right hEvNorm hP0).trans_eq (one_mul _))
      exact (ForcingJet.scale isOpen_univ Subset.rfl (B.width : ℝ) hEv).increase
        (by rw [abs_of_pos B.width.property]; exact mul_le_of_le_one_left hP0 hd1)
    have hFreqU : |B.frequency u| ≤ M_ξ := by
      rw [← Real.norm_eq_abs]
      exact (B.frequency.le_opNorm u).trans ((mul_le_of_le_one_right (norm_nonneg _) hu1).trans hFreqBd)
    have hSc (f : X → Y) (hf : ForcingJet (J_out + 1) oneWidth univ univ f P) :
        ForcingJet J_out oneWidth univ univ (fun t => B.frequency u • f t) (M_ξ * P) := by
      have hDrop : ForcingJet J_out oneWidth univ univ f P :=
        ⟨hf.smooth, hf.budget.1.of_le (by exact_mod_cast Nat.le_succ J_out), hf.budget.2.1,
          fun k hk t ht => hf.budget.2.2 k (Nat.le_succ_of_le hk) t ht⟩
      exact (ForcingJet.scale isOpen_univ Subset.rfl (B.frequency u) hDrop).increase
        (mul_le_mul_of_nonneg_right hFreqU hP0)
    exact ⟨(ForcingJet.sub isOpen_univ Subset.rfl (hDer fRe hRe) (hSc fIm hIm)).increase (le_of_eq (by ring)),
      (ForcingJet.add isOpen_univ Subset.rfl (hDer fIm hIm) (hSc fRe hRe)).increase (le_of_eq (by ring))⟩
  have hInnerNorm : ‖(innerSL ℝ : Y →L[ℝ] Y →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b' => by
        simpa only [innerSL_apply_apply, one_mul, Real.norm_eq_abs] using abs_real_inner_le_norm a b'
  have hEntries (i j : Fin n) :
      WeightedJetBound J_out B.width B.chart.target
        (fun x => chartTensorField B.chart ΔH x (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j))
        (c ^ 2 * ((2 : ℝ) ^ J_out * (1 + M_ξ) ^ 2 * (2 * P_B + E_diff) * E_diff)) := by
    let u := EuclideanSpace.basisFun (Fin n) ℝ i
    let v := EuclideanSpace.basisFun (Fin n) ℝ j
    have hu1 : ‖u‖ ≤ 1 := ((EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i).le
    have hv1 : ‖v‖ ≤ 1 := ((EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one j).le
    have hORe : ForcingJet (J_out + 1) oneWidth univ univ
        (fun t => GaussianPrimary.envelope t • B_outer.realShape t) (P_B + E_diff) :=
      ForcingJet.congr isOpen_univ Subset.rfl (ForcingJet.add isOpen_univ Subset.rfl hBRe hDRe)
        (fun t _ => by dsimp only [Pi.add_apply]; abel)
    have hOIm : ForcingJet (J_out + 1) oneWidth univ univ
        (fun t => GaussianPrimary.envelope t • B_outer.imagShape t) (P_B + E_diff) :=
      ForcingJet.congr isOpen_univ Subset.rfl (ForcingJet.add isOpen_univ Subset.rfl hBIm hDIm)
        (fun t _ => by dsimp only [Pi.add_apply]; abel)
    obtain ⟨hBRu, hBIu⟩ := rowJetOf hBRe hBIm u hu1
    obtain ⟨hBRv, hBIv⟩ := rowJetOf hBRe hBIm v hv1
    obtain ⟨hDRu, hDIu⟩ := rowJetOf hDRe hDIm u hu1
    obtain ⟨hDRv, hDIv⟩ := rowJetOf hDRe hDIm v hv1
    obtain ⟨hORu, hOIu⟩ := rowJetOf hORe hOIm u hu1
    obtain ⟨hORv, hOIv⟩ := rowJetOf hORe hOIm v hv1
    have hPart1 := ForcingJet.bilinear isOpen_univ Subset.rfl (innerSL ℝ) hInnerNorm hDRu hORv
    have hPart2 := ForcingJet.bilinear isOpen_univ Subset.rfl (innerSL ℝ) hInnerNorm hBRu hDRv
    have hPart3 := ForcingJet.bilinear isOpen_univ Subset.rfl (innerSL ℝ) hInnerNorm hDIu hOIv
    have hPart4 := ForcingJet.bilinear isOpen_univ Subset.rfl (innerSL ℝ) hInnerNorm hBIu hDIv
    have hSum4 := ForcingJet.add isOpen_univ Subset.rfl
      (ForcingJet.add isOpen_univ Subset.rfl hPart1 hPart2)
      (ForcingJet.add isOpen_univ Subset.rfl hPart3 hPart4)
    have hScaled := ForcingJet.scale isOpen_univ Subset.rfl (c ^ 2 * (1 / 2 : ℝ)) hSum4
    let rDR (w : X) (t : X) : Y := (B.width : ℝ) • fderiv ℝ (fun s => GaussianPrimary.envelope s • B_outer.realShape s - GaussianPrimary.envelope s • B.realShape s) t w - B.frequency w • (GaussianPrimary.envelope t • B_outer.imagShape t - GaussianPrimary.envelope t • B.imagShape t)
    let rDI (w : X) (t : X) : Y := (B.width : ℝ) • fderiv ℝ (fun s => GaussianPrimary.envelope s • B_outer.imagShape s - GaussianPrimary.envelope s • B.imagShape s) t w + B.frequency w • (GaussianPrimary.envelope t • B_outer.realShape t - GaussianPrimary.envelope t • B.realShape t)
    let rBR (w : X) (t : X) : Y := (B.width : ℝ) • fderiv ℝ (fun s => GaussianPrimary.envelope s • B.realShape s) t w - B.frequency w • (GaussianPrimary.envelope t • B.imagShape t)
    let rBI (w : X) (t : X) : Y := (B.width : ℝ) • fderiv ℝ (fun s => GaussianPrimary.envelope s • B.imagShape s) t w + B.frequency w • (GaussianPrimary.envelope t • B.realShape t)
    let rOR (w : X) (t : X) : Y := (B.width : ℝ) • fderiv ℝ (fun s => GaussianPrimary.envelope s • B_outer.realShape s) t w - B.frequency w • (GaussianPrimary.envelope t • B_outer.imagShape t)
    let rOI (w : X) (t : X) : Y := (B.width : ℝ) • fderiv ℝ (fun s => GaussianPrimary.envelope s • B_outer.imagShape s) t w + B.frequency w • (GaussianPrimary.envelope t • B_outer.realShape t)
    let fClean : X → ℝ := fun t => (c ^ 2 * (1 / 2 : ℝ)) *
      ((inner ℝ (rDR u t) (rOR v t) + inner ℝ (rBR u t) (rDR v t)) +
       (inner ℝ (rDI u t) (rOI v t) + inner ℝ (rBI u t) (rDI v t)))
    have hBndEq : |c ^ 2 * (1 / 2 : ℝ)| *
        (((2 : ℝ) ^ J_out * ((1 + M_ξ) * E_diff) * ((1 + M_ξ) * (P_B + E_diff)) +
          (2 : ℝ) ^ J_out * ((1 + M_ξ) * P_B) * ((1 + M_ξ) * E_diff)) +
         ((2 : ℝ) ^ J_out * ((1 + M_ξ) * E_diff) * ((1 + M_ξ) * (P_B + E_diff)) +
          (2 : ℝ) ^ J_out * ((1 + M_ξ) * P_B) * ((1 + M_ξ) * E_diff))) ≤
        c ^ 2 * ((2 : ℝ) ^ J_out * (1 + M_ξ) ^ 2 * (2 * P_B + E_diff) * E_diff) := by
      rw [abs_of_nonneg (by positivity)]; exact le_of_eq (by ring)
    have hClean : ForcingJet J_out oneWidth univ univ fClean
        (c ^ 2 * ((2 : ℝ) ^ J_out * (1 + M_ξ) ^ 2 * (2 * P_B + E_diff) * E_diff)) :=
      ForcingJet.congr isOpen_univ Subset.rfl (hScaled.increase hBndEq)
        (fun _ _ => rfl)
    have hPull := forcingJet_pull_offset J_out B.center B.width hClean
    refine ⟨hPull.1, fun k hk x hx => ?_⟩
    have hEv : (fun x' => chartTensorField B.chart ΔH x' u v) =ᶠ[𝓝 x]
        fClean ∘ (GaussianPrimary.offset B.center (B.width : ℝ)) := by
      filter_upwards [B.chart.open_target.mem_nhds hx] with x' hx'
      change chartTensorField B.chart (scaledGaussianHermitianTensor B_outer c) x' u v -
          chartTensorField B.chart (scaledGaussianHermitianTensor B c) x' u v = _
      have h1 := scaledGaussianHermitianTensor_chart_eval site B_outer c (by rwa [hChartEq]) u v
      have h2 := scaledGaussianHermitianTensor_chart_eval site B c hx' u v
      rw [hChartEq, hCtr, hW, hFreq] at h1
      rw [h1, h2]
      simp only [Function.comp_apply, fClean, rDR, rDI, rBR, rBI, rOR, rOI]
      set y' := GaussianPrimary.offset B.center (B.width : ℝ) x'
      have hDReEq : fderiv ℝ (fun s => GaussianPrimary.envelope s • B_outer.realShape s -
          GaussianPrimary.envelope s • B.realShape s) y' =
          fderiv ℝ (fun s => GaussianPrimary.envelope s • B_outer.realShape s) y' -
          fderiv ℝ (fun s => GaussianPrimary.envelope s • B.realShape s) y' :=
        fderiv_fun_sub (hORe.smooth.contDiffAt (isOpen_univ.mem_nhds (mem_univ y')) |>.differentiableAt (by simp))
          (hBRe.smooth.contDiffAt (isOpen_univ.mem_nhds (mem_univ y')) |>.differentiableAt (by simp))
      have hDImEq : fderiv ℝ (fun s => GaussianPrimary.envelope s • B_outer.imagShape s -
          GaussianPrimary.envelope s • B.imagShape s) y' =
          fderiv ℝ (fun s => GaussianPrimary.envelope s • B_outer.imagShape s) y' -
          fderiv ℝ (fun s => GaussianPrimary.envelope s • B.imagShape s) y' :=
        fderiv_fun_sub (hOIm.smooth.contDiffAt (isOpen_univ.mem_nhds (mem_univ y')) |>.differentiableAt (by simp))
          (hBIm.smooth.contDiffAt (isOpen_univ.mem_nhds (mem_univ y')) |>.differentiableAt (by simp))
      simp only [hDReEq, hDImEq, ContinuousLinearMap.sub_apply, smul_sub,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      ring
    rw [(hEv.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hPull.2 k hk x (mem_univ x)
  have hForm := chartForm_weightedJetBound_of_basis_entries B.chart.open_target hSmDiff (by positivity) hEntries
  exact ⟨hSupp, hSmDiff, ⟨by positivity, fun k hk x hx => (hForm.2 k hk x hx).trans_eq (by ring)⟩⟩

/-- **Transfer 2: Stage-0 `NativePacketBound` for ANY `B_outer : FixedGaussianMaterial site`**:
Directly instantiates `SampledGaussianMaterial` + `spatialPrimary_observed_native` from a
`ForcingJet (g + 1) oneWidth univ univ` bound `P_prof` on `envelope • B_outer.realShape/imagShape`! -/
theorem outerWave_observed_native_bound
    (site : MixedPhysicalSite Reg «ι» n M) (B_outer : FixedGaussianMaterial site)
    (g : ℕ) (hd1 : (B_outer.width : ℝ) ≤ 1) (hBand : site.δ ≤ (B_outer.width : ℝ) ^ 2)
    (M_ξ : ℝ) (hFreqBd : ‖B_outer.frequency‖ ≤ M_ξ) (P_prof : ℝ≥0)
    (hReJet : ForcingJet (g + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B_outer.realShape y) (P_prof : ℝ))
    (hImJet : ForcingJet (g + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B_outer.imagShape y) (P_prof : ℝ))
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside g
    let P := packetTransitionPrice T g * spatialPrimaryNativePrice g M_ξ (P_prof : ℝ)
    let budget := if (site.chart b).symm z ∈ B_outer.chart.symm '' B_outer.body then P else 0
    NativePacketBound (site.chart b) z g site.δ (B_outer.onManifold B_outer.nativeReal) budget ∧
    NativePacketBound (site.chart b) z g site.δ (B_outer.onManifold B_outer.nativeImag) budget := by
  intro T P budget
  let raw : SampledGaussianMaterial B_outer.chart B_outer.body
      (B_outer.onManifold B_outer.nativeReal) (B_outer.onManifold B_outer.nativeImag)
      (GaussianPrimary.phase B_outer.frequency B_outer.center) ((B_outer.width : ℝ) ^ 2) g :=
    { center := B_outer.center
      frequency := B_outer.frequency
      spatial := B_outer.width
      width := rfl
      realShape := B_outer.realShape
      imagShape := B_outer.imagShape
      native := B_outer.chart.target
      normalized := univ
      openNative := B_outer.chart.open_target
      openNormalized := isOpen_univ
      marked := B_outer.target
      target := Subset.rfl
      maps := fun _ _ => mem_univ _
      phase := fun _ _ => rfl
      realPosition := fun y hy => (B_outer.real_spec.2.2 y hy).eq_of_nhds
      imagPosition := fun y hy => (B_outer.imag_spec.2.2 y hy).eq_of_nhds
      profile := P_prof
      realJets := ⟨hReJet.smooth, hReJet.budget.1, hReJet.budget.2.1, fun k hk y _ => hReJet.budget.2.2 k hk y (mem_univ y)⟩
      imagJets := ⟨hImJet.smooth, hImJet.budget.1, hImJet.budget.2.1, fun k hk y _ => hImJet.budget.2.2 k hk y (mem_univ y)⟩ }
  have hObs := spatialPrimary_observed_native site B_outer raw hd1 hBand b z hz
  have hMono : spatialPrimaryNativePrice g ‖B_outer.frequency‖ (P_prof : ℝ) ≤
      spatialPrimaryNativePrice g M_ξ (P_prof : ℝ) := by
    unfold spatialPrimaryNativePrice
    gcongr
  have hT0 : 0 ≤ T := zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g).1
  have hP0 : 0 ≤ packetTransitionPrice T g := by unfold packetTransitionPrice; positivity
  have hUp : (if (site.chart b).symm z ∈ B_outer.chart.symm '' B_outer.body then
        packetTransitionPrice T g * spatialPrimaryNativePrice g ‖B_outer.frequency‖ (P_prof : ℝ) else 0) ≤ budget := by
    dsimp only [budget, P]
    split_ifs
    · exact mul_le_mul_of_nonneg_left hMono hP0
    · exact le_rfl
  exact ⟨⟨hObs.1.1.trans hUp, fun k hk => (hObs.1.2 k hk).trans hUp⟩,
    ⟨hObs.2.1.trans hUp, fun k hk => (hObs.2.2 k hk).trans hUp⟩⟩

/-- **Transfer 3: Arbitrary-`(N, P_mom)` Attenuated Native Velocity for ANY `B_outer : FixedGaussianMaterial site`**:
Feeds pointwise `(1 + ‖y‖) ^ (-P_mom)`-attenuated `envelope • B_outer.realShape/imagShape` jets directly
into `sampled_gaussian_native_velocity`! -/
theorem outerWave_attenuated_native_velocity
    (site : MixedPhysicalSite Reg «ι» n M) (B_outer : FixedGaussianMaterial site)
    (N P_mom : ℕ) (hd1 : (B_outer.width : ℝ) ≤ 1) (C_att : ℝ)
    (hReAtt : ∀ y : X, ForcingJet (N + 1) oneWidth univ {y}
      (fun w => GaussianPrimary.envelope w • B_outer.realShape w) (C_att / (1 + ‖y‖) ^ P_mom))
    (hImAtt : ∀ y : X, ForcingJet (N + 1) oneWidth univ {y}
      (fun w => GaussianPrimary.envelope w • B_outer.imagShape w) (C_att / (1 + ‖y‖) ^ P_mom))
    (W : QuarticWeight n M) (i : Fin W.count) (key : Reg) (tab : WeightCarrierTable W)
    (φ : Reg → X → ℝ) («λ₀» : Reg → ℝ) (Ω : Set X)
    (opΩ : IsOpen Ω) (hBodyΩ : B_outer.body ⊆ Ω) (hΩTgt : Ω ⊆ B_outer.chart.target)
    (hPhase : tab.phase i = materialIntegerPhase (Finsupp.single key 1) φ «λ₀»)
    (hImag : ContMDiff IM IY ∞ (W.imagField i))
    (hWave : «λ₀» key = (B_outer.width : ℝ) ^ 2)
    (hLetter : EqOn (φ key) (GaussianPrimary.phase B_outer.frequency B_outer.center) Ω)
    (ρ_mass : ℝ)
    (hRe : EqOn (W.realField i ∘ (B_outer.chart.symm : X → M))
      (ρ_mass • (B_outer.onManifold B_outer.nativeReal ∘ (B_outer.chart.symm : X → M))) Ω)
    (hIm : EqOn (W.imagField i ∘ (B_outer.chart.symm : X → M))
      (ρ_mass • (B_outer.onManifold B_outer.nativeImag ∘ (B_outer.chart.symm : X → M))) Ω)
    (x : X) (hx : x ∈ B_outer.body) :
    let fee := |ρ_mass| * (C_att / (1 + dist x B_outer.center / (B_outer.width : ℝ)) ^ P_mom) *
      (1 + (2 : ℝ) ^ N * ‖B_outer.frequency‖)
    ForcingJet N B_outer.width Ω {x} (fun y => (fullIntegerVelocityOperators tab B_outer.chart y (some i)).1) fee ∧
    ForcingJet N B_outer.width Ω {x} (fun y => (fullIntegerVelocityOperators tab B_outer.chart y (some i)).2) fee := by
  have hOffZ : GaussianPrimary.offset B_outer.center (B_outer.width : ℝ) '' {x} =
      {GaussianPrimary.offset B_outer.center (B_outer.width : ℝ) x} := Set.image_singleton
  have hNormOff : ‖GaussianPrimary.offset B_outer.center (B_outer.width : ℝ) x‖ =
      dist x B_outer.center / (B_outer.width : ℝ) := by
    rw [GaussianPrimary.offset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr B_outer.width.property.le),
      ← dist_eq_norm, div_eq_inv_mul]
  have hRealP : ForcingJet (N + 1) oneWidth univ (GaussianPrimary.offset B_outer.center (B_outer.width : ℝ) '' {x})
      (fun y => GaussianPrimary.envelope y • B_outer.realShape y)
      (C_att / (1 + dist x B_outer.center / (B_outer.width : ℝ)) ^ P_mom) := by
    rw [hOffZ, ← hNormOff]
    exact hReAtt (GaussianPrimary.offset B_outer.center (B_outer.width : ℝ) x)
  have hImagP : ForcingJet (N + 1) oneWidth univ (GaussianPrimary.offset B_outer.center (B_outer.width : ℝ) '' {x})
      (fun y => GaussianPrimary.envelope y • B_outer.imagShape y)
      (C_att / (1 + dist x B_outer.center / (B_outer.width : ℝ)) ^ P_mom) := by
    rw [hOffZ, ← hNormOff]
    exact hImAtt (GaussianPrimary.offset B_outer.center (B_outer.width : ℝ) x)
  have hRePos : EqOn (W.realField i ∘ (B_outer.chart.symm : X → M))
      (ρ_mass • GaussianPrimary.realPosition B_outer.frequency B_outer.realShape B_outer.imagShape B_outer.center (B_outer.width : ℝ))
      Ω := fun y hy => by
    have h2 : B_outer.onManifold B_outer.nativeReal (B_outer.chart.symm y) = B_outer.nativeReal y :=
      (B_outer.real_spec.2.2 y (hΩTgt hy)).eq_of_nhds
    change W.realField i (B_outer.chart.symm y) = ρ_mass • B_outer.nativeReal y
    rw [← h2]; exact hRe hy
  have hImPos : EqOn (W.imagField i ∘ (B_outer.chart.symm : X → M))
      (ρ_mass • GaussianPrimary.imagPosition B_outer.frequency B_outer.realShape B_outer.imagShape B_outer.center (B_outer.width : ℝ))
      Ω := fun y hy => by
    have h2 : B_outer.onManifold B_outer.nativeImag (B_outer.chart.symm y) = B_outer.nativeImag y :=
      (B_outer.imag_spec.2.2 y (hΩTgt hy)).eq_of_nhds
    change W.imagField i (B_outer.chart.symm y) = ρ_mass • B_outer.nativeImag y
    rw [← h2]; exact hIm hy
  exact sampled_gaussian_native_velocity i key tab φ «λ₀» hPhase B_outer.chart
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart B_outer.source) (site.center B_outer.source) site.scale)
    hImag N B_outer.width hd1 hWave Ω univ {x} opΩ isOpen_univ
    (singleton_subset_iff.mpr (hBodyΩ hx)) hΩTgt
    B_outer.center B_outer.frequency B_outer.realShape B_outer.imagShape ρ_mass
    (C_att / (1 + dist x B_outer.center / (B_outer.width : ℝ)) ^ P_mom)
    (fun _ _ => mem_univ _) hLetter hRePos hImPos hRealP hImagP

end OuterWaveTransfers

#print axioms rawHessian_forcingJet_of_firstArray
#print axioms normalSynthesisMap_jet_of_normalMeanChart
#print axioms exists_stageA_double_pad_cutoff
#print axioms exists_exact_outer_fixedGaussianMaterial
#print axioms universal_marked_material_buffer_jet_price_of_raw
#print axioms vector_taylor_jet_at_offset
#print axioms exists_outer_minus_taylor_envelope_jet
#print axioms outerWave_hermitian_diff_jet
#print axioms outerWave_observed_native_bound
#print axioms outerWave_attenuated_native_velocity

end CriticalEmbedding.Feedback.Neon2MainForwardWave
