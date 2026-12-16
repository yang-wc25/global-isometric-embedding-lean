import CriticalEmbedding.Feedback.Neon2RoomToPrimaryLayerBridge
import CriticalEmbedding.Feedback.PhysicalJointApplication
import CriticalEmbedding.Feedback.PhysicalPlacedHermite
import CriticalEmbedding.Feedback.PhysicalJointLayers
import CriticalEmbedding.Feedback.PhysicalMomentCells
import CriticalEmbedding.Feedback.PhysicalPartitionPurchase
import CriticalEmbedding.Feedback.PhysicalAssignedPurchase
import CriticalEmbedding.Feedback.PhysicalNativeFamily
import CriticalEmbedding.Feedback.PhysicalGridGeometry
import CriticalEmbedding.Feedback.HistoryOwnerEnvelope
import CriticalEmbedding.Feedback.HistoryProfileOrders
import CriticalEmbedding.Coefficients.PhysicalHermiteWhitening
import CriticalEmbedding.Coefficients.PhysicalHermiteDecay

/-!
# Round-3 Unconditional Closure of `PrepaidRoomStepLeaf` (Zero `TerminalSampledShape`, Unified `par`)

Closes all three sub-obligations of `Neon2RoomToPrimary.PrepaidRoomStepLeaf` unconditionally
from existing `origin/main` `Feedback/` modules (with ZERO import of `AbsoluteEndpointThreshold`,
`TerminalSampledShape`, or `NativeMeasuredSmoothedShape` — avoiding all 23 duplicate-declaration
collisions!), feeding directly into BOTH Stage 0 (`X` on `Sum.inl`, `levels_L`) AND Stage 2
(`(P, M_fine)` on `Sum.inr`, `levels_R`) under **ONE SINGLE shared `par : PhysicalFeedbackParameters n stage`**
(matching `Neon2TwoSchedule` / `Neon2CrossTierSmokeTest` with common reference wavelength
`λ_* = h ^ (e + 2 * par.β)` and common sampling radius `≤ Rad * h ^ par.β`):

1. **Section 1 — Unconditional `ℓ = 0` Hermite Profile Constructor (Sub-obligation 3)**:
   Proves that `SolvedColumn`, `PlacedReturn`, and `SlowPair` require ZERO multi-step Hermite
   PDE returns (`ℓ = 0`, `D₁ = 0`, `a₁ = 0`, `b₁ = 0`, `fee = 0`, `solution = 1`).
   Using `PhysicalHermiteWhitening.physical_packet_whitening` + `physical_whitening_norms` +
   `PrimaryGaussianTransport.physicalSchwartzTransport_uniform_prices` applied to the vacuum
   Schwartz Gaussian `physicalGaussianMode 1`, constructs `A₁ 0` with a strictly pre-state
   uniform Schwartz seminorm bound `initial(n, need, c, freq)` satisfying `RegisteredProfileCosts`
   at every active lattice point!
2. **Section 2 — Local `u`-Room Chart Restriction & Geometric Transfer (Sub-obligation 1)**:
   Constructs `restrictNormalChartBall` (`domain = ball center (24*u)`, `support = closedBall center (8*u)`)
   preserving `stress, metric, row, frame, groundVector` definitionally, transfers
   `PurchasedNormalRowBounds`, builds smooth domain gates on `P.window`, and bridges
   `MaterialHaarRoom.sheetPolynomial` to `nativeSheetEntry`.
3. **Section 3 — `PaidMaterialRoomCover` → Unconditional `PrepaidRoomStepLeaf` (Sub-obligations 1–3)**:
   Packages the exact pre-state room/bump/Haar cover delivered by `OriginalSpatialSiteRoom` +
   `ReachedGaussianPartition.PhysicalBumps` + `RadialDensityStagesWithRowPrices` into
   `PaidMaterialRoomCover` (completely independent of the target tensor `T`), and proves
   `paid_rooms_step_data` & `prepaidRoomStepLeaf_of_paid_rooms`: wires `joint_product_cells`,
   `joint_layer_entry`, `registered_partition_purchase`, `assigned_band_prices`,
   `physical_native_family`, `physical_shift_window` + `ground_cut_extension`, `realize_joint_room`,
   `reached_grid_geometry`, `registered_room_placements`, and `history_owner_envelope` to
   unconditionally produce `PrepaidRoomStepLeaf` (with `keep` carrying the full `SlowPair` draw
   certificate!) for ANY `Priced site T` tensor `T`!
4. **Section 4 — Stage-0 End-to-End Instantiation (`X` on `Sum.inl`)**:
   Wires `paid_rooms_step_data` directly into `installed_grid_mean_at` + `measured_layer` AND
   `stage0_primary_draw_cover_and_velocity`, producing `X` on `Sum.inl` (`mean = 0`,
   `HasOnlyLeftLabels X`), `MixedPrimaryCover`, exact node-address & wavelength provenance,
   fine-width `observedVelocityWindow`, and Stage-0 `MaterialGridMeanData` from `PaidMaterialRoomCover`!
5. **Section 5 — Unified-`par` Stage-2 End-to-End Instantiation (`(P, M_fine)` on `Sum.inr`)**:
   Uses **ONE SINGLE shared `par : PhysicalFeedbackParameters n stage`** (e.g. `twoTierSampling`),
   ONE SINGLE `site`, ONE SINGLE reference wavelength `λ_* = h ^ (e + 2 * par.β)`, and ONE SINGLE
   `PaidMaterialRoomCover` across BOTH Stage 0 (`levels_L`) and Stage 2 (`levels_R := stage2RefinementDepth stage`),
   proving `localNormals_stage2_mean_at_same_par` (with ZERO extra `h ^ (-2 * par.β)` loss!) and
   `stage2_fine_primary_and_mean_of_paid_rooms` delivering `P` on `Sum.inr`, `MixedPrimaryCover`,
   exact node-address & wavelength provenance, right-register velocity bounds, AND Stage-2
   `CommonGridFourthNormalMeans` + `MaterialGridMeanData ... 2` directly ON `site`!
-/

noncomputable section

open Set Function Metric Filter MeasureTheory Manifold IsManifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2RoomStepLeaf

open CriticalEmbedding.Phase1 CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
  CriticalEmbedding.Convergence.RegisteredGridSpectrum
  CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
  CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.PhysicalAngles
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.Endpoint.PhysicalSampleRoom
  CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.Feedback
  CriticalEmbedding.Feedback.PhysicalBand CriticalEmbedding.Feedback.Neon2SplitFourthTensor
  CriticalEmbedding.Feedback.Neon2RoomToPrimary
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
  CriticalEmbedding.SignedPencils.P04
  CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev leafMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev leafMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev leafMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

attribute [local instance 2300] leafMapNorm leafMapSeminorm leafMapSpace

private abbrev leafMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev leafMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := leafMapNorm A B
  infer_instance

attribute [local instance 2300] leafMapOpNorm leafMapTopology

private abbrev leafDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] leafDualSeminorm

private abbrev leafFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev leafFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev leafFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] leafFormNorm leafFormSeminorm leafFormSpace

@[reducible] private local instance leafChartFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

@[reducible] private local instance leafChartFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-! ## Section 1: Pure Utilities & Unconditional `ℓ = 0` Hermite Profile Constructor -/

section UnconditionalHermiteProfiles

local notation "Pos" => {s : ℝ // 0 < s}

/-- Monotonicity of `WeightedJetBound` in derivative order, positive width, domain, and price. -/
theorem weightedJetBound_mono {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {k₁ k₂ : ℕ} {r₁ r₂ : Pos} {U₁ U₂ : Set A} {f : A → B} {C₁ C₂ : ℝ}
    (hk : k₁ ≤ k₂) (hr : (r₁ : ℝ) ≤ (r₂ : ℝ)) (hU : U₁ ⊆ U₂) (hC : C₁ ≤ C₂)
    (h : WeightedJetBound k₂ r₂ U₂ f C₁) :
    WeightedJetBound k₁ r₁ U₁ f C₂ := by
  refine ⟨h.1.trans hC, ?_⟩
  intro j hj x hx
  have hpow : (r₁ : ℝ) ^ j ≤ (r₂ : ℝ) ^ j := pow_le_pow_left₀ r₁.property.le hr j
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans ((h.2 j (hj.trans hk) x (hU hx)).trans hC)

/-- `SchwartzMap.seminorm ℂ w l` agrees identically with `SchwartzMap.seminorm ℝ w l`. -/
theorem schwartz_seminorm_complex_eq_real {n : ℕ} (w l : ℕ) (f : SchwartzMap (CriticalEmbedding.E n) ℂ) :
    SchwartzMap.seminorm ℂ w l f = SchwartzMap.seminorm ℝ w l f := by
  apply le_antisymm
  · exact SchwartzMap.seminorm_le_bound ℂ w l f (apply_nonneg _ _) fun x ↦
      SchwartzMap.le_seminorm ℝ w l f x
  · exact SchwartzMap.seminorm_le_bound ℝ w l f (apply_nonneg _ _) fun x ↦
      SchwartzMap.le_seminorm ℂ w l f x

/-- Exact norm bound `‖registeredPrimaryScale d₀‖ ≤ (d₀ : ℝ) ^ 3`. -/
theorem registeredPrimaryScale_norm_le (d₀ : Pos) :
    ‖registeredPrimaryScale d₀‖ ≤ (d₀ : ℝ) ^ 3 := by
  unfold registeredPrimaryScale
  have hd : 0 ≤ (d₀ : ℝ) := d₀.property.le
  have hnorm : ‖-Complex.I * ((d₀ : ℝ) : ℂ) ^ 3 / 4‖ = (d₀ : ℝ) ^ 3 / 4 := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hd]
    norm_num
  rw [hnorm]
  have hpow : 0 ≤ (d₀ : ℝ) ^ 3 := pow_nonneg hd 3
  linarith only [hpow]

/-- Vacuum Schwartz Gaussian `y ↦ (Real.exp (-‖y‖^2 / 4) : ℂ)`. -/
def gaussianVacuumSchwartz (n : ℕ) : SchwartzMap (CriticalEmbedding.E n) ℂ :=
  physicalGaussianMode (1 : MvPolynomial (Fin n) ℂ)

theorem gaussianVacuumSchwartz_apply (n : ℕ) (x : CriticalEmbedding.E n) :
    gaussianVacuumSchwartz n x = (Real.exp (-‖x‖ ^ 2 / 4) : ℂ) := by
  unfold gaussianVacuumSchwartz
  rw [physicalGaussianMode_apply]
  change MvPolynomial.eval (fun i ↦ (x i : ℂ)) (1 : MvPolynomial (Fin n) ℂ) * _ = _
  rw [map_one, one_mul]

/-- **Unconditional `ℓ = 0` Gaussian Seed Profile Price (Sub-obligation 3)**:
For any dimension `n`, derivative order `need`, and positive quadratic damping floor `c` with
upper bound `freq`, there is a strictly pre-state constant `initial ≥ 0` (completely independent
of the site, amplitude `h`, width `d₀`, center, or point!) such that for EVERY symmetric complex
Hessian `H` with positive-definite imaginary part satisfying `c * ‖y‖^2 ≤ Q_im y y` and
`‖Q_im‖, ‖Q_re‖ ≤ freq`, the whitened-transported Gaussian `A₁ 0 = registeredPrimaryScale d₀ • seed`
(with `D₁ = 0`, `a₁ = 0`, `b₁ = 0`, `ℓ = 0`) satisfies `RegisteredProfileCosts` at EVERY weight
`w ≤ need` with zero PDE equations! -/
theorem exists_gaussian_seed_profile_price (n need : ℕ) (c freq : ℝ)
    (hc : 0 < c) (hfreq : 0 ≤ freq) :
    ∃ initial : ℝ, 0 ≤ initial ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℂ),
        H.transpose = H → (phaseImaginaryWeight H).PosDef →
        let std := EuclideanSpace.equiv (Fin n) ℝ
        let Q_im := markHessianForm H std Complex.imCLM
        let Q_re := markHessianForm H std Complex.reCLM
        (∀ y : CriticalEmbedding.E n, c * ‖y‖ ^ 2 ≤ Q_im y y) →
        ‖Q_im‖ ≤ freq → ‖Q_re‖ ≤ freq →
        ∀ (d₀ : Pos) (h η gain : ℝ), 0 < h → h ≤ 1 → 0 ≤ η →
          ∃ (A₁ D₁ : ℕ → SchwartzMap (CriticalEmbedding.E n) ℂ)
            (a₁ b₁ : ℕ → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))),
            D₁ 0 = 0 ∧
            (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
              (physicalSchwartzChirp 2 0 Q_re y * (Real.exp (-Q_im y y) : ℂ))) ∧
            ∀ (p : Fin 1), ∀ w ≤ need,
              RegisteredProfileCosts need w (A₁ p.val) (D₁ p.val) (a₁ p.val) (b₁ p.val)
                ((1 : ℝ) * h ^ (-η) * ((d₀ : ℝ) ^ 3 *
                  registeredFineValues (fun _ : Fin 1 ↦ (0 : ℝ)) h η gain initial p.val)) := by
  let R : ℝ := max 2 (max freq (max (Real.sqrt (4 * freq)) (Real.sqrt (4 * c))⁻¹))
  have hR1 : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  let vac := gaussianVacuumSchwartz n
  have hpair : ∀ k : Fin (need + 1) × Fin (need + 2),
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ (B : ChartForm (CriticalEmbedding.E n)) (e : CriticalEmbedding.E n ≃L[ℝ] CriticalEmbedding.E n),
          ‖B‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
          SchwartzMap.seminorm ℂ k.1.val k.2.val (physicalSchwartzTransport 2 0 B e 0 vac) ≤ M := by
    intro k
    obtain ⟨l, C, hC, hpaid⟩ :=
      physicalSchwartzTransport_uniform_prices (X := CriticalEmbedding.E n) R hR1 k.1.val k.2.val
    let Q := ((Finset.Iic (l + k.1.val, k.2.val)).sup
      (schwartzSeminormFamily ℝ (CriticalEmbedding.E n) ℂ)) vac
    refine ⟨C * Q, mul_nonneg hC (apply_nonneg _ _), ?_⟩
    intro B e hB he hei
    rw [schwartz_seminorm_complex_eq_real]
    have hdata : ‖((2 : ℝ), (0 : StrongDual ℝ (CriticalEmbedding.E n)), B, (0 : CriticalEmbedding.E n))‖ ≤ R := by
      simp only [Prod.norm_def, Real.norm_eq_abs, norm_zero, max_le_iff]
      refine ⟨?_, (zero_le_one.trans hR1), hB, (zero_le_one.trans hR1)⟩
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_max_left _ _
    exact hpaid 2 0 B e 0 hdata he hei vac
  choose M hMnn hMspec using hpair
  let Mmax : ℝ := Finset.univ.sum M
  have hMmax_nn : 0 ≤ Mmax := Finset.sum_nonneg fun k _ ↦ hMnn k
  let initial : ℝ := ((need + 2 : ℕ) : ℝ) * Mmax
  refine ⟨initial, mul_nonneg (Nat.cast_nonneg _) hMmax_nn, ?_⟩
  intro H hsymm himPos std Q_im Q_re hlo hhiIm hhiRe d₀ h η gain hh hh1 hη
  obtain ⟨e, _, heNorm, _, heExp⟩ := physical_packet_whitening H hsymm himPos 2 (by norm_num)
  have hwn := physical_whitening_norms Q_im e 2 c freq (by norm_num) hc hfreq heNorm hlo hhiIm
  have hB : ‖Q_re‖ ≤ R := hhiRe.trans ((le_max_left _ _).trans (le_max_right _ _))
  have he : ‖e.toContinuousLinearMap‖ ≤ R := by
    have h4 : 2 * 2 * freq = 4 * freq := by ring
    rw [h4] at hwn
    exact hwn.1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hei : ‖e.symm.toContinuousLinearMap‖ ≤ R := by
    have h4 : 2 * 2 * c = 4 * c := by ring
    rw [h4] at hwn
    exact hwn.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let seed : SchwartzMap (CriticalEmbedding.E n) ℂ := physicalSchwartzTransport 2 0 Q_re e 0 vac
  refine ⟨fun _ ↦ registeredPrimaryScale d₀ • seed, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, rfl, ?_, ?_⟩
  · intro y
    change registeredPrimaryScale d₀ * physicalSchwartzTransport 2 0 Q_re e 0 vac y = _
    rw [physicalSchwartzTransport_apply, sub_zero, gaussianVacuumSchwartz_apply]
    have hexp : Real.exp (-‖e y‖ ^ 2 / 4) = Real.exp (-Q_im y y) := by
      have h1 : Real.exp (-‖e y‖ ^ 2 / 4) = Real.exp (-(2 / 2 : ℝ) * Q_im y y) := heExp y
      rw [h1, show -(2 / 2 : ℝ) * Q_im y y = -Q_im y y by ring]
    rw [hexp]
  · intro p w hw
    have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    have hval0 : registeredFineValues (fun _ : Fin 1 ↦ (0 : ℝ)) h η gain initial 0 = initial := rfl
    simp only [Fin.val_zero]
    rw [hval0]
    have hscale_le : (d₀ : ℝ) ^ 3 * initial ≤ (1 : ℝ) * h ^ (-η) * ((d₀ : ℝ) ^ 3 * initial) := by
      rw [one_mul]
      have h1h : (1 : ℝ) ≤ h ^ (-η) := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1 (neg_nonpos.mpr hη)
      exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg d₀.property.le 3)
        (mul_nonneg (Nat.cast_nonneg _) hMmax_nn)) h1h
    have hterm (l : ℕ) (hl : l ≤ need + 1) :
        SchwartzMap.seminorm ℂ w l (registeredPrimaryScale d₀ • seed) ≤ (d₀ : ℝ) ^ 3 * Mmax := by
      rw [map_smul_eq_mul]
      let idxK : Fin (need + 1) × Fin (need + 2) := (⟨w, Nat.lt_succ_of_le hw⟩, ⟨l, Nat.lt_succ_of_le hl⟩)
      have hMle : M idxK ≤ Mmax := Finset.single_le_sum (fun k _ ↦ hMnn k) (Finset.mem_univ idxK)
      have hsemi : SchwartzMap.seminorm ℂ w l seed ≤ Mmax :=
        (hMspec idxK Q_re e hB he hei).trans hMle
      exact mul_le_mul (registeredPrimaryScale_norm_le d₀) hsemi (apply_nonneg _ _) (pow_nonneg d₀.property.le 3)
    have hbill_nn : 0 ≤ (d₀ : ℝ) ^ 3 * initial :=
      mul_nonneg (pow_nonneg d₀.property.le 3) (mul_nonneg (Nat.cast_nonneg _) hMmax_nn)
    have hMmax_le_init : (d₀ : ℝ) ^ 3 * Mmax ≤ (d₀ : ℝ) ^ 3 * initial := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg d₀.property.le 3)
      dsimp only [initial]
      have hge1 : (1 : ℝ) ≤ ((need + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ need + 2 by omega)
      exact le_mul_of_one_le_left hMmax_nn hge1
    refine ⟨?_, ?_⟩
    · have hsum : (∑ l ∈ Finset.range (need + 2),
          ((SchwartzMap.seminorm ℂ w l (registeredPrimaryScale d₀ • seed) +
            SchwartzMap.seminorm ℂ w l (0 : SchwartzMap (CriticalEmbedding.E n) ℂ)) +
          (SchwartzMap.seminorm ℝ w l (0 : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))) +
            SchwartzMap.seminorm ℝ w l (0 : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))))) ≤
          (d₀ : ℝ) ^ 3 * initial := by
        calc
          _ = ∑ l ∈ Finset.range (need + 2), SchwartzMap.seminorm ℂ w l (registeredPrimaryScale d₀ • seed) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [map_zero, add_zero]
          _ ≤ ∑ _l ∈ Finset.range (need + 2), ((d₀ : ℝ) ^ 3 * Mmax) :=
              Finset.sum_le_sum fun l hl ↦ hterm l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
          _ = (d₀ : ℝ) ^ 3 * initial := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              dsimp only [initial]; ring
      exact hsum.trans hscale_le
    · intro l hl
      have hA : SchwartzMap.seminorm ℂ w l (registeredPrimaryScale d₀ • seed) ≤
          (1 : ℝ) * h ^ (-η) * ((d₀ : ℝ) ^ 3 * initial) :=
        ((hterm l hl).trans hMmax_le_init).trans hscale_le
      have h0 : (0 : ℝ) ≤ (1 : ℝ) * h ^ (-η) * ((d₀ : ℝ) ^ 3 * initial) := hbill_nn.trans hscale_le
      refine ⟨?_, hA, ?_, ?_, ?_⟩ <;> simp only [map_zero, add_zero]
      · exact hA
      · exact h0
      · exact h0
      · exact h0

/-- Existence of a pre-state Hermite moment count `moments` with
`blockExponent stage / 1024 ≤ 2 * par.β * moments`. -/
theorem exists_hermite_moment_count {n stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    ∃ moments : ℕ, blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ) := by
  have hpos : 0 < 2 * par.β := mul_pos two_pos par.beta_pos
  obtain ⟨m, hm⟩ := exists_nat_gt ((blockExponent stage / 1024) / (2 * par.β))
  exact ⟨m, ((div_lt_iff₀ hpos).mp hm).le.trans_eq (mul_comm _ _)⟩

end UnconditionalHermiteProfiles

/-! ## Section 2: `u`-Room Chart Restriction & Geometric Helpers -/

section RoomChartRestriction

variable {n k : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Restrict a `NormalMeanChart` `N` to the open ball `ball center (24 * u)` with support
`closedBall center (8 * u)`, preserving `stress, metric, row, frame, groundVector` definitionally. -/
def restrictNormalChartBall {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S k F e σ) (center : X) (u : Pos)
    (h24 : ball center (24 * (u : ℝ)) ⊆ N.domain) :
    NormalMeanChart S k F e σ where
  domain := ball center (24 * (u : ℝ))
  openDomain := isOpen_ball
  inside := h24.trans N.inside
  support := closedBall center (8 * (u : ℝ))
  compact := isCompact_closedBall _ _
  buffered := closedBall_subset_ball (by linarith only [u.property])
  stress := N.stress
  metric := N.metric
  row := N.row
  frame := N.frame
  forcing := fun _ ↦ 0
  metricSmooth := N.metricSmooth.mono h24
  rowSmooth := N.rowSmooth.mono h24
  frameSmooth := N.frameSmooth.mono h24
  forcingSmooth := contDiffOn_const
  positive := fun z hz ↦ N.positive z (h24 hz)
  onto := fun z hz ↦ N.onto z (h24 hz)
  vanishes := fun _ _ _ ↦ rfl
  normal := fun z hz ↦ N.normal z (h24 hz)
  shape := fun z hz ↦ N.shape z (h24 hz)

/-- Transfer `PurchasedNormalRowBounds` from `N` on `Z` down to `restrictNormalChartBall N center u h24`
on its domain `ball center (24 * u) ⊆ Z`. -/
theorem purchasedNormalRowBounds_restrict {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {N : NormalMeanChart S k F e σ} {met : S ≃L[ℝ] StrongDual ℝ S}
    {order : ℕ} {Z : Set X} {t rowFee inverseFee : ℝ}
    (center : X) (u : Pos) (h24 : ball center (24 * (u : ℝ)) ⊆ N.domain)
    (hsub : ball center (24 * (u : ℝ)) ⊆ Z)
    (hrow : PurchasedNormalRowBounds N met order Z t rowFee inverseFee) :
    PurchasedNormalRowBounds (restrictNormalChartBall N center u h24) met order
      (restrictNormalChartBall N center u h24).domain t rowFee inverseFee :=
  ⟨fun z hz ↦ hrow.1 z (hsub hz), fun v hv W hW ↦ hrow.2 v hv W (hW.trans hsub)⟩

/-- Smooth domain gate supported inside `W` and identically `1` on `K`. -/
theorem exists_room_domain_gate {K W : Set X} (hK : IsCompact K) (hW : IsOpen W) (hsub : K ⊆ W) :
    ∃ gate : X → ℝ, ContDiff ℝ ∞ gate ∧ tsupport gate ⊆ W ∧ ∀ z ∈ K, gate z = 1 := by
  obtain ⟨buf⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer K W hK hW hsub
  exact ⟨buf.cutoff, buf.smooth, buf.supported, fun z hz ↦ buf.plateau (buf.includes hz)⟩

/-- Coordinate projection from the product space `(∀ b : Fin m, NativeMarkSource 96 (a b))`
has operator norm at most `1`. -/
theorem proj_opNorm_le_one {m : ℕ} (arity : Fin m → ℕ) (a : Fin m) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun b : Fin m ↦ NativeMarkSource 96 (arity b)) a)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa only [one_mul, ContinuousLinearMap.proj_apply] using norm_le_pi_norm x a

/-- Closed unit ball in `NativeMarkSource 96 d` is compact, convex, and contains `0` in its interior. -/
theorem nativeMarkUnitBall_geometry (d : ℕ) :
    IsCompact (closedBall (0 : NativeMarkSource 96 d) 1) ∧
      Convex ℝ (closedBall (0 : NativeMarkSource 96 d) 1) ∧
      (0 : NativeMarkSource 96 d) ∈ interior (closedBall (0 : NativeMarkSource 96 d) 1) :=
  ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one)⟩

end RoomChartRestriction

/-! ## Section 3: `PaidMaterialRoomCover` → Unconditional `PrepaidRoomStepLeaf` -/

section PaidRoomsToPrepaidLeaf

universe uIdx
variable {n : ℕ} {M : Type*} {idx : Type uIdx} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Tensor" => SymmetricTensorSection (I := IM) (M := M)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Minimal pre-state-funded room cover bundle at a failed state `(stage, p)` on `site`,
completely independent of the target tensor `T` (so ONE SINGLE cover serves BOTH Stage 0
`site.demand` AND Stage 2 `renormalize (mixedFourthZeroTensor ...) A_tight`, across ALL bands!).
Every field is directly supplied by `OriginalSpatialSiteRoom` + `ReachedGaussianPartition.PhysicalBumps`
+ `RadialDensityStagesWithRowPrices` (zero `TerminalSampledShape`). -/
structure PaidMaterialRoomCover {stage : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage) (site : Site) (u : Pos)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (kFrame count arityCap overlap order material angularOrder : ℕ)
    (rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad : ℝ)
    (Room : Type) [Fintype Room] where
  owner : Room → idx
  center : Room → X
  roomChart : ∀ i : Room, NormalMeanChart S kFrame site.reference (site.chart (owner i)) site.σ
  stress_eq : ∀ i, (roomChart i).stress = stress
  metric_eq : ∀ i, (roomChart i).metric = fun _ ↦ met
  Host : Room → Type
  packet : ∀ i : Room,
    MaterialHaarRoom (fun (_ : Host i) ↦ μ₀) (fun (_ : Host i) ↦ K₀) (roomChart i) (center i)
  window_eq : ∀ i, (packet i).window = ball (center i) (128 * (u : ℝ))
  seen : ∀ i, ball (center i) (32 * (u : ℝ)) ⊆ site.obs (owner i)
  collar : ∀ i, closedBall (center i) (64 * (u : ℝ)) ⊆
    CenteredGaussianMenu.sourceInterior site (owner i)
  count_le : ∀ i, (packet i).count ≤ count
  arity_le : ∀ i (a : Fin (packet i).count), (packet i).arity a ≤ arityCap
  sampling_le : ∀ i, (packet i).samplingRadius ≤ Rad * site.amplitude ^ par.β
  rowBounds : ∀ i, PurchasedNormalRowBounds (roomChart i) met order (packet i).window
    (min (128 * (u : ℝ)) (1 / 2)) rowFee inverseFee
  templateBound : ∀ i, ∀ z ∈ ball (center i) (24 * (u : ℝ)),
    ‖(packet i).originalTemplate (Equiv.refl _) z‖ ≤ templateCap
  templateVis : ∀ i, ∀ z ∈ ball (center i) (24 * (u : ℝ)), ∀ a : Fin (packet i).count,
    ∀ v : X, ‖v‖ = 1 →
      let p := (packet i).originalTemplate (Equiv.refl _) z a
      ∃ j, visGap ≤ inner ℝ (p.2.1 (p.1 j)) v
  templateJet : ∀ i, WeightedJetBound material u (ball (center i) (24 * (u : ℝ)))
    ((packet i).originalTemplate (Equiv.refl _)) highSlow
  polyBounds : ∀ i, ∀ z ∈ (packet i).window, ∀ a : Fin (packet i).count,
    ∀ t₀ ∈ Icc (0 : ℝ) (packet i).samplingRadius, ∀ θ : K₀ ((packet i).arity a),
      let sh := ((packet i).original a).angular.physicalShape ((packet i).original a).offset z (t₀ • θ.val)
      (∀ y : X, c * ‖y‖ ^ 2 ≤ sh.2.1 y y) ∧ ‖sh‖ ≤ freq
  frozenAngular : ∀ i (a : Fin (packet i).count), ∀ z ∈ (packet i).window,
    ∀ θ : K₀ ((packet i).arity a), ∀ t₀ ∈ Icc (0 : ℝ) (packet i).samplingRadius, ∀ j ≤ angularOrder,
      ‖iteratedFDeriv ℝ j (((packet i).original a).angular.physicalShape ((packet i).original a).offset z)
        (t₀ • θ.val)‖ ≤ angular
  jointCoeff : ∀ i (a : Fin (packet i).count),
    let Θ := (j : Fin (packet i).count) → NativeMarkSource 96 ((packet i).arity j)
    let Kθ : Set Θ := univ.pi fun j : Fin (packet i).count ↦ K₀ ((packet i).arity j)
    WeightedJetBound material u {p : Θ × (ℝ × X) | p.1 ∈ Kθ ∧ p.2.2 ∈ ball (center i) (24 * (u : ℝ))}
      (fun p : Θ × (ℝ × X) ↦
        ((packet i).original a).angular.physicalShape ((packet i).original a).offset p.2.2
          ((packet i).samplingRadius • p.1 a)) spatial₀
  rightBound : ∀ i (a : Fin (packet i).count), ∀ z ∈ (packet i).window,
    ∀ θ : K₀ ((packet i).arity a),
      ‖((packet i).original a).angular.right
        (z, ((packet i).original a).offset z + (packet i).samplingRadius • θ.val)‖ ≤ right
  amplitudeBase : SmoothPartitionOfUnity Room IM M (univ : Set M)
  bumpCover : ∀ x : M, ∃ i : Room,
    materialPhysicalBump (site.chart (owner i)) (center i) u x = 1
  bumpOverlap : ∀ x : M, (Finset.univ.filter fun i : Room ↦
    x ∈ tsupport (materialPhysicalBump (site.chart (owner i)) (center i) u)).card ≤ overlap
  bumpNormalized : ∀ (i : Room) (x : M),
    materialSquareAmplitude amplitudeBase i x =
      materialPhysicalBump (site.chart (owner i)) (center i) u x *
        (Real.sqrt (∑ j : Room, (materialPhysicalBump (site.chart (owner j)) (center j) u x) ^ 2))⁻¹

/-- Predicate carried through `PrepaidRoomStepLeaf.keep` so every produced layer retains the
exact `SlowPair J_vel` and lattice-center support certificate needed by Section-5 draw packages! -/
def SlowPairDrawKeep {stage depth : ℕ} (par : PhysicalFeedbackParameters n stage)
    (site : Site) (t : Fin depth) (J_vel : ℕ) (freq base : ℝ)
    {Room : Type} (owner : Room → idx) (center : Room → X)
    (i : Room) (code : ℕ × ℕ × (Fin n → ℤ)) (_ : ℝ) (_ : Set M) (f g : M → Y) : Prop :=
  let h := site.amplitude
  let e := blockExponent stage
  let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
  let d : Pos := ⟨bandWidth par depth h t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let step : Pos := ⟨(d : ℝ) * h ^ par.β,
    mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  let z := physicalLatticeSite (step : ℝ) code.2.2
  let ob := site.chart (owner i)
  let O := ball (center i) (8 * (u : ℝ))
  z ∈ closedBall (center i) (4 * (u : ℝ)) ∧ O ⊆ ob.target ∧ 0 ≤ base ∧
  ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
    SlowPair J_vel (registeredPrimaryWidth d) z ξ O
      (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base * h ^ (-par.η))

/-- Helper: pick a positive-amplitude threshold below which `h ^ stepExponent par depth ≤ ratio t`
for every band `t : Fin depth`. -/
private theorem exists_band_ratio_cap {stage depth : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hdepth : 0 < depth) (ratio : Fin depth → ℝ) (hratio : ∀ t, 0 < ratio t) :
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
      ∀ t : Fin depth, h ^ stepExponent par depth ≤ ratio t := by
  have hstep : 0 < stepExponent par depth := (step_range par hdepth).1
  have hne : Nonempty (Fin depth) := ⟨⟨0, hdepth⟩⟩
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
  have hmin : 0 < ratio t₀ := hratio t₀
  let r₀ := min 1 (ratio t₀)
  have hr₀ : 0 < r₀ := lt_min one_pos hmin
  refine ⟨⟨r₀ ^ (stepExponent par depth)⁻¹, Real.rpow_pos_of_pos hr₀ _⟩, ?_⟩
  intro h hh hle t
  have hpow := Real.rpow_le_rpow hh.le hle hstep.le
  rw [← Real.rpow_mul hr₀.le, inv_mul_cancel₀ hstep.ne', Real.rpow_one] at hpow
  exact hpow.trans ((min_le_right 1 (ratio t₀)).trans (ht₀ t (Finset.mem_univ t)))

/-- Helper: any set with strictly positive `measureReal` is nonempty. -/
private theorem nonempty_of_measureReal_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (h : 0 < μ.real s) : s.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty.mp hemp] at h
  simp [Measure.real] at h

/-- Helper: casting `PositiveMomentRule` across an equality of measures preserves `.node`. -/
private theorem positiveMomentRule_cast_node {Θ V : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ν₁ ν₂ : Measure Θ}
    {f : Θ → V} {L : ℕ} (h : ν₁ = ν₂) (r : PositiveMomentRule ν₁ f L) :
    (h ▸ r).node = r.node := by
  subst h; rfl

/-- Helper (Part 1 of per-room assembly): constructs `G.Coefficients a unitIntensity` for each sheet `a`
using Feedback-native `physical_shift_window` + `exists_nativeMaterialBuffer` + `ground_cut_extension`
(ZERO `NativeMeasuredSmoothedShape` import). -/
private theorem single_room_unit_coefficients
    {stage kFrame : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k)) (convexK : ∀ k, Convex ℝ (K₀ k))
    (zeroK : ∀ k, (0 : NativeMarkSource 96 k) ∈ K₀ k)
    (c freq : ℝ) (hc : 0 < c)
    (site : Site) (u : Pos) (i : idx) (center : X)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (hPoly : ∀ z ∈ P.window, ∀ a : Fin P.count, ∀ t₀ ∈ Icc (0 : ℝ) P.samplingRadius, ∀ θ : K₀ (P.arity a),
      let sh := (P.original a).angular.physicalShape (P.original a).offset z (t₀ • θ.val)
      (∀ y : X, c * ‖y‖ ^ 2 ≤ sh.2.1 y y) ∧ ‖sh‖ ≤ freq)
    (D₀ : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hD₀_compact : IsCompact (closure D₀.domain))
    (hClosD₀_sub_win : closure D₀.domain ⊆ P.window)
    (A_cov : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (G : SpatialGaussianFamily (site := site) (i := i) A_cov (Fin P.count))
    (gate : X → ℝ) (hGateSm : ContDiff ℝ ∞ gate) (hGateSupp : tsupport gate ⊆ P.window)
    (hGateOne : ∀ z ∈ closure D₀.domain, gate z = 1)
    (hInsideGuard : ∀ a : Fin P.count, ∀ x ∈ P.window, ∀ θ : (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)),
      (x, (P.original a).offset x + P.samplingRadius • (ContinuousLinearMap.proj (R := ℝ) a) θ.val) ∈
        (P.original a).angular.guard)
    (hGmenuAt : ∀ a : Fin P.count,
      G.menu a = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
        P.openWindow ((P.original a).offsetSmooth) (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))
        (ContinuousLinearMap.proj (R := ℝ) a) P.samplingRadius (hInsideGuard a)
        gate hGateSm hGateSupp)
    (d : Pos)
    (hGspecs : ∀ a : Fin P.count,
      (G.plan a).cap = (d : ℝ) ∧ (G.plan a).tube.cap = 4 * (u : ℝ) ∧
      G.radius a (d : ℝ) = site.amplitude ^ par.β ∧ G.centers a = closure D₀.domain ∧
      G.offsets a = closedBall 0 1 ∧ G.transport a = ContinuousLinearEquiv.refl ℝ (StrongDual ℝ S) ∧
      G.jacobian a = (fun _ ↦ 1) ∧ G.weights a = fun _ _ ↦ productDensity μ₀ K₀ P.arity a) :
    let Θ := (a : Fin P.count) → NativeMarkSource 96 (P.arity a)
    let Kθ : Set Θ := univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)
    let dens : Fin P.count → ℝ≥0 := productDensity μ₀ K₀ P.arity
    let read : ∀ a : Fin P.count, Θ →L[ℝ] NativeMarkSource 96 (P.arity a) :=
      fun a ↦ ContinuousLinearMap.proj (R := ℝ) a
    ∃ unit : ∀ a : Fin P.count, G.Coefficients a SpatialGaussianFamily.unitIntensity,
      (∀ a, closure D₀.domain ⊆ interior (unit a).compactCenters) ∧
      (∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' D₀.domain) ∧
      (∀ a, (unit a).density = (fun _ ↦ (dens a : ℝ))) ∧
      (∀ a, (unit a).compactCenters ⊆ P.window) ∧
      (∀ a, ∀ θ ∈ Kθ, ∀ x ∈ (unit a).compactCenters, ∀ d₁ : ℝ,
        (unit a).raw =ᶠ[𝓝 (θ, (d₁, x))] fun w' ↦ nativeSheetEntry (G.menu a).size w'.2.1
          ((P.original a).angular.physicalShape (P.original a).offset w'.2.2 (P.samplingRadius • read a w'.1))) := by
  intro Θ Kθ dens read
  have hUnitAll (a : Fin P.count) :
      ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity,
        closure D₀.domain ⊆ interior E.compactCenters ∧
        E.buffer = (Prod.snd : ℝ × X → X) ⁻¹' D₀.domain ∧
        E.density = (fun _ ↦ (dens a : ℝ)) ∧
        E.compactCenters ⊆ P.window ∧
        (∀ θ ∈ Kθ, ∀ x ∈ E.compactCenters, ∀ d₁ : ℝ,
          E.raw =ᶠ[𝓝 (θ, (d₁, x))] fun w' ↦ nativeSheetEntry (G.menu a).size w'.2.1
            ((P.original a).angular.physicalShape (P.original a).offset w'.2.2 (P.samplingRadius • read a w'.1))) := by
    obtain ⟨bufX⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
      (closure D₀.domain) P.window hD₀_compact P.openWindow hClosD₀_sub_win
    let large := tsupport bufX.cutoff
    have hLargeThick : closure D₀.domain ⊆ interior large :=
      bufX.includes.trans (interior_maximal
        (fun z hz ↦ subset_tsupport _ (by rw [Function.mem_support, bufX.plateau hz]; exact one_ne_zero)) bufX.openBody)
    obtain ⟨U_sh, hUopen, hUsmooth, hUmem⟩ :=
      (P.original a).angular.physical_shift_window (P.original a).offset P.window P.openWindow
        (P.original a).offsetSmooth Kθ (convex_pi fun j _ ↦ convexK (P.arity j))
        (fun j _ ↦ zeroK (P.arity j)) (read a) P.samplingRadius (hInsideGuard a)
    let projPair : Θ × X → NativeMarkSource 96 (P.arity a) × X := fun q ↦ (P.samplingRadius • read a q.1, q.2)
    have hπSm : ContDiff ℝ ∞ projPair :=
      (((read a).contDiff.comp contDiff_fst).const_smul P.samplingRadius).prodMk contDiff_snd
    let W_pair : Set (Θ × X) := projPair ⁻¹' U_sh
    have hWopen : IsOpen W_pair := hUopen.preimage hπSm.continuous
    have hKL_sub : Kθ ×ˢ large ⊆ W_pair := fun ⟨θ, x⟩ ⟨hθ, hx⟩ ↦
      hUmem x (bufX.supported hx) ⟨θ, hθ⟩ P.samplingRadius ⟨P.radius_pos.le, le_rfl⟩
    obtain ⟨bufP⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
      (Kθ ×ˢ large) W_pair ((isCompact_univ_pi fun j ↦ compactK (P.arity j)).prod bufX.compact) hWopen hKL_sub
    have hShapeOn : ContDiffOn ℝ ∞ (fun q : Θ × X ↦
        (P.original a).angular.physicalShape (P.original a).offset q.2 (P.samplingRadius • read a q.1)) W_pair :=
      hUsmooth.comp hπSm.contDiffOn (fun _ h ↦ h)
    have hCutShape : ContDiff ℝ ∞ (fun q : Θ × X ↦
        bufP.cutoff q • (P.original a).angular.physicalShape (P.original a).offset q.2
          (P.samplingRadius • read a q.1)) :=
      ground_cut_extension W_pair hWopen _ hShapeOn bufP.cutoff bufP.smooth bufP.supported
    let rawShape : Θ × (ℝ × X) → BroadShape n := fun w' ↦
      bufP.cutoff (w'.1, w'.2.2) •
        (P.original a).angular.physicalShape (P.original a).offset w'.2.2 (P.samplingRadius • read a w'.1)
    have hRawShapeSm : ContDiff ℝ ∞ rawShape :=
      hCutShape.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
    let raw : Θ × (ℝ × X) → PolynomialMark (Fin (G.menu a).size) n (criticalDim n) :=
      fun w' ↦ nativeSheetEntry (G.menu a).size w'.2.1 (rawShape w')
    have hRawSm : PolynomialMarkSmooth raw :=
      ⟨contDiff_fst.comp contDiff_snd, contDiff_const, hRawShapeSm.fst, hRawShapeSm.snd.fst,
        hRawShapeSm.snd.snd.fst, fun _ ↦ hRawShapeSm.snd.snd.snd.fst, fun _ ↦ hRawShapeSm.snd.snd.snd.snd⟩
    have hRawMarks : ∀ z ∈ (Prod.snd : ℝ × X → X) ⁻¹' D₀.domain, ∀ θ : Kθ,
        raw (θ.val, z) = (G.menu a).mark θ z := by
      intro z hz θ
      have hzLarge : z.2 ∈ large := interior_subset (hLargeThick (subset_closure hz))
      have hbuf1 : bufP.cutoff (θ.val, z.2) = 1 := bufP.plateau (bufP.includes ⟨θ.property, hzLarge⟩)
      have hgate1 : gate z.2 = 1 := hGateOne z.2 (subset_closure hz)
      have hraw1 : raw (θ.val, z) = nativeSheetEntry (G.menu a).size z.1
          ((P.original a).angular.physicalShape (P.original a).offset z.2 (P.samplingRadius • read a θ.val)) := by
        simp only [raw, rawShape, hbuf1, one_smul]
      rw [hraw1]
      generalize hM : G.menu a = M_cur at hGmenuAt ⊢
      have hMeq : M_cur = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
          P.openWindow ((P.original a).offsetSmooth) Kθ (read a) P.samplingRadius (hInsideGuard a)
          gate hGateSm hGateSupp := hM ▸ hGmenuAt a
      subst hMeq
      let v_sh := (P.original a).angular.physicalShape (P.original a).offset z.2 (P.samplingRadius • read a θ.val)
      change nativeSheetEntry 1 z.1 v_sh =
        (⟨z.1, 1, (gate z.2 • v_sh).1, (gate z.2 • v_sh).2.1, (gate z.2 • v_sh).2.2.1,
          fun _ ↦ (gate z.2 • v_sh).2.2.2.1, fun _ ↦ (gate z.2 • v_sh).2.2.2.2⟩ :
            PolynomialMark (Fin 1) n (criticalDim n))
      simp only [nativeSheetEntry, hgate1, one_smul]
    have hRawDef : ∀ p ∈ Kθ, ∀ x ∈ large, ∀ y : X, y ≠ 0 → 0 < (raw (p, (0, x))).damping y y := by
      intro p hp x hx y hy
      have hbuf1 : bufP.cutoff (p, x) = 1 := bufP.plateau (bufP.includes ⟨hp, hx⟩)
      have hdamp := (hPoly x (bufX.supported hx) a P.samplingRadius ⟨P.radius_pos.le, le_rfl⟩
        ⟨p a, hp a (mem_univ a)⟩).1 y
      have hpos : 0 < c * ‖y‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hy))
      change 0 < (rawShape (p, (0, x))).2.1 y y
      have hrawEq : rawShape (p, (0, x)) =
          (P.original a).angular.physicalShape (P.original a).offset x (P.samplingRadius • p a) := by
        simp only [rawShape, hbuf1, one_smul]; rfl
      rw [hrawEq]
      exact hpos.trans_le hdamp
    have hRawGerm : ∀ θ ∈ Kθ, ∀ x ∈ large, ∀ d₁ : ℝ,
        raw =ᶠ[𝓝 (θ, (d₁, x))] fun w' ↦ nativeSheetEntry (G.menu a).size w'.2.1
          ((P.original a).angular.physicalShape (P.original a).offset w'.2.2 (P.samplingRadius • read a w'.1)) := by
      intro θ hθ x hx d₁
      have hmem : (θ, (d₁, x)) ∈ {w' : Θ × (ℝ × X) | (w'.1, w'.2.2) ∈ bufP.body} :=
        bufP.includes ⟨hθ, hx⟩
      have hopen : IsOpen {w' : Θ × (ℝ × X) | (w'.1, w'.2.2) ∈ bufP.body} :=
        bufP.openBody.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      filter_upwards [hopen.mem_nhds hmem] with w' hw'
      simp only [raw, rawShape, bufP.plateau hw', one_smul]
    refine ⟨{
      buffer := (Prod.snd : ℝ × X → X) ⁻¹' D₀.domain
      openBuffer := D₀.openDomain.preimage continuous_snd
      centers := fun _ hz ↦ hz
      inside := fun _ hz ↦ hz
      placed := fun _ hz ↦ (G.plan a).tube.centers (by rw [(hGspecs a).2.2.2.1]; exact subset_closure hz)
      raw := raw
      smooth := hRawSm
      marks := hRawMarks
      density := fun _ ↦ (dens a : ℝ)
      smoothDensity := contDiff_const
      certified := fun z _ θ ↦ by
        rw [(hGspecs a).2.2.2.2.2.2.1, (hGspecs a).2.2.2.2.2.2.2]
        simp [SpatialGaussianFamily.unitIntensity]
        rfl
      compactCenters := large
      compact := bufX.compact
      contains := subset_closure.trans (hLargeThick.trans interior_subset)
      definite := hRawDef }, hLargeThick, rfl, rfl, bufX.supported, hRawGerm⟩
  choose unit hUnitThick hUnitBuf hUnitDens hUnitSubW hUnitGerm using hUnitAll
  exact ⟨unit, hUnitThick, hUnitBuf, hUnitDens, hUnitSubW, hUnitGerm⟩

/-- Identify the actual measured slot before solving any visit. The selected
product angle gives both its exact covector and both of its ground columns. -/
private theorem single_room_native_mark_at
    {stage kFrame : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (c freq right : ℝ)
    (site : Site) (u d : Pos) (i : idx) (center : X)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (h24_sub_win : ball center (24 * (u : ℝ)) ⊆ P.window)
    (hPoly : ∀ z ∈ P.window, ∀ a : Fin P.count, ∀ t₀ ∈ Icc (0 : ℝ) P.samplingRadius, ∀ θ : K₀ (P.arity a),
      let sh := (P.original a).angular.physicalShape (P.original a).offset z (t₀ • θ.val)
      (∀ y : X, c * ‖y‖ ^ 2 ≤ sh.2.1 y y) ∧ ‖sh‖ ≤ freq)
    (hRight : ∀ a, ∀ z ∈ P.window, ∀ θ : K₀ (P.arity a),
      ‖(P.original a).angular.right (z, (P.original a).offset z + P.samplingRadius • θ.val)‖ ≤ right)
    (D₀ : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hD₀_dom : D₀.domain = ball center (24 * (u : ℝ)))
    (A_cov : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (G : SpatialGaussianFamily (site := site) (i := i) A_cov (Fin P.count))
    (gate : X → ℝ) (hGateSm : ContDiff ℝ ∞ gate) (hGateSupp : tsupport gate ⊆ P.window)
    (hGateOne : ∀ z ∈ closure D₀.domain, gate z = 1)
    (hInsideGuard : ∀ a : Fin P.count, ∀ x ∈ P.window, ∀ θ : (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)),
      (x, (P.original a).offset x + P.samplingRadius • (ContinuousLinearMap.proj (R := ℝ) a) θ.val) ∈
        (P.original a).angular.guard)
    (hGmenuAt : ∀ a : Fin P.count,
      G.menu a = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
        P.openWindow ((P.original a).offsetSmooth) (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))
        (ContinuousLinearMap.proj (R := ℝ) a) P.samplingRadius (hInsideGuard a)
        gate hGateSm hGateSupp)
    (a : Fin P.count) (z : X) (hz4 : z ∈ closedBall center (4 * (u : ℝ)))
    (θ : (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))) :
    let mk := singleHistoryMark ((G.menu a).mark θ ((d:ℝ),z)) (by rw [hGmenuAt a]; rfl)
    let pt := (z,(P.original a).offset z+P.samplingRadius • θ.val a)
    let H := (P.original a).angular.hessian pt
    let β := (P.original a).angular.right pt
    broadEntries 0 mk = (P.original a).angular.physicalShape (P.original a).offset z (P.samplingRadius • θ.val a) ∧
    (∀ y, c*‖y‖^2 ≤ mk.damping y y) ∧ ‖broadEntries 0 mk‖≤freq ∧
    mk.frequency=(P.original a).frequency pt ∧
    mk.damping=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM ∧
    mk.chirp=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM ∧
    ‖β‖≤right ∧
    mk.realCoeff 0=N.groundVector z mk.frequency (β 0) ∧
    mk.imagCoeff 0=N.groundVector z mk.frequency (β 1) ∧
    H.transpose=H ∧ (phaseImaginaryWeight H).PosDef ∧
    ‖mk.damping‖≤freq ∧ ‖mk.chirp‖≤freq := by
  intro mk pt H β
  let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
  let Kθ : Set Θ := univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)
  let read : ∀ j : Fin P.count, Θ →L[ℝ] NativeMarkSource 96 (P.arity j) :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) j
  have hu : 0 < (u : ℝ) := u.property
  have hzD₀ : z ∈ D₀.domain := by
    rw [hD₀_dom]; exact closedBall_subset_ball (by linarith only [hu]) hz4
  have hzWin : z ∈ P.window := h24_sub_win (by rwa [← hD₀_dom])
  have hentry := ((P.original a).angular).physical_native_entry ((P.original a).offset) P.window
    P.openWindow ((P.original a).offsetSmooth) Kθ (read a) P.samplingRadius (hInsideGuard a)
    gate hGateSm hGateSupp z hzWin (hGateOne z (subset_closure hzD₀)) θ (d : ℝ)
  have hmkEq : mk = ((P.original a).angular.physicalNativeMenu ((P.original a).offset) P.window
      P.openWindow ((P.original a).offsetSmooth) Kθ (read a) P.samplingRadius (hInsideGuard a)
      gate hGateSm hGateSupp).mark θ ((d : ℝ), z) := by
    dsimp only [mk]
    generalize_proofs hs1
    revert hs1
    rw [hGmenuAt a]
    intro hs1
    rfl
  have hptIn := hInsideGuard a z hzWin θ
  have hphys := (P.original a).angular.physical _ hptIn
  have hpolyAt := hPoly z hzWin a P.samplingRadius ⟨P.radius_pos.le, le_rfl⟩
    ⟨θ.val a, θ.property a (mem_univ a)⟩
  have hdampEq : mk.damping = markHessianForm ((P.original a).angular.hessian
      (z, (P.original a).offset z + P.samplingRadius • read a θ.val))
      (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM := by
    rw [hmkEq]; exact hentry.2.2.2.1
  have hchirpEq : mk.chirp = markHessianForm ((P.original a).angular.hessian
      (z, (P.original a).offset z + P.samplingRadius • read a θ.val))
      (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM := by
    rw [hmkEq]; exact hentry.2.2.2.2.1
  have hbe : broadEntries 0 mk =
      (P.original a).angular.physicalShape (P.original a).offset z (P.samplingRadius • θ.val a) := by
    rw [hmkEq]
    simp only [broadEntries, NativeAngularField.physicalShape, hentry.2.2.1, hentry.2.2.2.1,
      hentry.2.2.2.2.1, hentry.2.2.2.2.2.1, hentry.2.2.2.2.2.2.1]
    rfl
  have hbroadLe : ‖broadEntries 0 mk‖ ≤ freq := by
    rw [hbe]
    exact hpolyAt.2
  have hdampLo : ∀ y, c * ‖y‖ ^ 2 ≤ mk.damping y y := by
    intro y; rw [hdampEq]; exact hpolyAt.1 y
  have hQimNorm : ‖mk.damping‖ ≤ freq := by
    have h2 := hbroadLe; simp only [broadEntries, Prod.norm_def, max_le_iff] at h2; exact h2.2.1
  have hQreNorm : ‖mk.chirp‖ ≤ freq := by
    have h2 := hbroadLe; simp only [broadEntries, Prod.norm_def, max_le_iff] at h2; exact h2.2.2.1
  have hβbd : ‖β‖≤right := hRight a z hzWin ⟨θ.val a,θ.property a (mem_univ a)⟩
  refine ⟨hbe,hdampLo,hbroadLe,?_,hdampEq,hchirpEq,hβbd,?_,?_,hphys.2.2.1,hphys.2.2.2.2.1,
    hQimNorm,hQreNorm⟩
  · rw [hmkEq]
    exact hentry.2.2.1
  · rw [hmkEq]
    exact hentry.2.2.2.2.2.1
  · rw [hmkEq]
    exact hentry.2.2.2.2.2.2.1

/-- Helper (Part 2 of per-room assembly): verifies the pointwise broad-mark + `ℓ = 0` Gaussian seed profile
certificate at one active lattice point `(a, j, l)`. -/
private theorem single_room_broad_at
    {stage kFrame needProf : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (c freq right initialProf : ℝ)
    (site : Site) (u d : Pos) (i : idx) (center : X)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (h24_sub_win : ball center (24 * (u : ℝ)) ⊆ P.window)
    (hPoly : ∀ z ∈ P.window, ∀ a : Fin P.count, ∀ t₀ ∈ Icc (0 : ℝ) P.samplingRadius, ∀ θ : K₀ (P.arity a),
      let sh := (P.original a).angular.physicalShape (P.original a).offset z (t₀ • θ.val)
      (∀ y : X, c * ‖y‖ ^ 2 ≤ sh.2.1 y y) ∧ ‖sh‖ ≤ freq)
    (hRight : ∀ a, ∀ z ∈ P.window, ∀ θ : K₀ (P.arity a),
      ‖(P.original a).angular.right (z, (P.original a).offset z + P.samplingRadius • θ.val)‖ ≤ right)
    (D₀ : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hD₀_dom : D₀.domain = ball center (24 * (u : ℝ)))
    (A_cov : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (G : SpatialGaussianFamily (site := site) (i := i) A_cov (Fin P.count))
    (gate : X → ℝ) (hGateSm : ContDiff ℝ ∞ gate) (hGateSupp : tsupport gate ⊆ P.window)
    (hGateOne : ∀ z ∈ closure D₀.domain, gate z = 1)
    (hInsideGuard : ∀ a : Fin P.count, ∀ x ∈ P.window, ∀ θ : (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)),
      (x, (P.original a).offset x + P.samplingRadius • (ContinuousLinearMap.proj (R := ℝ) a) θ.val) ∈
        (P.original a).angular.guard)
    (hGmenuAt : ∀ a : Fin P.count,
      G.menu a = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
        P.openWindow ((P.original a).offsetSmooth) (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))
        (ContinuousLinearMap.proj (R := ℝ) a) P.samplingRadius (hInsideGuard a)
        gate hGateSm hGateSupp)
    (hInitProf : ∀ (H : Matrix (Fin n) (Fin n) ℂ),
      H.transpose = H → (phaseImaginaryWeight H).PosDef →
      let std := EuclideanSpace.equiv (Fin n) ℝ
      let Q_im := markHessianForm H std Complex.imCLM
      let Q_re := markHessianForm H std Complex.reCLM
      (∀ y : X, c * ‖y‖ ^ 2 ≤ Q_im y y) → ‖Q_im‖ ≤ freq → ‖Q_re‖ ≤ freq →
      ∀ (d₀ : Pos),
        ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
          D₁ 0 = 0 ∧
          (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
            (physicalSchwartzChirp 2 0 Q_re y * (Real.exp (-Q_im y y) : ℂ))) ∧
          ∀ (p' : Fin 1), ∀ w' ≤ needProf,
            RegisteredProfileCosts needProf w' (A₁ p'.val) (D₁ p'.val) (a₁ p'.val) (b₁ p'.val)
              ((1 : ℝ) * site.amplitude ^ (-par.η) * ((d₀ : ℝ) ^ 3 *
                registeredFineValues (fun _ : Fin 1 ↦ (0 : ℝ)) site.amplitude par.η
                  (7 * (blockExponent stage / 5120)) initialProf p'.val)))
    (a : Fin P.count) (z : X) (hz4 : z ∈ closedBall center (4 * (u : ℝ)))
    (θ : (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))) :
    let h := site.amplitude
    let vals := registeredFineValues (fun _ : Fin 1 ↦ (0 : ℝ)) h par.η
      (7 * (blockExponent stage / 5120)) initialProf
    let mk := singleHistoryMark ((G.menu a).mark θ ((d : ℝ), z)) (by rw [hGmenuAt a]; rfl)
    broadEntries 0 mk =
      (P.original a).angular.physicalShape (P.original a).offset z (P.samplingRadius • θ.val a) ∧
    (∀ y, c * ‖y‖ ^ 2 ≤ mk.damping y y) ∧ ‖broadEntries 0 mk‖ ≤ freq ∧
    ∃ β : Fin 2 → StrongDual ℝ X, ‖β‖ ≤ right ∧
      mk.realCoeff 0 = N.groundVector z mk.frequency (β 0) ∧
      mk.imagCoeff 0 = N.groundVector z mk.frequency (β 1) ∧
      ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
        (β = (P.original a).angular.right
          (z,(P.original a).offset z+P.samplingRadius • θ.val a) ∧
          ‖β‖ ≤ right ∧ ∀ p' : Fin 1, ∀ w' ≤ needProf,
          RegisteredProfileCosts needProf w' (A₁ p'.val) (D₁ p'.val) (a₁ p'.val) (b₁ p'.val)
            ((1 : ℝ) * h ^ (-par.η) * ((registeredPrimaryWidth d : ℝ) ^ 3 * vals p'.val))) ∧
        D₁ 0 = 0 ∧
        (∀ y, A₁ 0 y = registeredPrimaryScale (registeredPrimaryWidth d) *
          (physicalSchwartzChirp 2 0 mk.chirp y * (Real.exp (-mk.damping y y) : ℂ))) ∧
        ∀ p' : Fin 1, ∀ w' ≤ needProf,
          RegisteredProfileCosts needProf w' (A₁ p'.val) (D₁ p'.val) (a₁ p'.val) (b₁ p'.val)
            ((1 : ℝ) * h ^ (-par.η) * ((registeredPrimaryWidth d : ℝ) ^ 3 * vals p'.val)) := by
  intro h vals mk
  let pt := (z,(P.original a).offset z+P.samplingRadius • θ.val a)
  let H := (P.original a).angular.hessian pt
  let β := (P.original a).angular.right pt
  obtain ⟨same,damp,bound,_,dampEq,chirpEq,βBound,realRead,imagRead,symmetric,positive,imBound,reBound⟩ :=
    single_room_native_mark_at par μ₀ K₀ c freq right site u d i center N P h24_sub_win hPoly hRight
      D₀ hD₀_dom A_cov G gate hGateSm hGateSupp hGateOne hInsideGuard hGmenuAt a z hz4 θ
  obtain ⟨A₁,D₁,a₁,b₁,zero,vacuum,paid⟩ :=
    hInitProf H symmetric positive (by rwa [←dampEq]) (by rwa [←dampEq]) (by rwa [←chirpEq])
      (registeredPrimaryWidth d)
  refine ⟨same,damp,bound,β,βBound,realRead,imagRead,A₁,D₁,a₁,b₁,⟨rfl,βBound,paid⟩,zero,?_,paid⟩
  intro y
  rw [dampEq,chirpEq]
  exact vacuum y

/-- The actual slot rule at each original room station, on its unmodified product law. -/
abbrev RoomStationRules {cnt : ℕ}
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (q L : ℕ) (arity : Fin cnt → ℕ) (center : X) (u step : Pos) :=
  let body := univ.pi fun a : Fin cnt ↦ K₀ (arity a)
  let law := compactMaterialHaar body (Measure.pi fun a : Fin cnt ↦ μ₀ (arity a))
  Fin cnt → ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step) →
    PositiveMomentRule (samplingProbability law)
      (polynomialMoments (polynomialMomentExponent
        (σ:=Axes ((a : Fin cnt) → NativeMarkSource 96 (arity a))) q) (coords body)) L

/-- Provenance of an occupied measured pair. The Cartesian product
point is the node at the declared sheet, physical site and slot. -/
def RoomStationRead {stage kFrame L : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (site : Site) (i : idx) (center : X) (u step d : Pos)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (node : Fin P.count →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step) →
      Fin L → ↥(univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (code : ℕ × ℕ × (Fin n → ℤ)) (f g : M → Y) : Prop :=
  ∃ (a : Fin P.count)
    (j : ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step))
    (l : Fin L),
    code = ((Fintype.equivFin (Fin P.count) a).val,l.val,j.val) ∧
    let z := physicalLatticeSite (step:ℝ) j.val
    let θ := node a j l
    let Trace := (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop
    ∃ (mk : PolynomialMark (Fin 1) n (criticalDim n)) (trace : Trace),
      broadEntries 0 mk =
        (P.original a).angular.physicalShape (P.original a).offset z (P.samplingRadius • θ.val a) ∧
      PlacedReturn (site:=site) (i:=i) N 0 (site.amplitude^par.β) (ball center (8*(u:ℝ)))
        z d mk trace f g

/-- Retained placement at the original station, with the actual starting right
column recorded in its profile trace. The visit count does not change the node. -/
def RoomStationReadAt {stage kFrame L : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (site : Site) (i : idx) (center : X) (u step d : Pos)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (node : Fin P.count →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step) →
      Fin L → ↥(univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (payload : ∀ (a : Fin P.count)
      (j : ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step))
      (l : Fin L),
      (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
    (ℓ : ℕ) (code : ℕ × ℕ × (Fin n → ℤ)) (f g : M → Y) : Prop :=
  ∃ (a : Fin P.count)
    (j : ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step))
    (l : Fin L),
    code = ((Fintype.equivFin (Fin P.count) a).val,l.val,j.val) ∧
    let z := physicalLatticeSite (step:ℝ) j.val
    let θ := node a j l
    let Trace := (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop
    ∃ (mk : PolynomialMark (Fin 1) n (criticalDim n)) (trace : Trace),
      broadEntries 0 mk =
        (P.original a).angular.physicalShape (P.original a).offset z (P.samplingRadius • θ.val a) ∧
      (∀ β A D a₁ b₁, trace β A D a₁ b₁ →
        β = (P.original a).angular.right
          (z,(P.original a).offset z+P.samplingRadius • θ.val a) ∧ payload a j l β A D a₁ b₁) ∧
      PlacedReturn (site:=site) (i:=i) N ℓ (site.amplitude^par.β) (ball center (8*(u:ℝ)))
        z d mk trace f g

theorem RoomStationReadAt.initial {stage kFrame L : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (site : Site) (i : idx) (center : X) (u step d : Pos)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (node : Fin P.count →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step) →
      Fin L → ↥(univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (payload : ∀ (a : Fin P.count)
      (j : ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u) step))
      (l : Fin L),
      (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
    (code : ℕ × ℕ × (Fin n → ℤ)) (f g : M → Y)
    (read : RoomStationReadAt par μ₀ K₀ site i center u step d N P node payload 0 code f g) :
    RoomStationRead par μ₀ K₀ site i center u step d N P node code f g := by
  unfold RoomStationReadAt at read
  unfold RoomStationRead
  obtain ⟨a,j,l,same,mk,trace,broad,_,placed⟩ := read
  exact ⟨a,j,l,same,mk,trace,broad,placed⟩

/-- Helper (Part 3 of per-room assembly): wires `G.registered_room_placements` + `hSlowEnv` on an already
constructed `(G, rule, hPosχ, hCutActive)` so the kernel checks `realize_joint_room` and
`registered_room_placements` in separate fast declarations. -/
theorem room_placements_of_paid_profiles
    {stage depth kFrame q L_slots order J_vel moments needProf ℓ : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (t : Fin depth) (grade : Fin depth → ℕ)
    (visitGrade : ℕ → ℕ)
    (hNeed8 : ∀ p, 8 * (grade t + 1) + 1 ≤ visitGrade p)
    (hVisitLe : ∀ p, visitGrade p ≤ needProf)
    (hManyMom : blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ))
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (rowFee inverseFee c freq right L α initialProf maxC slowBase C_hist : ℝ)
    (hc : 0 < c) (hinitProfNN : 0 ≤ initialProf)
    (fee solution : Fin (ℓ+1) → ℝ)
    (hFee : ∀ p, 0 ≤ fee p) (hSolution : ∀ p, 0 ≤ solution p)
    (hMaxC : solution 0 * initialProf ≤ maxC)
    (scale : Pos) (site : Site) (h1 : site.amplitude ≤ 1)
    (u : Pos) (huEq : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (i : idx) (center : X)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hStress : N.stress = stress) (hMet : N.metric = fun _ ↦ met)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (hWin : P.window = ball center (128 * (u : ℝ)))
    (hSeen : ball center (32 * (u : ℝ)) ⊆ site.obs i)
    (hRows : PurchasedNormalRowBounds N met order P.window (128 * (u : ℝ)) rowFee inverseFee)
    (h24_sub_win : ball center (24 * (u : ℝ)) ⊆ P.window)
    (hPoly : ∀ z ∈ P.window, ∀ a : Fin P.count, ∀ t₀ ∈ Icc (0 : ℝ) P.samplingRadius, ∀ θ : K₀ (P.arity a),
      let sh := (P.original a).angular.physicalShape (P.original a).offset z (t₀ • θ.val)
      (∀ y : X, c * ‖y‖ ^ 2 ≤ sh.2.1 y y) ∧ ‖sh‖ ≤ freq)
    (hRight : ∀ a, ∀ z ∈ P.window, ∀ θ : K₀ (P.arity a),
      ‖(P.original a).angular.right (z, (P.original a).offset z + P.samplingRadius • θ.val)‖ ≤ right)
    (D₀ : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hD₀_dom : D₀.domain = ball center (24 * (u : ℝ)))
    (hClosD₀ : closure D₀.domain = closedBall center (24 * (u : ℝ)))
    (A_cov : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (G : SpatialGaussianFamily (site := site) (i := i) A_cov (Fin P.count))
    (hPol : ∀ a, (G.plan a).EnergyAgreement (G.measureData a))
    (gate : X → ℝ) (hGateSm : ContDiff ℝ ∞ gate) (hGateSupp : tsupport gate ⊆ P.window)
    (hGateOne : ∀ z ∈ closure D₀.domain, gate z = 1)
    (hInsideGuard : ∀ a : Fin P.count, ∀ x ∈ P.window, ∀ θ : (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)),
      (x, (P.original a).offset x + P.samplingRadius • (ContinuousLinearMap.proj (R := ℝ) a) θ.val) ∈
        (P.original a).angular.guard)
    (hGmenuAt : ∀ a : Fin P.count,
      G.menu a = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
        P.openWindow ((P.original a).offsetSmooth) (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))
        (ContinuousLinearMap.proj (R := ℝ) a) P.samplingRadius (hInsideGuard a)
        gate hGateSm hGateSupp)
    (T : Tensor) (cut : X → ℝ)
    (hGspecs : ∀ a : Fin P.count,
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (G.plan a).cap = (d : ℝ) ∧ (G.plan a).tube.cap = 4 * (u : ℝ) ∧
      G.radius a (d : ℝ) = site.amplitude ^ par.β ∧ G.centers a = closure D₀.domain ∧
      G.offsets a = closedBall 0 1 ∧ G.transport a = ContinuousLinearEquiv.refl ℝ (StrongDual ℝ S) ∧
      G.jacobian a = (fun _ ↦ 1) ∧ G.weights a = fun _ _ ↦ productDensity μ₀ K₀ P.arity a)
    (hNarrow : bandWidth par depth site.amplitude t.succ.val * (2 / site.amplitude ^ par.β) ≤ (u : ℝ))
    (hGeoSrc :
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let O := ball center (8 * (u : ℝ))
      let Gmap := site.reference ∘ ((site.chart i).symm : X → M)
      let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E kFrame)
      let fee := ∑ j : Fin kFrame, ‖physicalNormalColumnRead N.stress j‖
      PhysicalSourceRowGeometry N.stress site.σ Gmap N.frame str O O (registeredPrimaryWidth d)
        1 order ((scale : ℝ) ^ 2 * α ^ 2) ((scale : ℝ) * max L 1) (fee * rowFee) (1 + inverseFee) 2 1)
    (hSlowEnv :
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d₀ := registeredPrimaryWidth d
      let O := ball center (8 * (u : ℝ))
      let vals := registeredFineValues fee site.amplitude par.η
        (7 * (blockExponent stage / 5120)) initialProf
      ∀ (z : X) (mark : PolynomialMark (Fin 1) n (criticalDim n))
        (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
          (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
        (u_fn v_fn : M → Y),
      z ∈ closedBall center (4 * (u : ℝ)) →
      ‖broadEntries 0 mark‖ ≤ freq →
      PlacedReturn (site := site) (i := i) N ℓ (site.amplitude ^ par.β) O z d mark trace u_fn v_fn →
      (∀ β A₁ D₁ a₁ b₁, trace β A₁ D₁ a₁ b₁ → ‖β‖ ≤ right ∧
        ∀ l : Fin (ℓ+1), ∀ j' ≤ visitGrade l.val, RegisteredProfileCosts (visitGrade l.val) j'
          (A₁ l.val) (D₁ l.val) (a₁ l.val) (b₁ l.val)
          (solution l * site.amplitude ^ (-par.η) * ((d₀ : ℝ) ^ 3 * vals l.val))) →
      0 ≤ slowBase ∧ ‖mark.frequency‖ ≤ freq ∧ O ⊆ (site.chart i).target ∧
      SlowPair J_vel d₀ z mark.frequency O (u_fn ∘ ((site.chart i).symm : X → M))
        (v_fn ∘ ((site.chart i).symm : X → M)) (slowBase * site.amplitude ^ (-par.η)))
    (rule : Fin P.count →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments
          (polynomialMomentExponent (σ := Axes ((a : Fin P.count) → NativeMarkSource 96 (P.arity a))) q)
          (coords (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))) L_slots)
    (node : Fin P.count →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin L_slots → ↥(univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (hRuleSame : ∀ a j, (rule a j).node = node a j)
    (hPosχ : ∀ z ∈ tsupport (flightWindow center u), cut z ≠ 0 → z ∈ closedBall center (4 * (u : ℝ)))
    (hCutActive :
      let h := site.amplitude
      let d : Pos := ⟨bandWidth par depth h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let step : Pos := ⟨(d : ℝ) * h ^ par.β,
        mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
      let A := G.activeRoom hPol T C_hist q step d cut
        (fun a ↦ PhysicalStencil.fromPolynomialRule q
          (coords (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))) step (flightWindow center u)
          (flight_window_compact center u) (rule a))
      ∀ pt : A.Point, cut (physicalLatticeSite (step : ℝ) (A.code pt).2.2) ≠ 0)
    (payload : ∀ (a : Fin P.count)
      (j : ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩)) (l : Fin L_slots),
      (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
    (hProfiles : ∀ (a : Fin P.count)
      (j : ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩)) (l : Fin L_slots),
      let z := physicalLatticeSite (bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β) j.val
      let θ := node a j l
      z ∈ closedBall center (4*(u:ℝ)) → cut z ≠ 0 →
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d₀ := registeredPrimaryWidth d
      let m := singleHistoryMark ((G.menu a).mark θ ((d:ℝ),z)) (by rw [hGmenuAt a]; rfl)
      let h := site.amplitude
      let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initialProf
      ∃ (A D : ℕ → SchwartzMap X ℂ) (b₁ b₂ : ℕ → SchwartzMap X (StrongDual ℝ X)),
        payload a j l ((P.original a).angular.right
          (z,(P.original a).offset z+P.samplingRadius • θ.val a)) A D b₁ b₂ ∧
        D 0 = 0 ∧ (∀ y, A 0 y = registeredPrimaryScale d₀ *
          (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) ∧
        ∀ p : Fin (ℓ+1), ∀ j ≤ visitGrade p.val,
          RegisteredProfileCosts (visitGrade p.val) j (A p.val) (D p.val) (b₁ p.val) (b₂ p.val)
            (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) :
    let h := site.amplitude
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d : ℝ) * h ^ par.β,
      mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let Cχ := (history_fine_masks n ℓ needProf).choose
    let B_vis := historyVisitBound L α rowFee inverseFee freq right Cχ
    let billT := coveredColumnCost par (grade t) kFrame stress fee solution
      initialProf L α B_vis rowFee inverseFee c (1 / 4) moments 1 hc
    let A := G.activeRoom hPol T C_hist q step d cut
      (fun a ↦ PhysicalStencil.fromPolynomialRule q
        (coords (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))) step (flightWindow center u)
        (flight_window_compact center u) (rule a))
    ∀ pt : A.Point, ∃ f g : M → Y,
      ContMDiff IM IY ∞ f ∧ ContMDiff IM IY ∞ g ∧
      tsupport f ⊆ A.body pt ∧ tsupport g ⊆ A.body pt ∧
      (let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
       let ob := site.chart i
       let O := ball center (8 * (u : ℝ))
       z ∈ closedBall center (4 * (u : ℝ)) ∧ O ⊆ ob.target ∧ 0 ≤ slowBase ∧
       ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
         SlowPair J_vel (registeredPrimaryWidth d) z ξ O
           (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (slowBase * h ^ (-par.η))) ∧
      RoomStationReadAt par μ₀ K₀ site i center u step d N P node payload ℓ (A.code pt) f g ∧
      ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
        W.realField j = A.positions.realPosition pt → W.imagField j = A.positions.imagPosition pt →
        U.realField l = f → U.imagField l = g →
        SolvedColumn.{_, _, _, 0} (W := W) (T := U) S par (grade t) order 2 maxC L α billT
          site d i j l (A.body pt) := by
  intro h d step Cχ B_vis billT A
  let Θ := (a : Fin P.count) → NativeMarkSource 96 (P.arity a)
  let Kθ : Set Θ := univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)
  let χ := flightWindow center u
  let compactχ := flight_window_compact center u
  let sites := physicalLatticeSites (tsupport χ) compactχ step
  have hu : 0 < (u : ℝ) := u.property
  let vals := registeredFineValues fee h par.η
    (7 * (blockExponent stage / 5120)) initialProf
  let trace : Fin P.count → ↥sites → Fin L_slots →
      (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop :=
    fun a j l β A₁ D₁ a₁ b₁ ↦
      let z := physicalLatticeSite (step:ℝ) j.val
      let θ := node a j l
      β = (P.original a).angular.right
        (z,(P.original a).offset z+P.samplingRadius • θ.val a) ∧
      payload a j l β A₁ D₁ a₁ b₁ ∧
      ‖β‖ ≤ right ∧
      ∀ p' : Fin (ℓ+1), ∀ w' ≤ visitGrade p'.val,
        RegisteredProfileCosts (visitGrade p'.val) w' (A₁ p'.val) (D₁ p'.val) (a₁ p'.val) (b₁ p'.val)
          (solution p' * h ^ (-par.η) * ((registeredPrimaryWidth d : ℝ) ^ 3 * vals p'.val))
  have hActiveTube (a : Fin P.count) : tsupport χ ⊆ (G.plan a).tube.centerWindow := by
    rw [flight_window_support]
    intro x hx
    exact (G.plan a).tube.centers (by
      rw [(hGspecs a).2.2.2.1, hClosD₀]
      exact closedBall_subset_closedBall (by linarith only [hu]) hx)
  have hO_sub_win : ball center (8 * (u : ℝ)) ⊆ P.window := by
    rw [hWin]; exact ball_subset_ball (by linarith only [hu])
  have hO_sub_seen : ball center (8 * (u : ℝ)) ⊆ site.obs i :=
    (ball_subset_ball (by linarith only [hu])).trans hSeen
  have hRows128 : PurchasedNormalRowBounds N met order P.window
      (33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640)) rowFee inverseFee := by
    rwa [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) = 128 * (u : ℝ) by
      rw [huEq]; ring]
  have hPlaced :=
    G.registered_room_placements hPol T C_hist q step d cut q L_slots (coords Kθ) χ compactχ
      rule node hRuleSame (fun a ↦ le_of_eq (hGspecs a).1.symm) hActiveTube
      (fun a ↦ by rw [hGmenuAt a]; rfl) (fun a ↦ by rw [hGmenuAt a]; rfl)
      (fun a ↦ by rw [hGmenuAt a]; rfl) (fun a ↦ by rw [hGmenuAt a]; rfl)
      par (grade t) order 2 maxC L α billT le_rfl (fun a ↦ (hGspecs a).2.2.1)
      needProf moments stress rowFee inverseFee freq right c hc
      fee solution initialProf hFee hSolution hinitProfNN visitGrade
      hNeed8 hVisitLe hManyMom N met hStress P.window P.inDomain
      (fun z _ ↦ congrFun hMet z) center h1 trace hMaxC le_rfl
      (by
        intro z hzχ hcutz
        rw [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm]
        exact hPosχ z hzχ hcutz)
      (by
        rw [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm]
        exact hNarrow)
      (by
        rw [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm]
        exact hO_sub_win)
      (by
        rw [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm]
        exact hO_sub_seen)
      hRows128
      (by
        rw [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm]
        exact hGeoSrc)
      (by
        intro a j l hzχ hcutz _
        let z := physicalLatticeSite (step:ℝ) j.val
        let θ := node a j l
        have inside := hPosχ z hzχ hcutz
        obtain ⟨_,damp,tuple,_,_,_,rightPaid,re,im,_,_,_,_⟩ :=
          single_room_native_mark_at par μ₀ K₀ c freq right site u d i center
            N P h24_sub_win hPoly hRight D₀ hD₀_dom A_cov G gate hGateSm hGateSupp hGateOne
            hInsideGuard hGmenuAt a z inside θ
        obtain ⟨A,D,b₁,b₂,retain,zero,lead,paid⟩ := hProfiles a j l inside hcutz
        exact ⟨damp,tuple,_,rightPaid,re,im,A,D,b₁,b₂,⟨rfl,retain,rightPaid,paid⟩,zero,lead,paid⟩)
  intro pt
  obtain ⟨f, g, hfSm, hgSm, htf, htg, ⟨a, j, l, hcode, _, _, hRet⟩, hSolved⟩ := hPlaced pt
  have hzCode : physicalLatticeSite (step : ℝ) (A.code pt).2.2 = physicalLatticeSite (step : ℝ) j.val := by
    rw [hcode]
  have hzχ : physicalLatticeSite (step : ℝ) j.val ∈ tsupport χ :=
    (mem_physicalLatticeSites (tsupport χ) compactχ step j.val).mp j.property
  have hcutz : cut (physicalLatticeSite (step : ℝ) j.val) ≠ 0 := by
    rw [← hzCode]; exact hCutActive pt
  have hz4 : physicalLatticeSite (step : ℝ) j.val ∈ closedBall center (4 * (u : ℝ)) :=
    hPosχ _ hzχ hcutz
  have hB := single_room_native_mark_at par μ₀ K₀ c freq right site u d i center
    N P h24_sub_win hPoly hRight D₀ hD₀_dom A_cov G gate hGateSm hGateSupp hGateOne hInsideGuard
    hGmenuAt a (physicalLatticeSite (step : ℝ) j.val) hz4 (node a j l)
  have hRet' : PlacedReturn (site := site) (i := i) N ℓ (h ^ par.β) (ball center (8 * (u : ℝ)))
      (physicalLatticeSite (step : ℝ) j.val) d
      (singleHistoryMark ((G.menu a).mark (node a j l) ((d : ℝ), physicalLatticeSite (step : ℝ) j.val))
        (by rw [hGmenuAt a]; rfl))
      (trace a j l) f g := by
    rwa [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm] at hRet
  obtain ⟨hsbNN, hξle, hOsub, hSlow⟩ :=
    hSlowEnv (physicalLatticeSite (step : ℝ) j.val) _ (trace a j l) f g hz4 hB.2.2.1 hRet'
      (fun β A₁ D₁ a₁ b₁ ht ↦ ht.2.2)
  refine ⟨f, g, hfSm, hgSm, htf, htg, ?_, ⟨a,j,l,hcode,_,_,hB.1,(fun _ _ _ _ _ ht => ⟨ht.1,ht.2.1⟩),hRet'⟩, hSolved⟩
  rw [hzCode]
  exact ⟨hz4, hOsub, hsbNN, _, hξle, hSlow⟩

set_option maxHeartbeats 1200000 in
/-- Helper (Part 2b of per-room assembly): isolates `realize_joint_room` on abstract `(D₀, A_cov, G, unit, geo, rule, node)`
so the kernel checks `realize_joint_room` and `registered_room_placements` independently in seconds. -/
private theorem single_room_realize_of_family
    {stage depth N₀ kFrame count arityCap q cap L_slots order material angularOrder : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (hdepth : 0 < depth) (hEnough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (t : Fin depth) (grade : Fin depth → ℕ) (before : ℕ)
    (hSuff : max (grade t + q + n + 1) (N₀ + 3) + q ≤ before)
    (hHigh : N₀ + 3 ≤ order)
    (hMat : max (grade t + q + n + 1) (N₀ + 3) + q ≤ material)
    (hAngOrd : grade t + q + n + 1 ≤ angularOrder)
    (rowFee inverseFee cutFeeN cutFeeJ targetFee initialT floor R₀ mass total atom : ℝ)
    (c freq angular spatial₀ Rad : ℝ)
    (hinvNN : 0 ≤ inverseFee) (hc : 0 < c) (hft : targetFee ≤ initialT)
    (site : Site) (hSameAtlas : site.atlas = atlas) (hSameWin : site.window = win.window)
    (h1 : site.amplitude ≤ 1)
    (u : Pos) (huEq : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (i : idx) (center : X)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hStress : N.stress = stress) (hMet : N.metric = fun _ ↦ met)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (hCnt : P.count ≤ count) (hArity : ∀ a, P.arity a ≤ arityCap)
    (hSamp : P.samplingRadius ≤ Rad * site.amplitude ^ par.β)
    (hPoly : ∀ z ∈ P.window, ∀ a : Fin P.count, ∀ t₀ ∈ Icc (0 : ℝ) P.samplingRadius, ∀ θ : K₀ (P.arity a),
      let sh := (P.original a).angular.physicalShape (P.original a).offset z (t₀ • θ.val)
      (∀ y : X, c * ‖y‖ ^ 2 ≤ sh.2.1 y y) ∧ ‖sh‖ ≤ freq)
    (hFroz : ∀ a : Fin P.count, ∀ z ∈ P.window, ∀ θ : K₀ (P.arity a),
      ∀ t₀ ∈ Icc (0 : ℝ) P.samplingRadius, ∀ j ≤ angularOrder,
        ‖iteratedFDeriv ℝ j ((P.original a).angular.physicalShape (P.original a).offset z) (t₀ • θ.val)‖ ≤ angular)
    (hJoint : ∀ a : Fin P.count,
      let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
      let Kθ : Set Θ := univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)
      WeightedJetBound material u {p : Θ × (ℝ × X) | p.1 ∈ Kθ ∧ p.2.2 ∈ ball center (24 * (u : ℝ))}
        (fun p : Θ × (ℝ × X) ↦
          (P.original a).angular.physicalShape (P.original a).offset p.2.2 (P.samplingRadius • p.1 a)) spatial₀)
    (mask : M → ℝ) (cut : X → ℝ)
    (hMaskSm : ContMDiff IM 𝓘(ℝ, ℝ) ∞ mask)
    (hCutEq : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (hCutSm : ContDiff ℝ ∞ cut) (hCutRng : ∀ x, cut x ∈ Icc (0 : ℝ) 1)
    (hMaskSub : tsupport mask ⊆ (site.chart i).source ∩ (site.chart i) ⁻¹' closedBall center (4 * (u : ℝ)))
    (hJetN : WeightedJetBound (N₀ + 3) u univ cut cutFeeN)
    (hJetJ : WeightedJetBound (grade t + 1) u univ cut cutFeeJ)
    (hLle : L_slots ≤ cap)
    (hPrepared : PreparedLayout.{uIdx, 0} (M := M) (S := S) μ₀ K₀ par depth count arityCap q mass
      c hc (grade t) N₀ q stress initialT floor R₀ angular (max 1 spatial₀) Rad cutFeeJ total atom)
    (hScales :
      let h := site.amplitude
      let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let w : Pos := ⟨bandWidth par depth h t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d : Pos := ⟨bandWidth par depth h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let m := max (grade t + q + n + 1) (N₀ + 3)
      let ratio := historyPurchaseRatio stress q m count c (max 1 spatial₀) R₀ mass initialT floor hc
      h ^ par.β ∈ Ioc (0 : ℝ) 1 ∧ (d : ℝ) ≤ w ∧ (w : ℝ) ≤ v ∧ (v : ℝ) ≤ 1 ∧ (v : ℝ) ≤ u ∧
      (w : ℝ) ≤ u ∧ (d : ℝ) * (2 / h ^ par.β) ≤ (u : ℝ) ∧ (d : ℝ) / h ^ par.β ≤ (u : ℝ) ∧
      (d : ℝ) / (w : ℝ) ≤ ratio)
    (T : Tensor)
    (hPriced : Priced site T before ⟨bandWidth par depth site.amplitude t.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ targetFee)
    (D₀ : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hD₀_stress : D₀.stress = stress) (hD₀_met : ∀ z ∈ D₀.domain, D₀.metric z = met)
    (hD₀_dom : D₀.domain = ball center (24 * (u : ℝ)))
    (hD₀_supp : D₀.support = closedBall center (8 * (u : ℝ)))
    (hD₀_seen : D₀.domain ⊆ site.obs i)
    (hD₀_source : D₀.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (hD₀_compact : IsCompact (closure D₀.domain))
    (hD₀_inside : closure D₀.domain ⊆ (site.chart i).target)
    (hD₀_rows : PurchasedNormalRowBounds D₀ met order D₀.domain (128 * (u : ℝ)) rowFee inverseFee)
    (A_cov : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (hPlateau : ∀ (z : D₀.domain) b, (A_cov z).mask b ≠ 0 → (A_cov z).guard b = 1)
    (hGuard : ∀ (z : D₀.domain) b, ((A_cov z).guard b) ^ 2 ≤ 1)
    (hPosWt : ∀ (z : D₀.domain) b j, ((A_cov z).menu b).positiveWeight j ∈ Icc floor (count : ℝ))
    (G : SpatialGaussianFamily (site := site) (i := i) A_cov (Fin P.count))
    (hPol : ∀ a, (G.plan a).EnergyAgreement (G.measureData a))
    (hGlaw₀ : G.law₀ = compactMaterialHaar (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a))
      (Measure.pi fun a : Fin P.count ↦ μ₀ (P.arity a)))
    (gate : X → ℝ) (hGateSm : ContDiff ℝ ∞ gate) (hGateSupp : tsupport gate ⊆ P.window)
    (hInsideGuard : ∀ a : Fin P.count, ∀ x ∈ P.window, ∀ θ : (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)),
      (x, (P.original a).offset x + P.samplingRadius • (ContinuousLinearMap.proj (R := ℝ) a) θ.val) ∈
        (P.original a).angular.guard)
    (hGmenuAt : ∀ a : Fin P.count,
      G.menu a = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
        P.openWindow ((P.original a).offsetSmooth) (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))
        (ContinuousLinearMap.proj (R := ℝ) a) P.samplingRadius (hInsideGuard a)
        gate hGateSm hGateSupp)
    (hGspecs : ∀ a : Fin P.count,
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (G.plan a).cap = (d : ℝ) ∧ (G.plan a).tube.cap = 4 * (u : ℝ) ∧
      G.radius a (d : ℝ) = site.amplitude ^ par.β ∧ G.centers a = closure D₀.domain ∧
      G.offsets a = closedBall 0 1 ∧ G.transport a = ContinuousLinearEquiv.refl ℝ (StrongDual ℝ S) ∧
      G.jacobian a = (fun _ ↦ 1) ∧ G.weights a = fun _ _ ↦ productDensity μ₀ K₀ P.arity a)
    (unit : ∀ a : Fin P.count, G.Coefficients a SpatialGaussianFamily.unitIntensity)
    (hUnitThick : ∀ a, closure D₀.domain ⊆ interior (unit a).compactCenters)
    (hUnitBuf : ∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' D₀.domain)
    (hUnitDens : ∀ a, (unit a).density = (fun _ ↦ (productDensity μ₀ K₀ P.arity a : ℝ)))
    (hUnitSubW : ∀ a, (unit a).compactCenters ⊆ P.window)
    (hUnitGerm : ∀ a, ∀ θ ∈ (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)),
      ∀ x ∈ (unit a).compactCenters, ∀ d₁ : ℝ,
        (unit a).raw =ᶠ[𝓝 (θ, (d₁, x))] fun w' ↦ nativeSheetEntry (G.menu a).size w'.2.1
          ((P.original a).angular.physicalShape (P.original a).offset w'.2.2
            (P.samplingRadius • (ContinuousLinearMap.proj (R := ℝ) a) w'.1)))
    (geo : ∀ a : Fin P.count, G.SelectedLabelGeometry a)
    (hGeoJets : ∀ a : Fin P.count,
      let w : Pos := ⟨bandWidth par depth site.amplitude t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ForcingJet (max (grade t + q + n + 1) (N₀ + 3) + q) w D₀.domain D₀.domain (geo a).offset R₀ ∧
        ForcingJet (max (grade t + q + n + 1) (N₀ + 3) + q) w D₀.domain D₀.domain (geo a).response R₀)
    (rule : Fin P.count →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      PositiveMomentRule (samplingProbability G.law₀)
        (polynomialMoments
          (polynomialMomentExponent (σ := Axes ((a : Fin P.count) → NativeMarkSource 96 (P.arity a))) q)
          (coords (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))) L_slots)
    (node : Fin P.count →
      ↥(physicalLatticeSites (tsupport (flightWindow center u)) (flight_window_compact center u)
        ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude ^ par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩) →
      Fin L_slots → ↥(univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (hRuleSame : ∀ a j, (rule a j).node = node a j) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d : ℝ) * h ^ par.β,
      mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (grade t + q + n + 1) (N₀ + 3)
    let C_hist := historyPurchaseBase stress R₀ initialT floor
    let fees_hist := historyPurchaseFee stress q m count c (max 1 spatial₀) R₀ mass initialT floor hc
    let errorT := bandContinuumFee stress c (max 1 spatial₀) R₀ mass C_hist hc fees_hist q
      (grade t) q count cutFeeJ + (count : ℝ) * (mass * total)
    let normalT := jointNormalCost stress atlas win kFrame N₀ (grade t) q q count c (max 1 spatial₀)
      R₀ mass initialT floor hc rowFee inverseFee cutFeeN
    let A := G.activeRoom hPol T C_hist q step d cut
      (fun a ↦ PhysicalStencil.fromPolynomialRule q
        (coords (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))) step (flightWindow center u)
        (flight_window_compact center u) (rule a))
    (∀ z ∈ tsupport (flightWindow center u), cut z ≠ 0 → z ∈ closedBall center (4 * (u : ℝ))) ∧
    (∀ pt : A.Point, cut (physicalLatticeSite (step : ℝ) (A.code pt).2.2) ≠ 0) ∧
    ∃ P_plan : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
      P_plan.owner = i ∧ P_plan.mask = mask ∧
      P_plan.region = (site.chart i).symm '' closedBall center (8 * (u : ℝ)) ∧
      (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P_plan.price ≤ |normalT| * h ^ (-par.η) ∧
      (∀ (H : ℕ) (cutH : ℝ), max N₀ H+3 ≤ q → H+3 ≤ order →
        WeightedJetBound (H+3) u univ cut cutH →
        let fine : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∃ src : SourcePrices P_plan.fitted (H+2) fine,
          (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice P_plan.fitted ≤
            |jointNormalCost stress atlas win kFrame H (grade t) q q count c (max 1 spatial₀)
              R₀ mass initialT floor hc rowFee inverseFee cutH|) ∧
      (Injective A.code ∧ ∀ pt : A.Point, (A.code pt).1 < count ∧ (A.code pt).2.1 < cap) ∧
      (∀ pt : A.Point,
        let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
        A.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom) ∧
        IsClosed (A.body pt) ∧ A.body pt ⊆ P_plan.region ∧
        tsupport (A.positions.realPosition pt) ⊆ A.body pt ∧
        tsupport (A.positions.imagPosition pt) ⊆ A.body pt ∧
        ∀ x ∈ A.body pt, ‖site.chart P_plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
      ForcingJet (grade t) d P_plan.chart.domain P_plan.chart.support
        (P_plan.nominal - A.reading (site.chart P_plan.owner))
        (errorT * h ^ (3 * blockExponent stage / 8192)) := by
  intro h v d step m C_hist fees_hist errorT normalT A
  let Θ := (a : Fin P.count) → NativeMarkSource 96 (P.arity a)
  let Kθ : Set Θ := univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)
  let μ_pi : Measure Θ := Measure.pi fun a : Fin P.count ↦ μ₀ (P.arity a)
  let dens : Fin P.count → ℝ≥0 := productDensity μ₀ K₀ P.arity
  let read : ∀ a : Fin P.count, Θ →L[ℝ] NativeMarkSource 96 (P.arity a) :=
    fun a ↦ ContinuousLinearMap.proj (R := ℝ) a
  have hu : 0 < (u : ℝ) := u.property
  obtain ⟨hLawMass, hLawAtom, hDensSpec, priceJ, hPriceMem, hDraw⟩ :=
    hPrepared P.count hCnt P.arity hArity
  have hGermNat (a : Fin P.count) (x : X) (hx : x ∈ (unit a).compactCenters) (θ : Kθ) (d₁ : ℝ) :
      (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
        fun w' ↦ nativeSheetEntry (G.menu a).size w'.2.1
          ((P.original a).angular.physicalShape (P.original a).offset w'.2.2 (P.samplingRadius • read a w'.1)) :=
    hUnitGerm a θ.val θ.property x hx d₁
  have hFrozenBound (a : Fin P.count) (x : X) (hx : x ∈ (unit a).compactCenters) (θ : Kθ)
      (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 P.samplingRadius) (j : ℕ) (hj : j ≤ grade t + q + n + 1) :
      ‖iteratedFDeriv ℝ j ((P.original a).angular.physicalShape (P.original a).offset x)
        (t₀ • read a θ.val)‖ ≤ angular :=
    hFroz a x (hUnitSubW a hx) ⟨θ.val a, θ.property a (mem_univ a)⟩ t₀ ht₀ j (hj.trans hAngOrd)
  have hDampBound (a : Fin P.count) (x : X) (hx : x ∈ (unit a).compactCenters) (θ : Kθ)
      (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 P.samplingRadius) (y : X) :
      c * ‖y‖ ^ 2 ≤ ((P.original a).angular.physicalShape (P.original a).offset x (t₀ • read a θ.val)).2.1 y y :=
    (hPoly x (hUnitSubW a hx) a t₀ ht₀ ⟨θ.val a, θ.property a (mem_univ a)⟩).1 y
  have hSpatialJet (a : Fin P.count) :
      WeightedJetBound (m + q) ⟨bandWidth par depth h t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        {w' : Θ × (ℝ × X) | w'.1 ∈ Kθ ∧ w'.2.2 ∈ D₀.domain}
        (flightRawShape (⟨0, by rw [hGmenuAt a]; exact Nat.zero_lt_one⟩ : Fin (G.menu a).size) (unit a).raw)
        (max 1 spatial₀) := by
    have hJ0 := weightedJetBound_mono hMat hScales.2.2.2.2.2.1 Subset.rfl (le_max_right 1 spatial₀) (hJoint a)
    refine ⟨hJ0.1, fun j hj w' hw' ↦ ?_⟩
    have hgerm : flightRawShape (⟨0, by rw [hGmenuAt a]; exact Nat.zero_lt_one⟩ : Fin (G.menu a).size) (unit a).raw =ᶠ[𝓝 w']
        fun p : Θ × (ℝ × X) ↦
          (P.original a).angular.physicalShape (P.original a).offset p.2.2 (P.samplingRadius • p.1 a) := by
      have hxC : w'.2.2 ∈ (unit a).compactCenters := interior_subset (hUnitThick a (subset_closure hw'.2))
      filter_upwards [hUnitGerm a w'.1 hw'.1 w'.2.2 hxC w'.2.1] with p hp
      dsimp only [flightRawShape]
      rw [hp]
      rfl
    rw [(hgerm.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hJ0.2 j hj w' ⟨hw'.1, by rw [← hD₀_dom]; exact hw'.2⟩
  have hCollar16 : closedBall center (16 * (u : ℝ)) ⊆ D₀.domain := by
    rw [hD₀_dom]; exact closedBall_subset_ball (by linarith only [hu])
  have hRealize := realize_joint_room_fine D₀ A_cov G hPol par hEnough hdepth h1 t stress hD₀_stress
    atlas win hSameAtlas hSameWin T (grade t) q q before order count cap L_slots u
    hSuff (Nat.le_succ q) hHigh (by simpa only [Fintype.card_fin] using hCnt) hLle hD₀_seen hD₀_source met hD₀_met
    rowFee inverseFee cutFeeN targetFee hinvNN c (max 1 spatial₀) R₀ mass initialT floor hc
    (hGlaw₀.symm ▸ hLawMass) hft hD₀_rows mask hMaskSm center hMaskSub hD₀_supp
    hCollar16 cut hCutEq hCutSm hJetN μ_pi hGlaw₀
    angular Rad cutFeeJ total atom priceJ hPriceMem.2 hDraw huEq hD₀_compact hD₀_inside
    hPlateau hGuard hPosWt hJetJ hCutRng
    (hGlaw₀.symm ▸ hLawAtom) hScales.2.1 hScales.2.2.1 hScales.2.2.2.1 hScales.2.2.2.2.1
    hScales.2.2.2.2.2.2.1 hScales.2.2.2.2.2.2.2.2 hPriced
    (fun a ↦ le_of_eq (hGspecs a).1.symm) P.samplingRadius P.radius_pos.le hSamp
    (fun a ↦ ⟨0, by rw [hGmenuAt a]; exact Nat.zero_lt_one⟩)
    (fun a ↦ by rw [hGmenuAt a]; rfl) (fun a ↦ by rw [hGmenuAt a]; rfl)
    (fun a ↦ by rw [hGmenuAt a]; rfl) (fun a ↦ by rw [hGmenuAt a]; rfl)
    (fun a ↦ by rw [hGmenuAt a]; rfl) (fun a ↦ (hGspecs a).2.2.1)
    unit (fun a ↦ (dens a : ℝ)) geo hUnitBuf hUnitDens (fun a ↦ (hDensSpec a).1)
    (fun a ↦ (hDensSpec a).2.1) hUnitThick (fun a ↦ (hGspecs a).2.2.2.2.2.1)
    (fun a ↦ (hGeoJets a).1) (fun a ↦ (hGeoJets a).2)
    (fun a ↦ NativeMarkSource 96 (P.arity a)) read N P.basis
    (fun a ↦ (P.original a).frequency) (fun a ↦ (P.original a).anchor)
    (fun a ↦ (P.original a).angular) (fun a ↦ (P.original a).offset) P.window
    (fun a ↦ proj_opNorm_le_one P.arity a) P.openWindow hUnitSubW
    (fun a ↦ (P.original a).offsetSmooth) hInsideGuard hGermNat hFrozenBound hDampBound hSpatialJet
    node
  obtain ⟨hPosχ, _, _, hRoomOut⟩ := hRealize
  obtain ⟨_, _, hCutActive, plan, hPlanOwner, hPlanMask, hPlanReg, hPlanPrice, hPlanBuy, hRoomCode, hRoomPts, hRoomJet⟩ :=
    hRoomOut rule hRuleSame
  rw [hD₀_supp] at hPlanReg
  exact ⟨hPosχ, hCutActive, plan, hPlanOwner, hPlanMask, hPlanReg, hPlanPrice, hPlanBuy, hRoomCode, hRoomPts, hRoomJet⟩

/-- Helper (Part 3a of per-room assembly): isolates `SpatialGaussianFamily.physical_native_family`
on `D₀ := restrictNormalChartBall N center u h24_sub_dom` and `A_cov := P.assignedCover D₀ ...`
so `P.assignedCover` and `restrictNormalChartBall` are NEVER unfolded inside downstream assembly. -/
private theorem single_room_build_family
    {stage kFrame : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k))
    (site : Site) (u : Pos) (i : idx) (center : X)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (hCollar : closedBall center (64 * (u : ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (hSign : ∀ z ∈ ball center (24 * (u : ℝ)), ∀ v : X, v ≠ 0 → ∃ a, 0 < inner ℝ (P.originalVectors z a) v)
    (h24_sub_win : ball center (24 * (u : ℝ)) ⊆ P.window)
    (gate : X → ℝ) (hGateSm : ContDiff ℝ ∞ gate) (hGateSupp : tsupport gate ⊆ P.window)
    (hGateOne : ∀ z ∈ closure (restrictNormalChartBall N center u (h24_sub_win.trans P.inDomain)).domain,
      gate z = 1)
    (d : Pos)
    (hBetaIoc : site.amplitude ^ par.β ∈ Ioc (0 : ℝ) 1)
    (hShort : (d : ℝ) / site.amplitude ^ par.β ≤ (u : ℝ)) :
    let D₀ := restrictNormalChartBall N center u (h24_sub_win.trans P.inDomain)
    let A_cov := P.assignedCover D₀ rfl rfl rfl rfl h24_sub_win (fun a ↦ compactK (P.arity a)) hSign
    let lab := P.assignedLabels D₀ rfl rfl rfl rfl h24_sub_win (fun a ↦ compactK (P.arity a)) hSign
    let Θ := (a : Fin P.count) → NativeMarkSource 96 (P.arity a)
    let Kθ : Set Θ := univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)
    let μ_pi : Measure Θ := Measure.pi fun a : Fin P.count ↦ μ₀ (P.arity a)
    let read : ∀ a : Fin P.count, Θ →L[ℝ] NativeMarkSource 96 (P.arity a) :=
      fun a ↦ ContinuousLinearMap.proj (R := ℝ) a
    ∃ G : SpatialGaussianFamily (site := site) (i := i) A_cov (Fin P.count),
      (∀ a, (G.plan a).EnergyAgreement (G.measureData a)) ∧
      (∀ a : Fin P.count,
        G.menu a = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
          P.openWindow ((P.original a).offsetSmooth) Kθ (read a) P.samplingRadius
          (fun x hx θ ↦ (P.original a).inside x hx ⟨θ.val a, θ.property a (mem_univ a)⟩)
          gate hGateSm hGateSupp) ∧
      G.labels = lab ∧
      G.law₀ = compactMaterialHaar Kθ μ_pi ∧
      ∀ a : Fin P.count,
        (G.plan a).cap = (d : ℝ) ∧ (G.plan a).tube.cap = 4 * (u : ℝ) ∧
        G.radius a (d : ℝ) = site.amplitude ^ par.β ∧ G.centers a = closure D₀.domain ∧
        G.offsets a = closedBall 0 1 ∧ G.transport a = ContinuousLinearEquiv.refl ℝ (StrongDual ℝ S) ∧
        G.jacobian a = (fun _ ↦ 1) ∧ G.weights a = fun _ _ ↦ productDensity μ₀ K₀ P.arity a := by
  intro D₀ A_cov lab Θ Kθ μ_pi read
  have hInsideGuard : ∀ a : Fin P.count, ∀ x ∈ P.window, ∀ θ : Kθ,
      (x, (P.original a).offset x + P.samplingRadius • read a θ.val) ∈ (P.original a).angular.guard :=
    fun a x hx θ ↦ (P.original a).inside x hx ⟨θ.val a, θ.property a (mem_univ a)⟩
  have hD₀_sub_32 : D₀.domain ⊆ ball center (32 * (u : ℝ)) :=
    ball_subset_ball (by linarith only [u.property])
  have hLawEq : ∀ (z : D₀.domain) (a : Fin P.count),
      ((A_cov z).menu (lab z a).1).law (lab z a).2 =
        (compactMaterialHaar Kθ μ_pi).withDensity (fun _ ↦ (productDensity μ₀ K₀ P.arity a : ℝ≥0∞)) :=
    fun _ _ ↦ rfl
  have hColEq : ∀ (z : D₀.domain) (a : Fin P.count) (θ : Kθ),
      let pt := (z.1, (P.original a).offset z.1 + P.samplingRadius • read a θ.val)
      let β := (P.original a).angular.right pt
      ((A_cov z).menu (lab z a).1).mark (lab z a).2 θ =
        D₀.complexColumnMark z.1 ((P.original a).frequency pt) (β 0) (β 1)
          (nativeGaussianMass (markHessianForm ((P.original a).angular.hessian pt)
            (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)) := by
    intro z a θ
    exact (P.original a).realizes z.1 (h24_sub_win z.2) ⟨θ.val a, θ.property a (mem_univ a)⟩
  obtain ⟨G, hPol, hGmenu, hGlabels, hGlaw₀, _, hGspecs⟩ :=
    SpatialGaussianFamily.physical_native_family (site := site) (i := i) (A := A_cov)
      lab μ_pi inferInstance (isCompact_univ_pi fun a ↦ compactK (P.arity a))
      (productDensity μ₀ K₀ P.arity) hLawEq (fun a ↦ (P.original a).angular)
      (fun a ↦ (P.original a).offset) read P.window P.openWindow (fun a ↦ (P.original a).offsetSmooth)
      P.samplingRadius hInsideGuard gate hGateSm hGateSupp (fun z hz ↦ hGateOne z (subset_closure hz))
      (fun _ _ ↦ rfl) hColEq center u hD₀_sub_32 hCollar d (site.amplitude ^ par.β) hBetaIoc hShort 0
  exact ⟨G, hPol, fun a ↦ congrFun hGmenu a, hGlabels, hGlaw₀, hGspecs⟩

/-- Package the two certificates before instantiating the room.
Neither a stencil, a Gaussian, nor the surrounding atlas choice occurs in the proof term. -/
private theorem zip_room_certificates
    {stage N₀ count cap order J_vel : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (site : Site) (T : Tensor)
    (grade : ℕ) (i : idx) (center : X) (mask : M → ℝ)
    (u v d step : Pos) (h normalT atom errorT initialProf L α billT freq slowBase : ℝ)
    (A : PhysicalSampleRoom.{_, 0} n M)
    (Read : (ℕ × ℕ × (Fin n → ℤ)) → (M → Y) → (M → Y) → Prop)
    (Extra : NormalPlan.{_,_,0} S site T (N₀+2) v d → Prop)
    (realized :
    ∃ P_plan : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
      P_plan.owner = i ∧ P_plan.mask = mask ∧
      P_plan.region = (site.chart i).symm '' closedBall center (8 * (u : ℝ)) ∧
      (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P_plan.price ≤ |normalT| * h ^ (-par.η) ∧
      Extra P_plan ∧
      (Injective A.code ∧ ∀ pt : A.Point, (A.code pt).1 < count ∧ (A.code pt).2.1 < cap) ∧
      (∀ pt : A.Point,
        let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
        A.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom) ∧
        IsClosed (A.body pt) ∧ A.body pt ⊆ P_plan.region ∧
        tsupport (A.positions.realPosition pt) ⊆ A.body pt ∧
        tsupport (A.positions.imagPosition pt) ⊆ A.body pt ∧
        ∀ x ∈ A.body pt, ‖site.chart P_plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
      ForcingJet grade d P_plan.chart.domain P_plan.chart.support
        (P_plan.nominal - A.reading (site.chart P_plan.owner))
        (errorT * h ^ (3 * blockExponent stage / 8192)))
    (placed :
    ∀ pt : A.Point, ∃ f g : M → Y,
      ContMDiff IM IY ∞ f ∧ ContMDiff IM IY ∞ g ∧
      tsupport f ⊆ A.body pt ∧ tsupport g ⊆ A.body pt ∧
      (let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
       let ob := site.chart i
       let O := ball center (8 * (u : ℝ))
       z ∈ closedBall center (4 * (u : ℝ)) ∧ O ⊆ ob.target ∧ 0 ≤ slowBase ∧
       ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
         SlowPair J_vel (registeredPrimaryWidth d) z ξ O
           (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (slowBase * h ^ (-par.η))) ∧
      Read (A.code pt) f g ∧
      ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
        W.realField j = A.positions.realPosition pt → W.imagField j = A.positions.imagPosition pt →
        U.realField l = f → U.imagField l = g →
        SolvedColumn.{_, _, _, 0} (W := W) (T := U) S par grade order 2 initialProf L α billT
          site d i j l (A.body pt)) :
    ∃ A : PhysicalSampleRoom.{_, 0} n M, ∃ P_plan : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
      P_plan.owner = i ∧ P_plan.mask = mask ∧
      P_plan.region = (site.chart i).symm '' closedBall center (8 * (u : ℝ)) ∧
      (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P_plan.price ≤ |normalT| * h ^ (-par.η) ∧
      Extra P_plan ∧
      (Injective A.code ∧ ∀ pt : A.Point, (A.code pt).1 < count ∧ (A.code pt).2.1 < cap) ∧
      (∀ pt : A.Point,
        let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
        A.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom) ∧
        IsClosed (A.body pt) ∧ A.body pt ⊆ P_plan.region ∧
        tsupport (A.positions.realPosition pt) ⊆ A.body pt ∧
        tsupport (A.positions.imagPosition pt) ⊆ A.body pt ∧
        ∀ x ∈ A.body pt, ‖site.chart P_plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
      ForcingJet grade d P_plan.chart.domain P_plan.chart.support
        (P_plan.nominal - A.reading (site.chart P_plan.owner))
        (errorT * h ^ (3 * blockExponent stage / 8192)) ∧
      ∀ pt : A.Point, ∃ f g : M → Y,
        ContMDiff IM IY ∞ f ∧ ContMDiff IM IY ∞ g ∧
        tsupport f ⊆ A.body pt ∧ tsupport g ⊆ A.body pt ∧
        (let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
         let ob := site.chart i
         let O := ball center (8 * (u : ℝ))
         z ∈ closedBall center (4 * (u : ℝ)) ∧ O ⊆ ob.target ∧ 0 ≤ slowBase ∧
         ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
           SlowPair J_vel (registeredPrimaryWidth d) z ξ O
             (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (slowBase * h ^ (-par.η))) ∧
        Read (A.code pt) f g ∧
      ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition pt → W.imagField j = A.positions.imagPosition pt →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_, _, _, 0} (W := W) (T := U) S par grade order 2 initialProf L α billT
            site d P_plan.owner j l (A.body pt) := by
  obtain ⟨plan, owner, maskEq, region, planPrice, bought, code, points, jet⟩ := realized
  refine ⟨A, plan, owner, maskEq, region, planPrice, bought, code, points, jet, ?_⟩
  intro pt
  obtain ⟨f, g, hf, hg, sf, sg, slow, address, col⟩ := placed pt
  refine ⟨f, g, hf, hg, sf, sg, slow, address, ?_⟩
  intro W U j l hr hi hu hv
  rw [owner]
  exact col W U j l hr hi hu hv

private theorem with_room_inputs
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {K : Set V} {ν μ : Measure K} {q L : ℕ}
    {Sheet SiteIndex Units : Type*} {enough : Units → Prop} {Goal : Prop}
    (law : ν = μ)
    (paid : Sheet → SiteIndex → PositiveMomentRule (samplingProbability μ)
      (polynomialMoments (polynomialMomentExponent (σ := Axes V) q) (coords K)) L)
    (units : ∃ unit, enough unit)
    (applyRoom : ∀ unit, enough unit →
      ∀ (rule : Sheet → SiteIndex → PositiveMomentRule (samplingProbability ν)
          (polynomialMoments (polynomialMomentExponent (σ := Axes V) q) (coords K)) L),
      (∀ a j, (rule a j).node = (paid a j).node) → Goal) : Goal := by
  obtain ⟨unit, cost⟩ := units
  exact applyRoom unit cost (fun a j ↦ (congrArg samplingProbability law.symm) ▸ paid a j)
    (fun a j ↦ positiveMomentRule_cast_node (congrArg samplingProbability law.symm) (paid a j))

/-- Only the two support facts are needed to place the already realized room.
Keep these projections out of the dependent room proof. -/
private theorem compose_room_step {Zone Active Plan Placement Goal : Prop}
    (actual : Zone ∧ Active ∧ Plan) (assemble : Plan → Placement → Goal)
    (place : Zone → Active → Placement) : Goal :=
  assemble actual.2.2 (place actual.1 actual.2.1)

set_option maxHeartbeats 1200000 in
/-- Helper (Part 3b of per-room assembly): combines `single_room_unit_coefficients`,
`single_room_realize_of_family`, and `single_room_placements_of_realized` on abstract
`(D₀, A_cov, G, gate, geo)` — NEVER unfolding `restrictNormalChartBall` or `P.assignedCover`. -/
private theorem single_room_step_of_family
    {stage depth N₀ kFrame count arityCap q cap L_slots order material angularOrder J_vel moments : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (hdepth : 0 < depth)
    (hEnough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k))
    (convexK : ∀ k, Convex ℝ (K₀ k))
    (zeroK : ∀ k, (0 : NativeMarkSource 96 k) ∈ K₀ k)
    (t : Fin depth) (grade : Fin depth → ℕ) (before : ℕ)
    (hSuff : max (grade t + q + n + 1) (N₀ + 3) + q ≤ before)
    (hHigh : N₀ + 3 ≤ order)
    (hMat : max (grade t + q + n + 1) (N₀ + 3) + q ≤ material)
    (hAngOrd : grade t + q + n + 1 ≤ angularOrder)
    (hManyMom : blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ))
    (rowFee inverseFee cutFeeN cutFeeJ targetFee initialT floor R₀ mass total atom : ℝ)
    (c freq right angular spatial₀ Rad L α initialProf slowBase : ℝ)
    (hinvNN : 0 ≤ inverseFee) (hc : 0 < c)
    (hinitProfNN : 0 ≤ initialProf) (hft : targetFee ≤ initialT)
    (scale : Pos)
    (site : Site) (hSameAtlas : site.atlas = atlas) (hSameWin : site.window = win.window)
    (h1 : site.amplitude ≤ 1)
    (u : Pos) (huEq : (u : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (i : idx) (center : X)
    (N : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hStress : N.stress = stress) (hMet : N.metric = fun _ ↦ met)
    {Host : Type}
    (P : MaterialHaarRoom (fun (_ : Host) ↦ μ₀) (fun (_ : Host) ↦ K₀) N center)
    (hWin : P.window = ball center (128 * (u : ℝ)))
    (hSeen : ball center (32 * (u : ℝ)) ⊆ site.obs i)
    (hCnt : P.count ≤ count) (hArity : ∀ a, P.arity a ≤ arityCap)
    (hSamp : P.samplingRadius ≤ Rad * site.amplitude ^ par.β)
    (hRows : PurchasedNormalRowBounds N met order P.window (128 * (u : ℝ)) rowFee inverseFee)
    (hPoly : ∀ z ∈ P.window, ∀ a : Fin P.count, ∀ t₀ ∈ Icc (0 : ℝ) P.samplingRadius, ∀ θ : K₀ (P.arity a),
      let sh := (P.original a).angular.physicalShape (P.original a).offset z (t₀ • θ.val)
      (∀ y : X, c * ‖y‖ ^ 2 ≤ sh.2.1 y y) ∧ ‖sh‖ ≤ freq)
    (hFroz : ∀ a : Fin P.count, ∀ z ∈ P.window, ∀ θ : K₀ (P.arity a),
      ∀ t₀ ∈ Icc (0 : ℝ) P.samplingRadius, ∀ j ≤ angularOrder,
        ‖iteratedFDeriv ℝ j ((P.original a).angular.physicalShape (P.original a).offset z) (t₀ • θ.val)‖ ≤ angular)
    (hJoint : ∀ a : Fin P.count,
      let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
      let Kθ : Set Θ := univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)
      WeightedJetBound material u {p : Θ × (ℝ × X) | p.1 ∈ Kθ ∧ p.2.2 ∈ ball center (24 * (u : ℝ))}
        (fun p : Θ × (ℝ × X) ↦
          (P.original a).angular.physicalShape (P.original a).offset p.2.2 (P.samplingRadius • p.1 a)) spatial₀)
    (hRight : ∀ a, ∀ z ∈ P.window, ∀ θ : K₀ (P.arity a),
      ‖(P.original a).angular.right (z, (P.original a).offset z + P.samplingRadius • θ.val)‖ ≤ right)
    (mask : M → ℝ) (cut : X → ℝ)
    (hMaskSm : ContMDiff IM 𝓘(ℝ, ℝ) ∞ mask)
    (hCutEq : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (hCutSm : ContDiff ℝ ∞ cut) (hCutRng : ∀ x, cut x ∈ Icc (0 : ℝ) 1)
    (hMaskSub : tsupport mask ⊆ (site.chart i).source ∩ (site.chart i) ⁻¹' closedBall center (4 * (u : ℝ)))
    (hJetN : WeightedJetBound (N₀ + 3) u univ cut cutFeeN)
    (hJetJ : WeightedJetBound (grade t + 1) u univ cut cutFeeJ)
    (h24_sub_win : ball center (24 * (u : ℝ)) ⊆ P.window)
    (hPrepared : PreparedLayout.{uIdx, 0} (M := M) (S := S) μ₀ K₀ par depth count arityCap q mass
      c hc (grade t) N₀ q stress initialT floor R₀ angular (max 1 spatial₀) Rad cutFeeJ total atom)
    (hLle : L_slots ≤ cap)
    (rule : RoomStationRules μ₀ K₀ q L_slots P.arity center u
      ⟨bandWidth par depth site.amplitude t.succ.val * site.amplitude^par.β,
        mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
          (Real.rpow_pos_of_pos site.positive _)⟩)
    (hGeoSrc :
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let O := ball center (8 * (u : ℝ))
      let Gmap := site.reference ∘ ((site.chart i).symm : X → M)
      let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E kFrame)
      let fee := ∑ j : Fin kFrame, ‖physicalNormalColumnRead N.stress j‖
      PhysicalSourceRowGeometry N.stress site.σ Gmap N.frame str O O (registeredPrimaryWidth d)
        1 order ((scale : ℝ) ^ 2 * α ^ 2) ((scale : ℝ) * max L 1) (fee * rowFee) (1 + inverseFee) 2 1)
    (hScales :
      let h := site.amplitude
      let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let w : Pos := ⟨bandWidth par depth h t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d : Pos := ⟨bandWidth par depth h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let m := max (grade t + q + n + 1) (N₀ + 3)
      let ratio := historyPurchaseRatio stress q m count c (max 1 spatial₀) R₀ mass initialT floor hc
      h ^ par.β ∈ Ioc (0 : ℝ) 1 ∧ (d : ℝ) ≤ w ∧ (w : ℝ) ≤ v ∧ (v : ℝ) ≤ 1 ∧ (v : ℝ) ≤ u ∧
      (w : ℝ) ≤ u ∧ (d : ℝ) * (2 / h ^ par.β) ≤ (u : ℝ) ∧ (d : ℝ) / h ^ par.β ≤ (u : ℝ) ∧
      (d : ℝ) / (w : ℝ) ≤ ratio)
    (needProf : ℕ) (hNeed8 : 8 * (grade t + 1) + 1 ≤ needProf)
    (hInitProf : ∀ (H : Matrix (Fin n) (Fin n) ℂ),
      H.transpose = H → (phaseImaginaryWeight H).PosDef →
      let std := EuclideanSpace.equiv (Fin n) ℝ
      let Q_im := markHessianForm H std Complex.imCLM
      let Q_re := markHessianForm H std Complex.reCLM
      (∀ y : X, c * ‖y‖ ^ 2 ≤ Q_im y y) → ‖Q_im‖ ≤ freq → ‖Q_re‖ ≤ freq →
      ∀ (d₀ : Pos),
        ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
          D₁ 0 = 0 ∧
          (∀ y, A₁ 0 y = registeredPrimaryScale d₀ *
            (physicalSchwartzChirp 2 0 Q_re y * (Real.exp (-Q_im y y) : ℂ))) ∧
          ∀ (p' : Fin 1), ∀ w' ≤ needProf,
            RegisteredProfileCosts needProf w' (A₁ p'.val) (D₁ p'.val) (a₁ p'.val) (b₁ p'.val)
              ((1 : ℝ) * site.amplitude ^ (-par.η) * ((d₀ : ℝ) ^ 3 *
                registeredFineValues (fun _ : Fin 1 ↦ (0 : ℝ)) site.amplitude par.η
                  (7 * (blockExponent stage / 5120)) initialProf p'.val)))
    (hSlowEnv :
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d₀ := registeredPrimaryWidth d
      let O := ball center (8 * (u : ℝ))
      let vals := registeredFineValues (fun _ : Fin 1 ↦ (0 : ℝ)) site.amplitude par.η
        (7 * (blockExponent stage / 5120)) initialProf
      ∀ (z : X) (mark : PolynomialMark (Fin 1) n (criticalDim n))
        (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
          (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
        (u_fn v_fn : M → Y),
      z ∈ closedBall center (4 * (u : ℝ)) →
      ‖broadEntries 0 mark‖ ≤ freq →
      PlacedReturn (site := site) (i := i) N 0 (site.amplitude ^ par.β) O z d mark trace u_fn v_fn →
      (∀ β A₁ D₁ a₁ b₁, trace β A₁ D₁ a₁ b₁ → ‖β‖ ≤ right ∧
        ∀ l : Fin 1, ∀ j' ≤ needProf, RegisteredProfileCosts needProf j'
          (A₁ l.val) (D₁ l.val) (a₁ l.val) (b₁ l.val)
          ((1 : ℝ) * site.amplitude ^ (-par.η) * ((d₀ : ℝ) ^ 3 * vals l.val))) →
      0 ≤ slowBase ∧ ‖mark.frequency‖ ≤ freq ∧ O ⊆ (site.chart i).target ∧
      SlowPair J_vel d₀ z mark.frequency O (u_fn ∘ ((site.chart i).symm : X → M))
        (v_fn ∘ ((site.chart i).symm : X → M)) (slowBase * site.amplitude ^ (-par.η)))
    (T : Tensor)
    (hPriced : Priced site T before ⟨bandWidth par depth site.amplitude t.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ targetFee)
    (D₀ : NormalMeanChart S kFrame site.reference (site.chart i) site.σ)
    (hD₀_stress : D₀.stress = stress) (hD₀_met : ∀ z ∈ D₀.domain, D₀.metric z = met)
    (hD₀_dom : D₀.domain = ball center (24 * (u : ℝ)))
    (hD₀_supp : D₀.support = closedBall center (8 * (u : ℝ)))
    (hClosD₀ : closure D₀.domain = closedBall center (24 * (u : ℝ)))
    (hD₀_seen : D₀.domain ⊆ site.obs i)
    (hD₀_source : D₀.domain ⊆ CenteredGaussianMenu.sourceInterior site i)
    (hD₀_compact : IsCompact (closure D₀.domain))
    (hD₀_inside : closure D₀.domain ⊆ (site.chart i).target)
    (hClosD₀_sub_win : closure D₀.domain ⊆ P.window)
    (hD₀_rows : PurchasedNormalRowBounds D₀ met order D₀.domain (128 * (u : ℝ)) rowFee inverseFee)
    (A_cov : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (hPlateau : ∀ (z : D₀.domain) b, (A_cov z).mask b ≠ 0 → (A_cov z).guard b = 1)
    (hGuard : ∀ (z : D₀.domain) b, ((A_cov z).guard b) ^ 2 ≤ 1)
    (hPosWt : ∀ (z : D₀.domain) b j, ((A_cov z).menu b).positiveWeight j ∈ Icc floor (count : ℝ))
    (G : SpatialGaussianFamily (site := site) (i := i) A_cov (Fin P.count))
    (hPol : ∀ a, (G.plan a).EnergyAgreement (G.measureData a))
    (hGlaw₀ : G.law₀ = compactMaterialHaar (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a))
      (Measure.pi fun a : Fin P.count ↦ μ₀ (P.arity a)))
    (gate : X → ℝ) (hGateSm : ContDiff ℝ ∞ gate) (hGateSupp : tsupport gate ⊆ P.window)
    (hGateOne : ∀ z ∈ closure D₀.domain, gate z = 1)
    (hInsideGuard : ∀ a : Fin P.count, ∀ x ∈ P.window, ∀ θ : (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)),
      (x, (P.original a).offset x + P.samplingRadius • (ContinuousLinearMap.proj (R := ℝ) a) θ.val) ∈
        (P.original a).angular.guard)
    (hGmenuAt : ∀ a : Fin P.count,
      G.menu a = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
        P.openWindow ((P.original a).offsetSmooth) (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))
        (ContinuousLinearMap.proj (R := ℝ) a) P.samplingRadius (hInsideGuard a)
        gate hGateSm hGateSupp)
    (hGspecs : ∀ a : Fin P.count,
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (G.plan a).cap = (d : ℝ) ∧ (G.plan a).tube.cap = 4 * (u : ℝ) ∧
      G.radius a (d : ℝ) = site.amplitude ^ par.β ∧ G.centers a = closure D₀.domain ∧
      G.offsets a = closedBall 0 1 ∧ G.transport a = ContinuousLinearEquiv.refl ℝ (StrongDual ℝ S) ∧
      G.jacobian a = (fun _ ↦ 1) ∧ G.weights a = fun _ _ ↦ productDensity μ₀ K₀ P.arity a)
    (geo : ∀ a : Fin P.count, G.SelectedLabelGeometry a)
    (hGeoJets : ∀ a : Fin P.count,
      let w : Pos := ⟨bandWidth par depth site.amplitude t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ForcingJet (max (grade t + q + n + 1) (N₀ + 3) + q) w D₀.domain D₀.domain (geo a).offset R₀ ∧
        ForcingJet (max (grade t + q + n + 1) (N₀ + 3) + q) w D₀.domain D₀.domain (geo a).response R₀) :
    let h := site.amplitude
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d : ℝ) * h ^ par.β,
      mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let m := max (grade t + q + n + 1) (N₀ + 3)
    let C_hist := historyPurchaseBase stress R₀ initialT floor
    let fees_hist := historyPurchaseFee stress q m count c (max 1 spatial₀) R₀ mass initialT floor hc
    let errorT := bandContinuumFee stress c (max 1 spatial₀) R₀ mass C_hist hc fees_hist q
      (grade t) q count cutFeeJ + (count : ℝ) * (mass * total)
    let normalT := jointNormalCost stress atlas win kFrame N₀ (grade t) q q count c (max 1 spatial₀)
      R₀ mass initialT floor hc rowFee inverseFee cutFeeN
    let Cχ := (history_fine_masks n 0 needProf).choose
    let B_vis := historyVisitBound L α rowFee inverseFee freq right Cχ
    let billT := coveredColumnCost par (grade t) kFrame stress (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ (1 : ℝ)) initialProf L α B_vis rowFee inverseFee c (1 / 4) moments 1 hc
    ∃ A : PhysicalSampleRoom.{_, 0} n M, ∃ P_plan : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
      P_plan.owner = i ∧ P_plan.mask = mask ∧
      P_plan.region = (site.chart i).symm '' closedBall center (8 * (u : ℝ)) ∧
      (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P_plan.price ≤ |normalT| * h ^ (-par.η) ∧
      (∀ (H : ℕ) (cutH : ℝ), max N₀ H+3 ≤ q → H+3 ≤ order →
        WeightedJetBound (H+3) u univ cut cutH →
        let fine : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∃ src : SourcePrices P_plan.fitted (H+2) fine,
          (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice P_plan.fitted ≤
            |jointNormalCost stress atlas win kFrame H (grade t) q q count c (max 1 spatial₀)
              R₀ mass initialT floor hc rowFee inverseFee cutH|) ∧
      (Injective A.code ∧ ∀ pt : A.Point, (A.code pt).1 < count ∧ (A.code pt).2.1 < cap) ∧
      (∀ pt : A.Point,
        let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
        A.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom) ∧
        IsClosed (A.body pt) ∧ A.body pt ⊆ P_plan.region ∧
        tsupport (A.positions.realPosition pt) ⊆ A.body pt ∧
        tsupport (A.positions.imagPosition pt) ⊆ A.body pt ∧
        ∀ x ∈ A.body pt, ‖site.chart P_plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
      ForcingJet (grade t) d P_plan.chart.domain P_plan.chart.support
        (P_plan.nominal - A.reading (site.chart P_plan.owner))
        (errorT * h ^ (3 * blockExponent stage / 8192)) ∧
      ∀ pt : A.Point, ∃ f g : M → Y,
        ContMDiff IM IY ∞ f ∧ ContMDiff IM IY ∞ g ∧
        tsupport f ⊆ A.body pt ∧ tsupport g ⊆ A.body pt ∧
        (let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
         let ob := site.chart i
         let O := ball center (8 * (u : ℝ))
         z ∈ closedBall center (4 * (u : ℝ)) ∧ O ⊆ ob.target ∧ 0 ≤ slowBase ∧
         ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
           SlowPair J_vel (registeredPrimaryWidth d) z ξ O
             (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (slowBase * h ^ (-par.η))) ∧
        RoomStationRead par μ₀ K₀ site i center u step d N P
          (fun a j => (rule a j).node) (A.code pt) f g ∧
        ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition pt → W.imagField j = A.positions.imagPosition pt →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_, _, _, 0} (W := W) (T := U) S par (grade t) order 2 initialProf L α billT
            site d P_plan.owner j l (A.body pt) := by
  intro h v d step m C_hist fees_hist errorT normalT Cχ B_vis billT
  refine with_room_inputs hGlaw₀ rule
    (single_room_unit_coefficients par μ₀ K₀ compactK convexK zeroK c freq hc site u i center N P
      hPoly D₀ hD₀_compact hClosD₀_sub_win A_cov G gate hGateSm hGateSupp hGateOne
      hInsideGuard hGmenuAt d hGspecs) ?_
  intro unit enough paid hRuleSame
  let node := fun a j => (rule a j).node
  as_aux_lemma =>
    refine compose_room_step
      (single_room_realize_of_family atlas win par hdepth hEnough stress met μ₀ K₀ t grade before
          hSuff hHigh hMat hAngOrd rowFee inverseFee cutFeeN cutFeeJ targetFee initialT floor R₀ mass total atom
          c freq angular spatial₀ Rad hinvNN hc hft site hSameAtlas hSameWin h1 u huEq i center N hStress hMet P
          hCnt hArity hSamp hPoly hFroz hJoint mask cut hMaskSm hCutEq hCutSm hCutRng hMaskSub hJetN hJetJ
          hLle hPrepared hScales T hPriced D₀ hD₀_stress hD₀_met hD₀_dom hD₀_supp hD₀_seen hD₀_source
          hD₀_compact hD₀_inside hD₀_rows A_cov hPlateau hGuard hPosWt G hPol hGlaw₀ gate hGateSm hGateSupp
          hInsideGuard hGmenuAt hGspecs unit enough.1 enough.2.1 enough.2.2.1 enough.2.2.2.1
          enough.2.2.2.2 geo hGeoJets
          paid node hRuleSame)
      (zip_room_certificates (S := S) (N₀ := N₀) (count := count) (cap := cap)
        (order := order) (J_vel := J_vel) atlas win par site T (grade t) i center mask
        u v d step h normalT atom errorT initialProf L α billT freq slowBase
        (G.activeRoom hPol T C_hist q step d cut
          (fun a ↦ PhysicalStencil.fromPolynomialRule q
            (coords (univ.pi fun j : Fin P.count ↦ K₀ (P.arity j))) step (flightWindow center u)
            (flight_window_compact center u) (paid a)))
        (RoomStationRead par μ₀ K₀ site i center u step d N P node) _) ?_
    as_aux_lemma =>
      have place := room_placements_of_paid_profiles (ℓ:=0) par μ₀ K₀ t grade
        (fun _ => needProf) (fun _ => hNeed8) (fun _ => le_rfl) hManyMom stress met
        rowFee inverseFee c freq right L α initialProf initialProf slowBase C_hist hc hinitProfNN
        (fun _ : Fin 1 => (0:ℝ)) (fun _ : Fin 1 => (1:ℝ)) (fun _ => le_rfl) (fun _ => zero_le_one)
        (by simp only [one_mul]; exact le_rfl) scale site h1 u huEq
        i center N hStress hMet P hWin hSeen hRows h24_sub_win hPoly hRight D₀ hD₀_dom hClosD₀ A_cov G hPol
        gate hGateSm hGateSupp hGateOne hInsideGuard hGmenuAt T cut hGspecs hScales.2.2.2.2.2.2.1
        hGeoSrc hSlowEnv paid node hRuleSame (fun _ _ _ _ _ _ _ _ => True) (by
          intro a j l hz4 _
          let z := physicalLatticeSite (step:ℝ) j.val
          let θ := node a j l
          obtain ⟨_,_,_,β,_,_,_,A,D,b₁,b₂,_,zero,lead,paid⟩ :=
            single_room_broad_at par μ₀ K₀ c freq right initialProf site u d i center
              N P h24_sub_win hPoly hRight D₀ hD₀_dom A_cov G gate hGateSm hGateSupp hGateOne
              hInsideGuard hGmenuAt hInitProf a z hz4 θ
          exact ⟨A,D,b₁,b₂,trivial,zero,lead,paid⟩)
      intro pt
      obtain ⟨f,g,sf,sg,tf,tg,slow,read,solved⟩ := place pt
      exact ⟨f,g,sf,sg,tf,tg,slow,
        RoomStationReadAt.initial par μ₀ K₀ site i center u step d N P node (fun _ _ _ _ _ _ _ _ => True) _ f g read,solved⟩

set_option maxHeartbeats 1400000 in
/-- **Concrete Room-Level Step Data (preserving `cover.Room, cover.owner, cover.center` definitionally)**:
produces `inside, mask, partition, roomData` directly on `cover.Room` with `SlowPairDrawKeep`,
feeding BOTH `PrepaidRoomStepLeaf` (below) AND `measured_layer` without any type casts! -/
theorem paid_rooms_step_data_at
    {stage depth N₀ kFrame count arityCap overlap J_vel : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (hdepth : 0 < depth) (hAngle : par.η < blockExponent stage / 400000)
    (hEnough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k)) (convexK : ∀ k, Convex ℝ (K₀ k))
    (insideK : ∀ k, (0 : NativeMarkSource 96 k) ∈ interior (K₀ k))
    (rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad L α targetCap : ℝ)
    (hinvNN : 0 ≤ inverseFee) (hvisPos : 0 < visGap) (hc : 0 < c) (hfreqNN : 0 ≤ freq)
    (hRadNN : 0 ≤ Rad) (hα : 0 < α) (htargetNN : 0 ≤ targetCap)
    (fee : Fin depth → ℝ) (hfeePos : ∀ t, 0 < fee t)
    (q : ℕ) (hqPos : 0 < q)
    (hqOrd : blockExponent stage/640 ≤ stepExponent par depth*(q:ℝ))
    (profileRequest : Option (ℕ → Finset (ℕ × ℕ)) := none) :
    ∃ cap : ℕ, 0 < cap ∧
      ∃ reserve > (0:ℝ),
      (∀ slots ≤ count, ∀ a : Fin slots → ℕ, (∀ j, a j ≤ arityCap) →
        let body := univ.pi fun j => K₀ (a j)
        let law := compactMaterialHaar body (Measure.pi fun j => μ₀ (a j))
        ∃ L : ℕ, 0 < L ∧ L ≤ cap ∧ ∃ cells : Fin L → Set body,
          (∀ j, IsOpen (cells j) ∧ reserve ≤ law.real (cells j)) ∧
          JointMomentCells body law q L cells) ∧
      ∀ (grade : Fin depth → ℕ) (material angularOrder : ℕ),
        historyMaterialDepth n q N₀ grade (fun _ ↦ q) ≤ material →
        (∀ t, grade t + q + n + 1 ≤ angularOrder) →
        ∃ (bill atom error normal ratio slowBase : Fin depth → ℝ) (credit : ℝ) (fineBill : ℕ → Fin depth → ℝ)
          (old : Fin depth → Pos) (limit : Pos),
          (∀ t, 0 ≤ atom t) ∧ (∀ t, 0 < ratio t) ∧ 0 ≤ credit ∧
          EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade
            (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap) (fun _ ↦ count) (fun _ ↦ cap)
            bill (fun _ ↦ 2) atom error normal fee ratio old limit ∧
          ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
            (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
            (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
            (μ_sc ρ_sc : ℝ) (mp : 0 < μ_sc) (unit : μ_sc ≤ 1)
            (p : PhysicalIterationState (n := n) (M := M))
            (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ)
            (Q order : ℕ),
            PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_sc L α ρ_sc stage Q p →
            order ≤ Q →
            PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ_sc) stage p →
            (blocks stage).ε = blockExponent stage / 2048 →
            p.amplitude ≤ (limit : ℝ) →
            J_vel + 1 + 1 ≤ order →
            let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_sc mp unit stage
              par.β par.beta_pos.le par.fine_width p phase tune
            let u : Pos := ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
              div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
            ∀ {Room : Type} [Fintype Room]
              (cover : PaidMaterialRoomCover (S := S) par site u stress met μ₀ K₀ kFrame count arityCap overlap
                order material angularOrder rowFee inverseFee templateCap visGap highSlow c freq right
                angular spatial₀ Rad Room),
            (∀ i, ball (cover.center i) (32 * (u : ℝ)) ⊆ (site.chart (cover.owner i)).target) ∧
            ∀ (t : Fin depth) (before : ℕ) (T : Tensor) (targetFee : ℝ),
              max (grade t + q + n + 1) (N₀ + 3) + q ≤ before →
              N₀ + 3 ≤ order → 8 * (grade t + 1) + 1 + 1 ≤ order →
              targetFee ≤ targetCap →
              Priced site T before ⟨bandWidth par depth site.amplitude t.val,
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ targetFee →
              let h := site.amplitude
              let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              let d : Pos := ⟨bandWidth par depth h t.succ.val,
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              let step : Pos := ⟨(d : ℝ) * h ^ par.β,
                mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
              let mask := fun i : Room ↦ (materialSquarePartition cover.amplitudeBase i : M → ℝ)
              ∀ (L_slots : Room → ℕ), (∀ i, L_slots i ≤ cap) →
              ∀ (stationRule : ∀ i : Room,
                RoomStationRules μ₀ K₀ q (L_slots i) (cover.packet i).arity (cover.center i) u step),
              (∀ x, ∑ i : Room, mask i x = 1) ∧
              ∀ i : Room,
                ∃ A : PhysicalSampleRoom.{_, 0} n M, ∃ P_plan : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
                  P_plan.owner = cover.owner i ∧ P_plan.mask = mask i ∧
                  P_plan.region = (site.chart (cover.owner i)).symm '' closedBall (cover.center i) (8 * (u : ℝ)) ∧
                  (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P_plan.price ≤ |normal t| * h ^ (-par.η) ∧
                  (∀ H, max N₀ H+3 ≤ q → H+3 ≤ order →
                    let fine : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
                      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                    ∃ src : SourcePrices P_plan.fitted (H+2) fine,
                      (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice P_plan.fitted ≤ |fineBill H t|) ∧
                  (Injective A.code ∧ ∀ pt : A.Point, (A.code pt).1 < count ∧ (A.code pt).2.1 < cap) ∧
                  (∀ pt : A.Point,
                    let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
                    A.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
                    IsClosed (A.body pt) ∧ A.body pt ⊆ P_plan.region ∧
                    tsupport (A.positions.realPosition pt) ⊆ A.body pt ∧
                    tsupport (A.positions.imagPosition pt) ⊆ A.body pt ∧
                    ∀ x ∈ A.body pt, ‖site.chart P_plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
                  ForcingJet (grade t) d P_plan.chart.domain P_plan.chart.support
                    (P_plan.nominal - A.reading (site.chart P_plan.owner))
                    (error t * h ^ (3 * blockExponent stage / 8192)) ∧
                  ∀ pt : A.Point, ∃ f g : M → Y,
                    ContMDiff IM IY ∞ f ∧ ContMDiff IM IY ∞ g ∧
                    tsupport f ⊆ A.body pt ∧ tsupport g ⊆ A.body pt ∧
                    SlowPairDrawKeep par site t J_vel freq (slowBase t) cover.owner cover.center
                      i (A.code pt) (A.mass pt) (A.body pt) f g ∧
                    RoomStationRead par μ₀ K₀ site (cover.owner i) (cover.center i) u step d
                      (cover.roomChart i) (cover.packet i)
                      (fun a j => (stationRule i a j).node) (A.code pt) f g ∧
                    ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
                      W.realField j = A.positions.realPosition pt → W.imagField j = A.positions.imagPosition pt →
                      U.realField l = f → U.imagField l = g →
                      SolvedColumn.{_, _, _, 0} (W := W) (T := U) S par (grade t) order 2 credit L α (bill t)
                        site d P_plan.owner j l (A.body pt) := by
  obtain ⟨cap, hcapPos, reserve, hresPos, hCellsAll⟩ :=
    joint_product_cells_at μ₀ K₀ q count arityCap compactK convexK insideK
  refine ⟨cap, hcapPos, reserve, hresPos, hCellsAll, ?_⟩
  intro grade material angularOrder hMatDepth hAngOrd
  obtain ⟨partFee, hpartFeePos, hPartPurchase⟩ :=
    registered_partition_purchase.{0, _, _} atlas win overlap
  obtain ⟨R₀, hR₀nn, limAssign, hAssign⟩ :=
    MaterialHaarRoom.assigned_band_prices.{0, _} (n := n) (M := M) («ι» := idx) (Vg := S) (qFrame := kFrame)
      par hdepth count q N₀ material grade (fun _ ↦ q) hMatDepth templateCap visGap highSlow hvisPos
  let floor : ℝ := Real.exp (-((templateCap * templateCap) * ((count : ℝ) / visGap)))
  have hfloorPos : 0 < floor := Real.exp_pos _
  obtain ⟨mass, hmass1, hJointEntry⟩ :=
    joint_layer_entry.{_} (M := M) (S := S) (idx := idx) μ₀ K₀ par hdepth hAngle count arityCap q cap hqOrd
      compactK convexK insideK
  obtain ⟨total, atom, htotalNN, hatomNN, hPrep, hRatioGood, _, hEntryWith⟩ :=
    hJointEntry stress c hc N₀ grade (fun _ ↦ q) (fun _ ↦ targetCap) (fun _ ↦ floor) R₀
      (fun _ ↦ angular) (fun _ ↦ max 1 spatial₀) (fun _ ↦ Rad) (fun t ↦ partFee (grade t + 1))
      (fun _ ↦ htargetNN) (fun _ ↦ hfloorPos) hR₀nn (fun _ ↦ hRadNN)
      (fun t ↦ (hpartFeePos (grade t + 1)).le)
  let mAt : Fin depth → ℕ := fun t ↦ max (grade t + q + n + 1) (N₀ + 3)
  let CHist : Fin depth → ℝ := fun t ↦ historyPurchaseBase stress (R₀ t) targetCap floor
  let feesHist : Fin depth → ℕ → ℝ := fun t ↦
    historyPurchaseFee stress q (mAt t) count c (max 1 spatial₀) (R₀ t) mass targetCap floor hc
  let ratio : Fin depth → ℝ := fun t ↦
    historyPurchaseRatio stress q (mAt t) count c (max 1 spatial₀) (R₀ t) mass targetCap floor hc
  let error : Fin depth → ℝ := fun t ↦
    bandContinuumFee stress c (max 1 spatial₀) (R₀ t) mass (CHist t) hc (feesHist t) q (grade t) q count
      (partFee (grade t + 1)) + (count : ℝ) * (mass * total t)
  let normal : Fin depth → ℝ := fun t ↦
    jointNormalCost stress atlas win kFrame N₀ (grade t) q q count c (max 1 spatial₀)
      (R₀ t) mass targetCap floor hc rowFee inverseFee (partFee (N₀ + 3))
  let fineBill : ℕ → Fin depth → ℝ := fun H t =>
    jointNormalCost stress atlas win kFrame H (grade t) q q count c (max 1 spatial₀)
      (R₀ t) mass targetCap floor hc rowFee inverseFee (partFee (H+3))
  obtain ⟨oldMoments, hOldMoments⟩ := exists_hermite_moment_count par
  let moments : ℕ := match profileRequest with
    | none => oldMoments
    | some _ => PhysicalBand.registeredRoomThinVisitMoments n stage par.β par.η
  have hManyMom : blockExponent stage / 1024 ≤ 2 * par.β * (moments : ℝ) := by
    cases profileRequest with
    | none => exact hOldMoments
    | some request =>
      have paid := (PhysicalBand.registered_room_thin_visit_moments n stage par.β par.η par.beta_pos).1
      change blockExponent stage / 1024 ≤
        2 * par.β * (PhysicalBand.registeredRoomThinMoments stage visits par.β par.η : ℝ)
      nlinarith only [paid,blockExponent_pos stage]
  let observer : ℕ := match profileRequest with
    | none => 0
    | some request => PhysicalBand.registeredLayerHistoryObserverAtMoments request n stage grade moments
  let needProf : ℕ := max (max
    (Finset.univ.sup fun t : Fin depth ↦ 8 * (grade t + 1) + 1) observer) (J_vel + 1)
  have hNeed8 (t : Fin depth) : 8 * (grade t + 1) + 1 ≤ needProf :=
    (Finset.le_sup (f := fun i : Fin depth ↦ 8 * (grade i + 1) + 1) (Finset.mem_univ t)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hNeedVel : J_vel + 1 ≤ needProf := le_max_right _ _
  obtain ⟨initialProf, hinitProfNN, hInitProf⟩ :=
    exists_gaussian_seed_profile_price n needProf c freq hc hfreqNN
  let Cχ := (history_fine_masks n 0 needProf).choose
  let B_vis := historyVisitBound L α rowFee inverseFee freq right Cχ
  let bill : Fin depth → ℝ := fun t ↦
    coveredColumnCost par (grade t) kFrame stress (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ (1 : ℝ)) initialProf L α B_vis rowFee inverseFee c (1 / 4) moments 1 hc
  let slowBase : Fin depth → ℝ := fun _ ↦
    historyOwnerPrice par J_vel needProf kFrame stress L α rowFee inverseFee freq right
      (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) initialProf
  let old : Fin depth → Pos := fun _ ↦ ⟨1, one_pos⟩
  obtain ⟨limEntry, hEntry, _⟩ :=
    hEntryWith atlas win (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap) bill normal fee hfeePos old
  obtain ⟨limGeo, hGeo⟩ := MaterialHaarRoom.reached_grid_geometry (n := n) (k := kFrame)
    (stage := stage) (depth := depth) (idx := idx) (M := M) (S := S) par hdepth
  obtain ⟨limMat, hMat⟩ := history_material_purchase (n := n) (stage := stage) par
  obtain ⟨limRatio, hRatioCap⟩ := exists_band_ratio_cap par hdepth ratio (fun t ↦ (hRatioGood t).1)
  obtain ⟨limEnv, hEnv⟩ := history_owner_envelope (n := n) (r := stage) (M := M) (ι₀ := idx)
    (S := S) (k := kFrame) (ℓ := 0) par hAngle J_vel (J_vel + 1 + 1) needProf le_rfl stress L α
    rowFee inverseFee freq right hα (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) initialProf
    (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) hinitProfNN (fun _ ↦ needProf) (fun _ ↦ hNeedVel)
    (fun _ ↦ le_rfl)
  let lim1 := min (limEntry : ℝ) (min (limAssign : ℝ) (limGeo : ℝ))
  let lim2 := min (limMat : ℝ) (min (limRatio : ℝ) (limEnv : ℝ))
  let limit : Pos := ⟨min lim1 lim2,
    lt_min (lt_min limEntry.property (lt_min limAssign.property limGeo.property))
      (lt_min limMat.property (lt_min limRatio.property limEnv.property))⟩
  have hEntryLim : EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade
      (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap) (fun _ ↦ count) (fun _ ↦ cap)
      bill (fun _ ↦ 2) atom error normal fee ratio old limit := by
    intro site hA hW hE hle
    exact hEntry site hA hW hE (hle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨bill, atom, error, normal, ratio, slowBase, initialProf, fineBill, old, limit,
    hatomNN, fun t ↦ (hRatioGood t).1, hinitProfNN, hEntryLim, ?_⟩
  intro centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phase tune Q order
    hCorr hleQ hStd hEps hleLim hOrdVel site u Room _ cover
  have hleAssign : p.amplitude ≤ (limAssign : ℝ) :=
    hleLim.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hleGeo : p.amplitude ≤ (limGeo : ℝ) :=
    hleLim.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hleMat : p.amplitude ≤ (limMat : ℝ) :=
    hleLim.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleRatio : p.amplitude ≤ (limRatio : ℝ) :=
    hleLim.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hleEnv : p.amplitude ≤ (limEnv : ℝ) :=
    hleLim.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hGeoBase := hGeo atlas win centers scale hs blocks g F₀ sm μ_sc L α ρ_sc mp unit hα
    p phase tune Q hCorr order hleQ hStd hEps hleGeo
  have hEntryMat := hGeoBase.1
  have h1 : site.amplitude ≤ 1 := hGeoBase.2.1
  have hRadSpec := (MaterialHaarRoom.material_radius_entry stage).choose_spec site.amplitude site.positive hEntryMat
  have huLe1 : (u : ℝ) ≤ 1 := by
    have htHalf : 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) ≤ 1 / 2 := hRadSpec.2.1
    change 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 ≤ 1
    linarith only [htHalf]
  have hPart := hPartPurchase site rfl rfl cover.owner cover.center u huLe1 cover.seen cover.collar
    cover.bumpCover cover.bumpOverlap cover.amplitudeBase (materialSquarePartition cover.amplitudeBase)
    rfl cover.bumpNormalized
  obtain ⟨hSumMask, _, hTarget32, _, hPartEach⟩ := hPart
  refine ⟨hTarget32, ?_⟩
  intro t before T targetFee hSuff hHigh hOrd8 hft hPriced h v d step mask L_slots capLe stationRule
  have hMatRun := hMat site.amplitude site.positive h1 hleMat u rfl depth hdepth q N₀ material
    grade (fun _ ↦ q) hMatDepth t
    ⟨bandWidth par depth site.amplitude t.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ⟨bandWidth par depth site.amplitude t.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    rfl rfl
  have hdwRatio : bandWidth par depth site.amplitude t.succ.val / bandWidth par depth site.amplitude t.val ≤ ratio t := by
    have hstepEq := (band_step par hdepth site.positive h1 t.val).2.2.2.2.2
    have hwPos : 0 < bandWidth par depth site.amplitude t.val :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
    rw [show t.succ.val = t.val + 1 from rfl, hstepEq, mul_div_cancel_left₀ _ hwPos.ne']
    exact hRatioCap site.amplitude site.positive hleRatio t
  have hScales :
      let h := site.amplitude
      let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let w : Pos := ⟨bandWidth par depth h t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d : Pos := ⟨bandWidth par depth h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      h ^ par.β ∈ Ioc (0 : ℝ) 1 ∧ (d : ℝ) ≤ w ∧ (w : ℝ) ≤ v ∧ (v : ℝ) ≤ 1 ∧ (v : ℝ) ≤ u ∧
      (w : ℝ) ≤ u ∧ (d : ℝ) * (2 / h ^ par.β) ≤ (u : ℝ) ∧ (d : ℝ) / h ^ par.β ≤ (u : ℝ) ∧
      (d : ℝ) / (w : ℝ) ≤ ratio t := by
    have hvLe1 : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ 1 :=
      Real.sqrt_le_one.mpr (Real.rpow_le_one site.positive.le h1 (blockExponent_pos stage).le)
    have hvLeU : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (u : ℝ) := by
      have h0 := (hMat site.amplitude site.positive h1 hleMat u rfl depth hdepth q N₀ material
        grade (fun _ ↦ q) hMatDepth ⟨0, hdepth⟩
        ⟨bandWidth par depth site.amplitude 0, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ⟨bandWidth par depth site.amplitude 1, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        rfl rfl).2.2.1
      simpa only [(band_endpoints par hdepth).1] using h0
    have hwLeV : bandWidth par depth site.amplitude t.val ≤ Real.sqrt (site.amplitude ^ blockExponent stage) :=
      (band_range par hdepth site.positive h1 t.val t.isLt.le).2.2.1
    exact ⟨hMatRun.1, hMatRun.2.1, hwLeV, hvLe1, hvLeU, hMatRun.2.2.1,
      hMatRun.2.2.2.2.1, hMatRun.2.2.2.2.2.1, hdwRatio⟩
  refine ⟨hSumMask, ?_⟩
  intro i
  let P := cover.packet i
  let N := cover.roomChart i
  let tRad := 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
  have ht128 : 128 * (u : ℝ) = tRad := by
    dsimp only [u, tRad]; ring
  have hWinT : P.window = ball (cover.center i) tRad := by
    rw [cover.window_eq i, ht128]
  have hRowsMin : PurchasedNormalRowBounds N met order P.window (min tRad (1 / 2)) rowFee inverseFee := by
    rw [← ht128]; exact cover.rowBounds i
  have hGeoRoom := hGeoBase.2.2 t (cover.owner i) N met P.window (cover.center i) (tRad / 4)
    rowFee inverseFee u rfl rfl hWinT P.inDomain
    (by rw [show tRad / 4 = 32 * (u : ℝ) by dsimp only [u, tRad]; ring]; exact cover.seen i)
    hRowsMin
  have hRows128 : PurchasedNormalRowBounds N met order P.window (128 * (u : ℝ)) rowFee inverseFee := by
    rw [ht128]; exact hGeoRoom.2.2.1
  have hSign : ∀ z ∈ ball (cover.center i) (24 * (u : ℝ)), ∀ v : X, v ≠ 0 →
      ∃ a, 0 < inner ℝ (P.originalVectors z a) v :=
    P.original_signed_of_gap (ball (cover.center i) (24 * (u : ℝ))) visGap hvisPos
      (P.original_slot_gap (Equiv.refl _) (ball (cover.center i) (24 * (u : ℝ))) visGap (cover.templateVis i))
  have h24_sub_win : ball (cover.center i) (24 * (u : ℝ)) ⊆ P.window := by
    rw [cover.window_eq i]; exact ball_subset_ball (by linarith only [u.property])
  have h24_sub_dom : ball (cover.center i) (24 * (u : ℝ)) ⊆ N.domain := h24_sub_win.trans P.inDomain
  have hAssignAt := hAssign site.amplitude site.positive h1 hleAssign u rfl t
    ⟨bandWidth par depth site.amplitude t.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ⟨bandWidth par depth site.amplitude t.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    rfl rfl site (cover.owner i) site.reference site.reference site.σ site.σ N
    (restrictNormalChartBall N (cover.center i) u h24_sub_dom) (cover.Host i)
    (fun _ ↦ μ₀) (fun _ ↦ K₀) (cover.center i) P rfl rfl rfl rfl
    (by
      rw [show closure (restrictNormalChartBall N (cover.center i) u h24_sub_dom).domain =
            closedBall (cover.center i) (24 * (u : ℝ)) from
          closure_ball _ (mul_pos (by norm_num : (0 : ℝ) < 24) u.property).ne', cover.window_eq i]
      exact closedBall_subset_ball (by linarith only [u.property]))
    (fun a ↦ compactK (P.arity a)) P.count (cover.count_le i) (Equiv.refl _)
    (cover.templateBound i) (cover.templateVis i) (cover.templateJet i)
  let D₀ : NormalMeanChart S kFrame site.reference (site.chart (cover.owner i)) site.σ :=
    restrictNormalChartBall N (cover.center i) u h24_sub_dom
  have hu : 0 < (u : ℝ) := u.property
  have hClosD₀ : closure D₀.domain = closedBall (cover.center i) (24 * (u : ℝ)) :=
    closure_ball (cover.center i) (mul_pos (by norm_num : (0 : ℝ) < 24) hu).ne'
  have hClosD₀_sub_32 : closure D₀.domain ⊆ ball (cover.center i) (32 * (u : ℝ)) := by
    rw [hClosD₀]; exact closedBall_subset_ball (by linarith only [hu])
  have hClosD₀_sub_win : closure D₀.domain ⊆ P.window :=
    hClosD₀_sub_32.trans (by rw [cover.window_eq i]; exact ball_subset_ball (by linarith only [hu]))
  have hD₀_sub_32 : D₀.domain ⊆ ball (cover.center i) (32 * (u : ℝ)) := subset_closure.trans hClosD₀_sub_32
  have hD₀_compact : IsCompact (closure D₀.domain) := by rw [hClosD₀]; exact isCompact_closedBall _ _
  have hD₀_inside : closure D₀.domain ⊆ (site.chart (cover.owner i)).target :=
    hClosD₀_sub_32.trans (hTarget32 i)
  have hD₀_seen : D₀.domain ⊆ site.obs (cover.owner i) := hD₀_sub_32.trans (cover.seen i)
  have hD₀_source : D₀.domain ⊆ CenteredGaussianMenu.sourceInterior site (cover.owner i) :=
    hD₀_sub_32.trans ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith only [hu]))).trans (cover.collar i))
  have hD₀_rows : PurchasedNormalRowBounds D₀ met order D₀.domain (128 * (u : ℝ)) rowFee inverseFee :=
    purchasedNormalRowBounds_restrict (cover.center i) u h24_sub_dom h24_sub_win hRows128
  obtain ⟨gate, hGateSm, hGateSupp, hGateOne⟩ :=
    exists_room_domain_gate hD₀_compact P.openWindow hClosD₀_sub_win
  let d_band : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  obtain ⟨G, hPol, hGmenuAt, hGlabels, hGlaw₀, hGspecs⟩ :=
    single_room_build_family par μ₀ K₀ compactK site u (cover.owner i) (cover.center i) N P
      (cover.collar i) hSign h24_sub_win gate hGateSm hGateSupp hGateOne d_band
      hScales.1 hScales.2.2.2.2.2.2.2.1
  obtain ⟨geo, hGeoJets, hPosWt⟩ := hAssignAt G hGlabels
  have hPartI := hPartEach i
  have hEnvAt :
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d₀ := registeredPrimaryWidth d
      let O := ball (cover.center i) (8 * (u : ℝ))
      let vals := registeredFineValues (fun _ : Fin 1 ↦ (0 : ℝ)) site.amplitude par.η
        (7 * (blockExponent stage / 5120)) initialProf
      ∀ (z : X) (mark : PolynomialMark (Fin 1) n (criticalDim n))
        (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
          (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
        (u_fn v_fn : M → Y),
      z ∈ closedBall (cover.center i) (4 * (u : ℝ)) →
      ‖broadEntries 0 mark‖ ≤ freq →
      PlacedReturn (site := site) (i := cover.owner i) N 0 (site.amplitude ^ par.β) O z d mark trace u_fn v_fn →
      (∀ β A₁ D₁ a₁ b₁, trace β A₁ D₁ a₁ b₁ → ‖β‖ ≤ right ∧
        ∀ l : Fin 1, ∀ j' ≤ needProf, RegisteredProfileCosts needProf j'
          (A₁ l.val) (D₁ l.val) (a₁ l.val) (b₁ l.val)
          ((1 : ℝ) * site.amplitude ^ (-par.η) * ((d₀ : ℝ) ^ 3 * vals l.val))) →
      0 ≤ slowBase t ∧ ‖mark.frequency‖ ≤ freq ∧ O ⊆ (site.chart (cover.owner i)).target ∧
      SlowPair J_vel d₀ z mark.frequency O (u_fn ∘ ((site.chart (cover.owner i)).symm : X → M))
        (v_fn ∘ ((site.chart (cover.owner i)).symm : X → M)) (slowBase t * site.amplitude ^ (-par.η)) := by
    intro d d₀ O vals z mark trace u_fn v_fn hz4 hbr hPR htr
    have hRowsVel : PurchasedNormalRowBounds N met (J_vel + 1 + 1) P.window tRad rowFee inverseFee := by
      refine ⟨fun x hx ↦ ?_, fun v hv Z hZ ↦ ?_⟩
      · have h1 := hGeoRoom.2.2.1.1 x hx
        exact ⟨h1.1, h1.2.1, h1.2.2.1, fun k hk ↦ h1.2.2.2 k (by omega)⟩
      · obtain ⟨hr, hd, hf⟩ := hGeoRoom.2.2.1.2 v hv Z hZ
        exact ⟨weightedJetBound_mono hOrdVel le_rfl Subset.rfl le_rfl hr,
          weightedJetBound_mono hOrdVel le_rfl Subset.rfl le_rfl hd,
          weightedJetBound_mono hOrdVel le_rfl Subset.rfl le_rfl hf⟩
    have hOsubWin : ball (cover.center i) (8 * (tRad / 128)) ⊆ P.window := by
      rw [hWinT]; exact ball_subset_ball (by
        have htPos : 0 < tRad := by
          dsimp only [tRad]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)
        linarith only [htPos])
    have hOsubObs : ball (cover.center i) (8 * (tRad / 128)) ⊆ site.obs (cover.owner i) := by
      rw [show tRad / 128 = (u : ℝ) from rfl]
      exact (ball_subset_ball (by linarith only [u.property])).trans (cover.seen i)
    have hres := hEnv atlas win centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phase tune
      Q hCorr (hOrdVel.trans hleQ) hStd hEps hleEnv (cover.owner i) N met P.window (cover.center i) z d
      (cover.stress_eq i) (congrFun (cover.metric_eq i) z) hz4 hOsubWin P.inDomain hOsubObs
      hGeoRoom.1 hRowsVel mark trace u_fn v_fn hbr hPR htr
    exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1⟩
  obtain ⟨data,plan,owner,maskEq,region,planPrice,read,names,rooms,err,placed⟩ :=
    single_room_step_of_family atlas win par hdepth hEnough stress met μ₀ K₀ compactK convexK
    (fun k ↦ interior_subset (insideK k)) t grade before
    hSuff hHigh ((history_material_depth q N₀ material grade (fun _ ↦ q)).mp hMatDepth t).1
    (hAngOrd t) hManyMom rowFee inverseFee (partFee (N₀ + 3)) (partFee (grade t + 1)) targetFee targetCap
    floor (R₀ t) mass (total t) (atom t) c freq right angular spatial₀ Rad L α initialProf (slowBase t)
    hinvNN hc hinitProfNN hft scale site rfl rfl h1 u rfl (cover.owner i) (cover.center i) N
    (cover.stress_eq i) (cover.metric_eq i) P (cover.window_eq i) (cover.seen i)
    (cover.count_le i) (cover.arity_le i) (cover.sampling_le i) hRows128 (cover.polyBounds i)
    (cover.frozenAngular i) (cover.jointCoeff i) (cover.rightBound i)
    (materialSquarePartition cover.amplitudeBase i : M → ℝ)
    (materialChartPart (site.chart (cover.owner i)) (materialSquarePartition cover.amplitudeBase i : M → ℝ))
    hPartI.1 hPartI.2.1 hPartI.2.2.1
    hPartI.2.2.2.1 hPartI.2.2.2.2.1 (hPartI.2.2.2.2.2.2.2 N₀ (grade t)).1
    (hPartI.2.2.2.2.2.2.2 N₀ (grade t)).2 h24_sub_win (hPrep t)
    (capLe i) (stationRule i) hGeoRoom.2.2.2
    hScales needProf (hNeed8 t)
    (fun H hsymm him hlo hhiIm hhiRe d₀ ↦ hInitProf H hsymm him hlo hhiIm hhiRe d₀
      site.amplitude par.η (7 * (blockExponent stage / 5120)) site.positive h1 par.eta_pos.le)
    hEnvAt T hPriced
    D₀ (cover.stress_eq i) (fun z _ ↦ congrFun (cover.metric_eq i) z) rfl rfl hClosD₀
    hD₀_seen hD₀_source hD₀_compact hD₀_inside hClosD₀_sub_win hD₀_rows
    (P.assignedCover D₀ rfl rfl rfl rfl h24_sub_win (fun j ↦ compactK (P.arity j)) hSign)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ by change (1 : ℝ) ^ 2 ≤ 1; norm_num) hPosWt
    G hPol hGlaw₀ gate hGateSm hGateSupp hGateOne
    (fun a x hx θ ↦ (P.original a).inside x hx ⟨θ.val a, θ.property a (mem_univ a)⟩)
    hGmenuAt hGspecs geo hGeoJets
  refine ⟨data,plan,owner,maskEq,region,planPrice,?_,names,rooms,err,placed⟩
  intro H hq
  intro hHorder
  exact read H (partFee (H+3)) hq hHorder (hPartI.2.2.2.2.2.2.2 H (grade t)).1

set_option maxHeartbeats 1400000 in
theorem paid_rooms_step_data
    {stage depth N₀ kFrame count arityCap overlap J_vel : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (hdepth : 0 < depth) (hAngle : par.η < blockExponent stage / 400000)
    (hEnough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k)) (convexK : ∀ k, Convex ℝ (K₀ k))
    (insideK : ∀ k, (0 : NativeMarkSource 96 k) ∈ interior (K₀ k))
    (rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad L α targetCap : ℝ)
    (hinvNN : 0 ≤ inverseFee) (hvisPos : 0 < visGap) (hc : 0 < c) (hfreqNN : 0 ≤ freq)
    (hRadNN : 0 ≤ Rad) (hα : 0 < α) (htargetNN : 0 ≤ targetCap)
    (fee : Fin depth → ℝ) (hfeePos : ∀ t, 0 < fee t) :
    ∃ (q cap : ℕ), 0 < q ∧ 0 < cap ∧
      blockExponent stage / 640 ≤ stepExponent par depth * (q : ℝ) ∧
      ∀ (grade : Fin depth → ℕ) (material angularOrder : ℕ),
        historyMaterialDepth n q N₀ grade (fun _ ↦ q) ≤ material →
        (∀ t, grade t + q + n + 1 ≤ angularOrder) →
        ∃ (bill atom error normal ratio slowBase : Fin depth → ℝ) (credit : ℝ)
          (old : Fin depth → Pos) (limit : Pos),
          (∀ t, 0 ≤ atom t) ∧ (∀ t, 0 < ratio t) ∧ 0 ≤ credit ∧
          EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade
            (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap) (fun _ ↦ count) (fun _ ↦ cap)
            bill (fun _ ↦ 2) atom error normal fee ratio old limit ∧
          ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
            (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
            (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
            (μ_sc ρ_sc : ℝ) (mp : 0 < μ_sc) (unit : μ_sc ≤ 1)
            (p : PhysicalIterationState (n := n) (M := M))
            (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ)
            (Q order : ℕ),
            PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_sc L α ρ_sc stage Q p →
            order ≤ Q →
            PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ_sc) stage p →
            (blocks stage).ε = blockExponent stage / 2048 →
            p.amplitude ≤ (limit : ℝ) →
            J_vel + 1 + 1 ≤ order →
            let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_sc mp unit stage
              par.β par.beta_pos.le par.fine_width p phase tune
            let u : Pos := ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
              div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
            ∀ {Room : Type} [Fintype Room]
              (cover : PaidMaterialRoomCover (S := S) par site u stress met μ₀ K₀ kFrame count arityCap overlap
                order material angularOrder rowFee inverseFee templateCap visGap highSlow c freq right
                angular spatial₀ Rad Room),
            (∀ i, ball (cover.center i) (32 * (u : ℝ)) ⊆ (site.chart (cover.owner i)).target) ∧
            ∀ (t : Fin depth) (before : ℕ) (T : Tensor) (targetFee : ℝ),
              max (grade t + q + n + 1) (N₀ + 3) + q ≤ before →
              N₀ + 3 ≤ order → 8 * (grade t + 1) + 1 + 1 ≤ order →
              targetFee ≤ targetCap →
              Priced site T before ⟨bandWidth par depth site.amplitude t.val,
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ targetFee →
              let h := site.amplitude
              let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              let d : Pos := ⟨bandWidth par depth h t.succ.val,
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              let step : Pos := ⟨(d : ℝ) * h ^ par.β,
                mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
              let mask := fun i : Room ↦ (materialSquarePartition cover.amplitudeBase i : M → ℝ)
              (∀ x, ∑ i : Room, mask i x = 1) ∧
              ∀ i : Room,
                ∃ A : PhysicalSampleRoom.{_, 0} n M, ∃ P_plan : NormalPlan.{_, _, 0} S site T (N₀ + 2) v d,
                  P_plan.owner = cover.owner i ∧ P_plan.mask = mask i ∧
                  P_plan.region = (site.chart (cover.owner i)).symm '' closedBall (cover.center i) (8 * (u : ℝ)) ∧
                  (earlyNormalChartPrice atlas win (N₀ + 2) : ℝ) * P_plan.price ≤ |normal t| * h ^ (-par.η) ∧
                  (Injective A.code ∧ ∀ pt : A.Point, (A.code pt).1 < count ∧ (A.code pt).2.1 < cap) ∧
                  (∀ pt : A.Point,
                    let z := physicalLatticeSite (step : ℝ) (A.code pt).2.2
                    A.mass pt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
                    IsClosed (A.body pt) ∧ A.body pt ⊆ P_plan.region ∧
                    tsupport (A.positions.realPosition pt) ⊆ A.body pt ∧
                    tsupport (A.positions.imagPosition pt) ⊆ A.body pt ∧
                    ∀ x ∈ A.body pt, ‖site.chart P_plan.owner x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
                  ForcingJet (grade t) d P_plan.chart.domain P_plan.chart.support
                    (P_plan.nominal - A.reading (site.chart P_plan.owner))
                    (error t * h ^ (3 * blockExponent stage / 8192)) ∧
                  ∀ pt : A.Point, ∃ f g : M → Y,
                    ContMDiff IM IY ∞ f ∧ ContMDiff IM IY ∞ g ∧
                    tsupport f ⊆ A.body pt ∧ tsupport g ⊆ A.body pt ∧
                    SlowPairDrawKeep par site t J_vel freq (slowBase t) cover.owner cover.center
                      i (A.code pt) (A.mass pt) (A.body pt) f g ∧
                    ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
                      W.realField j = A.positions.realPosition pt → W.imagField j = A.positions.imagPosition pt →
                      U.realField l = f → U.imagField l = g →
                      SolvedColumn.{_, _, _, 0} (W := W) (T := U) S par (grade t) order 2 credit L α (bill t)
                        site d P_plan.owner j l (A.body pt) := by
  obtain ⟨q,hqPos,hqOrd⟩ := stencil_order par hdepth
  obtain ⟨cap,hcap,reserve,rp,cells,build⟩ := paid_rooms_step_data_at (kFrame:=kFrame)
    (count:=count) (arityCap:=arityCap) (overlap:=overlap) (J_vel:=J_vel)
    atlas win par hdepth hAngle hEnough stress met μ₀ K₀ compactK convexK insideK
    rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad L α targetCap
    hinvNN hvisPos hc hfreqNN hRadNN hα htargetNN fee hfeePos q hqPos hqOrd
  refine ⟨q,cap,hqPos,hcap,hqOrd,?_⟩
  intro grade material angularOrder hMat hAng
  obtain ⟨bill,atom,error,normal,ratio,slowBase,credit,_,old,limit,
    nn,ratioPos,cn,entry,data⟩ := build grade material angularOrder hMat hAng
  refine ⟨bill,atom,error,normal,ratio,slowBase,credit,old,limit,nn,ratioPos,cn,entry,?_⟩
  intro centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phase tune Q order
    hCorr hleQ hStd hEps hleLim hOrdVel site u Room ft cover
  obtain ⟨inside,run⟩ := data centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phase tune
    Q order hCorr hleQ hStd hEps hleLim hOrdVel cover
  refine ⟨inside,?_⟩
  intro t before T targetFee hSuff hHigh hOrd8 hft hPriced
  have simple (i : Room) :
      let d : Pos := ⟨bandWidth par depth site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let step : Pos := ⟨(d:ℝ)*site.amplitude^par.β,
        mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
      ∃ L_slots ≤ cap,
        Nonempty (RoomStationRules μ₀ K₀ q L_slots (cover.packet i).arity (cover.center i) u step) := by
    intro d step
    let P := cover.packet i
    obtain ⟨slots,_,cap₂,cells₀,cost,exactCell⟩ :=
      cells P.count (cover.count_le i) P.arity (cover.arity_le i)
    have pick (l : Fin slots) : ∃ θ, θ ∈ cells₀ l :=
      nonempty_of_measureReal_pos (rp.trans_le (cost l).2)
    choose node hit using pick
    obtain ⟨packet,_,_⟩ := exactCell node hit
    exact ⟨slots,cap₂,⟨fun _ _ ↦ packet⟩⟩
  dsimp only at simple
  choose slots slotsLe rule using simple
  obtain ⟨sum,draw⟩ := run t before T targetFee hSuff hHigh hOrd8 hft hPriced
    slots slotsLe (fun i => Classical.choice (rule i))
  refine ⟨sum,?_⟩
  intro i
  obtain ⟨A,P,owner,mask,region,price,_,names,points,jet,stored⟩ := draw i
  refine ⟨A,P,owner,mask,region,price,names,points,jet,?_⟩
  intro p
  obtain ⟨f,g,sf,sg,tf,tg,keep,_,solved⟩ := stored p
  exact ⟨f,g,sf,sg,tf,tg,keep,solved⟩

/-- **Direct `PrepaidRoomStepLeaf` Corollary**: packages `paid_rooms_step_data` directly into
`Neon2RoomToPrimary.PrepaidRoomStepLeaf` (carrying `SlowPairDrawKeep`) with zero remaining leaves! -/
theorem prepaidRoomStepLeaf_of_paid_rooms
    {stage depth N₀ kFrame count arityCap overlap J_vel : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (hdepth : 0 < depth) (hAngle : par.η < blockExponent stage / 400000)
    (hEnough : ((N₀ + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k)) (convexK : ∀ k, Convex ℝ (K₀ k))
    (insideK : ∀ k, (0 : NativeMarkSource 96 k) ∈ interior (K₀ k))
    (rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad L α targetCap : ℝ)
    (hinvNN : 0 ≤ inverseFee) (hvisPos : 0 < visGap) (hc : 0 < c) (hfreqNN : 0 ≤ freq)
    (hRadNN : 0 ≤ Rad) (hα : 0 < α) (htargetNN : 0 ≤ targetCap)
    (fee : Fin depth → ℝ) (hfeePos : ∀ t, 0 < fee t) :
    ∃ (q cap : ℕ), 0 < q ∧ 0 < cap ∧
      blockExponent stage / 640 ≤ stepExponent par depth * (q : ℝ) ∧
      ∀ (grade : Fin depth → ℕ) (material angularOrder : ℕ),
        historyMaterialDepth n q N₀ grade (fun _ ↦ q) ≤ material →
        (∀ t, grade t + q + n + 1 ≤ angularOrder) →
        ∃ (bill atom error normal ratio slowBase : Fin depth → ℝ) (credit : ℝ)
          (old : Fin depth → Pos) (limit : Pos),
          (∀ t, 0 ≤ atom t) ∧ (∀ t, 0 < ratio t) ∧ 0 ≤ credit ∧
          EntryForRoomsWith.{0, 0, 0} atlas win par N₀ grade
            (fun _ ↦ normalRegionCount n (Fintype.card idx) overlap) (fun _ ↦ count) (fun _ ↦ cap)
            bill (fun _ ↦ 2) atom error normal fee ratio old limit ∧
          ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
            (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
            (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
            (μ_sc ρ_sc : ℝ) (mp : 0 < μ_sc) (unit : μ_sc ≤ 1)
            (p : PhysicalIterationState (n := n) (M := M))
            (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ)
            (Q order : ℕ),
            PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_sc L α ρ_sc stage Q p →
            order ≤ Q →
            PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ_sc) stage p →
            (blocks stage).ε = blockExponent stage / 2048 →
            p.amplitude ≤ (limit : ℝ) →
            J_vel + 1 + 1 ≤ order →
            let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_sc mp unit stage
              par.β par.beta_pos.le par.fine_width p phase tune
            let u : Pos := ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
              div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
            ∀ {Room : Type} [Fintype Room],
              PaidMaterialRoomCover (S := S) par site u stress met μ₀ K₀ kFrame count arityCap overlap
                order material angularOrder rowFee inverseFee templateCap visGap highSlow c freq right
                angular spatial₀ Rad Room →
            ∀ (t : Fin depth) (before : ℕ) (T : Tensor) (targetFee : ℝ),
              max (grade t + q + n + 1) (N₀ + 3) + q ≤ before →
              N₀ + 3 ≤ order → 8 * (grade t + 1) + 1 + 1 ≤ order →
              targetFee ≤ targetCap →
              Priced site T before ⟨bandWidth par depth site.amplitude t.val,
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ targetFee →
              Nonempty (PrepaidRoomStepLeaf (S := S) atlas win par N₀ count cap overlap
                grade bill atom error normal site t T order credit L α
                (SlowPairDrawKeep par site t J_vel freq (slowBase t))) := by
  obtain ⟨q, cap, hqPos, hcapPos, hqOrd, hBuild⟩ :=
    paid_rooms_step_data (S := S) (M := M) (idx := idx) (kFrame := kFrame) (count := count)
      (arityCap := arityCap) (overlap := overlap) (J_vel := J_vel) atlas win par hdepth hAngle hEnough
      stress met μ₀ K₀ compactK convexK insideK rowFee inverseFee templateCap visGap highSlow c freq
      right angular spatial₀ Rad L α targetCap hinvNN hvisPos hc hfreqNN hRadNN hα htargetNN fee hfeePos
  refine ⟨q, cap, hqPos, hcapPos, hqOrd, fun grade material angularOrder hMat hAng ↦ ?_⟩
  obtain ⟨bill, atom, error, normal, ratio, slowBase, credit, old, limit,
    hatomNN, hratioPos, hcreditNN, hEntry, hData⟩ := hBuild grade material angularOrder hMat hAng
  refine ⟨bill, atom, error, normal, ratio, slowBase, credit, old, limit,
    hatomNN, hratioPos, hcreditNN, hEntry, ?_⟩
  intro centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phase tune Q order
    hCorr hleQ hStd hEps hleLim hOrdVel site u Room _ cover t before T targetFee
    hSuff hHigh hOrd8 hft hPriced
  obtain ⟨hInside, hStep⟩ := hData centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phase tune
    Q order hCorr hleQ hStd hEps hleLim hOrdVel cover
  obtain ⟨hSumMask, hRoomData⟩ := hStep t before T targetFee hSuff hHigh hOrd8 hft hPriced
  exact ⟨⟨Room, inferInstance, cover.owner, cover.center, u, rfl, hInside,
    fun i ↦ (materialSquarePartition cover.amplitudeBase i : M → ℝ), hSumMask, cover.bumpOverlap, hRoomData⟩⟩

end PaidRoomsToPrepaidLeaf

/-! ## Section 4: Stage-0 End-to-End Primary `X` (`Sum.inl`) + Draw Package + Mean Data -/

section Stage0EndToEnd

variable {n : ℕ} {M idx Test : Type*} [Fintype idx] [DecidableEq idx] [Fintype Test]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Tensor" => SymmetricTensorSection (I := IM) (M := M)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Helper packaging `bandWidth` as a `Pos` at top level (avoids nested tactic-mode `Subtype` proofs). -/
private def bandWidthPos {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (levels : ℕ)
    (site : Site) (i : ℕ) : Pos :=
  ⟨bandWidth par levels site.amplitude i,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩

/-- Helper packaging coarse width `√(h ^ blockExponent stage)` as a `Pos` at top level. -/
private def coarseWidthPos (stage : ℕ) (site : Site) : Pos :=
  ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩

/-- Top-level `keep` predicate carrying the `measured_layer` address + `SlowPairDrawKeep` witness
for one refinement band `t`, shared by Stage 0 and Stage 2. -/
private def MeasuredBandKeep {stage levels count cap J_vel : ℕ}
    (par : PhysicalFeedbackParameters n stage) (site : Site)
    (atom slowBase : Fin levels → ℝ) (freq : ℝ)
    {Room : Type} (owner : Room → idx) (center : Room → X)
    (t : Fin levels) (layer : PhysicalBand n M) : Prop :=
  let h := site.amplitude
  let d : Pos := bandWidthPos par levels site t.succ.val
  let step : Pos := ⟨(d : ℝ) * h ^ par.β,
    mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  ∃ address : Fin layer.count → Room × (ℕ × ℕ × (Fin n → ℤ)), Injective address ∧
    ∀ pt, let a := address pt
    layer.wavelength pt = (d : ℝ) ^ 2 ∧ a.2.1 < count ∧ a.2.2.1 < cap ∧
    ∃ (wt : ℝ) (body : Set M) (f g : M → Y),
      wt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
      layer.primary.realPosition pt = Real.sqrt wt • f ∧
      layer.primary.imagPosition pt = Real.sqrt wt • g ∧
      IsClosed body ∧ body ⊆ site.window (owner a.1) ∧
      tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
      (∀ x ∈ body, ‖site.chart (owner a.1) x - physicalLatticeSite (step : ℝ) a.2.2.2‖ ≤
        (d : ℝ) * (2 / h ^ par.β)) ∧
      SlowPairDrawKeep par site t J_vel freq (slowBase t) owner center a.1 a.2 wt body f g

/-- Assemble the actual charged positions and the common normal field once. The
fine receipt comes from the same room source that supports the old solve. -/
theorem measured_layer_with_fine {stage depth : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (N₀ count cap overlap : ℕ)
    (grade : Fin depth → ℕ) (bill atom error normal fee : Fin depth → ℝ)
    (H : ℕ) (fineBill : ℝ) (fineFee : ℝ) (fp : 0 < fineFee)
    (hdepth : 0 < depth) (angle : par.η < blockExponent stage/400000)
    (t : Fin depth) (ff : 0 < fee t) (nn : 0 ≤ atom t) :
    ∃ limit : Pos, ∀ (site : Site), site.atlas = atlas → site.window = win.window →
    site.exponent = blockExponent stage+2*par.β → site.amplitude ≤ (limit:ℝ) →
    ∀ {Room : Type*} [Fintype Room]
    (owner : Room → idx) (center : Room → X) (u : Pos)
    (inside : ∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (mask : Room → M → ℝ) (partition : ∀ x, ∑ i, mask i x = 1)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    (T : Tensor) (before order : ℕ) (target credit C L α : ℝ) (funded : credit ≤ C)
    (keep : Room → (ℕ × ℕ × (Fin n → ℤ)) → ℝ → Set M → (M → Y) → (M → Y) → Prop),
    let h := site.amplitude
    let J := N₀+2
    let N := grade t
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h t.val,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let finalWidth : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let quote := earlyLayerQuote atlas win N (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (error t)
    Priced site T before w target →
    (∀ i : Room, ∃ A : PhysicalSampleRoom.{_,0} n M, ∃ P : NormalPlan.{_,_,0} S site T J v d,
      P.owner = owner i ∧ P.mask = mask i ∧
      P.region = (site.chart (owner i)).symm '' closedBall (center i) (8*(u:ℝ)) ∧
      (earlyNormalChartPrice atlas win J:ℝ)*P.price ≤ |normal t| * h^(-par.η) ∧
      (∃ src : SourcePrices P.fitted (H+2) finalWidth,
        (normalMeanChartPrice site (H+2):ℝ)*src.positionPrice P.fitted ≤ |fineBill|) ∧
      (Injective A.code ∧ ∀ p : A.Point, (A.code p).1 < count ∧ (A.code p).2.1 < cap) ∧
      (∀ p : A.Point,
        let z := physicalLatticeSite (step:ℝ) (A.code p).2.2
        A.mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom t) ∧
        IsClosed (A.body p) ∧ A.body p ⊆ P.region ∧
        tsupport (A.positions.realPosition p) ⊆ A.body p ∧
        tsupport (A.positions.imagPosition p) ⊆ A.body p ∧
        ∀ x ∈ A.body p, ‖site.chart P.owner x - z‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      ForcingJet N d P.chart.domain P.chart.support
        (P.nominal - A.reading (site.chart P.owner)) (error t*h^(3*blockExponent stage/8192)) ∧
      ∀ p : A.Point, ∃ f g : M → Y,
        ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ f ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ g ∧
        tsupport f ⊆ A.body p ∧ tsupport g ⊆ A.body p ∧ keep i (A.code p) (A.mass p) (A.body p) f g ∧
        ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition p → W.imagField j = A.positions.imagPosition p →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_,_,_,0} (W:=W) (T:=U) S par N order 2 credit L α (bill t)
            site d P.owner j l (A.body p)) →
    ∃ layer : PhysicalBand n M,
      (∃ address : Fin layer.count → Room × (ℕ × ℕ × (Fin n → ℤ)), Injective address ∧
        ∀ p, let a := address p
        layer.wavelength p = (d:ℝ)^2 ∧ a.2.1 < count ∧ a.2.2.1 < cap ∧
        ∃ (m : ℝ) (body : Set M) (f g : M → Y),
          m ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom t) ∧
          layer.primary.realPosition p = Real.sqrt m • f ∧
          layer.primary.imagPosition p = Real.sqrt m • g ∧
          IsClosed body ∧ body ⊆ site.window (owner a.1) ∧ tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
          (∀ x ∈ body, ‖site.chart (owner a.1) x - physicalLatticeSite (step:ℝ) a.2.2.2‖ ≤
            (d:ℝ)*(2/h^par.β)) ∧ keep a.1 a.2 m body f g) ∧
      Nonempty (LocalNormals S site layer J v (fee t)) ∧
      Nonempty (LocalNormals S site layer (H+2) finalWidth fineFee) ∧
      SolvedGrid.{0,_,_,0} S par N order 2 C L α quote site T d layer := by
  let size := normalRegionCount n (Fintype.card idx) overlap
  obtain ⟨lo, early⟩ := history_normal_gate par angle size (normal t) ff
  obtain ⟨hi, paid⟩ := joint_fine_assembly_entry (S:=S) (N:=N₀) (idx:=idx) (M:=M)
    par angle size H fineBill fineFee fp
  refine ⟨⟨min (lo:ℝ) (hi:ℝ),lt_min lo.property hi.property⟩,?_⟩
  intro site sameAtlas sameWindow exponent small Room inst owner center u inside mask partition many
    T before order target credit C L α funded keep h J N v w d step finalWidth quote priced provide
  have gate := le_min_iff.mp small
  obtain ⟨unit,hn,low⟩ := early h site.positive gate.1
  have reserve : (size:ℝ)*(|normal t|*h^(-par.η)) ≤ fee t*site.δ^(-1:ℝ) := by
    simpa only [MixedPhysicalSite.δ,exponent] using low
  have dn : 0 ≤ h^(-par.η) := Real.rpow_nonneg site.positive.le _
  have ds : (d:ℝ) ≤ 1 :=
    ((band_range par hdepth site.positive unit t.succ.val t.isLt).2.2.1).trans
      (Real.sqrt_le_one.mpr (Real.rpow_le_one site.positive.le unit (blockExponent_pos stage).le))
  have fine : (step:ℝ) ≤ d := mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one site.positive.le unit par.beta_pos.le)
  choose data plans valid using provide
  let index : Fin (Fintype.card Room) ≃ Room := (Fintype.equivFin _).symm
  let rooms := data ∘ index
  let P := plans ∘ index
  have good i := valid (index i)
  obtain ⟨sum,few⟩ := installed_region_partition site owner center u mask overlap
    inside partition many index P (fun i => (good i).2.1) (fun i => (good i).2.2.1)
  have names (i : Fin (Fintype.card Room)) := (good i).2.2.2.2.2.1
  have rows (i : Fin (Fintype.card Room)) := (good i).2.2.2.2.2.2.1
  have cap₀ := prepaid_room_normal P atlas win sameAtlas sameWindow
    (normal:=|normal t|) (H:=|normal t|*h^(-par.η)) dn
    (fun i => (good i).2.2.2.1) (by rw [abs_abs])
  obtain ⟨fields,dataAt,paired⟩ := paid site exponent gate.2 P (|normal t|*h^(-par.η)) (fee t)
    hn cap₀ few reserve (fun i => (good i).2.2.2.2.1)
  have solvedAt (i : Fin (Fintype.card Room)) (p : (rooms i).Point) := (good i).2.2.2.2.2.2.2.2 p
  choose re im cert using solvedAt
  let U : GlobalSamplingPrimary (Fin (Count rooms)) n M := {
    realPosition := fun p => re (room rooms p) (slot rooms p)
    imagPosition := fun p => im (room rooms p) (slot rooms p)
    realSmooth := fun p => (cert (room rooms p) (slot rooms p)).1
    imagSmooth := fun p => (cert (room rooms p) (slot rooms p)).2.1 }
  let rawLayer := (band rooms d).measured (weight rooms d U) id U.imagSmooth (charge rooms)
  let layer := rawLayer.withNormals fields
  have held (p : Fin (Count rooms)) := (cert (room rooms p) (slot rooms p)).2.2
  have entry (p : Fin (Count rooms)) := rows (room rooms p) (slot rooms p)
  have bounds (p : Fin (Count rooms)) := (names (room rooms p)).2 (slot rooms p)
  have solved : SolvedGrid.{0,_,_,0} S par N order 2 C L α quote site T d layer := by
    refine layer_from_placed_fields P par N order 2 C L α quote
      (band rooms d) (nominal rooms d) (weight rooms d U) id id (raw rooms).imagSmooth U.imagSmooth
      (charge rooms) (fun p => (entry p).1.1.le) (room rooms)
      (fun p => (label rooms p).1) (fun p => (label rooms p).2.1) (fun p => (label rooms p).2.2)
      size count cap (footprint rooms) step (bill t) 2 (atom t) (max 0 (error t))
      (distinct rooms (fun i => (names i).1)) (fun p => (bounds p).1) (fun p => (bounds p).2)
      (fun p => (entry p).2.1) (fun p => (entry p).2.2.1)
      (fun p => ⟨(entry p).2.2.2.1,(entry p).2.2.2.2.1⟩)
      (fun p => ⟨(held p).1,(held p).2.1⟩)
      fine ds (by norm_num) nn sum few ?_ (fun p => (entry p).1.2) ?_ (le_max_left _ _)
      (fun i => (priced i).smooth)
      (early_layer_quote atlas win site sameAtlas sameWindow N (bill t) size count cap 2 (atom t) (error t)).le
      ?_ fields dataAt
    · intro p x hx j
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ j).trans ((entry p).2.2.2.2.2 x hx)
    · intro p
      exact ((held p).2.2.2 (nominal rooms d) (weight rooms d U) p p rfl rfl rfl rfl).mono
        le_rfl funded le_rfl
    · intro i e
      change ForcingJet N d (P i).chart.domain (P i).chart.support
        ((P i).nominal - fun z => ∑ p : Fin (Count rooms) with room rooms p = i,
          charge rooms p • bandGram (nominal rooms d) p e z)
        (max 0 (error t)*h^(3*blockExponent stage/8192))
      rw [funext (read_room rooms d i e)]
      exact early_layer_local_error ((good i).2.2.2.2.2.2.2.1) le_rfl
        (Real.rpow_pos_of_pos site.positive _).le
  refine ⟨layer,?_,(paired rawLayer).1,(paired rawLayer).2,solved⟩
  let address := fun p : Fin (Count rooms) => (index (room rooms p),label rooms p)
  refine ⟨address,?_,?_⟩
  · intro p q eq
    apply distinct rooms (fun i => (names i).1)
    have short := congrArg (fun x : Room × (ℕ × ℕ × (Fin n → ℤ)) => x.2) eq
    have same := congrArg (fun x : Room × (ℕ × ℕ × (Fin n → ℤ)) => x.1) eq
    exact Prod.ext (index.injective same) short
  intro p a
  let j := room rooms p
  let r := slot rooms p
  obtain ⟨mass,closed,covered,_,_,close⟩ := rows j r
  refine ⟨rfl,((names j).2 r).1,((names j).2 r).2,charge rooms p,footprint rooms p,
    U.realPosition p,U.imagPosition p,mass,rfl,rfl,closed,?_,
    (held p).1,(held p).2.1,?_,(held p).2.2.1⟩
  · rw [← show (P j).owner = owner a.1 from (good j).1]
    exact covered.trans (P j).body
  · rw [← show (P j).owner = owner a.1 from (good j).1]
    exact close

#print axioms measured_layer_with_fine

/-- Helper converting a `measured_layer` address witness with `SlowPairDrawKeep` into the exact
`HistoryLayerLabels` retained witness expected by `stage0_primary_draw_cover_and_velocity`
and `stage2_right_primary_draw_cover_and_velocity`. -/
private theorem retained_of_measured_address {stage levels count cap J_vel : ℕ}
    (par : PhysicalFeedbackParameters n stage) (site : Site)
    (t : Fin levels) (atom freq base : ℝ)
    {Room : Type} [Fintype Room] (owner : Room → idx) (center : Room → X)
    (layer : PhysicalBand n M) :
    let h := site.amplitude
    let e := blockExponent stage
    let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
      div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
    let d : Pos := ⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d : ℝ) * h ^ par.β,
      mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let K := fun i : Room ↦ closedBall (center i) (16 * (u : ℝ))
    let compact := fun i : Room ↦ isCompact_closedBall (center i) (16 * (u : ℝ))
    (∃ address : Fin layer.count → Room × (ℕ × ℕ × (Fin n → ℤ)), Injective address ∧
      ∀ pt, let a := address pt
      layer.wavelength pt = (d : ℝ) ^ 2 ∧ a.2.1 < count ∧ a.2.2.1 < cap ∧
      ∃ (wt : ℝ) (body : Set M) (f g : M → Y),
        wt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom) ∧
        layer.primary.realPosition pt = Real.sqrt wt • f ∧
        layer.primary.imagPosition pt = Real.sqrt wt • g ∧
        IsClosed body ∧ body ⊆ site.window (owner a.1) ∧
        tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
        (∀ x ∈ body, ‖site.chart (owner a.1) x - physicalLatticeSite (step : ℝ) a.2.2.2‖ ≤
          (d : ℝ) * (2 / h ^ par.β)) ∧
        SlowPairDrawKeep par site t J_vel freq base owner center a.1 a.2 wt body f g) →
    ∃ (locate : Fin layer.count ↪ HistoryLayerLabels K compact (fun _ ↦ count) (fun _ ↦ cap) step)
      (body : Fin layer.count → Set M), ∀ pt,
      let y := locate pt
      let z := physicalLatticeSite (step : ℝ) y.2.2.1.val
      let ob := site.chart (owner y.1)
      let O := ball (center y.1) (8 * (u : ℝ))
      (IsClosed (body pt) ∧ body pt ⊆ site.window (owner y.1) ∧
        tsupport (layer.primary.realPosition pt) ⊆ body pt ∧
        tsupport (layer.primary.imagPosition pt) ⊆ body pt ∧
        z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
        ∀ x ∈ body pt, ‖ob x - z‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
      layer.wavelength pt = (d : ℝ) ^ 2 ∧
      ∃ (wt : ℝ) (f g : M → Y),
        wt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom) ∧
        layer.primary.realPosition pt = Real.sqrt wt • f ∧
        layer.primary.imagPosition pt = Real.sqrt wt • g ∧
        tsupport f ⊆ body pt ∧ tsupport g ⊆ body pt ∧
        O ⊆ ob.target ∧ 0 ≤ base ∧
        ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
          SlowPair J_vel (registeredPrimaryWidth d) z ξ O
            (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base * h ^ (-par.η)) := by
  intro h e u d step K compact hAddr
  obtain ⟨address, hinj, hspec⟩ := hAddr
  have hmem (pt : Fin layer.count) :
      (address pt).2.2.2 ∈ physicalLatticeSites (K (address pt).1) (compact (address pt).1) step := by
    obtain ⟨_, _, _, wt, body, f, g, _, _, _, _, _, _, _, _, hkeep⟩ := hspec pt
    have hz4 : physicalLatticeSite (step : ℝ) (address pt).2.2.2 ∈ closedBall (center (address pt).1) (4 * (u : ℝ)) :=
      hkeep.1
    exact (mem_physicalLatticeSites (K (address pt).1) (compact (address pt).1) step _).mpr
      (closedBall_subset_closedBall (by linarith only [u.property]) hz4)
  let locateFun : Fin layer.count → HistoryLayerLabels K compact (fun _ ↦ count) (fun _ ↦ cap) step :=
    fun pt ↦ ⟨(address pt).1, (⟨(address pt).2.1, (hspec pt).2.1⟩,
      ⟨(address pt).2.2.2, hmem pt⟩, ⟨(address pt).2.2.1, (hspec pt).2.2.1⟩)⟩
  have hlocInj : Injective locateFun := by
    intro p₁ p₂ heq
    apply hinj
    have h1 : (address p₁).1 = (address p₂).1 := congrArg Sigma.fst heq
    have h2 : (address p₁).2.1 = (address p₂).2.1 :=
      congrArg (fun x : HistoryLayerLabels K compact (fun _ ↦ count) (fun _ ↦ cap) step ↦ x.2.1.val) heq
    have h3 : (address p₁).2.2.1 = (address p₂).2.2.1 :=
      congrArg (fun x : HistoryLayerLabels K compact (fun _ ↦ count) (fun _ ↦ cap) step ↦ x.2.2.2.val) heq
    have h4 : (address p₁).2.2.2 = (address p₂).2.2.2 :=
      congrArg (fun x : HistoryLayerLabels K compact (fun _ ↦ count) (fun _ ↦ cap) step ↦ x.2.2.1.val) heq
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  have hdata (pt : Fin layer.count) :
      ∃ body : Set M,
        IsClosed body ∧ body ⊆ site.window (owner (address pt).1) ∧
        tsupport (layer.primary.realPosition pt) ⊆ body ∧
        tsupport (layer.primary.imagPosition pt) ⊆ body ∧
        physicalLatticeSite (step : ℝ) (address pt).2.2.2 ∈ closedBall (center (address pt).1) (4 * (u : ℝ)) ∧
        (∀ x ∈ body, ‖site.chart (owner (address pt).1) x - physicalLatticeSite (step : ℝ) (address pt).2.2.2‖ ≤
          (d : ℝ) * (2 / h ^ par.β)) ∧
        ∃ (wt : ℝ) (f g : M → Y),
          wt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom) ∧
          layer.primary.realPosition pt = Real.sqrt wt • f ∧
          layer.primary.imagPosition pt = Real.sqrt wt • g ∧
          tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
          ball (center (address pt).1) (8 * (u : ℝ)) ⊆ (site.chart (owner (address pt).1)).target ∧
          0 ≤ base ∧
          ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
            SlowPair J_vel (registeredPrimaryWidth d) (physicalLatticeSite (step : ℝ) (address pt).2.2.2) ξ
              (ball (center (address pt).1) (8 * (u : ℝ)))
              (f ∘ ((site.chart (owner (address pt).1)).symm : X → M))
              (g ∘ ((site.chart (owner (address pt).1)).symm : X → M)) (base * h ^ (-par.η)) := by
    obtain ⟨_, _, _, wt, body, f, g, hwt, hre, him, hcl, hwin, htf, htg, hnear, hkeep⟩ := hspec pt
    refine ⟨body, hcl, hwin, ?_, ?_, hkeep.1, hnear, wt, f, g, hwt, hre, him, htf, htg,
      hkeep.2.1, hkeep.2.2.1, hkeep.2.2.2⟩
    · rw [hre]; exact (tsupport_smul_subset_right (fun _ : M ↦ Real.sqrt wt) f).trans htf
    · rw [him]; exact (tsupport_smul_subset_right (fun _ : M ↦ Real.sqrt wt) g).trans htg
  choose body hBody using hdata
  refine ⟨⟨locateFun, hlocInj⟩, body, fun pt ↦ ?_⟩
  obtain ⟨hcl, hwin, htr, hti, hz4, hnear, hrest⟩ := hBody pt
  exact ⟨⟨hcl, hwin, htr, hti, hz4, hnear⟩, (hspec pt).1, hrest⟩

/-- Helper: runs `stage0_primary_draw_cover_and_velocity` on any family of bands equipped with
`measured_layer` address witnesses carrying `SlowPairDrawKeep`. Shared by Stage 0 and Stage 2. -/
private theorem draw_from_measured_bands
    {stage levels count cap overlap m : ℕ}
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (hlevels : 0 < levels) (freq : ℝ) (slowBase atom : Fin levels → ℝ) (hatomNN : ∀ t, 0 ≤ atom t)
    (site : Site) (collar : MaterialPhaseCollar site.atlas site.window)
    {Room : Type} [Fintype Room] (owner : Room → idx) (center : Room → X)
    (hInside32 : ∀ i : Room, ball (center i)
      (32 * (33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)) ⊆
        (site.chart (owner i)).target)
    (hOverlap : ∀ x : M, (Finset.univ.filter fun i : Room ↦
      x ∈ tsupport (materialPhysicalBump (site.chart (owner i)) (center i)
        ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
          div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩)).card ≤ overlap)
    (family : Fin levels → PhysicalBand n M)
    (hKeep : ∀ t : Fin levels,
      MeasuredBandKeep (count := count) (cap := cap)
        (J_vel := quarticFeedbackOrder m (nativeGridFeedbackDepth n stage))
        par site atom slowBase freq owner center t (family t))
    (massB intensityB shapeB frequencyB : ℝ≥0)
    (hM : 1 ≤ massB) (hI : 1 ≤ intensityB) (hS : 1 ≤ shapeB)
    (limDraw : Pos) (hleDraw : site.amplitude ≤ (limDraw : ℝ))
    (hDraw :
      let depthₛ := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackOrder m depthₛ
      let τ := par.β + par.η
      let e := blockExponent stage
      let roomCap := normalRegionCount n (Fintype.card idx) overlap
      let countRate := samplingGridCountRate n ((levels * roomCap) * count * cap) 2 dv power
      ∀ (site' : Site), site'.amplitude ≤ (limDraw : ℝ) →
      ∀ (collar' : MaterialPhaseCollar site'.atlas site'.window),
      let h := site'.amplitude
      let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
        div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site'.positive _)) (by norm_num)⟩
      let s := fun t : Fin levels ↦ (h ^ (e / 4096)) ^ t.val
      let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site'.positive _)⟩ : Pos)
      let step := fun t ↦ (⟨(d t : ℝ) * h ^ par.β,
        mul_pos (d t).property (Real.rpow_pos_of_pos site'.positive _)⟩ : Pos)
      ∀ {cnt : ℕ} {Room' : Type} [Fintype Room'] (index : Fin cnt ≃ Room')
        (owner' : Room' → idx) (center' : Room' → X),
      (∀ i, closedBall (center' i) (4 * (u : ℝ)) ⊆ (site'.chart (owner' i)).target) →
      (∀ x, (Finset.univ.filter (fun i ↦ x ∈ tsupport
        (materialPhysicalBump (site'.chart (owner' i)) (center' i) u))).card ≤ overlap) →
      ∀ (K : Room' → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room' → ℕ),
      (∀ i, sheets i ≤ count) → (∀ i, slots i ≤ cap) →
      ∀ (fam : Fin levels → PhysicalBand n M),
      let label := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
      let U := PhysicalBand.total fam s
      (∀ t, ∃ (locate : Fin (fam t).count ↪ label t) (body : Fin (fam t).count → Set M), ∀ pt,
        let y := locate pt
        let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
        let ob := site'.chart (owner' y.1)
        let O := ball (center' y.1) (8 * (u : ℝ))
        (IsClosed (body pt) ∧ body pt ⊆ site'.window (owner' y.1) ∧
          tsupport ((fam t).primary.realPosition pt) ⊆ body pt ∧
          tsupport ((fam t).primary.imagPosition pt) ⊆ body pt ∧
          z ∈ closedBall (center' y.1) (4 * (u : ℝ)) ∧
          ∀ x ∈ body pt, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
        (fam t).wavelength pt = (d t : ℝ) ^ 2 ∧
        ∃ (wt : ℝ) (f g : M → Y),
          wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
          (fam t).primary.realPosition pt = Real.sqrt wt • f ∧
          (fam t).primary.imagPosition pt = Real.sqrt wt • g ∧
          tsupport f ⊆ body pt ∧ tsupport g ⊆ body pt ∧
          O ⊆ ob.target ∧ 0 ≤ slowBase t ∧
          ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
            SlowPair J (registeredPrimaryWidth (d t)) z ξ O
              (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (slowBase t * h ^ (-par.η))) →
      ∀ (mass' intensity' shape' frequency' : ℝ≥0),
      1 ≤ mass' → 1 ≤ intensity' → 1 ≤ shape' →
      let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site'.positive _)⟩
      let chart := returnedVelocityAtlasBudget site'.atlas site'.window site'.closed site'.inside m depthₛ
      let price := sampledPrimarySeedRate countRate (mass' * intensity') shape' frequency' chart J
      ∃ (φ : Key → M → ℝ) (tune : Key → ℝ),
        let live := site'.withMaterialPhases φ tune
        U.weight.mean = 0 ∧ HasOnlyLeftLabels U ∧
        ∃ cover : MixedPrimaryCover live U,
          (∀ j, cover.primary j = Sum.inl j.val) ∧
          cover.countRate = countRate.coefficient ∧ (cover.loss : ℝ) = (countRate.loss : ℝ) * τ ∧
          ∀ (i : Fin 3) b z, z ∈ site'.obs b →
            live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depthₛ i) v price τ 0 z) :
    let depthₛ := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depthₛ
    let τ := par.β + par.η
    let e := blockExponent stage
    let roomCap := normalRegionCount n (Fintype.card idx) overlap
    let countRate := samplingGridCountRate n ((levels * roomCap) * count * cap) 2 dv power
    let h := site.amplitude
    let s := fun t : Fin levels ↦ (h ^ (e / 4096)) ^ t.val
    let U := PhysicalBand.total family s
    let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depthₛ
    let price := sampledPrimarySeedRate countRate (massB * intensityB) shapeB frequencyB chart J
    ∃ (φ : Key → M → ℝ) (tune : Key → ℝ),
      let live := site.withMaterialPhases φ tune
      U.weight.mean = 0 ∧ HasOnlyLeftLabels U ∧
      ∃ cover : MixedPrimaryCover live U,
        (∀ j, cover.primary j = Sum.inl j.val) ∧
        cover.countRate = countRate.coefficient ∧ (cover.loss : ℝ) = (countRate.loss : ℝ) * τ ∧
        ∀ (i : Fin 3) b z, z ∈ site.obs b →
          live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depthₛ i) v price τ 0 z := by
  let u : Pos := ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
  have hClosed4 : ∀ i : Room, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target := by
    intro i
    have huPos : 0 < (u : ℝ) := u.property
    exact (closedBall_subset_ball (by
      change 4 * (u : ℝ) < 32 * (u : ℝ)
      linarith only [huPos])).trans (hInside32 i)
  have hRetained := fun t ↦ retained_of_measured_address par site t (atom t) freq (slowBase t)
    owner center (family t) (hKeep t)
  exact hDraw site hleDraw collar (Fintype.equivFin Room).symm owner center
    hClosed4 hOverlap (fun i ↦ closedBall (center i) (16 * (u : ℝ)))
    (fun i ↦ isCompact_closedBall _ _) (fun _ ↦ count) (fun _ ↦ cap)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) family hRetained
    massB intensityB shapeB frequencyB hM hI hS

/-- Keep proof-producing subterms out of the nested dependent room quantifiers. -/
private def roomAperture (stage : ℕ) (site : Site) : Pos :=
  ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
   div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩

private def roomMesh {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (site : Site) : Pos :=
  ⟨Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)),
   Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 1000000 in
/-- **Stage-0 End-to-End Unconditional Primary Layer + Draw Package + Mean Data from `PaidMaterialRoomCover`**:
Zero `PrepaidRoomStepLeaf` assumption left! Consumes ONLY `PaidMaterialRoomCover` at one failed state
`(stage, p)` and produces:
- `T : Fin (depth + 1) → Tensor`, `family : Fin depth → PhysicalBand n M`
- `U := PhysicalBand.total family scales` on `Sum.inl` (`U.weight.mean = 0`, `HasOnlyLeftLabels U`)
- `φ : Key → M → ℝ`, `tune : Key → ℝ`, `coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U`
  (with `coverU.primary j = Sum.inl j.val`, exact `countRate` & `loss`)
- Fine-width `observedVelocityWindow U` at `quarticFeedbackSourceOrder m depthₛ i` for all `i : Fin 3`
- Stage-0 `MaterialGridMeanData ... (compactPhysicalBook cost) U V Z 0`! -/
theorem stage0_primary_layer_and_draw_of_paid_rooms
    {stage m q_codim kFrame count arityCap overlap : ℕ} {J F : Type*} {S : Type}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (dv : Test → ℕ) (power : Test → Pos)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k)) (convexK : ∀ k, Convex ℝ (K₀ k))
    (insideK : ∀ k, (0 : NativeMarkSource 96 k) ∈ interior (K₀ k))
    (rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad L α targetCap : ℝ)
    (hinvNN : 0 ≤ inverseFee) (hvisPos : 0 < visGap) (hc : 0 < c) (hfreqNN : 0 ≤ freq)
    (hRadNN : 0 ≤ Rad) (hα : 0 < α) (htarget1 : 1 ≤ targetCap) :
    let depth := (refinement_depth stage).choose
    let depthₛ := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackBase m depthₛ (0 : Fin 2).castSucc
    let J_vel := quarticFeedbackOrder m depthₛ
    let cost := historyFirstBook N raw
    let par := pricedGridParameters (κ := Key) (q := q_codim) stress dual basis atlas win stage m rates cost
    let roomCap := normalRegionCount n (Fintype.card idx) overlap
    ∃ (q_st cap_st : ℕ) (need : ℕ → ℕ) (material angularOrder : ℕ) (limit : Pos),
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q_codim) stress dual basis atlas win
        stage m rates cost fraction ∧
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q_codim) stress dual basis atlas win
        stage m rates (compactPhysicalBook cost) fraction ∧
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ_sc ρ_sc : ℝ) (mp : 0 < μ_sc) (unit : μ_sc ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phaseInit : idx → Key → X → ℝ) (tuneInit : idx → Key → ℝ)
        (Q order : ℕ),
        let grade := historyGrade depth N need
        let countRate := samplingGridCountRate n ((depth * roomCap) * count * cap_st) 2 dv power
        PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_sc L α ρ_sc stage Q p →
        order ≤ Q →
        PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ_sc) stage p →
        (blocks stage).ε = blockExponent stage / 2048 →
        p.amplitude ≤ (limit : ℝ) →
        grade 0 ≤ order → J_vel + 1 + 1 ≤ order →
        exitGainPrice (n := n) (blocks stage) Q ρ_sc ≤ targetCap →
        let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_sc mp unit stage
          par.β par.beta_pos.le par.fine_width p phaseInit tuneInit
        let h := site.amplitude
        let u : Pos := roomAperture stage site
        let r := h ^ (blockExponent stage / 4096)
        let scales := fun i : Fin depth ↦ r ^ i.val
        let vFine : Pos := roomMesh par site
        let chartBud := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depthₛ
        ∀ {Room : Type} [Fintype Room]
          (cover : PaidMaterialRoomCover (S := S) par site u stress met μ₀ K₀ kFrame count arityCap overlap
            order material angularOrder rowFee inverseFee templateCap visGap highSlow c freq right
            angular spatial₀ Rad Room),
        MaterialPhaseCollar site.atlas site.window →
        ∀ (massB intensityB shapeB frequencyB : ℝ≥0),
          1 ≤ massB → 1 ≤ intensityB → 1 ≤ shapeB →
          let price := sampledPrimarySeedRate countRate (massB * intensityB) shapeB frequencyB chartBud J_vel
          ∃ (T : Fin (depth + 1) → Tensor) (family : Fin depth → PhysicalBand n M)
            (φ : Key → M → ℝ) (tune : Key → ℝ),
            T 0 = site.demand ∧
            (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
            (∀ t : Fin depth,
              ∃ address : Fin (family t).count → Room × (ℕ × ℕ × (Fin n → ℤ)),
                Injective address ∧
                ∀ pt, (family t).wavelength pt = (bandWidth par depth h t.succ.val) ^ 2 ∧
                  (address pt).2.1 < count ∧ (address pt).2.2.1 < cap_st) ∧
            let U := PhysicalBand.total family scales
            let live := site.withMaterialPhases φ tune
            U.weight.mean = 0 ∧ HasOnlyLeftLabels U ∧
            (∃ coverU : MixedPrimaryCover live U,
              (∀ j, coverU.primary j = Sum.inl j.val) ∧
              coverU.countRate = countRate.coefficient ∧
              (coverU.loss : ℝ) = (countRate.loss : ℝ) * (par.β + par.η) ∧
              ∀ (i : Fin 3) b z, z ∈ site.obs b →
                live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depthₛ i) vFine
                  price (par.β + par.η) 0 z) ∧
            ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
              Nonempty (MaterialGridMeanData (q := q_codim) stress dual basis site phase' tune'
                stage m rates (compactPhysicalBook cost) U V Z (0 : Fin 2).castSucc) := by
  intro depth depthₛ N J_vel cost par roomCap
  have hdepth : 0 < depth := (refinement_depth stage).choose_spec.1
  obtain ⟨hAngle, hEnough⟩ :=
    history_priced_reserve (κ := Key) (q := q_codim) stress dual basis atlas win stage m rates cost
  have hFeePos : ∀ _ : Fin depth, 0 < ((cost.mean 0).coefficient : ℝ) / 2 := by
    intro _
    have h1 := (history_first_book N raw).2.2.2.1
    linarith only [h1]
  obtain ⟨q_st, cap_st, _, _, _, hLeafBuilder⟩ :=
    paid_rooms_step_data (S := S) (M := M) (idx := idx) (kFrame := kFrame)
      (count := count) (arityCap := arityCap) (overlap := overlap) (J_vel := J_vel)
      atlas win par hdepth hAngle hEnough stress met μ₀ K₀ compactK convexK insideK
      rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad L α targetCap
      hinvNN hvisPos hc hfreqNN hRadNN hα (zero_le_one.trans htarget1)
      (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) hFeePos
  let need : ℕ → ℕ := fun J₀ ↦ max (J₀ + q_st + n + 1) (N + 3) + q_st
  let gradeOut : Fin depth → ℕ := fun t ↦ PhysicalBand.registeredRoomLayerGrade n depth N q_st t
  let material : ℕ := historyMaterialDepth n q_st N gradeOut (fun _ ↦ q_st)
  let angularOrder : ℕ := Finset.univ.sup fun t : Fin depth ↦ gradeOut t + q_st + n + 1
  obtain ⟨bill, atom, error, normal, ratio, slowBase, credit, old, limLeaf,
    hatomNN, _, hcreditNN, hEntry, hDataOf⟩ :=
    hLeafBuilder gradeOut material angularOrder le_rfl (fun t ↦
      Finset.le_sup (f := fun i : Fin depth ↦ gradeOut i + q_st + n + 1) (Finset.mem_univ t))
  let quote := fun t : Fin depth ↦
    earlyLayerQuote atlas win (gradeOut t) (bill t)
      roomCap count cap_st 2 (atom t) (error t)
  obtain ⟨limMean, hCap1, hCap2, hMean⟩ :=
    installed_grid_mean_at (stage := stage) (m := m) (q := q_codim)
      stress dual basis atlas win rates raw fraction need quote 2 credit hcreditNN
  obtain ⟨limDraw, hDraw⟩ :=
    stage0_primary_draw_cover_and_velocity (M := M) (idx := idx) (Test := Test)
      par dv power hdepth count cap_st overlap m freq slowBase atom hatomNN
  let limit : Pos := ⟨min (limMean : ℝ) (min (limLeaf : ℝ) (limDraw : ℝ)),
    lt_min limMean.property (lt_min limLeaf.property limDraw.property)⟩
  refine ⟨q_st, cap_st, need, material, angularOrder, limit,
    (min_le_left _ _).trans hCap1, (min_le_left _ _).trans hCap2, ?_⟩
  intro centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phaseInit tuneInit Q order
    grade countRate hCorr hleQ hStd hEps hleLim hStart hOrdVel hExitCap site h u r scales vFine chartBud
    Room roomFinite cover collar massB intensityB shapeB frequencyB hM hI hS price
  have hleMean : p.amplitude ≤ (limMean : ℝ) := hleLim.trans (min_le_left _ _)
  have hleLeaf : p.amplitude ≤ (limLeaf : ℝ) := hleLim.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleDraw : p.amplitude ≤ (limDraw : ℝ) := hleLim.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hInside32, hStepData⟩ :=
    hDataOf centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phaseInit tuneInit Q order
      hCorr hleQ hStd hEps hleLeaf hOrdVel cover
  let keepBand : Fin depth → Tensor → PhysicalBand n M → Prop :=
    fun t _ layer ↦ MeasuredBandKeep (count := count) (cap := cap_st) (J_vel := J_vel)
      par site atom slowBase freq cover.owner cover.center t layer
  have hStepLayer : ∀ t : Fin depth, N + 3 ≤ grade t.castSucc → need (grade t.succ) ≤ grade t.castSucc →
      8 * (grade t.succ + 1) + 1 + 1 ≤ order → grade t.castSucc ≤ order →
      ∀ Q_cur : Tensor, Priced site Q_cur (grade t.castSucc)
        (bandWidthPos par depth site t.val)
        (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ_sc) else 1) →
      ∃ layer : PhysicalBand n M, keepBand t Q_cur layer ∧
        Nonempty (LocalNormals S site layer (N + 2)
          (coarseWidthPos stage site)
          (((cost.mean 0).coefficient : ℝ) / 2)) ∧
        SolvedGrid.{0, _, _, 0} S par (grade t.succ) order 2 credit L α (quote t) site Q_cur
          (bandWidthPos par depth site t.succ.val) layer := by
    intro t hN3 hNeedStep hOrd8 hCarry Q_cur hQ
    have hft : (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ_sc) else 1) ≤ targetCap := by
      split_ifs
      · exact max_le (zero_le_one.trans htarget1) hExitCap
      · exact htarget1
    obtain ⟨hSumMask, hRoomData⟩ := hStepData t (grade t.castSucc) Q_cur
      (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ_sc) else 1)
      hNeedStep (hN3.trans hCarry) hOrd8 hft hQ
    exact measured_layer (S := S) atlas win par N count cap_st overlap gradeOut
      bill atom error normal (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) ratio old limLeaf
      hEntry site rfl rfl rfl hleLeaf t (hatomNN t) cover.owner cover.center u hInside32
      (fun i ↦ (materialSquarePartition cover.amplitudeBase i : M → ℝ)) hSumMask cover.bumpOverlap
      Q_cur (grade t.castSucc) order
      (if t.val = 0 then max 0 (exitGainPrice (n := n) (blocks stage) Q ρ_sc) else 1)
      credit credit L α le_rfl (SlowPairDrawKeep par site t J_vel freq (slowBase t) cover.owner cover.center)
      hQ hRoomData
  obtain ⟨T, family, hT0, hKeep, hTstep, hMatData⟩ :=
    hMean centers scale hs blocks g F₀ sm μ_sc L α ρ_sc mp unit hα p phaseInit tuneInit
      Q hCorr order hleQ hStd hEps hleMean hStart keepBand hStepLayer
  obtain ⟨φ, tune, hUmean, hUleft, coverU, hUprim, hUrate, hUloss, hUvel⟩ :=
    draw_from_measured_bands (levels := depth) (m := m) (count := count)
      (cap := cap_st) (overlap := overlap) par dv power hdepth freq slowBase atom hatomNN site collar
      cover.owner cover.center hInside32 cover.bumpOverlap family hKeep
      massB intensityB shapeB frequencyB hM hI hS limDraw hleDraw hDraw
  have hAddrOut : ∀ t : Fin depth,
      ∃ address : Fin (family t).count → Room × (ℕ × ℕ × (Fin n → ℤ)),
        Injective address ∧
        ∀ pt, (family t).wavelength pt = (bandWidth par depth h t.succ.val) ^ 2 ∧
          (address pt).2.1 < count ∧ (address pt).2.2.1 < cap_st := by
    intro t
    obtain ⟨address, hinj, hsp⟩ := hKeep t
    exact ⟨address, hinj, fun pt ↦ ⟨(hsp pt).1, (hsp pt).2.1, (hsp pt).2.2.1⟩⟩
  exact ⟨T, family, φ, tune, hT0, hTstep, hAddrOut, hUmean, hUleft,
    ⟨coverU, hUprim, hUrate, hUloss, hUvel⟩, hMatData⟩

end Stage0EndToEnd

/-! ## Section 5: Unified-`par` Stage-2 End-to-End Closure (`(P, M_fine)` on `Sum.inr`) -/

section Stage2EndToEnd

variable {n : ℕ} {M idx Test : Type*} [Fintype idx] [DecidableEq idx] [Fintype Test]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Tensor" => SymmetricTensorSection (I := IM) (M := M)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Helper: pointwise value bound for a single realized normal mean field in terms of
`normalMeanOccupiedPrice` (mirrors `MaterialTargetJets.placedNormalMean_value_le_occupied`). -/
private theorem placedNormalMean_value_le_occupied_here
    {k J : ℕ} {S : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {v : Pos} (L : Site) (owner : idx)
    (D_ch : NormalMeanChart S k L.G (L.chart owner) L.slope)
    (cost : RealizedNormalMean.SourcePrices D_ch J v) (U : QuarticMeanField n M)
    (supp : tsupport U.field ⊆ (L.chart owner).symm '' D_ch.support)
    (ann : ∀ z ∈ D_ch.domain, ∀ q ∈ (D_ch.row z).ker, D_ch.forcing z q = 0)
    (germ : ∀ z ∈ D_ch.domain, U.field ∘ ((L.chart owner).symm : X → M) =ᶠ[𝓝 z] D_ch.position)
    (x : M) :
    ‖U.field x‖ ≤ normalMeanOccupiedPrice ((L.chart owner).symm '' D_ch.support) x
      ((normalMeanChartPrice L J : ℝ) * cost.positionPrice D_ch) := by
  by_cases hit : x ∈ (L.chart owner).symm '' D_ch.support
  · simp only [normalMeanOccupiedPrice, hit, ↓reduceIte]
    obtain ⟨y, hy, hyx⟩ := hit
    have yd : y ∈ D_ch.domain := D_ch.buffered hy
    let Fc := L.G ∘ ((L.chart owner).symm : X → M)
    let cols := fun (i : Fin k) (z : X) ↦ D_ch.frame z (EuclideanSpace.single i 1)
    let N := inImageNormalDisplacement L.slope Fc cols (RealizedNormalMean.signedForm D_ch)
    let ident := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    have tables := inImage_frame_velocity_selfGram_jetBudgets L.slope Fc D_ch.frame ident
      (RealizedNormalMean.signedForm D_ch) D_ch.openDomain J v cost.upper cost.lower cost.forcing
      cost.frame 1 cost.row cost.positive cost.shape (RealizedNormalMean.signedForm_smooth D_ch)
      cost.classBound cost.rowJets cost.forcingJets cost.frameJets
      (RealizedNormalMean.id_strength_budget (k := k) D_ch.domain (J + 1) v)
    have position : JetBudget (J + 1) v D_ch.domain D_ch.domain N (cost.positionPrice D_ch) := tables.1
    have atZero : ‖N y‖ ≤ cost.positionPrice D_ch := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using position.2.2 0 (Nat.zero_le _) y yd
    have same : U.field x = N y := by
      calc
        U.field x = U.field ((L.chart owner).symm y) := congrArg U.field hyx.symm
        _ = D_ch.position y := (germ y yd).eq_of_nhds
        _ = N y := RealizedNormalMean.position_eq_inImage D_ch y yd (ann y yd)
          (UniformPolar.injective_of_lower (normalRowEntryMap L.slope Fc cols y)
            cost.lower cost.positive (cost.classBound y yd).2)
    let T := L.atlas.returnedVelocityTransition L.window L.closed L.inside J
    have transOne : (1 : ℝ≥0) ≤ T := by
      change (1 : ℝ) ≤ L.atlas.integerPacketTransitionCost L.window L.closed L.inside J
      exact (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside J).1
    have sumOne : (1 : ℝ≥0) ≤ ∑ p ∈ Finset.range (J + 1), (p.factorial : ℝ≥0) * T ^ p := by
      have h := Finset.single_le_sum (s := Finset.range (J + 1))
        (f := fun p : ℕ ↦ (p.factorial : ℝ≥0) * T ^ p) (fun _ _ ↦ zero_le)
        (Finset.mem_range.mpr (Nat.zero_lt_succ J))
      simpa only [Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul] using h
    have twoOne : (1 : ℝ≥0) ≤ 2 ^ J := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le (show (1 : ℝ≥0) ≤ 2 by norm_num) J
    have powOne : (1 : ℝ≥0) ≤ T ^ (J + 1) := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le transOne (J + 1)
    have chartOne : (1 : ℝ≥0) ≤ normalMeanChartPrice L J := by
      change 1 ≤ (2 : ℝ≥0) ^ J * (∑ p ∈ Finset.range (J + 1), (p.factorial : ℝ≥0) * T ^ p) * T ^ (J + 1)
      simpa only [one_mul] using
        mul_le_mul (mul_le_mul twoOne sumOne zero_le zero_le) powOne zero_le zero_le
    have chartOneReal : (1 : ℝ) ≤ (normalMeanChartPrice L J : ℝ) := by exact_mod_cast chartOne
    rw [same]
    exact atZero.trans ((one_mul (cost.positionPrice D_ch)).symm.le.trans
      (mul_le_mul_of_nonneg_right chartOneReal position.2.1))
  · have off : x ∉ tsupport U.field := fun h ↦ hit (supp h)
    have zero : U.field x = 0 := (notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
    simp only [zero, norm_zero, normalMeanOccupiedPrice, hit, ↓reduceIte, le_rfl]

/-- **Unified-`par` Stage-2 Mean Assembly from `LocalNormals` ON THE SAME `site` AND SAME `par`**:
consumes `LocalNormals S site (family i) (m_exit + 2) v (((cost.mean 0).coefficient : ℝ) / 2)`
and `Priced site (T_last) m_exit d_last 1` at the **ONE SINGLE shared `par` and `site`**
(ZERO `par₂`, ZERO `site₂`, ZERO extra `par.β` loss!), and directly builds BOTH
`CommonGridFourthNormalMeans` AND `MaterialGridMeanData ... stage m_exit ... 2` ON `site`! -/
theorem localNormals_stage2_mean_at_same_par
    {stage m_exit q_codim : ℕ} {J F : Type*} {S : Type}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (par : PhysicalFeedbackParameters n stage)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (site : Site) (hExp : site.exponent = blockExponent stage + 2 * par.β)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    (L_A : ℝ≥0)
    (hLA : (L_A : ℝ) * (par.β + par.η) < blockExponent stage / 300)
    (hmovCap :
      (((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
        site.amplitude ^ (-2 * ((L_A : ℝ) * (par.β + par.η))) ≤
        (cost.meanMovement 2 : ℝ) * site.amplitude ^ (-(1 / 40 : ℝ)))
    (herr1 : 1 ≤ (cost.meanError 2 : ℝ))
    (X₀ Y₀ Z₀ R : Weight)
    (hXleft : HasOnlyLeftLabels X₀) (hYleft : HasOnlyLeftLabels Y₀) (hRright : HasRightComponent R)
    (T : Fin (stage2RefinementDepth stage + 1) → Tensor)
    (family : Fin (stage2RefinementDepth stage) → PhysicalBand n M) :
    let h := site.amplitude
    let τ := par.β + par.η
    let A_tight := site.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ)
    let r := h ^ (blockExponent stage / 4096)
    let s := fun i : Fin (stage2RefinementDepth stage) ↦ r ^ i.val
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d_last : Pos := ⟨bandWidth par (stage2RefinementDepth stage) h (stage2RefinementDepth stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let live := site.withMaterialPhases phase wave
    let P := scaleRightWeight (Real.sqrt A_tight) (PhysicalBand.total family s)
    r ≤ 1 / 2 →
    T 0 = renormalize (mixedFourthZeroTensor live X₀ Y₀ Z₀) A_tight →
    (∀ i : Fin (stage2RefinementDepth stage),
      T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) →
    Priced site (T (Fin.last (stage2RefinementDepth stage))) m_exit d_last 1 →
    (∀ i : Fin (stage2RefinementDepth stage),
      LocalNormals S site (family i) (m_exit + 2) v (((cost.mean 0).coefficient : ℝ) / 2)) →
    Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m_exit X₀ (Y₀.appendModes P) (Z₀.appendModes R)) ∧
    Nonempty (MaterialGridMeanData (q := q_codim) stress dual basis site phase wave stage m_exit rates cost
      X₀ (Y₀.appendModes P) (Z₀.appendModes R) 2) := by
  intro h τ A_tight r s v d_last live P hrHalf hT0 hstep hterm hLocal
  have hp : 0 < h := site.positive
  have h1 : h ≤ 1 := site.small
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos hp _
  have hδEq : site.δ = h ^ (blockExponent stage + 2 * par.β) := by
    change h ^ site.exponent = _; rw [hExp]
  have hApos : 0 < A_tight := mul_pos (Real.rpow_pos_of_pos hδpos _) (Real.rpow_pos_of_pos hp _)
  have hrpos : 0 < r := Real.rpow_pos_of_pos hp _
  have hvpos : 0 < (v : ℝ) := v.property
  have hv1 : (v : ℝ) ≤ 1 :=
    Real.sqrt_le_one.mpr (Real.rpow_le_one hp.le h1 (blockExponent_pos stage).le)
  let means₀ := PhysicalBand.means family s
  let means_fine := scaleMeans A_tight means₀
  let idxN := normalIndex family
  let cnt := Fintype.card (NormalIndex family)
  let own : Fin cnt → idx := fun l ↦ (hLocal (idxN l).1).owner (idxN l).2
  let rnk : Fin cnt → ℕ := fun l ↦ (hLocal (idxN l).1).rank (idxN l).2
  let ch₀ : ∀ l : Fin cnt, NormalMeanChart S (rnk l) live.G (live.chart (own l)) live.slope :=
    fun l ↦ scaleChart ((hLocal (idxN l).1).chart (idxN l).2) (s (idxN l).1)
  let src₀ : ∀ l : Fin cnt, RealizedNormalMean.SourcePrices (ch₀ l) (m_exit + 2) v :=
    fun l ↦ scaleSource _ (s (idxN l).1) ((hLocal (idxN l).1).source (idxN l).2)
  have hSupp₀ (l : Fin cnt) : tsupport (means₀ l).field ⊆ (live.chart (own l)).symm '' (ch₀ l).support := by
    apply Set.Subset.trans _ ((hLocal (idxN l).1).support (idxN l).2)
    apply closure_mono
    intro x hx
    change s (idxN l).1 • ((family (idxN l).1).field (idxN l).2).field x ≠ 0 at hx
    exact fun hz ↦ hx ((congrArg (s (idxN l).1 • ·) hz).trans (smul_zero _))
  have hKern₀ (l : Fin cnt) (z : X) (hz : z ∈ (ch₀ l).domain) (q' : S) (hq' : q' ∈ ((ch₀ l).row z).ker) :
      (ch₀ l).forcing z q' = 0 := by
    change s (idxN l).1 * ((hLocal (idxN l).1).chart (idxN l).2).forcing z q' = 0
    exact mul_eq_zero_of_right _ ((hLocal (idxN l).1).kernel (idxN l).2 z hz q' hq')
  have hGerm₀ (l : Fin cnt) (z : X) (hz : z ∈ (ch₀ l).domain) :
      (means₀ l).field ∘ ((live.chart (own l)).symm : X → M) =ᶠ[𝓝 z] (ch₀ l).position := by
    filter_upwards [(hLocal (idxN l).1).germ (idxN l).2 z hz] with x hx
    exact (congrArg (s (idxN l).1 • ·) hx).trans (scale_position _ (s (idxN l).1) x).symm
  have hBody₀ (l : Fin cnt) : (live.chart (own l)).symm '' (ch₀ l).support ⊆ live.window (own l) :=
    (hLocal (idxN l).1).body (idxN l).2
  have hTollSum (a : idx) (z : X) (hz : z ∈ live.obs a) :
      ∑ l : Fin cnt, normalMeanOccupiedPrice ((live.chart (own l)).symm '' (ch₀ l).support)
        ((live.chart a).symm z) ((normalMeanChartPrice live (m_exit + 2) : ℝ) * (src₀ l).positionPrice (ch₀ l)) ≤
        ((cost.mean 0).coefficient : ℝ) * site.δ ^ (-1 : ℝ) := by
    let value := fun (i : Fin (stage2RefinementDepth stage)) (j : Fin (family i).normals) ↦
      normalMeanOccupiedPrice ((site.chart ((hLocal i).owner j)).symm '' ((hLocal i).chart j).support)
        ((site.chart a).symm z)
        ((normalMeanChartPrice site (m_exit + 2) : ℝ) * ((hLocal i).source j).positionPrice ((hLocal i).chart j))
    let sumAt : NormalIndex family → ℝ := fun u ↦ |s u.1| * value u.1 u.2
    have hstep1 : ∑ l : Fin cnt, normalMeanOccupiedPrice ((live.chart (own l)).symm '' (ch₀ l).support)
        ((live.chart a).symm z) ((normalMeanChartPrice live (m_exit + 2) : ℝ) * (src₀ l).positionPrice (ch₀ l)) ≤
        ∑ l : Fin cnt, sumAt (idxN l) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      change normalMeanOccupiedPrice _ _ ((normalMeanChartPrice site (m_exit + 2) : ℝ) *
        (scaleSource _ (s (idxN l).1) _).positionPrice _) ≤ _
      rw [scale_position_price]
      by_cases hit : (site.chart a).symm z ∈
          (site.chart ((hLocal (idxN l).1).owner (idxN l).2)).symm '' ((hLocal (idxN l).1).chart (idxN l).2).support
      · have hit₁ : (live.chart a).symm z ∈ (live.chart (own l)).symm '' (ch₀ l).support := hit
        dsimp only [sumAt, value]
        simp only [normalMeanOccupiedPrice, hit₁, hit, ↓reduceIte]
        exact le_of_eq (by ring)
      · have hit₁ : (live.chart a).symm z ∉ (live.chart (own l)).symm '' (ch₀ l).support := hit
        dsimp only [sumAt, value]
        simp only [normalMeanOccupiedPrice, hit₁, hit, ↓reduceIte, mul_zero, le_rfl]
    refine hstep1.trans ?_
    rw [idxN.sum_comp]
    unfold NormalIndex
    rw [Fintype.sum_sigma]
    have hge := geometric_charge (stage2RefinementDepth stage) hrpos.le hrHalf (cost.mean 0).coefficient.property
    calc
      ∑ i : Fin (stage2RefinementDepth stage), ∑ j : Fin (family i).normals, |s i| * value i j
          = ∑ i : Fin (stage2RefinementDepth stage), |s i| * ∑ j : Fin (family i).normals, value i j := by
              refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin (stage2RefinementDepth stage), |s i| * ((((cost.mean 0).coefficient : ℝ) / 2) * site.δ ^ (-1 : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left ((hLocal i).price a z hz) (abs_nonneg _)
      _ = (∑ i : Fin (stage2RefinementDepth stage), |s i| * (((cost.mean 0).coefficient : ℝ) / 2)) * site.δ ^ (-1 : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ((cost.mean 0).coefficient : ℝ) * site.δ ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hδpos.le _)
  have hG_smooth : ContMDiff IM IY ∞ live.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (live.scale : ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((live.scale : ℝ)⁻¹)).contMDiff.comp live.smooth
  have hmax : ∀ b : idx, live.chart b ∈ maximalAtlas IM ∞ M := fun b ↦
    nativeChart_mem_maximalAtlas (live.atlas.smoothChart b) (live.center b) live.scale
  have hδ_le_v : live.δ ≤ (v : ℝ) := by
    change site.δ ≤ Real.sqrt (h ^ blockExponent stage)
    rw [hδEq, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    linarith only [blockExponent_pos stage, par.beta_pos]
  have hδ_div_v : site.δ ^ (-1 : ℝ) / (v : ℝ) ≤ live.δ ^ (-3 / 2 : ℝ) := by
    have hvEq : (v : ℝ) = h ^ (blockExponent stage / 2) := by
      change Real.sqrt (h ^ blockExponent stage) = _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
    have hL : site.δ ^ (-1 : ℝ) / (v : ℝ) = h ^ (-(3 / 2 : ℝ) * blockExponent stage - 2 * par.β) := by
      rw [hδEq, hvEq, div_eq_mul_inv, ← Real.rpow_neg hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      congr 1; ring
    have hR : live.δ ^ (-3 / 2 : ℝ) = h ^ (-(3 / 2 : ℝ) * blockExponent stage - 3 * par.β) := by
      change site.δ ^ (-3 / 2 : ℝ) = _
      rw [hδEq, ← Real.rpow_mul hp.le]
      congr 1; ring
    rw [hL, hR]
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    linarith only [par.beta_pos]
  have hmov : ∀ a z, z ∈ live.obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means_fine).field ∘ ((live.chart a).symm : X → M))
        z (quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2) live.δ ≤
        (cost.meanMovement 2 : ℝ) * h ^ (-(1 / 40 : ℝ)) * live.δ ^ (-9 / 2 : ℝ) := by
    intro a z hz
    have hbaseEq : quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2 = m_exit := by
      simp [quarticFeedbackBase]
    rw [hbaseEq]
    have hzt : z ∈ (live.chart a).target :=
      nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff a) (live.center a) live.scale hz
    let g_fn : X → Y := (finiteNormalMean Finset.univ means₀).field ∘ ((live.chart a).symm : X → M)
    have hf_smooth : ContDiffOn ℝ ∞ g_fn (live.chart a).target :=
      ((finiteNormalMean Finset.univ means₀).smooth.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (hmax a))).contDiffOn
    have hcomp : ((finiteNormalMean Finset.univ means_fine).field ∘ ((live.chart a).symm : X → M)) =
        fun x ↦ A_tight • g_fn x := by
      funext x
      change (finiteNormalMean Finset.univ (scaleMeans A_tight means₀)).field ((live.chart a).symm x) = _
      rw [finiteNormalMean_scaleMeans]; rfl
    rw [hcomp, meanObservationPrice_const_smul g_fn (live.chart a).open_target hzt m_exit live.δ A_tight hApos.le hf_smooth]
    have hvalBd : ‖g_fn z‖ ≤ ((cost.mean 0).coefficient : ℝ) * site.δ ^ (-1 : ℝ) := by
      have hsumEq : g_fn z = ∑ l : Fin cnt, (means₀ l).field ((live.chart a).symm z) := by
        simp only [g_fn, Function.comp_apply, finiteNormalMean, Finset.sum_apply]; rfl
      rw [hsumEq]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦
        placedNormalMean_value_le_occupied_here live (own l) (ch₀ l) (src₀ l) (means₀ l)
          (hSupp₀ l) (hKern₀ l) (hGerm₀ l) ((live.chart a).symm z)).trans (hTollSum a z hz))
    have hderivTerm (j : Fin (m_exit + 3)) :
        live.δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ g_fn) z‖ ≤
          ((cost.mean 0).coefficient : ℝ) * (site.δ ^ (-1 : ℝ) / (v : ℝ)) := by
      rw [norm_iteratedFDeriv_fderiv]
      let termFn : Fin cnt → X → Y := fun l ↦ (means₀ l).field ∘ ((live.chart a).symm : X → M)
      have htermReg (l : Fin cnt) : ContDiffAt ℝ (j.val + 1 : ℕ) (termFn l) z :=
        ((((means₀ l).smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (hmax a))).contDiffOn.contDiffAt
          ((live.chart a).open_target.mem_nhds hzt)).of_le (by simp))
      have hEqSum : g_fn = ∑ l : Fin cnt, termFn l := by
        funext y
        simp only [g_fn, termFn, Function.comp_apply, finiteNormalMean, Finset.sum_apply]; rfl
      rw [hEqSum, iteratedFDeriv_sum_apply (fun l _ ↦ htermReg l)]
      have hpowLe : live.δ ^ j.val ≤ (v : ℝ) ^ j.val := pow_le_pow_left₀ hδpos.le hδ_le_v j.val
      calc
        live.δ ^ j.val * ‖∑ l : Fin cnt, iteratedFDeriv ℝ (j.val + 1) (termFn l) z‖
            ≤ (v : ℝ) ^ j.val * ∑ l : Fin cnt, ‖iteratedFDeriv ℝ (j.val + 1) (termFn l) z‖ :=
              mul_le_mul hpowLe (norm_sum_le _ _) (norm_nonneg _) (pow_nonneg hvpos.le _)
        _ = ∑ l : Fin cnt, (v : ℝ) ^ j.val * ‖iteratedFDeriv ℝ (j.val + 1) (termFn l) z‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ l : Fin cnt, normalMeanOccupiedPrice ((live.chart (own l)).symm '' (ch₀ l).support)
              ((live.chart a).symm z) ((normalMeanChartPrice live (m_exit + 2) : ℝ) * (src₀ l).positionPrice (ch₀ l)) / (v : ℝ) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              by_cases hit : (live.chart a).symm z ∈ (live.chart (own l)).symm '' (ch₀ l).support
              · have hvel := RealizedNormalMean.placed_native_velocity (ch₀ l) (src₀ l) (means₀ l) (hKern₀ l) (hGerm₀ l)
                have hobs := placedNormalMean_observed live (own l) (ch₀ l) (means₀ l) hv1 (hBody₀ l) (hSupp₀ l) hvel a z hz j.val (Nat.le_of_lt_succ j.isLt)
                simpa only [termFn, normalMeanOccupiedPrice, hit, ↓reduceIte, mul_div_assoc] using hobs
              · have hoff : (live.chart a).symm z ∉ tsupport (means₀ l).field := fun hm ↦ hit (hSupp₀ l hm)
                dsimp only [termFn]
                rw [placedNormalMean_zero_off live (means₀ l) a z hz hoff j.val, norm_zero, mul_zero]
                simp only [normalMeanOccupiedPrice, hit, ↓reduceIte, zero_div, le_rfl]
        _ = (∑ l : Fin cnt, normalMeanOccupiedPrice ((live.chart (own l)).symm '' (ch₀ l).support)
              ((live.chart a).symm z) ((normalMeanChartPrice live (m_exit + 2) : ℝ) * (src₀ l).positionPrice (ch₀ l))) / (v : ℝ) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (((cost.mean 0).coefficient : ℝ) * site.δ ^ (-1 : ℝ)) / (v : ℝ) :=
            div_le_div_of_nonneg_right (hTollSum a z hz) hvpos.le
        _ = ((cost.mean 0).coefficient : ℝ) * (site.δ ^ (-1 : ℝ) / (v : ℝ)) := by ring
    have hM0 : meanObservationPrice g_fn z m_exit live.δ ≤
        (((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * live.δ ^ (-3 / 2 : ℝ) := by
      unfold meanObservationPrice
      have hBaseNN : 0 ≤ ((cost.mean 0).coefficient : ℝ) * (site.δ ^ (-1 : ℝ) / (v : ℝ)) :=
        mul_nonneg (cost.mean 0).coefficient.2 (div_nonneg (Real.rpow_nonneg hδpos.le _) hvpos.le)
      have hsumBd : (∑ j : Fin (m_exit + 3), live.δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ g_fn) z‖) ≤
          ((m_exit + 3 : ℕ) : ℝ) * (((cost.mean 0).coefficient : ℝ) * (site.δ ^ (-1 : ℝ) / (v : ℝ))) := by
        calc
          _ ≤ ∑ _j : Fin (m_exit + 3), ((cost.mean 0).coefficient : ℝ) * (site.δ ^ (-1 : ℝ) / (v : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ hderivTerm j
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hvalBd2 : ‖g_fn z‖ ≤ ((m_exit + 3 : ℕ) : ℝ) * (((cost.mean 0).coefficient : ℝ) * (site.δ ^ (-1 : ℝ) / (v : ℝ))) := by
        have h1v : site.δ ^ (-1 : ℝ) ≤ site.δ ^ (-1 : ℝ) / (v : ℝ) :=
          (le_div_iff₀ hvpos).mpr (mul_le_of_le_one_right (Real.rpow_nonneg hδpos.le _) hv1)
        have hm1 : (1 : ℝ) ≤ ((m_exit + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m_exit + 3 by omega)
        exact hvalBd.trans ((mul_le_mul_of_nonneg_left h1v (cost.mean 0).coefficient.2).trans
          (le_mul_of_one_le_left hBaseNN hm1))
      calc
        max ‖g_fn z‖ (∑ j : Fin (m_exit + 3), live.δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ g_fn) z‖)
            ≤ ((m_exit + 3 : ℕ) : ℝ) * (((cost.mean 0).coefficient : ℝ) * (site.δ ^ (-1 : ℝ) / (v : ℝ))) :=
              max_le hvalBd2 hsumBd
        _ = (((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * (site.δ ^ (-1 : ℝ) / (v : ℝ)) := by ring
        _ ≤ (((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * live.δ ^ (-3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hδ_div_v (mul_nonneg (Nat.cast_nonneg _) (cost.mean 0).coefficient.2)
    have hC0 : A_tight * ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * live.δ ^ (-3 / 2 : ℝ)) =
        ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
          h ^ (-2 * ((L_A : ℝ) * τ))) * live.δ ^ (-9 / 2 : ℝ) := by
      have hLδ : live.δ = site.δ := rfl
      rw [hLδ]
      dsimp only [A_tight]
      have hδexp : site.δ ^ (-3 : ℝ) * site.δ ^ (-3 / 2 : ℝ) = site.δ ^ (-9 / 2 : ℝ) := by
        rw [← Real.rpow_add hδpos]; congr 1; ring
      have hneg : -2 * (L_A : ℝ) * τ = -2 * ((L_A : ℝ) * τ) := by ring
      calc
        (site.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ)) *
            ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * site.δ ^ (-3 / 2 : ℝ))
            = ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
                h ^ (-2 * (L_A : ℝ) * τ)) * (site.δ ^ (-3 : ℝ) * site.δ ^ (-3 / 2 : ℝ)) := by ring
        _ = _ := by rw [hδexp, hneg]
    calc
      A_tight * meanObservationPrice g_fn z m_exit live.δ
          ≤ A_tight * ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * live.δ ^ (-3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hM0 hApos.le
      _ = ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
            h ^ (-2 * ((L_A : ℝ) * τ))) * live.δ ^ (-9 / 2 : ℝ) := hC0
      _ ≤ (cost.meanMovement 2 : ℝ) * h ^ (-(1 / 40 : ℝ)) * live.δ ^ (-9 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hmovCap (Real.rpow_nonneg hδpos.le _)
  have hread : ∀ a z, z ∈ live.obs a →
      ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ l, NormalMeanReading live.G (live.chart a) live.slope (means_fine l) O (read l) := by
    intro a z hz
    have hzt : z ∈ (live.chart a).target :=
      nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff a) (live.center a) live.scale hz
    let charts_scaled := fun l ↦ scaleChart (ch₀ l) A_tight
    have hsupp : ∀ l, tsupport (means_fine l).field ⊆ (live.chart (own l)).symm '' (charts_scaled l).support :=
      fun l ↦ (tsupport_smul_subset_right (fun _ : M ↦ A_tight) _).trans (hSupp₀ l)
    have hgerm : ∀ l y, y ∈ (charts_scaled l).domain →
        (means_fine l).field ∘ ((live.chart (own l)).symm : X → M) =ᶠ[𝓝 y] (charts_scaled l).position := by
      intro l y hy
      filter_upwards [hGerm₀ l y hy] with x hx
      change A_tight • (means₀ l).field ((live.chart (own l)).symm x) = (scaleChart (ch₀ l) A_tight).position x
      rw [scale_position]
      exact congrArg (A_tight • ·) hx
    have hann : ∀ l y, y ∈ (charts_scaled l).domain →
        ∀ q' ∈ ((charts_scaled l).row y).ker, (charts_scaled l).forcing y q' = 0 := by
      intro l y hy q' hq'
      change A_tight * (ch₀ l).forcing y q' = 0
      rw [hKern₀ l y hy q' hq', mul_zero]
    obtain ⟨O, read, hO, hzO, _, hreads⟩ := exists_observer_normal_readings_of_placed
      (hG_smooth.of_le (by simp)) (fun l ↦ live.chart (own l)) (fun l ↦ hmax (own l))
      rnk charts_scaled means_fine hsupp hgerm hann (live.chart a) (hmax a) z hzt
    exact ⟨O, read, hO, hzO, hreads⟩
  have hfine : live.δ ≤ (d_last : ℝ) := by
    have hdEq : (d_last : ℝ) = Real.sqrt (h ^ (blockExponent stage + 2 * par.β)) :=
      (band_endpoints par (stage2RefinementDepth_pos stage)).2
    change site.δ ≤ _
    rw [hδEq, hdEq, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    linarith only [blockExponent_pos stage, par.beta_pos]
  have hstrain : ∀ a z, z ∈ live.obs a → ∀ k ≤ quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2,
      ∀ u_v w_v : X, Nonempty (QuarticComponentJet (fun y ↦
        chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live X₀ (Y₀.appendModes P) (Z₀.appendModes R)).val u_v w_v y -
          quarticPacketComponent (live.chart a) u_v w_v (linearStrain (I := IM) live.slope live.G
            (finiteNormalMean Finset.univ means_fine).field) y) z k live.δ
        (((cost.meanError 2 : ℝ) * h ^ (1 / 8 : ℝ)) * (‖u_v‖ * ‖w_v‖))) := by
    intro a z hz k hk u_v w_v
    have hbaseEq : quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2 = m_exit := by
      simp [quarticFeedbackBase]
    rw [hbaseEq] at hk
    have hzt : z ∈ (live.chart a).target :=
      nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff a) (live.center a) live.scale hz
    let Q_fn := fun y : X ↦
      chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live X₀ (Y₀.appendModes P) (Z₀.appendModes R)).val u_v w_v y -
        quarticPacketComponent (live.chart a) u_v w_v (linearStrain (I := IM) live.slope live.G
          (finiteNormalMean Finset.univ means_fine).field) y
    let R_fn := quarticPacketComponent (live.chart a) u_v w_v (T (Fin.last (stage2RefinementDepth stage))).val
    have heqOn : EqOn Q_fn ((A_tight * r ^ stage2RefinementDepth stage) • R_fn) (live.chart a).target := by
      intro y hy
      dsimp only [Q_fn, R_fn, Pi.smul_apply, smul_eq_mul]
      rw [mixedFourthZeroTensor_right_append site phase wave X₀ Y₀ Z₀ P R
        (scaleRightWeight_mean_zero _ rfl) hXleft hYleft (scaleRightWeight_hasRightComponent _ _) hRright a y u_v w_v hy]
      have htel := arbitrary_target_band_telescope site phase wave
        (renormalize (mixedFourthZeroTensor live X₀ Y₀ Z₀) A_tight) T family r A_tight hrpos hApos
        hT0 hstep a y u_v w_v
      dsimp only at htel
      have hmul : A_tight * quarticPacketComponent ((site.withMaterialPhases phase wave).chart a) u_v w_v
          (renormalize (mixedFourthZeroTensor live X₀ Y₀ Z₀) A_tight).val y =
          chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live X₀ Y₀ Z₀).val u_v w_v y := by
        change A_tight * (A_tight⁻¹ * chartBilinCoefficient (live.chart a) (mixedFourthZeroTensor live X₀ Y₀ Z₀).val u_v w_v y) = _
        rw [mul_inv_cancel_left₀ hApos.ne']
      rw [hmul] at htel
      exact htel
    obtain ⟨hreg, hbd⟩ := PhysicalBand.final_price site (T (Fin.last (stage2RefinementDepth stage)))
      m_exit d_last hterm a z hz k hk u_v w_v
    obtain ⟨jet⟩ := residual_component (live.chart a).open_target hzt Q_fn R_fn k live.δ (d_last : ℝ)
      (A_tight * r ^ stage2RefinementDepth stage) (‖u_v‖ * ‖w_v‖) hδpos.le hfine
      (mul_nonneg hApos.le (pow_nonneg hrpos.le _)) heqOn hreg hbd
    have herr_paid : A_tight * r ^ stage2RefinementDepth stage ≤ (cost.meanError 2 : ℝ) * h ^ (1 / 8 : ℝ) := by
      have h1err : A_tight * r ^ stage2RefinementDepth stage ≤ h ^ (1 / 8 : ℝ) := by
        have hstepErr := stage2_tight_error_paid (stage := stage) (L_A := (L_A : ℝ))
          hp h1 par.fine_width hLA
        simpa only [A_tight, hδEq, τ, r] using hstepErr
      exact h1err.trans (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) herr1)
    exact ⟨⟨jet.window, jet.isOpen, jet.mem, jet.reg, jet.bound.trans
      (mul_le_mul_of_nonneg_right herr_paid (mul_nonneg (norm_nonneg u_v) (norm_nonneg w_v)))⟩⟩
  let H : CommonGridFourthNormalMeans cost site phase wave stage m_exit X₀ (Y₀.appendModes P) (Z₀.appendModes R) :=
    ⟨cnt, means_fine, hmov, hread, hstrain⟩
  exact ⟨⟨H⟩, ⟨materialGridMeanData_of_fourthMeans (q := q_codim) stress dual basis site phase wave
    stage m_exit rates cost X₀ (Y₀.appendModes P) (Z₀.appendModes R) H⟩⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 1000000 in
/-- **Unified-`par` Stage-2 End-to-End Unconditional Producer (`PaidMaterialRoomCover` → `P` on `Sum.inr`
+ `MixedPrimaryCover` + exact node provenance + Stage-2 `CommonGridFourthNormalMeans` &
`MaterialGridMeanData ... 2` ON THE SAME `site` AND SAME `par`)**:
Uses **ONE SINGLE shared `par : PhysicalFeedbackParameters n stage`** (e.g., Coordinator's approved
`twoTierSampling`), **ONE SINGLE `site`**, **ONE SINGLE reference wavelength `λ_* = h ^ (e + 2 * par.β)`**,
**ONE SINGLE sampling radius `≤ Rad * h ^ par.β`**, and **ONE SINGLE `PaidMaterialRoomCover`** across
both Stage 0 (`levels_L`) and Stage 2 (`levels_R := stage2RefinementDepth stage`) — matching
`Neon2TwoSchedule` / `Neon2CrossTierSmokeTest` with ZERO separate `par₂`! -/
theorem stage2_fine_primary_and_mean_of_paid_rooms
    {stage m_exit q_codim kFrame count arityCap overlap : ℕ} {J F : Type*} {S : Type}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (hAngle : par.η < blockExponent stage / 400000)
    (hEnough : ((m_exit + 3 : ℕ) : ℝ) * par.β ≤ par.η)
    (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (dv : Test → ℕ) (power : Test → Pos)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k)) (convexK : ∀ k, Convex ℝ (K₀ k))
    (insideK : ∀ k, (0 : NativeMarkSource 96 k) ∈ interior (K₀ k))
    (rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad L α : ℝ)
    (hinvNN : 0 ≤ inverseFee) (hvisPos : 0 < visGap) (hc : 0 < c) (hfreqNN : 0 ≤ freq)
    (hRadNN : 0 ≤ Rad) (hα : 0 < α)
    (hmean0Pos : 0 < ((cost.mean 0).coefficient : ℝ))
    (hmov2Pos : 0 < (cost.meanMovement 2 : ℝ))
    (herr2 : 1 ≤ (cost.meanError 2 : ℝ))
    (L_A : ℝ≥0) (hLA : (L_A : ℝ) * (par.β + par.η) < blockExponent stage / 300) :
    let depth₂ := stage2RefinementDepth stage
    let depthₛ := nativeGridFeedbackDepth n stage
    let J_vel := quarticFeedbackOrder m_exit depthₛ
    let roomCap := normalRegionCount n (Fintype.card idx) overlap
    ∃ (q₂ cap₂ : ℕ) (need₂ : ℕ → ℕ) (material₂ angularOrder₂ : ℕ) (limit : Pos),
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ_sc ρ_sc : ℝ) (mp : 0 < μ_sc) (unit : μ_sc ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phaseInit : idx → Key → X → ℝ) (tuneInit : idx → Key → ℝ)
        (Q order : ℕ),
        let grade₂ := historyGrade depth₂ m_exit need₂
        let countRate := samplingGridCountRate n ((depth₂ * roomCap) * count * cap₂) 2 dv power
        PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_sc L α ρ_sc stage Q p →
        order ≤ Q →
        PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ_sc) stage p →
        (blocks stage).ε = blockExponent stage / 2048 →
        p.amplitude ≤ (limit : ℝ) →
        grade₂ 0 ≤ order → J_vel + 1 + 1 ≤ order →
        let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_sc mp unit stage
          par.β par.beta_pos.le par.fine_width p phaseInit tuneInit
        let h := site.amplitude
        let τ := par.β + par.η
        let u : Pos := roomAperture stage site
        let v : Pos := coarseWidthPos stage site
        let meshFine : Pos := roomMesh par site
        let A_tight := site.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ)
        let r := h ^ (blockExponent stage / 4096)
        let s := fun i : Fin depth₂ ↦ r ^ i.val
        let chartBud := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m_exit depthₛ
        ∀ (phase : Key → M → ℝ) (wave : Key → ℝ),
        let live := site.withMaterialPhases phase wave
        ∀ (X₀ Y₀ Z₀ : Weight),
          HasOnlyLeftLabels X₀ → HasOnlyLeftLabels Y₀ →
          Priced site (renormalize (mixedFourthZeroTensor live X₀ Y₀ Z₀) A_tight) (grade₂ 0) v 1 →
          ∀ {Room : Type} [Fintype Room]
            (cover : PaidMaterialRoomCover (S := S) par site u stress met μ₀ K₀ kFrame count arityCap overlap
              order material₂ angularOrder₂ rowFee inverseFee templateCap visGap highSlow c freq right
              angular spatial₀ Rad Room),
          MaterialPhaseCollar site.atlas site.window →
          ∀ (massB intensityB shapeB frequencyB : ℝ≥0),
            1 ≤ massB → 1 ≤ intensityB → 1 ≤ shapeB →
            let priceP := sampledPrimarySeedRate countRate (massB * intensityB) shapeB frequencyB chartBud J_vel
            ∃ (T : Fin (depth₂ + 1) → Tensor) (family : Fin depth₂ → PhysicalBand n M)
              (φ_R : Key → M → ℝ) (tune_R : Key → ℝ),
              T 0 = renormalize (mixedFourthZeroTensor live X₀ Y₀ Z₀) A_tight ∧
              (∀ i : Fin depth₂, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
              (∀ t : Fin depth₂,
                ∃ address : Fin (family t).count → Room × (ℕ × ℕ × (Fin n → ℤ)),
                  Injective address ∧
                  ∀ pt, (family t).wavelength pt = (bandWidth par depth₂ h t.succ.val) ^ 2 ∧
                    (address pt).2.1 < count ∧ (address pt).2.2.1 < cap₂) ∧
              let P := scaleRightWeight (Real.sqrt A_tight) (PhysicalBand.total family s)
              let live_both := site.withMaterialPhases (mergeLeftRightPhases phase φ_R) (mergeLeftRightWaves wave tune_R)
              P.weight.mean = 0 ∧ HasOnlyRightLabels P ∧ HasRightComponent P ∧
              (∃ coverP : MixedPrimaryCover live_both P,
                (∀ j, coverP.primary j = Sum.inr j.val) ∧
                coverP.countRate = countRate.coefficient ∧
                (coverP.loss : ℝ) = (countRate.loss : ℝ) * τ ∧
                (∀ b z, z ∈ site.obs b →
                  ((P.occupiedLetters {(site.chart b).symm z}).card : ℝ) ≤
                    (countRate.coefficient : ℝ) * h ^ (-((countRate.loss : ℝ) * τ))) ∧
                ∀ (i : Fin 3) b z, z ∈ site.obs b →
                  live_both.observedVelocityWindow P b
                    (quarticFeedbackSourceOrder m_exit depthₛ i) meshFine
                    ⟨priceP.coefficient, priceP.loss + L_A⟩ τ 1 z) ∧
              ∀ (R : Weight), HasRightComponent R →
                Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m_exit
                  X₀ (Y₀.appendModes P) (Z₀.appendModes R)) ∧
                Nonempty (MaterialGridMeanData (q := q_codim) stress dual basis site phase wave stage m_exit
                  rawRates cost X₀ (Y₀.appendModes P) (Z₀.appendModes R) 2) := by
  intro depth₂ depthₛ J_vel roomCap
  have hdepth₂ : 0 < depth₂ := stage2RefinementDepth_pos stage
  obtain ⟨q₂, cap₂, _, _, _, hLeafBuilder₂⟩ :=
    paid_rooms_step_data (S := S) (M := M) (idx := idx) (kFrame := kFrame) (count := count)
      (arityCap := arityCap) (overlap := overlap) (J_vel := J_vel) atlas win par hdepth₂ hAngle hEnough
      stress met μ₀ K₀ compactK convexK insideK rowFee inverseFee templateCap visGap highSlow c freq
      right angular spatial₀ Rad L α 1 hinvNN hvisPos hc hfreqNN hRadNN hα zero_le_one
      (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) (fun _ ↦ half_pos hmean0Pos)
  let need₂ : ℕ → ℕ := fun J₀ ↦ max (J₀ + q₂ + n + 1) (m_exit + 3) + q₂
  let gradeOut₂ : Fin depth₂ → ℕ := fun t ↦ (historyGrade depth₂ m_exit need₂) t.succ
  let material₂ : ℕ := historyMaterialDepth n q₂ m_exit gradeOut₂ (fun _ ↦ q₂)
  let angularOrder₂ : ℕ := Finset.univ.sup fun t : Fin depth₂ ↦ gradeOut₂ t + q₂ + n + 1
  obtain ⟨bill, atom, error, normal, ratio, slowBase, credit, old, limLeaf₂,
    hatomNN, _, hcreditNN, hEntry₂, hDataOf₂⟩ :=
    hLeafBuilder₂ gradeOut₂ material₂ angularOrder₂ le_rfl (fun t ↦
      Finset.le_sup (f := fun i : Fin depth₂ ↦ gradeOut₂ i + q₂ + n + 1) (Finset.mem_univ t))
  let quote₂ := fun t : Fin depth₂ ↦
    earlyLayerQuote atlas win (gradeOut₂ t) (bill t)
      roomCap count cap₂ 2 (atom t) (error t)
  obtain ⟨hLast₂, hHigh₂⟩ := history_grade depth₂ m_exit need₂
  obtain ⟨limGrid₂, hGrid₂⟩ := installed_grid_at (S := S) (M := M) (idx := idx) par hAngle 2 credit hcreditNN
  obtain ⟨limRef₂, hRef₂⟩ := refinement_gate stage quote₂ (fun _ ↦ limGrid₂)
  let C_mov : ℝ := ((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)
  let limMov := stage2MovementCap C_mov (cost.meanMovement 2 : ℝ) hmov2Pos
  obtain ⟨limDraw₂, hDraw₂⟩ :=
    stage0_primary_draw_cover_and_velocity (M := M) (idx := idx) (Test := Test)
      par dv power hdepth₂ count cap₂ overlap m_exit freq slowBase atom hatomNN
  let limA := min (limLeaf₂ : ℝ) (limRef₂ : ℝ)
  let limB := min (limMov : ℝ) (limDraw₂ : ℝ)
  let limit : Pos := ⟨min limA limB,
    lt_min (lt_min limLeaf₂.property limRef₂.property) (lt_min limMov.property limDraw₂.property)⟩
  refine ⟨q₂, cap₂, need₂, material₂, angularOrder₂, limit, ?_⟩
  intro centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phaseInit tuneInit Q order
    grade₂ countRate hCorr hleQ hStd hEps hleLim hStart hOrdVel site h τ u v meshFine A_tight
    r s chartBud phase wave live X₀ Y₀ Z₀ hXleft hYleft hpriced_init Room roomFinite cover collar
    massB intensityB shapeB frequencyB hM hI hS priceP
  have hleLeaf₂ : p.amplitude ≤ (limLeaf₂ : ℝ) := hleLim.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hleRef₂ : p.amplitude ≤ (limRef₂ : ℝ) := hleLim.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hleMov : p.amplitude ≤ (limMov : ℝ) := hleLim.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleDraw₂ : p.amplitude ≤ (limDraw₂ : ℝ) := hleLim.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hunitH, hrHalf, hslots⟩ := hRef₂ h p.positive hleRef₂
  have hrpos : 0 < r := Real.rpow_pos_of_pos site.positive _
  let d₂ : Fin (depth₂ + 1) → Pos := fun i ↦ bandWidthPos par depth₂ site i.val
  have hhead₂ : d₂ 0 = v := Subtype.ext (band_endpoints (h := h) par hdepth₂).1
  obtain ⟨hInside32, hStepData₂⟩ :=
    hDataOf₂ centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phaseInit tuneInit Q order
      hCorr hleQ hStd hEps hleLeaf₂ hOrdVel cover
  let keepBand₂ : Fin depth₂ → Tensor → PhysicalBand n M → Prop := fun t _ layer ↦
    Nonempty (LocalNormals S site layer (m_exit + 2) v (((cost.mean 0).coefficient : ℝ) / 2)) ∧
    MeasuredBandKeep (count := count) (cap := cap₂) (J_vel := J_vel)
      par site atom slowBase freq cover.owner cover.center t layer
  have hStepLayer₂ : ∀ t : Fin depth₂, ∀ Q_cur : Tensor,
      Priced site Q_cur (grade₂ t.castSucc) (d₂ t.castSucc) (if t.val = 0 then 1 else 1) →
      ∃ layer : PhysicalBand n M, keepBand₂ t Q_cur layer ∧
        Priced site (layer.defect site Q_cur) (grade₂ t.succ) (d₂ t.succ) r := by
    intro t Q_cur hQ
    have hQ1 : Priced site Q_cur (grade₂ t.castSucc) (d₂ t.castSucc) 1 := by
      split_ifs at hQ <;> exact hQ
    have hcarry : grade₂ t.castSucc ≤ order := (hHigh₂ t).2.2.2.trans hStart
    have hbud : 8 * (grade₂ t.succ + 1) + 1 + 1 ≤ order := (hHigh₂ t).2.2.1.trans hcarry
    obtain ⟨hSumMask, hRoomData⟩ := hStepData₂ t (grade₂ t.castSucc) Q_cur 1
      (hHigh₂ t).2.1 ((hHigh₂ t).1.trans hcarry) hbud le_rfl hQ1
    obtain ⟨layer, hAddr, hNorm, hSolved⟩ :=
      measured_layer (S := S) atlas win par m_exit count cap₂ overlap gradeOut₂
        bill atom error normal (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) ratio old limLeaf₂
        hEntry₂ site rfl rfl rfl hleLeaf₂ t (hatomNN t) cover.owner cover.center u hInside32
        (fun i ↦ (materialSquarePartition cover.amplitudeBase i : M → ℝ)) hSumMask cover.bumpOverlap
        Q_cur (grade₂ t.castSucc) order 1 credit credit L α le_rfl
        (SlowPairDrawKeep par site t J_vel freq (slowBase t) cover.owner cover.center)
        hQ1 hRoomData
    have hwidth : (d₂ t.succ : ℝ) ≤ Real.sqrt (h ^ blockExponent stage) :=
      (band_range par hdepth₂ p.positive hunitH t.succ.val (Nat.le_of_lt_succ t.succ.isLt)).2.2.1
    have happlied := hGrid₂ atlas win centers scale hs blocks g F₀ sm μ_sc L α ρ_sc mp unit hα
      p phaseInit tuneInit Q hCorr order hleQ hStd hEps (hslots t).1 (grade₂ t.succ) hbud
      (quote₂ t) Q_cur (d₂ t.succ) layer hwidth hSolved
    refine ⟨layer, ⟨hNorm, hAddr⟩, fun j ↦ (happlied j).increase (hslots t).2⟩
  obtain ⟨T, family, hT0, _, hGood₂, hTstep, hTerm₂⟩ :=
    realize_bands_from hdepth₂ site (renormalize (mixedFourthZeroTensor live X₀ Y₀ Z₀) A_tight)
      r hrpos 1 grade₂ d₂ keepBand₂ (hhead₂.symm ▸ hpriced_init) hStepLayer₂
  have hTerm₂' : Priced site (T (Fin.last depth₂)) m_exit (d₂ (Fin.last depth₂)) 1 := by
    dsimp only [grade₂] at hTerm₂
    rwa [hLast₂] at hTerm₂
  obtain ⟨φ_R, tune_R, _, _, cover₀, _, hrate₀, hloss₀, hvel₀⟩ :=
    draw_from_measured_bands (levels := depth₂) (m := m_exit) (count := count)
      (cap := cap₂) (overlap := overlap) par dv power hdepth₂ freq slowBase atom hatomNN site collar
      cover.owner cover.center hInside32 cover.bumpOverlap family (fun t ↦ (hGood₂ t).2)
      massB intensityB shapeB frequencyB hM hI hS limDraw₂ hleDraw₂ hDraw₂
  let P := scaleRightWeight (Real.sqrt A_tight) (PhysicalBand.total family s)
  let coverP_site := scaleRightWeight_cover (Real.sqrt A_tight) cover₀
  let live_both := site.withMaterialPhases (mergeLeftRightPhases phase φ_R) (mergeLeftRightWaves wave tune_R)
  let coverP : MixedPrimaryCover live_both P := historyInstalledCover _ _ coverP_site
  have h2loss_small : 2 * ((L_A : ℝ) * τ) ≤ 1 / 80 := by
    have he := blockExponent_le stage
    linarith only [hLA, he]
  have hmovPaid : C_mov * h ^ (-2 * ((L_A : ℝ) * τ)) ≤ (cost.meanMovement 2 : ℝ) * h ^ (-(1 / 40 : ℝ)) :=
    stage2MovementCap_spec hmov2Pos site.positive hleMov h2loss_small
  have hAddrOut : ∀ t : Fin depth₂,
      ∃ address : Fin (family t).count → Room × (ℕ × ℕ × (Fin n → ℤ)),
        Injective address ∧
        ∀ pt, (family t).wavelength pt = (bandWidth par depth₂ h t.succ.val) ^ 2 ∧
          (address pt).2.1 < count ∧ (address pt).2.2.1 < cap₂ := by
    intro t
    obtain ⟨address, hinj, hsp⟩ := (hGood₂ t).2
    exact ⟨address, hinj, fun pt ↦ ⟨(hsp pt).1, (hsp pt).2.1, (hsp pt).2.2.1⟩⟩
  have hOccOut : ∀ b z, z ∈ site.obs b →
      ((P.occupiedLetters {(site.chart b).symm z}).card : ℝ) ≤
        (countRate.coefficient : ℝ) * h ^ (-((countRate.loss : ℝ) * τ)) := by
    intro b z hz
    have hocc := scaleRightWeight_occupiedLetters_le_active (Real.sqrt A_tight) cover₀ b z hz
    rw [show cover₀.countRate = _ from hrate₀, show (cover₀.loss : ℝ) = _ from hloss₀] at hocc
    exact hocc
  have hP0im : ∀ j, ContMDiff IM IY ∞ ((PhysicalBand.total family s).weight.imagField j) := by
    intro j
    have sn : ∀ t : Fin depth₂, 0 ≤ s t := fun t ↦ pow_nonneg hrpos.le _
    have hraw : (PhysicalBand.total family s).weight.imagField j =
        ((PhysicalBand.raw family).reweight (PhysicalBand.mass family s)).imagPosition j :=
      congrArg (fun Q ↦ Q.imagPosition j) (PhysicalBand.positions family s sn)
    rw [hraw]
    exact ((PhysicalBand.raw family).reweight (PhysicalBand.mass family s)).imagSmooth j
  have hVelOut : ∀ (i : Fin 3) b z, z ∈ site.obs b →
      live_both.observedVelocityWindow P b
        (quarticFeedbackSourceOrder m_exit depthₛ i) meshFine
        ⟨priceP.coefficient, priceP.loss + L_A⟩ τ 1 z := fun i b z hz ↦
    scaleRightWeight_observedVelocityWindow_scale_promote site phase φ_R wave tune_R
      (PhysicalBand.total family s) rfl rfl hP0im L_A τ b
      (quarticFeedbackSourceOrder m_exit depthₛ i) meshFine priceP z (hvel₀ i b z hz)
  have hMeanOut : ∀ (R : Weight), HasRightComponent R →
      Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m_exit
        X₀ (Y₀.appendModes P) (Z₀.appendModes R)) ∧
      Nonempty (MaterialGridMeanData (q := q_codim) stress dual basis site phase wave stage m_exit
        rawRates cost X₀ (Y₀.appendModes P) (Z₀.appendModes R) 2) := fun R hRright ↦
    localNormals_stage2_mean_at_same_par (stage := stage) (m_exit := m_exit) (q_codim := q_codim)
      stress dual basis par rawRates cost site rfl phase wave L_A hLA hmovPaid herr2
      X₀ Y₀ Z₀ R hXleft hYleft hRright T family hrHalf hT0 hTstep hTerm₂'
      (fun i ↦ Classical.choice (hGood₂ i).1)
  exact ⟨T, family, φ_R, tune_R, hT0, hTstep, hAddrOut,
    scaleRightWeight_mean_zero _ rfl, scaleRightWeight_hasOnlyRightLabels _ _,
    scaleRightWeight_hasRightComponent _ _,
    ⟨coverP, fun _ ↦ rfl, hrate₀, hloss₀, hOccOut, hVelOut⟩, hMeanOut⟩

end Stage2EndToEnd

#print axioms weightedJetBound_mono
#print axioms schwartz_seminorm_complex_eq_real
#print axioms registeredPrimaryScale_norm_le
#print axioms gaussianVacuumSchwartz
#print axioms gaussianVacuumSchwartz_apply
#print axioms exists_gaussian_seed_profile_price
#print axioms exists_hermite_moment_count
#print axioms restrictNormalChartBall
#print axioms purchasedNormalRowBounds_restrict
#print axioms exists_room_domain_gate
#print axioms proj_opNorm_le_one
#print axioms nativeMarkUnitBall_geometry
#print axioms PaidMaterialRoomCover
#print axioms SlowPairDrawKeep
#print axioms paid_rooms_step_data
#print axioms prepaidRoomStepLeaf_of_paid_rooms
#print axioms stage0_primary_layer_and_draw_of_paid_rooms
#print axioms localNormals_stage2_mean_at_same_par
#print axioms stage2_fine_primary_and_mean_of_paid_rooms

end CriticalEmbedding.Feedback.Neon2RoomStepLeaf
