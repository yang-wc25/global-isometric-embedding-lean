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
import CriticalEmbedding.Coefficients.PhysicalHermiteWhitening
import CriticalEmbedding.Coefficients.PhysicalHermiteDecay
import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape

/-!
# Round-3 Unconditional Closure of `PrepaidRoomStepLeaf` (Zero `TerminalSampledShape`)

Closes all three sub-obligations of `Neon2RoomToPrimary.PrepaidRoomStepLeaf` unconditionally
from existing `origin/main` modules (with ZERO import of `AbsoluteEndpointThreshold` or
`TerminalSampledShape`), feeding directly into BOTH Stage 0 (`X` on `Sum.inl`) AND Stage 2
(`(P, M_fine)` on `Sum.inr`):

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
   `physical_native_family`, `unit_spatial_coefficients_with_support_prices`, `realize_joint_room`,
   `reached_grid_geometry`, `registered_room_placements`, and `history_owner_envelope` to
   unconditionally produce `PrepaidRoomStepLeaf` (with `keep` carrying the full `SlowPair` draw
   certificate!) for ANY `Priced site T` tensor `T`!
4. **Section 4 — Stage-0 End-to-End Instantiation (`X` on `Sum.inl`)**:
   Wires `paid_rooms_step_data` directly into `installed_grid_mean_at` + `measured_layer` AND
   `stage0_primary_draw_cover_and_velocity`, producing `X` on `Sum.inl` (`mean = 0`,
   `HasOnlyLeftLabels X`), `MixedPrimaryCover`, fine-width `observedVelocityWindow`, and
   Stage-0 `MaterialGridMeanData` from `PaidMaterialRoomCover`!
5. **Section 5 — Acyclic Stage-2 End-to-End Instantiation (`(P, M_fine)` on `Sum.inr`)**:
   Resolves the Stage-2 `(m_high ↔ par, N_high > grade)` dependency cleanly by choosing an
   `m_high`-independent Stage-2 refinement parameter `stage2RefinementParameters n stage m_exit`,
   building `(depth₂, q₂, need₂, grade₂, m_high := grade₂ 0)` acyclically, consuming
   `split_fourth_zero_tensor_tight_priced` at `m_high` on `site₁`, running
   `paid_rooms_step_data` at `N₀ = m_exit` on `site₂` (same failed state, same `reference`,
   same `v = √(h^e)`!), and proving `localNormals_stage2_mean_of_site_transfer` to deliver
   BOTH `CommonGridFourthNormalMeans` AND `MaterialGridMeanData ... stage m_exit ... 2` ON `site₁`
   plus `MixedPrimaryCover` and right-register velocity bounds for `P` on `Sum.inr`!
-/

noncomputable section

open Set Function Metric Filter MeasureTheory Manifold IsManifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical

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
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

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

/-- Exact identity between `repeatGroundCoefficient 1 (P.sheetPolynomial a 1 ...)` and
`nativeSheetEntry 1 d ((P.original a).angular.physicalShape (P.original a).offset z shift)`. -/
theorem repeatGroundCoefficient_one_sheetPolynomial_eq_nativeSheetEntry
    [T2Space M] {H : Type*}
    {μ : H → ∀ d, Measure (NativeMarkSource 96 d)}
    {body : H → ∀ d, Set (NativeMarkSource 96 d)}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {N : NormalMeanChart S k F e σ} {y : X}
    (P : MaterialHaarRoom μ body N y) (a : Fin P.count)
    (z : X) (shift : NativeMarkSource 96 (P.arity a)) (d : ℝ) :
    repeatGroundCoefficient 1 (P.sheetPolynomial a 1 (z, (P.original a).offset z + shift) d) =
      nativeSheetEntry 1 d ((P.original a).angular.physicalShape (P.original a).offset z shift) := by
  simp only [repeatGroundCoefficient, MaterialHaarRoom.sheetPolynomial, nativeSheetEntry,
    NativeAngularField.physicalShape, one_smul]

/-- Coordinate projection from the product space `(∀ b : Fin m, NativeMarkSource 96 (a b))`
has operator norm at most `1`. -/
theorem proj_opNorm_le_one {m : ℕ} (arity : Fin m → ℕ) (a : Fin m) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun b : Fin m ↦ NativeMarkSource 96 (arity b)) a)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa only [one_mul, ContinuousLinearMap.proj_apply] using norm_le_pi_norm x a

/-- `nativeSamplingUnitBall` is compact, convex, and contains `0` in its interior. -/
theorem nativeSamplingUnitBall_geometry (d : ℕ) :
    IsCompact (nativeSamplingUnitBall d) ∧ Convex ℝ (nativeSamplingUnitBall d) ∧
      (0 : NativeMarkSource 96 d) ∈ interior (nativeSamplingUnitBall d) :=
  ⟨nativeSamplingUnitBall_compact d, convex_closedBall 0 1,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one)⟩

end RoomChartRestriction

/-! ## Section 3: `PaidMaterialRoomCover` → Unconditional `PrepaidRoomStepLeaf` -/

section PaidRoomsToPrepaidLeaf

variable {n : ℕ} {M idx : Type*} [Fintype idx] [DecidableEq idx]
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
    (rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad : ℝ) where
  Room : Type
  finiteRoom : Fintype Room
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
  polyBounds : ∀ i, (packet i).PolynomialGaussianBounds (packet i).samplingRadius c freq
  frozenAngular : ∀ i, (packet i).FrozenAngularJets angularOrder angular
  jointCoeff : ∀ i, (packet i).JointCoefficientPrice material u (ball (center i) (24 * (u : ℝ))) spatial₀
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
    {Room : Type} [Fintype Room] (owner : Room → idx) (center : Room → X)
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
private theorem positiveMomentRule_cast_node {Θ M : Type*} {ν₁ ν₂ : Measure Θ}
    {f : Θ → M} {L : ℕ} (h : ν₁ = ν₂) (r : PositiveMomentRule ν₁ f L) :
    (h ▸ r).node = r.node := by
  subst h; rfl

/-- **Per-room assembly helper (Sub-obligations 1 + 2 + 3 on one room `i`)**:
isolated with concrete parameters so Lean elaboration stays fast and modular. -/
private theorem single_room_step_data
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
    (hCollar : closedBall center (64 * (u : ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (hCnt : P.count ≤ count) (hArity : ∀ a, P.arity a ≤ arityCap)
    (hSamp : P.samplingRadius ≤ Rad * site.amplitude ^ par.β)
    (hRows : PurchasedNormalRowBounds N met order P.window (128 * (u : ℝ)) rowFee inverseFee)
    (hPoly : P.PolynomialGaussianBounds P.samplingRadius c freq)
    (hFroz : P.FrozenAngularJets angularOrder angular)
    (hJoint : P.JointCoefficientPrice material u (ball center (24 * (u : ℝ))) spatial₀)
    (hRight : ∀ a, ∀ z ∈ P.window, ∀ θ : K₀ (P.arity a),
      ‖(P.original a).angular.right (z, (P.original a).offset z + P.samplingRadius • θ.val)‖ ≤ right)
    (mask : M → ℝ) (cut : X → ℝ)
    (hMaskSm : ContMDiff IM 𝓘(ℝ, ℝ) ∞ mask)
    (hCutEq : EqOn cut (mask ∘ ((site.chart i).symm : X → M)) (site.chart i).target)
    (hCutSm : ContDiff ℝ ∞ cut) (hCutRng : ∀ x, cut x ∈ Icc (0 : ℝ) 1)
    (hMaskSub : tsupport mask ⊆ (site.chart i).source ∩ (site.chart i) ⁻¹' closedBall center (4 * (u : ℝ)))
    (hJetN : WeightedJetBound (N₀ + 3) u univ cut cutFeeN)
    (hJetJ : WeightedJetBound (grade t + 1) u univ cut cutFeeJ)
    (hTarget : ball center (32 * (u : ℝ)) ⊆ (site.chart i).target)
    (hSign : ∀ z ∈ ball center (24 * (u : ℝ)), ∀ v : X, v ≠ 0 → ∃ a, 0 < inner ℝ (P.originalVectors z a) v)
    (h24_sub_win : ball center (24 * (u : ℝ)) ⊆ P.window)
    (hPosWt : ∀ (z : ball center (24 * (u : ℝ))) (b : Fin 1) (a : Fin P.count),
      let D₀ := restrictNormalChartBall N center u (h24_sub_win.trans P.inDomain)
      let A := P.assignedCover D₀ rfl rfl rfl rfl h24_sub_win
        (fun j ↦ compactK (P.arity j)) hSign
      ((A z).menu b).positiveWeight a ∈ Icc floor (count : ℝ))
    (hGeoAssign :
      let D₀ := restrictNormalChartBall N center u (h24_sub_win.trans P.inDomain)
      let A := P.assignedCover D₀ rfl rfl rfl rfl h24_sub_win
        (fun j ↦ compactK (P.arity j)) hSign
      ∀ (G : SpatialGaussianFamily (site := site) (i := i) A (Fin P.count)),
        G.labels = P.assignedLabels D₀ rfl rfl rfl rfl h24_sub_win
          (fun j ↦ compactK (P.arity j)) hSign →
      let w : Pos := ⟨bandWidth par depth site.amplitude t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∃ geo : ∀ a, G.SelectedLabelGeometry a,
        ∀ a, ForcingJet (max (grade t + q + n + 1) (N₀ + 3) + q) w D₀.domain D₀.domain (geo a).offset R₀ ∧
          ForcingJet (max (grade t + q + n + 1) (N₀ + 3) + q) w D₀.domain D₀.domain (geo a).response R₀)
    (hPrepared : PreparedLayout.{0, 0} (M := M) (S := S) μ₀ K₀ par depth count arityCap q mass
      c hc (grade t) N₀ q stress initialT floor R₀ angular (max 1 spatial₀) Rad cutFeeJ total atom)
    (hLle : L_slots ≤ cap)
    (cells : Fin L_slots → Set (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)))
    (hCellsPos : ∀ l, 0 < (compactMaterialHaar (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a))
      (Measure.pi fun a : Fin P.count ↦ μ₀ (P.arity a))).real (cells l))
    (hCells : JointMomentCells (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a))
      (compactMaterialHaar (univ.pi fun a : Fin P.count ↦ K₀ (P.arity a))
        (Measure.pi fun a : Fin P.count ↦ μ₀ (P.arity a))) q L_slots cells)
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
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ targetFee) :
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
        ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition pt → W.imagField j = A.positions.imagPosition pt →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_, _, _, 0} (W := W) (T := U) S par (grade t) order 2 initialProf L α billT
            site d P_plan.owner j l (A.body pt) := by
  intro h v d step m C_hist fees_hist errorT normalT Cχ B_vis billT
  have hu : 0 < (u : ℝ) := u.property
  have h24_sub_dom : ball center (24 * (u : ℝ)) ⊆ N.domain := h24_sub_win.trans P.inDomain
  let D₀ : NormalMeanChart S kFrame site.reference (site.chart i) site.σ :=
    restrictNormalChartBall N center u h24_sub_dom
  have hClosD₀ : closure D₀.domain = closedBall center (24 * (u : ℝ)) :=
    closure_ball center (mul_pos (by norm_num : (0 : ℝ) < 24) hu).ne'
  have hClosD₀_sub_32 : closure D₀.domain ⊆ ball center (32 * (u : ℝ)) := by
    rw [hClosD₀]
    exact closedBall_subset_ball (by linarith only [hu])
  have hClosD₀_sub_win : closure D₀.domain ⊆ P.window :=
    hClosD₀_sub_32.trans (by rw [hWin]; exact ball_subset_ball (by linarith only [hu]))
  have hD₀_sub_32 : D₀.domain ⊆ ball center (32 * (u : ℝ)) := subset_closure.trans hClosD₀_sub_32
  have hD₀_compact : IsCompact (closure D₀.domain) := by rw [hClosD₀]; exact isCompact_closedBall _ _
  have hD₀_inside : closure D₀.domain ⊆ (site.chart i).target := hClosD₀_sub_32.trans hTarget
  have hD₀_seen : D₀.domain ⊆ site.obs i := hD₀_sub_32.trans hSeen
  have hD₀_source : D₀.domain ⊆ CenteredGaussianMenu.sourceInterior site i :=
    hD₀_sub_32.trans ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith only [hu]))).trans hCollar)
  have hD₀_rows : PurchasedNormalRowBounds D₀ met order D₀.domain (128 * (u : ℝ)) rowFee inverseFee :=
    purchasedNormalRowBounds_restrict center u h24_sub_dom h24_sub_win hRows
  let A_cov := P.assignedCover D₀ rfl rfl rfl rfl h24_sub_win
    (fun a ↦ compactK (P.arity a)) hSign
  let lab := P.assignedLabels D₀ rfl rfl rfl rfl h24_sub_win
    (fun a ↦ compactK (P.arity a)) hSign
  let Θ := (a : Fin P.count) → NativeMarkSource 96 (P.arity a)
  let Kθ : Set Θ := univ.pi fun a : Fin P.count ↦ K₀ (P.arity a)
  let μ_pi : Measure Θ := Measure.pi fun a : Fin P.count ↦ μ₀ (P.arity a)
  let dens : Fin P.count → ℝ≥0 := productDensity μ₀ K₀ P.arity
  let read : ∀ a : Fin P.count, Θ →L[ℝ] NativeMarkSource 96 (P.arity a) :=
    fun a ↦ ContinuousLinearMap.proj (R := ℝ) a
  obtain ⟨gate, hGateSm, hGateSupp, hGateOne⟩ :=
    exists_room_domain_gate hD₀_compact P.openWindow hClosD₀_sub_win
  have hLawEq : ∀ (z : D₀.domain) (a : Fin P.count),
      ((A_cov z).menu (lab z a).1).law (lab z a).2 =
        (compactMaterialHaar Kθ μ_pi).withDensity (fun _ ↦ (dens a : ℝ≥0∞)) :=
    fun _ _ ↦ rfl
  have hInsideGuard : ∀ a : Fin P.count, ∀ x ∈ P.window, ∀ θ : Kθ,
      (x, (P.original a).offset x + P.samplingRadius • read a θ.val) ∈ (P.original a).angular.guard :=
    fun a x hx θ ↦ (P.original a).inside x hx ⟨θ.val a, θ.property a (mem_univ a)⟩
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
      dens hLawEq (fun a ↦ (P.original a).angular) (fun a ↦ (P.original a).offset)
      read P.window P.openWindow (fun a ↦ (P.original a).offsetSmooth) P.samplingRadius
      hInsideGuard gate hGateSm hGateSupp (fun z hz ↦ hGateOne z (subset_closure hz))
      (fun _ _ ↦ rfl) hColEq center u hD₀_sub_32 hCollar d (h ^ par.β) hScales.1
      hScales.2.2.2.2.2.2.2.1 0
  have hGmenuAt (a : Fin P.count) :
      G.menu a = ((P.original a).angular).physicalNativeMenu ((P.original a).offset) P.window
        P.openWindow ((P.original a).offsetSmooth) Kθ (read a) P.samplingRadius (hInsideGuard a)
        gate hGateSm hGateSupp :=
    congrFun hGmenu a
  have hReadMenu (a : Fin P.count) (θ : Kθ) (z : X) (hz : z ∈ D₀.domain) (d₁ : ℝ) :
      (G.menu a).mark θ (d₁, z) =
        repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial a 1
          (z, (P.original a).offset z + P.samplingRadius • read a θ.val) d₁) := by
    rw [hGmenuAt a]
    have h1g := hGateOne z (subset_closure hz)
    let v_sh := (P.original a).angular.physicalShape (P.original a).offset z (P.samplingRadius • read a θ.val)
    change (⟨d₁, 1, (gate z • v_sh).1, (gate z • v_sh).2.1, (gate z • v_sh).2.2.1,
      fun _ ↦ (gate z • v_sh).2.2.2.1, fun _ ↦ (gate z • v_sh).2.2.2.2⟩ :
        PolynomialMark (Fin 1) n (criticalDim n)) = _
    simp only [h1g, one_smul, v_sh, repeatGroundCoefficient, MaterialHaarRoom.sheetPolynomial,
      NativeAngularField.physicalShape]
  have hUnitAll (a : Fin P.count) :
      ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity,
        closure D₀.domain ⊆ interior E.compactCenters ∧
        E.buffer = (Prod.snd : ℝ × X → X) ⁻¹' D₀.domain ∧
        E.density = (fun _ ↦ (dens a : ℝ)) ∧
        E.compactCenters ⊆ P.window ∧
        (∀ θ ∈ Kθ, ∀ z ∈ E.compactCenters, ∀ d₁ : ℝ,
          E.raw =ᶠ[𝓝 (θ, (d₁, z))] fun w ↦ repeatGroundCoefficient (G.menu a).size
            (P.sheetPolynomial a 1 (w.2.2, (P.original a).offset w.2.2 + P.samplingRadius • read a w.1) w.2.1)) := by
    obtain ⟨E, hthick, hbuf, hden, hsubW, hgerm, _⟩ :=
      P.unit_spatial_coefficients_with_support_prices (D₁ := D₀) G a a (read a)
        (fun θ hθ ↦ hθ a (mem_univ a)) hD₀_compact hClosD₀_sub_win
        (by rw [(hGspecs a).2.2.2.1]; exact subset_closure) (dens a : ℝ)
        (fun z _ θ ↦ by rw [(hGspecs a).2.2.2.2.2.2.1, (hGspecs a).2.2.2.2.2.2.2]; simp)
        (hReadMenu a)
    exact ⟨E, hthick, hbuf, hden, hsubW, hgerm⟩
  choose unit hUnitThick hUnitBuf hUnitDens hUnitSubW hUnitGerm using hUnitAll
  obtain ⟨geo, hGeoJets⟩ := hGeoAssign G hGlabels
  obtain ⟨hLawMass, hLawAtom, hDensSpec, priceJ, hPriceMem, hDraw⟩ :=
    hPrepared P.count hCnt P.arity hArity
  let χ := flightWindow center u
  let compactχ := flight_window_compact center u
  let sites := physicalLatticeSites (tsupport χ) compactχ step
  have hPickCell (l : Fin L_slots) : ∃ θ : Kθ, θ ∈ cells l := nonempty_of_measureReal_pos (hCellsPos l)
  choose cellNode hCellNode using hPickCell
  let node : Fin P.count → ↥sites → Fin L_slots → Kθ := fun _ _ l ↦ cellNode l
  obtain ⟨rule₀, hRuleNode, _, _, _⟩ := hCells cellNode hCellNode
  let rule : Fin P.count → ↥sites → PositiveMomentRule (samplingProbability G.law₀)
      (polynomialMoments (polynomialMomentExponent (σ := Axes Θ) q) (coords Kθ)) L_slots :=
    fun _ _ ↦ (congrArg samplingProbability hGlaw₀.symm) ▸ rule₀
  have hRuleSame (a : Fin P.count) (j : ↥sites) : (rule a j).node = node a j :=
    (positiveMomentRule_cast_node (congrArg samplingProbability hGlaw₀.symm) rule₀).trans hRuleNode
  have hGermNat (a : Fin P.count) (x : X) (hx : x ∈ (unit a).compactCenters) (θ : Kθ) (d₁ : ℝ) :
      (unit a).raw =ᶠ[𝓝 (θ.val, (d₁, x))]
        fun w' ↦ nativeSheetEntry (G.menu a).size w'.2.1
          ((P.original a).angular.physicalShape (P.original a).offset w'.2.2 (P.samplingRadius • read a w'.1)) := by
    have hsize1 : (G.menu a).size = 1 := by rw [hGmenuAt a]; rfl
    filter_upwards [hUnitGerm a θ.val θ.property x hx d₁] with w' hw'
    rw [hw']
    generalize hsz : (G.menu a).size = s at hsize1 ⊢
    subst hsize1
    exact repeatGroundCoefficient_one_sheetPolynomial_eq_nativeSheetEntry P a w'.2.2
      (P.samplingRadius • read a w'.1) w'.2.1
  have hFrozenBound (a : Fin P.count) (x : X) (hx : x ∈ (unit a).compactCenters) (θ : Kθ)
      (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 P.samplingRadius) (j : ℕ) (hj : j ≤ grade t + q + n + 1) :
      ‖iteratedFDeriv ℝ j ((P.original a).angular.physicalShape (P.original a).offset x)
        (t₀ • read a θ.val)‖ ≤ angular := by
    obtain ⟨_, _, _, hbd⟩ := hFroz a x (hUnitSubW a hx)
    exact (hbd ⟨θ.val a, θ.property a (mem_univ a)⟩ t₀ ht₀).2 j (hj.trans hAngOrd)
  have hDampBound (a : Fin P.count) (x : X) (hx : x ∈ (unit a).compactCenters) (θ : Kθ)
      (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 P.samplingRadius) (y : X) :
      c * ‖y‖ ^ 2 ≤ ((P.original a).angular.physicalShape (P.original a).offset x (t₀ • read a θ.val)).2.1 y y := by
    have hp := (hPoly x (hUnitSubW a hx) a t₀ ht₀ ⟨θ.val a, θ.property a (mem_univ a)⟩ 0).1 y
    simpa only [MaterialHaarRoom.sheetPolynomial, NativeAngularField.physicalShape, one_smul] using hp
  have hSpatialJet (a : Fin P.count) :
      WeightedJetBound (m + q) ⟨bandWidth par depth h t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        {w' : Θ × (ℝ × X) | w'.1 ∈ Kθ ∧ w'.2.2 ∈ D₀.domain}
        (flightRawShape (⟨0, by rw [hGmenuAt a]; exact Nat.zero_lt_one⟩ : Fin (G.menu a).size) (unit a).raw)
        (max 1 spatial₀) := by
    have hJ := hJoint a (G.menu a).size (unit a).raw
      (fun θ hθ z hz d₁ ↦ hUnitGerm a θ hθ z (interior_subset (hUnitThick a (subset_closure hz))) d₁)
      ⟨0, by rw [hGmenuAt a]; exact Nat.zero_lt_one⟩
    exact weightedJetBound_mono hMat hScales.2.2.2.2.2.1 Subset.rfl (le_max_right 1 spatial₀) hJ
  have hRealize := realize_joint_room D₀ A_cov G hPol par hEnough hdepth h1 t stress hStress
    atlas win hSameAtlas hSameWin T (grade t) q q before order count cap L_slots u
    hSuff (Nat.le_succ q) hHigh (by simpa only [Fintype.card_fin] using hCnt) hLle hD₀_seen hD₀_source met (fun z _ ↦ congrFun hMet z)
    rowFee inverseFee cutFeeN targetFee hinvNN c (max 1 spatial₀) R₀ mass initialT floor hc
    (hGlaw₀.symm ▸ hLawMass) hft hD₀_rows mask hMaskSm center hMaskSub rfl
    (closedBall_subset_ball (by linarith only [hu])) cut hCutEq hCutSm hJetN μ_pi hGlaw₀
    angular Rad cutFeeJ total atom priceJ hPriceMem.2 hDraw huEq hD₀_compact hD₀_inside
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ by change |(1 : ℝ)| ≤ 1; norm_num) hPosWt hJetJ hCutRng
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
  obtain ⟨_, _, hCutActive, plan, hPlanOwner, hPlanMask, hPlanReg, hPlanPrice, hRoomCode, hRoomPts, hRoomJet⟩ :=
    hRoomOut rule hRuleSame
  let vals := registeredFineValues (fun _ : Fin 1 ↦ (0 : ℝ)) h par.η
    (7 * (blockExponent stage / 5120)) initialProf
  let trace : Fin P.count → ↥sites → Fin L_slots →
      (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
      (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop :=
    fun _ _ _ β A₁ D₁ a₁ b₁ ↦
      ‖β‖ ≤ right ∧
      ∀ p' : Fin 1, ∀ w' ≤ needProf,
        RegisteredProfileCosts needProf w' (A₁ p'.val) (D₁ p'.val) (a₁ p'.val) (b₁ p'.val)
          ((1 : ℝ) * h ^ (-par.η) * ((registeredPrimaryWidth d : ℝ) ^ 3 * vals p'.val))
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
  have hBroadAt (a : Fin P.count) (j : ↥sites) (l : Fin L_slots)
      (hzχ : physicalLatticeSite (step : ℝ) j.val ∈ tsupport χ)
      (hcutz : cut (physicalLatticeSite (step : ℝ) j.val) ≠ 0) :
      let z := physicalLatticeSite (step : ℝ) j.val
      let θ := node a j l
      let mk := singleHistoryMark ((G.menu a).mark θ ((d : ℝ), z)) (by rw [hGmenuAt a]; rfl)
      z ∈ closedBall center (4 * (u : ℝ)) ∧
      (∀ y, c * ‖y‖ ^ 2 ≤ mk.damping y y) ∧ ‖broadEntries 0 mk‖ ≤ freq ∧
      ∃ β : Fin 2 → StrongDual ℝ X, ‖β‖ ≤ right ∧
        mk.realCoeff 0 = N.groundVector z mk.frequency (β 0) ∧
        mk.imagCoeff 0 = N.groundVector z mk.frequency (β 1) ∧
        ∃ (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X)),
          trace a j l β A₁ D₁ a₁ b₁ ∧ D₁ 0 = 0 ∧
          (∀ y, A₁ 0 y = registeredPrimaryScale (registeredPrimaryWidth d) *
            (physicalSchwartzChirp 2 0 mk.chirp y * (Real.exp (-mk.damping y y) : ℂ))) ∧
          ∀ p' : Fin 1, ∀ w' ≤ needProf,
            RegisteredProfileCosts needProf w' (A₁ p'.val) (D₁ p'.val) (a₁ p'.val) (b₁ p'.val)
              ((1 : ℝ) * h ^ (-par.η) * ((registeredPrimaryWidth d : ℝ) ^ 3 * vals p'.val)) := by
    intro z θ mk
    have hz4 : z ∈ closedBall center (4 * (u : ℝ)) := hPosχ z hzχ hcutz
    have hzD₀ : z ∈ D₀.domain := closedBall_subset_ball (by linarith only [hu]) hz4
    have hzWin : z ∈ P.window := h24_sub_win hzD₀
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
      ⟨θ.val a, θ.property a (mem_univ a)⟩ (d : ℝ)
    have hdampEq : mk.damping = markHessianForm ((P.original a).angular.hessian
        (z, (P.original a).offset z + P.samplingRadius • read a θ.val))
        (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM := by
      rw [hmkEq]; exact hentry.2.2.2.1
    have hchirpEq : mk.chirp = markHessianForm ((P.original a).angular.hessian
        (z, (P.original a).offset z + P.samplingRadius • read a θ.val))
        (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM := by
      rw [hmkEq]; exact hentry.2.2.2.2.1
    have hbroadLe : ‖broadEntries 0 mk‖ ≤ freq := by
      have hbe : broadEntries 0 mk = (P.original a).gaussianParameters z (P.samplingRadius • θ.val a) := by
        rw [hmkEq]
        simp only [broadEntries, hentry.2.2.1, hentry.2.2.2.1, hentry.2.2.2.2.1,
          hentry.2.2.2.2.2.1, hentry.2.2.2.2.2.2.1]
        rfl
      rw [hbe]
      simpa only [MaterialHaarRoom.sheetPolynomial_parameters] using hpolyAt.2
    have hdampLo : ∀ y, c * ‖y‖ ^ 2 ≤ mk.damping y y := by
      intro y
      rw [hdampEq]
      simpa only [MaterialHaarRoom.sheetPolynomial, one_smul] using hpolyAt.1 y
    have hQimNorm : ‖mk.damping‖ ≤ freq := by
      have h2 := hbroadLe
      simp only [broadEntries, Prod.norm_def, max_le_iff] at h2
      exact h2.2.1
    have hQreNorm : ‖mk.chirp‖ ≤ freq := by
      have h2 := hbroadLe
      simp only [broadEntries, Prod.norm_def, max_le_iff] at h2
      exact h2.2.2.1
    obtain ⟨A₁, D₁, a₁, b₁, hD0, hA0, hProf⟩ :=
      hInitProf ((P.original a).angular.hessian (z, (P.original a).offset z + P.samplingRadius • read a θ.val))
        hphys.2.2.1 hphys.2.2.2.2.1 (by rwa [← hdampEq]) (by rwa [← hdampEq]) (by rwa [← hchirpEq])
        (registeredPrimaryWidth d)
    have hβbd : ‖(P.original a).angular.right (z, (P.original a).offset z + P.samplingRadius • read a θ.val)‖ ≤ right :=
      hRight a z hzWin ⟨θ.val a, θ.property a (mem_univ a)⟩
    refine ⟨hz4, hdampLo, hbroadLe, (P.original a).angular.right _, hβbd, ?_, ?_,
      A₁, D₁, a₁, b₁, ⟨hβbd, hProf⟩, hD0, ?_, hProf⟩
    · rw [hmkEq]; exact hentry.2.2.2.2.2.1
    · rw [hmkEq]; exact hentry.2.2.2.2.2.2.1
    · intro y; rw [hdampEq, hchirpEq]; exact hA0 y
  have hPlaced :=
    G.registered_room_placements hPol T C_hist q step d cut q L_slots (coords Kθ) χ compactχ
      rule node hRuleSame (fun a ↦ le_of_eq (hGspecs a).1.symm) hActiveTube
      (fun a ↦ by rw [hGmenuAt a]; rfl) (fun a ↦ by rw [hGmenuAt a]; rfl)
      (fun a ↦ by rw [hGmenuAt a]; rfl) (fun a ↦ by rw [hGmenuAt a]; rfl)
      par (grade t) order 2 initialProf L α billT le_rfl (fun a ↦ (hGspecs a).2.2.1)
      needProf moments stress rowFee inverseFee freq right c hc
      (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) initialProf
      (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) hinitProfNN (fun _ ↦ needProf)
      (fun _ ↦ hNeed8) (fun _ ↦ le_rfl) hManyMom N met hStress P.window P.inDomain
      (fun z _ ↦ congrFun hMet z) center h1 trace
      (by simp only [one_mul]; exact le_rfl) le_rfl
      (by
        intro z hzχ hcutz
        have h1 := hPosχ z hzχ hcutz
        rwa [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm])
      (by
        have h1 := hScales.2.2.2.2.2.2.1
        rwa [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm])
      (by
        rwa [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm])
      (by
        rwa [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm])
      hRows128
      (by
        rwa [show 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 = (u : ℝ) from huEq.symm])
      (fun a j l hzχ hcutz _ ↦ (hBroadAt a j l hzχ hcutz).2)
  refine ⟨G.activeRoom hPol T C_hist q step d cut
      (fun a ↦ PhysicalStencil.fromPolynomialRule q (coords Kθ) step χ compactχ (rule a)),
    plan, hPlanOwner, hPlanMask, hPlanReg, hPlanPrice, hRoomCode, hRoomPts, hRoomJet, ?_⟩
  intro pt
  obtain ⟨f, g, hfSm, hgSm, htf, htg, ⟨a, j, l, hcode, _, _, hRet⟩, hSolved⟩ := hPlaced pt
  have hzCode : physicalLatticeSite (step : ℝ)
      ((G.activeRoom hPol T C_hist q step d cut
        (fun a ↦ PhysicalStencil.fromPolynomialRule q (coords Kθ) step χ compactχ (rule a))).code pt).2.2 =
      physicalLatticeSite (step : ℝ) j.val := by
    rw [hcode]
  have hzχ : physicalLatticeSite (step : ℝ) j.val ∈ tsupport χ :=
    (mem_physicalLatticeSites (tsupport χ) compactχ step j.val).mp j.property
  have hcutz : cut (physicalLatticeSite (step : ℝ) j.val) ≠ 0 := by
    rw [← hzCode]; exact hCutActive pt
  have hB := hBroadAt a j l hzχ hcutz
  have hRet' : PlacedReturn (site := site) (i := i) N 0 (h ^ par.β) (ball center (8 * (u : ℝ)))
      (physicalLatticeSite (step : ℝ) j.val) d
      (singleHistoryMark ((G.menu a).mark (node a j l) ((d : ℝ), physicalLatticeSite (step : ℝ) j.val))
        (by rw [hGmenuAt a]; rfl))
      (trace a j l) f g := by
    simpa only [← huEq] using hRet
  obtain ⟨hsbNN, hξle, hOsub, hSlow⟩ :=
    hSlowEnv (physicalLatticeSite (step : ℝ) j.val) _ (trace a j l) f g hB.1 hB.2.2.1 hRet'
      (fun β A₁ D₁ a₁ b₁ ht ↦ ht)
  refine ⟨f, g, hfSm, hgSm, htf, htg, ?_, ?_⟩
  · rw [hzCode]
    exact ⟨hB.1, hOsub, hsbNN, _, hξle, hSlow⟩
  · intro W U jW lU hre him hUre hUim
    rw [hPlanOwner]
    exact hSolved W U jW lU hre him hUre hUim

/-- **Concrete Room-Level Step Data (preserving `cover.Room, cover.owner, cover.center` definitionally)**:
produces `inside, mask, partition, roomData` directly on `cover.Room` with `SlowPairDrawKeep`,
feeding BOTH `PrepaidRoomStepLeaf` (below) AND `measured_layer` without any type casts! -/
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
            ∀ (cover : PaidMaterialRoomCover (S := S) par site u stress met μ₀ K₀ kFrame count arityCap overlap
                order material angularOrder rowFee inverseFee templateCap visGap highSlow c freq right
                angular spatial₀ Rad),
            letI := cover.finiteRoom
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
              let mask := fun i : cover.Room ↦ (materialSquarePartition cover.amplitudeBase i : M → ℝ)
              (∀ x, ∑ i, mask i x = 1) ∧
              ∀ i : cover.Room,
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
  obtain ⟨q, hqPos, hqOrd, cap, hcapPos, reserve, hresPos, hCellsAll⟩ :=
    joint_product_cells (n := n) (stage := stage) (levels := depth) μ₀ K₀ par hdepth count arityCap
      compactK convexK insideK
  refine ⟨q, cap, hqPos, hcapPos, hqOrd, ?_⟩
  intro grade material angularOrder hMatDepth hAngOrd
  obtain ⟨partFee, hpartFeePos, hPartPurchase⟩ :=
    registered_partition_purchase.{0, _, _} atlas win overlap
  obtain ⟨R₀, hR₀nn, limAssign, hAssign⟩ :=
    MaterialHaarRoom.assigned_band_prices.{0, _} (n := n) (M := M) («ι» := idx) (Vg := S) (qFrame := kFrame)
      par hdepth count q N₀ material grade (fun _ ↦ q) hMatDepth templateCap visGap highSlow hvisPos
  let floor : ℝ := Real.exp (-((templateCap * templateCap) * ((count : ℝ) / visGap)))
  have hfloorPos : 0 < floor := Real.exp_pos _
  obtain ⟨mass, hmass1, hJointEntry⟩ :=
    joint_layer_entry.{_} (M := M) (S := S) μ₀ K₀ par hdepth hAngle count arityCap q cap hqOrd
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
  let needProf : ℕ := max (Finset.univ.sup fun t : Fin depth ↦ 8 * (grade t + 1) + 1) (J_vel + 1)
  have hNeed8 (t : Fin depth) : 8 * (grade t + 1) + 1 ≤ needProf :=
    (Finset.le_sup (f := fun i : Fin depth ↦ 8 * (grade i + 1) + 1) (Finset.mem_univ t)).trans (le_max_left _ _)
  have hNeedVel : J_vel + 1 ≤ needProf := le_max_right _ _
  obtain ⟨initialProf, hinitProfNN, hInitProf⟩ :=
    exists_gaussian_seed_profile_price n needProf c freq hc hfreqNN
  obtain ⟨moments, hManyMom⟩ := exists_hermite_moment_count par
  let Cχ := (history_fine_masks n 0 needProf).choose
  let B_vis := historyVisitBound L α rowFee inverseFee freq right Cχ
  let bill : Fin depth → ℝ := fun t ↦
    coveredColumnCost par (grade t) kFrame stress (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ (1 : ℝ)) initialProf L α B_vis rowFee inverseFee c (1 / 4) moments 1 hc
  let slowBase : Fin depth → ℝ := fun _ ↦
    historyOwnerPrice par J_vel needProf kFrame stress L α rowFee inverseFee freq right
      (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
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
  refine ⟨bill, atom, error, normal, ratio, slowBase, initialProf, old, limit,
    hatomNN, fun t ↦ (hRatioGood t).1, hinitProfNN, hEntryLim, ?_⟩
  intro centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phase tune Q order
    hCorr hleQ hStd hEps hleLim hOrdVel site u cover
  letI := cover.finiteRoom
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
  intro t before T targetFee hSuff hHigh hOrd8 hft hPriced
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
  have hPosWt : ∀ (z : ball (cover.center i) (24 * (u : ℝ))) (b : Fin 1) (a : Fin P.count),
      let D₀ := restrictNormalChartBall N (cover.center i) u h24_sub_dom
      let A := P.assignedCover D₀ rfl rfl rfl rfl h24_sub_win (fun j ↦ compactK (P.arity j)) hSign
      ((A z).menu b).positiveWeight a ∈ Icc floor (count : ℝ) := by
    intro z b a
    let D₀ := restrictNormalChartBall N (cover.center i) u h24_sub_dom
    let A_cov := P.assignedCover D₀ rfl rfl rfl rfl h24_sub_win (fun j ↦ compactK (P.arity j)) hSign
    let lab := P.assignedLabels D₀ rfl rfl rfl rfl h24_sub_win (fun j ↦ compactK (P.arity j)) hSign
    let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
    let Kθ : Set Θ := univ.pi fun j : Fin P.count ↦ K₀ (P.arity j)
    let μ_pi : Measure Θ := Measure.pi fun j : Fin P.count ↦ μ₀ (P.arity j)
    let dens : Fin P.count → ℝ≥0 := productDensity μ₀ K₀ P.arity
    let read : ∀ j : Fin P.count, Θ →L[ℝ] NativeMarkSource 96 (P.arity j) :=
      fun j ↦ ContinuousLinearMap.proj (R := ℝ) j
    have hClosD₀ : closure D₀.domain = closedBall (cover.center i) (24 * (u : ℝ)) :=
      closure_ball _ (mul_pos (by norm_num : (0 : ℝ) < 24) u.property).ne'
    have hClosSubWin : closure D₀.domain ⊆ P.window := by
      rw [hClosD₀, cover.window_eq i]; exact closedBall_subset_ball (by linarith only [u.property])
    obtain ⟨gate, hGateSm, hGateSupp, hGateOne⟩ :=
      exists_room_domain_gate (by rw [hClosD₀]; exact isCompact_closedBall _ _) P.openWindow hClosSubWin
    obtain ⟨G_tmp, _, _, hGlab_tmp, _, _, _⟩ :=
      SpatialGaussianFamily.physical_native_family (site := site) (i := cover.owner i) (A := A_cov)
        lab μ_pi inferInstance (isCompact_univ_pi fun j ↦ compactK (P.arity j))
        dens (fun _ _ ↦ rfl) (fun j ↦ (P.original j).angular) (fun j ↦ (P.original j).offset)
        read P.window P.openWindow (fun j ↦ (P.original j).offsetSmooth) P.samplingRadius
        (fun j x hx θ ↦ (P.original j).inside x hx ⟨θ.val j, θ.property j (mem_univ j)⟩)
        gate hGateSm hGateSupp (fun y hy ↦ hGateOne y (subset_closure hy)) (fun _ _ ↦ rfl)
        (fun y j θ ↦ (P.original j).realizes y.1 (h24_sub_win y.2) ⟨θ.val j, θ.property j (mem_univ j)⟩)
        (cover.center i) u (ball_subset_ball (by linarith only [u.property])) (cover.collar i)
        ⟨bandWidth par depth site.amplitude t.succ.val, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        (site.amplitude ^ par.β) hScales.1 hScales.2.2.2.2.2.2.2.1 0
    obtain ⟨_, _, hwt⟩ := hAssignAt G_tmp hGlab_tmp
    exact hwt z b a
  have hGeoAssign :
      let D₀ := restrictNormalChartBall N (cover.center i) u (h24_sub_win.trans P.inDomain)
      let A := P.assignedCover D₀ rfl rfl rfl rfl h24_sub_win (fun j ↦ compactK (P.arity j)) hSign
      ∀ (G : SpatialGaussianFamily (site := site) (i := cover.owner i) A (Fin P.count)),
        G.labels = P.assignedLabels D₀ rfl rfl rfl rfl h24_sub_win (fun j ↦ compactK (P.arity j)) hSign →
      let w : Pos := ⟨bandWidth par depth site.amplitude t.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∃ geo : ∀ a, G.SelectedLabelGeometry a,
        ∀ a, ForcingJet (max (grade t + q + n + 1) (N₀ + 3) + q) w D₀.domain D₀.domain (geo a).offset (R₀ t) ∧
          ForcingJet (max (grade t + q + n + 1) (N₀ + 3) + q) w D₀.domain D₀.domain (geo a).response (R₀ t) := by
    intro G hLab
    obtain ⟨geo, hgeo, _⟩ := hAssignAt G hLab
    exact ⟨geo, hgeo⟩
  obtain ⟨L_slots, _, hLle, cells, hCellsSpec, hCells⟩ :=
    hCellsAll P.count (cover.count_le i) P.arity (cover.arity_le i)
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
  exact single_room_step_data atlas win par hdepth hEnough stress met μ₀ K₀ compactK t grade before
    hSuff hHigh ((history_material_depth q N₀ material grade (fun _ ↦ q)).mp hMatDepth t).1
    (hAngOrd t) hManyMom rowFee inverseFee (partFee (N₀ + 3)) (partFee (grade t + 1)) targetFee targetCap
    floor (R₀ t) mass (total t) (atom t) c freq right angular spatial₀ Rad L α initialProf (slowBase t)
    hinvNN hc hinitProfNN hft scale site rfl rfl h1 u rfl (cover.owner i) (cover.center i) N
    (cover.stress_eq i) (cover.metric_eq i) P (cover.window_eq i) (cover.seen i) (cover.collar i)
    (cover.count_le i) (cover.arity_le i) (cover.sampling_le i) hRows128 (cover.polyBounds i)
    (cover.frozenAngular i) (cover.jointCoeff i) (cover.rightBound i)
    (materialSquarePartition cover.amplitudeBase i : M → ℝ)
    (materialChartPart (site.chart (cover.owner i)) (materialSquarePartition cover.amplitudeBase i : M → ℝ))
    hPartI.1 hPartI.2.1 hPartI.2.2.1
    hPartI.2.2.2.1 hPartI.2.2.2.2.1 (hPartI.2.2.2.2.2.2.2 N₀ (grade t)).1
    (hPartI.2.2.2.2.2.2.2 N₀ (grade t)).2 (hTarget32 i) hSign h24_sub_win hPosWt hGeoAssign (hPrep t)
    hLle cells (fun l ↦ lt_of_lt_of_le hresPos (hCellsSpec l).2) hCells hGeoRoom.2.2.2
    hScales needProf (hNeed8 t)
    (fun H hsymm him hlo hhiIm hhiRe d₀ ↦ hInitProf H hsymm him hlo hhiIm hhiRe d₀
      site.amplitude par.η (7 * (blockExponent stage / 5120)) site.positive h1 par.eta_pos.le)
    hEnvAt T hPriced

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
            PaidMaterialRoomCover (S := S) par site u stress met μ₀ K₀ kFrame count arityCap overlap
              order material angularOrder rowFee inverseFee templateCap visGap highSlow c freq right
              angular spatial₀ Rad →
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
    hCorr hleQ hStd hEps hleLim hOrdVel site u cover t before T targetFee
    hSuff hHigh hOrd8 hft hPriced
  obtain ⟨hInside, hStep⟩ := hData centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phase tune
    Q order hCorr hleQ hStd hEps hleLim hOrdVel cover
  obtain ⟨hSumMask, hRoomData⟩ := hStep t before T targetFee hSuff hHigh hOrd8 hft hPriced
  letI := cover.finiteRoom
  exact ⟨⟨cover.Room, cover.finiteRoom, cover.owner, cover.center, u, rfl, hInside,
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
    ∃ (q_st cap_st : ℕ) (need : ℕ → ℕ) (material angularOrder : ℕ) (limit : Pos),
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q_codim) stress dual basis atlas win
        stage m rates cost fraction ∧
      (limit : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q_codim) stress dual basis atlas win
        stage m rates (compactPhysicalBook cost) fraction ∧
      let grade := historyGrade depth N need
      let roomCap := normalRegionCount n (Fintype.card idx) overlap
      let countRate := samplingGridCountRate n ((depth * roomCap) * count * cap_st) 2 dv power
      ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ_sc ρ_sc : ℝ) (mp : 0 < μ_sc) (unit : μ_sc ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phaseInit : idx → Key → X → ℝ) (tuneInit : idx → Key → ℝ)
        (Q order : ℕ),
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
        let u : Pos := ⟨33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
          div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)⟩
        let r := h ^ (blockExponent stage / 4096)
        let scales := fun i : Fin depth ↦ r ^ i.val
        let vFine : Pos := ⟨Real.sqrt (h ^ (blockExponent stage + 2 * par.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let chartBud := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depthₛ
        PaidMaterialRoomCover (S := S) par site u stress met μ₀ K₀ kFrame count arityCap overlap
          order material angularOrder rowFee inverseFee templateCap visGap highSlow c freq right
          angular spatial₀ Rad →
        MaterialPhaseCollar site.atlas site.window →
        ∀ (massB intensityB shapeB frequencyB : ℝ≥0),
          1 ≤ massB → 1 ≤ intensityB → 1 ≤ shapeB →
          let price := sampledPrimarySeedRate countRate (massB * intensityB) shapeB frequencyB chartBud J_vel
          ∃ (T : Fin (depth + 1) → Tensor) (family : Fin depth → PhysicalBand n M)
            (φ : Key → M → ℝ) (tune : Key → ℝ),
            T 0 = site.demand ∧
            (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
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
  intro depth depthₛ N J_vel cost par
  have hdepth : 0 < depth := (refinement_depth stage).choose_spec.1
  obtain ⟨hAngle, hEnough⟩ :=
    history_priced_reserve (κ := Key) (q := q_codim) stress dual basis atlas win stage m rates cost
  have hFeePos : ∀ _ : Fin depth, 0 < ((cost.mean 0).coefficient : ℝ) / 2 := fun _ ↦ by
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
  let grade := historyGrade depth N need
  let gradeOut : Fin depth → ℕ := fun t ↦ grade t.succ
  let material : ℕ := historyMaterialDepth n q_st N gradeOut (fun _ ↦ q_st)
  let angularOrder : ℕ := Finset.univ.sup fun t : Fin depth ↦ gradeOut t + q_st + n + 1
  obtain ⟨bill, atom, error, normal, ratio, slowBase, credit, old, limLeaf,
    hatomNN, _, hcreditNN, hEntry, hDataOf⟩ :=
    hLeafBuilder gradeOut material angularOrder le_rfl (fun t ↦
      Finset.le_sup (f := fun i : Fin depth ↦ gradeOut i + q_st + n + 1) (Finset.mem_univ t))
  let quote := fun t : Fin depth ↦
    earlyLayerQuote atlas win (gradeOut t) (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap_st 2 (atom t) (error t)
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
    hCorr hleQ hStd hEps hleLim hStart hOrdVel hExitCap site h u r scales vFine chartBud
    cover collar massB intensityB shapeB frequencyB hM hI hS price
  have hleMean : p.amplitude ≤ (limMean : ℝ) := hleLim.trans (min_le_left _ _)
  have hleLeaf : p.amplitude ≤ (limLeaf : ℝ) := hleLim.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleDraw : p.amplitude ≤ (limDraw : ℝ) := hleLim.trans ((min_le_right _ _).trans (min_le_right _ _))
  letI := cover.finiteRoom
  obtain ⟨hInside32, hStepData⟩ :=
    hDataOf centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phaseInit tuneInit Q order
      hCorr hleQ hStd hEps hleLeaf hOrdVel cover
  let keepBand : Fin depth → Tensor → PhysicalBand n M → Prop := fun t _ layer ↦
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d : ℝ) * h ^ par.β,
      mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ address : Fin layer.count → cover.Room × (ℕ × ℕ × (Fin n → ℤ)), Injective address ∧
      ∀ pt, let a := address pt
      layer.wavelength pt = (d : ℝ) ^ 2 ∧ a.2.1 < count ∧ a.2.2.1 < cap_st ∧
      ∃ (wt : ℝ) (body : Set M) (f g : M → Y),
        wt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
        layer.primary.realPosition pt = Real.sqrt wt • f ∧
        layer.primary.imagPosition pt = Real.sqrt wt • g ∧
        IsClosed body ∧ body ⊆ site.window (cover.owner a.1) ∧
        tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
        (∀ x ∈ body, ‖site.chart (cover.owner a.1) x - physicalLatticeSite (step : ℝ) a.2.2.2‖ ≤
          (d : ℝ) * (2 / h ^ par.β)) ∧
        SlowPairDrawKeep par site t J_vel freq (slowBase t) cover.owner cover.center a.1 a.2 wt body f g
  obtain ⟨T, family, hT0, hKeep, hTstep, hMatData⟩ :=
    hMean centers scale hs blocks g F₀ sm μ_sc L α ρ_sc mp unit hα p phaseInit tuneInit
      Q hCorr order hleQ hStd hEps hleMean hStart keepBand (by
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
          hQ hRoomData)
  obtain ⟨φ, tune, hUmean, hUleft, coverU, hUprim, hUrate, hUloss, hUvel⟩ :=
    hDraw site hleDraw collar (Fintype.equivFin cover.Room).symm cover.owner cover.center
      (fun i ↦ (closedBall_subset_ball (by linarith only [u.property])).trans (hInside32 i))
      cover.bumpOverlap (fun i ↦ closedBall (cover.center i) (16 * (u : ℝ)))
      (fun i ↦ isCompact_closedBall _ _) (fun _ ↦ count) (fun _ ↦ cap_st)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) family
      (fun t ↦ retained_of_measured_address par site t (atom t) freq (slowBase t)
        cover.owner cover.center (family t) (hKeep t))
      massB intensityB shapeB frequencyB hM hI hS
  exact ⟨T, family, φ, tune, hT0, hTstep, hUmean, hUleft,
    ⟨coverU, hUprim, hUrate, hUloss, hUvel⟩, hMatData⟩

end Stage0EndToEnd

/-! ## Section 5: Acyclic Stage-2 End-to-End Closure (`(P, M_fine)` on `Sum.inr`) -/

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

/-- **`m_high`-independent Stage-2 refinement parameters**:
chosen purely from `(n, stage, m_exit)` BEFORE `need₂, grade₂, m_high, par₁` so the Stage-2
dependency order is 100% acyclic! -/
def stage2RefinementParameters (n stage m_exit : ℕ) : PhysicalFeedbackParameters n stage :=
  let e := blockExponent stage
  let mg := physicalFeedbackMargin stage
  have he : 0 < e := blockExponent_pos stage
  have hmg : 0 < mg := physicalFeedbackMargin_pos stage
  let η₂ := min (e / 500000) (mg / 8)
  have hη₂ : 0 < η₂ := lt_min (by positivity) (by positivity)
  let β₂ := min (e / 8192) (min (η₂ / ((m_exit + 3 : ℕ) : ℝ)) (mg / (16 * ((n + 1 : ℕ) : ℝ))))
  have hβ₂ : 0 < β₂ :=
    lt_min (by positivity) (lt_min (div_pos hη₂ (by positivity)) (div_pos hmg (by positivity)))
  { β := β₂
    η := η₂
    beta_pos := hβ₂
    eta_pos := hη₂
    fine_width := by
      have h1 : β₂ ≤ e / 8192 := min_le_left _ _
      linarith only [h1]
    determinant_loss := by
      have h1 : η₂ ≤ mg / 8 := min_le_right _ _
      have h2 : β₂ ≤ mg / (16 * ((n + 1 : ℕ) : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
      have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h3 : 2 * (n : ℝ) * β₂ ≤ mg / 8 := by
        calc
          2 * (n : ℝ) * β₂ ≤ 2 * ((n + 1 : ℕ) : ℝ) * (mg / (16 * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) h2 hβ₂.le (by positivity)
          _ = mg / 8 := by field_simp [hnp.ne']; ring
      linarith only [h1, h3] }

theorem stage2RefinementParameters_spec (n stage m_exit : ℕ) :
    let par₂ := stage2RefinementParameters n stage m_exit
    par₂.η < blockExponent stage / 400000 ∧
    ((m_exit + 3 : ℕ) : ℝ) * par₂.β ≤ par₂.η ∧
    par₂.β ≤ blockExponent stage / 8192 := by
  intro par₂
  have he : 0 < blockExponent stage := blockExponent_pos stage
  refine ⟨?_, ?_, min_le_left _ _⟩
  · have h1 : par₂.η ≤ blockExponent stage / 500000 := min_le_left _ _
    linarith only [h1, he]
  · have h1 : par₂.β ≤ par₂.η / ((m_exit + 3 : ℕ) : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    have hpos : (0 : ℝ) < ((m_exit + 3 : ℕ) : ℝ) := by positivity
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hpos).mp h1)

/-- Helper: pointwise value bound for a single realized normal mean field in terms of
`normalMeanOccupiedPrice` (mirrors `MaterialTargetJets.placedNormalMean_value_le_occupied`). -/
private theorem placedNormalMean_value_le_occupied_here
    {k J : ℕ} {S : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {v : Pos} (L : Site) (owner : idx)
    (D : NormalMeanChart S k L.G (L.chart owner) L.slope)
    (cost : RealizedNormalMean.SourcePrices D J v) (U : QuarticMeanField n M)
    (supp : tsupport U.field ⊆ (L.chart owner).symm '' D.support)
    (ann : ∀ z ∈ D.domain, ∀ q ∈ (D.row z).ker, D.forcing z q = 0)
    (germ : ∀ z ∈ D.domain, U.field ∘ ((L.chart owner).symm : X → M) =ᶠ[𝓝 z] D.position)
    (x : M) :
    ‖U.field x‖ ≤ normalMeanOccupiedPrice ((L.chart owner).symm '' D.support) x
      ((normalMeanChartPrice L J : ℝ) * cost.positionPrice D) := by
  by_cases hit : x ∈ (L.chart owner).symm '' D.support
  · simp only [normalMeanOccupiedPrice, if_pos hit]
    obtain ⟨y, hy, hyx⟩ := hit
    have yd : y ∈ D.domain := D.buffered hy
    let Fc := L.G ∘ ((L.chart owner).symm : X → M)
    let cols := fun (i : Fin k) (z : X) ↦ D.frame z (EuclideanSpace.single i 1)
    let N := inImageNormalDisplacement L.slope Fc cols (RealizedNormalMean.signedForm D)
    let ident := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    have tables := inImage_frame_velocity_selfGram_jetBudgets L.slope Fc D.frame ident
      (RealizedNormalMean.signedForm D) D.openDomain J v cost.upper cost.lower cost.forcing
      cost.frame 1 cost.row cost.positive cost.shape (RealizedNormalMean.signedForm_smooth D)
      cost.classBound cost.rowJets cost.forcingJets cost.frameJets
      (RealizedNormalMean.id_strength_budget (k := k) D.domain (J + 1) v)
    have position : JetBudget (J + 1) v D.domain D.domain N (cost.positionPrice D) := tables.1
    have atZero : ‖N y‖ ≤ cost.positionPrice D := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using position.2.2 0 (Nat.zero_le _) y yd
    have same : U.field x = N y := by
      calc
        U.field x = U.field ((L.chart owner).symm y) := congrArg U.field hyx.symm
        _ = D.position y := (germ y yd).eq_of_nhds
        _ = N y := RealizedNormalMean.position_eq_inImage D y yd (ann y yd)
          (UniformPolar.injective_of_lower (normalRowEntryMap L.slope Fc cols y)
            cost.lower cost.positive (cost.classBound y yd).2)
    let T := L.atlas.returnedVelocityTransition L.window L.closed L.inside J
    have transOne : (1 : ℝ≥0) ≤ T := by
      change (1 : ℝ) ≤ L.atlas.integerPacketTransitionCost L.window L.closed L.inside J
      exact (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside J).1
    have sumOne : (1 : ℝ≥0) ≤ ∑ p ∈ Finset.range (J + 1), (p.factorial : ℝ≥0) * T ^ p := by
      have h := Finset.single_le_sum (s := Finset.range (J + 1))
        (f := fun p : ℕ ↦ (p.factorial : ℝ≥0) * T ^ p) (fun _ _ ↦ zero_le _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ J))
      simpa only [Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul] using h
    have twoOne : (1 : ℝ≥0) ≤ 2 ^ J := by
      simpa only [one_pow] using pow_le_pow_left₀ (zero_le _) (show (1 : ℝ≥0) ≤ 2 by norm_num) J
    have powOne : (1 : ℝ≥0) ≤ T ^ (J + 1) := by
      simpa only [one_pow] using pow_le_pow_left₀ (zero_le _) transOne (J + 1)
    have chartOne : (1 : ℝ≥0) ≤ normalMeanChartPrice L J := by
      change 1 ≤ (2 : ℝ≥0) ^ J * (∑ p ∈ Finset.range (J + 1), (p.factorial : ℝ≥0) * T ^ p) * T ^ (J + 1)
      simpa only [one_mul] using
        mul_le_mul (mul_le_mul twoOne sumOne (zero_le _) (zero_le _)) powOne (zero_le _) (zero_le _)
    have chartOneReal : (1 : ℝ) ≤ (normalMeanChartPrice L J : ℝ) := by exact_mod_cast chartOne
    rw [same]
    exact atZero.trans ((one_mul (cost.positionPrice D)).symm.le.trans
      (mul_le_mul_of_nonneg_right chartOneReal position.2.1))
  · have off : x ∉ tsupport U.field := fun h ↦ hit (supp h)
    have zero : U.field x = 0 := (notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
    simp only [zero, norm_zero, normalMeanOccupiedPrice, if_neg hit, le_rfl]

/-- **Direct Stage-2 Mean Assembly from `LocalNormals` on `site₂` transferred to `site₁`**:
consumes `LocalNormals S site₂ (family i) (m_exit + 2) v (fee i)` (requiring ONLY order `m_exit + 2`,
NEVER `N_high + 2`!) and `Priced site₂ (T_last) m_exit d₂_last 1` on `site₂` (with `par₂`), and
directly builds BOTH `CommonGridFourthNormalMeans` AND `MaterialGridMeanData ... stage m_exit ... 2`
ON `site₁` (with `par₁`)! -/
theorem localNormals_stage2_mean_of_site_transfer
    {stage m_par m_exit q_codim : ℕ} {J F : Type*} {S : Type}
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
    (block : TransferBlock) (g : Reference.Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
    (μ_sc : ℝ) (mp : 0 < μ_sc) (unit : μ_sc ≤ 1)
    (p : PhysicalIterationState (n := n) (M := M))
    (phaseInit : idx → Key → X → ℝ) (tuneInit : idx → Key → ℝ)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    (L_A : ℝ≥0)
    (hLA : (L_A : ℝ) * ((pricedGridParameters (κ := Key) (q := q_codim) stress dual basis atlas win
        stage m_par rates cost).β +
      (pricedGridParameters (κ := Key) (q := q_codim) stress dual basis atlas win
        stage m_par rates cost).η) < blockExponent stage / 300)
    (hmovCap :
      (((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
        p.amplitude ^ (-2 * ((L_A : ℝ) *
          ((pricedGridParameters (κ := Key) (q := q_codim) stress dual basis atlas win
            stage m_par rates cost).β +
           (pricedGridParameters (κ := Key) (q := q_codim) stress dual basis atlas win
            stage m_par rates cost).η) +
          (stage2RefinementParameters n stage m_exit).β)) ≤
        (cost.meanMovement 2 : ℝ) * p.amplitude ^ (-(1 / 40 : ℝ)))
    (herr1 : 1 ≤ (cost.meanError 2 : ℝ))
    (X₀ Y₀ Z₀ R : Weight)
    (hXleft : HasOnlyLeftLabels X₀) (hYleft : HasOnlyLeftLabels Y₀) (hRright : HasRightComponent R)
    (T : Fin (stage2RefinementDepth stage + 1) → Tensor)
    (family : Fin (stage2RefinementDepth stage) → PhysicalBand n M) :
    let par₁ := pricedGridParameters (κ := Key) (q := q_codim) stress dual basis atlas win stage m_par rates cost
    let par₂ := stage2RefinementParameters n stage m_exit
    let site₁ := physicalMixedSite atlas win centers scale hs block g F₀ sm μ_sc mp unit stage
      par₁.β par₁.beta_pos.le par₁.fine_width p phaseInit tuneInit
    let site₂ := physicalMixedSite atlas win centers scale hs block g F₀ sm μ_sc mp unit stage
      par₂.β par₂.beta_pos.le par₂.fine_width p phaseInit tuneInit
    let h := site₁.amplitude
    let τ₁ := par₁.β + par₁.η
    let A_tight := site₁.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ₁)
    let r := h ^ (blockExponent stage / 4096)
    let s := fun i : Fin (stage2RefinementDepth stage) ↦ r ^ i.val
    let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₁.positive _)⟩
    let d₂_last : Pos := ⟨bandWidth par₂ (stage2RefinementDepth stage) h (stage2RefinementDepth stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₁.positive _)⟩
    let live₁ := site₁.withMaterialPhases phase wave
    let P := scaleRightWeight (Real.sqrt A_tight) (PhysicalBand.total family s)
    r ≤ 1 / 2 →
    T 0 = renormalize (mixedFourthZeroTensor live₁ X₀ Y₀ Z₀) A_tight →
    (∀ i : Fin (stage2RefinementDepth stage),
      T i.succ = renormalize ((family i).defect site₂ (T i.castSucc)) r) →
    Priced site₂ (T (Fin.last (stage2RefinementDepth stage))) m_exit d₂_last 1 →
    (∀ i : Fin (stage2RefinementDepth stage),
      LocalNormals S site₂ (family i) (m_exit + 2) v (((cost.mean 0).coefficient : ℝ) / 2)) →
    Nonempty (CommonGridFourthNormalMeans cost site₁ phase wave stage m_exit X₀ (Y₀.appendModes P) (Z₀.appendModes R)) ∧
    Nonempty (MaterialGridMeanData (q := q_codim) stress dual basis site₁ phase wave stage m_exit rates cost
      X₀ (Y₀.appendModes P) (Z₀.appendModes R) 2) := by
  intro par₁ par₂ site₁ site₂ h τ₁ A_tight r s v d₂_last live₁ P hrHalf hT0 hstep hterm hLocal
  have hp : 0 < h := site₁.positive
  have h1 : h ≤ 1 := site₁.small
  have hδ₁pos : 0 < site₁.δ := Real.rpow_pos_of_pos hp _
  have hδ₂pos : 0 < site₂.δ := Real.rpow_pos_of_pos hp _
  have hApos : 0 < A_tight := mul_pos (Real.rpow_pos_of_pos hδ₁pos _) (Real.rpow_pos_of_pos hp _)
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
  let ch₀ : ∀ l : Fin cnt, NormalMeanChart S (rnk l) live₁.G (live₁.chart (own l)) live₁.slope :=
    fun l ↦ scaleChart ((hLocal (idxN l).1).chart (idxN l).2) (s (idxN l).1)
  let src₀ : ∀ l : Fin cnt, RealizedNormalMean.SourcePrices (ch₀ l) (m_exit + 2) v :=
    fun l ↦ scaleSource _ (s (idxN l).1) ((hLocal (idxN l).1).source (idxN l).2)
  have hSupp₀ (l : Fin cnt) : tsupport (means₀ l).field ⊆ (live₁.chart (own l)).symm '' (ch₀ l).support := by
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
      (means₀ l).field ∘ ((live₁.chart (own l)).symm : X → M) =ᶠ[𝓝 z] (ch₀ l).position := by
    filter_upwards [(hLocal (idxN l).1).germ (idxN l).2 z hz] with x hx
    exact (congrArg (s (idxN l).1 • ·) hx).trans (scale_position _ (s (idxN l).1) x).symm
  have hBody₀ (l : Fin cnt) : (live₁.chart (own l)).symm '' (ch₀ l).support ⊆ live₁.window (own l) :=
    (hLocal (idxN l).1).body (idxN l).2
  have hTollSum (a : idx) (z : X) (hz : z ∈ live₁.obs a) :
      ∑ l : Fin cnt, normalMeanOccupiedPrice ((live₁.chart (own l)).symm '' (ch₀ l).support)
        ((live₁.chart a).symm z) ((normalMeanChartPrice live₁ (m_exit + 2) : ℝ) * (src₀ l).positionPrice (ch₀ l)) ≤
        ((cost.mean 0).coefficient : ℝ) * site₂.δ ^ (-1 : ℝ) := by
    let value := fun (i : Fin (stage2RefinementDepth stage)) (j : Fin (family i).normals) ↦
      normalMeanOccupiedPrice ((site₂.chart ((hLocal i).owner j)).symm '' ((hLocal i).chart j).support)
        ((site₂.chart a).symm z)
        ((normalMeanChartPrice site₂ (m_exit + 2) : ℝ) * ((hLocal i).source j).positionPrice ((hLocal i).chart j))
    let sumAt : NormalIndex family → ℝ := fun u ↦ |s u.1| * value u.1 u.2
    have hstep1 : ∑ l : Fin cnt, normalMeanOccupiedPrice ((live₁.chart (own l)).symm '' (ch₀ l).support)
        ((live₁.chart a).symm z) ((normalMeanChartPrice live₁ (m_exit + 2) : ℝ) * (src₀ l).positionPrice (ch₀ l)) ≤
        ∑ l : Fin cnt, sumAt (idxN l) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      change normalMeanOccupiedPrice _ _ ((normalMeanChartPrice site₂ (m_exit + 2) : ℝ) *
        (scaleSource _ (s (idxN l).1) _).positionPrice _) ≤ _
      rw [scale_position_price]
      by_cases hit : (site₂.chart a).symm z ∈
          (site₂.chart ((hLocal (idxN l).1).owner (idxN l).2)).symm '' ((hLocal (idxN l).1).chart (idxN l).2).support
      · have hit₁ : (live₁.chart a).symm z ∈ (live₁.chart (own l)).symm '' (ch₀ l).support := hit
        dsimp only [sumAt, value]
        rw [normalMeanOccupiedPrice, if_pos hit₁, normalMeanOccupiedPrice, if_pos hit]
        exact le_of_eq (by ring)
      · have hit₁ : (live₁.chart a).symm z ∉ (live₁.chart (own l)).symm '' (ch₀ l).support := hit
        dsimp only [sumAt, value]
        rw [normalMeanOccupiedPrice, if_neg hit₁, normalMeanOccupiedPrice, if_neg hit, mul_zero]
    refine hstep1.trans ?_
    rw [idxN.sum_comp]
    unfold NormalIndex
    rw [Fintype.sum_sigma]
    have hge := geometric_charge (stage2RefinementDepth stage) hrpos.le hrHalf (cost.mean 0).coefficient.property
    calc
      ∑ i : Fin (stage2RefinementDepth stage), ∑ j : Fin (family i).normals, |s i| * value i j
          = ∑ i : Fin (stage2RefinementDepth stage), |s i| * ∑ j : Fin (family i).normals, value i j := by
              refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin (stage2RefinementDepth stage), |s i| * ((((cost.mean 0).coefficient : ℝ) / 2) * site₂.δ ^ (-1 : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left ((hLocal i).price a z hz) (abs_nonneg _)
      _ = (∑ i : Fin (stage2RefinementDepth stage), |s i| * (((cost.mean 0).coefficient : ℝ) / 2)) * site₂.δ ^ (-1 : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ((cost.mean 0).coefficient : ℝ) * site₂.δ ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hδ₂pos.le _)
  have hG_smooth : ContMDiff IM IY ∞ live₁.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (live₁.scale : ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((live₁.scale : ℝ)⁻¹)).contMDiff.comp live₁.smooth
  have hmax : ∀ b : idx, live₁.chart b ∈ maximalAtlas IM ∞ M := fun b ↦
    nativeChart_mem_maximalAtlas (live₁.atlas.smoothChart b) (live₁.center b) live₁.scale
  have hδ₁_le_v : live₁.δ ≤ (v : ℝ) := by
    change h ^ (blockExponent stage + 2 * par₁.β) ≤ Real.sqrt (h ^ blockExponent stage)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    linarith only [blockExponent_pos stage, par₁.beta_pos]
  have hδ₂_div_v : site₂.δ ^ (-1 : ℝ) / (v : ℝ) ≤ h ^ (-2 * par₂.β) * live₁.δ ^ (-3 / 2 : ℝ) := by
    have hvEq : (v : ℝ) = h ^ (blockExponent stage / 2) := by
      change Real.sqrt (h ^ blockExponent stage) = _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
    have hL : site₂.δ ^ (-1 : ℝ) / (v : ℝ) = h ^ (-(3 / 2 : ℝ) * blockExponent stage - 2 * par₂.β) := by
      rw [hvEq, div_eq_mul_inv, ← Real.rpow_neg hp.le]
      change (h ^ (blockExponent stage + 2 * par₂.β)) ^ (-1 : ℝ) * h ^ (-(blockExponent stage / 2)) = _
      rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      congr 1; ring
    have hR : h ^ (-2 * par₂.β) * live₁.δ ^ (-3 / 2 : ℝ) =
        h ^ (-(3 / 2 : ℝ) * blockExponent stage - 3 * par₁.β - 2 * par₂.β) := by
      change h ^ (-2 * par₂.β) * (h ^ (blockExponent stage + 2 * par₁.β)) ^ (-3 / 2 : ℝ) = _
      rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      congr 1; ring
    rw [hL, hR]
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    linarith only [par₁.beta_pos]
  have hmov : ∀ a z, z ∈ live₁.obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means_fine).field ∘ ((live₁.chart a).symm : X → M))
        z (quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2) live₁.δ ≤
        (cost.meanMovement 2 : ℝ) * h ^ (-(1 / 40 : ℝ)) * live₁.δ ^ (-9 / 2 : ℝ) := by
    intro a z hz
    have hbaseEq : quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2 = m_exit := by
      simp [quarticFeedbackBase]
    rw [hbaseEq]
    have hzt : z ∈ (live₁.chart a).target :=
      nativeOuterCutoff_support_in_chart (live₁.atlas.supportCutoff a) (live₁.center a) live₁.scale hz
    let g_fn : X → Y := (finiteNormalMean Finset.univ means₀).field ∘ ((live₁.chart a).symm : X → M)
    have hf_smooth : ContDiffOn ℝ ∞ g_fn (live₁.chart a).target :=
      ((finiteNormalMean Finset.univ means₀).smooth.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (hmax a))).contDiffOn
    have hcomp : ((finiteNormalMean Finset.univ means_fine).field ∘ ((live₁.chart a).symm : X → M)) =
        fun x ↦ A_tight • g_fn x := by
      funext x
      change (finiteNormalMean Finset.univ (scaleMeans A_tight means₀)).field ((live₁.chart a).symm x) = _
      rw [finiteNormalMean_scaleMeans]; rfl
    rw [hcomp, meanObservationPrice_const_smul g_fn (live₁.chart a).open_target hzt m_exit live₁.δ A_tight hApos.le hf_smooth]
    have hvalBd : ‖g_fn z‖ ≤ ((cost.mean 0).coefficient : ℝ) * site₂.δ ^ (-1 : ℝ) := by
      have hsumEq : g_fn z = ∑ l : Fin cnt, (means₀ l).field ((live₁.chart a).symm z) := by
        simp only [g_fn, Function.comp_apply, finiteNormalMean, Finset.sum_apply]
      rw [hsumEq]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦
        placedNormalMean_value_le_occupied_here live₁ (own l) (ch₀ l) (src₀ l) (means₀ l)
          (hSupp₀ l) (hKern₀ l) (hGerm₀ l) ((live₁.chart a).symm z)).trans (hTollSum a z hz))
    have hderivTerm (j : Fin (m_exit + 3)) :
        live₁.δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ g_fn) z‖ ≤
          ((cost.mean 0).coefficient : ℝ) * (site₂.δ ^ (-1 : ℝ) / (v : ℝ)) := by
      rw [norm_iteratedFDeriv_fderiv]
      let termFn : Fin cnt → X → Y := fun l y ↦ (means₀ l).field ((live₁.chart a).symm y)
      have htermReg (l : Fin cnt) : ContDiffAt ℝ (j.val + 1 : ℕ) (termFn l) z :=
        ((((means₀ l).smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (hmax a))).contDiffOn.contDiffAt
          ((live₁.chart a).open_target.mem_nhds hzt)).of_le (by simp))
      have hEqSum : g_fn = ∑ l : Fin cnt, termFn l := by
        funext y
        simp only [g_fn, termFn, Function.comp_apply, finiteNormalMean, Finset.sum_apply]
      rw [hEqSum, iteratedFDeriv_sum_apply (fun l _ ↦ htermReg l)]
      have hpowLe : live₁.δ ^ j.val ≤ (v : ℝ) ^ j.val := pow_le_pow_left₀ hδ₁pos.le hδ₁_le_v j.val
      calc
        live₁.δ ^ j.val * ‖∑ l : Fin cnt, iteratedFDeriv ℝ (j.val + 1) (termFn l) z‖
            ≤ (v : ℝ) ^ j.val * ∑ l : Fin cnt, ‖iteratedFDeriv ℝ (j.val + 1) (termFn l) z‖ :=
              mul_le_mul hpowLe (norm_sum_le _ _) (norm_nonneg _) (pow_nonneg hvpos.le _)
        _ = ∑ l : Fin cnt, (v : ℝ) ^ j.val * ‖iteratedFDeriv ℝ (j.val + 1) (termFn l) z‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ l : Fin cnt, normalMeanOccupiedPrice ((live₁.chart (own l)).symm '' (ch₀ l).support)
              ((live₁.chart a).symm z) ((normalMeanChartPrice live₁ (m_exit + 2) : ℝ) * (src₀ l).positionPrice (ch₀ l)) / (v : ℝ) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              by_cases hit : (live₁.chart a).symm z ∈ (live₁.chart (own l)).symm '' (ch₀ l).support
              · have hvel := RealizedNormalMean.placed_native_velocity (ch₀ l) (src₀ l) (means₀ l) (hKern₀ l) (hGerm₀ l)
                have hobs := placedNormalMean_observed live₁ (own l) (ch₀ l) (means₀ l) hv1 (hBody₀ l) (hSupp₀ l) hvel a z hz j.val (Nat.le_of_lt_succ j.isLt)
                simpa only [normalMeanOccupiedPrice, if_pos hit, mul_div_assoc] using hobs
              · have hoff : (live₁.chart a).symm z ∉ tsupport (means₀ l).field := fun hm ↦ hit (hSupp₀ l hm)
                rw [placedNormalMean_zero_off live₁ (means₀ l) a z hz hoff j.val, norm_zero, mul_zero]
                simp only [normalMeanOccupiedPrice, if_neg hit, zero_div, le_rfl]
        _ = (∑ l : Fin cnt, normalMeanOccupiedPrice ((live₁.chart (own l)).symm '' (ch₀ l).support)
              ((live₁.chart a).symm z) ((normalMeanChartPrice live₁ (m_exit + 2) : ℝ) * (src₀ l).positionPrice (ch₀ l))) / (v : ℝ) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (((cost.mean 0).coefficient : ℝ) * site₂.δ ^ (-1 : ℝ)) / (v : ℝ) :=
            div_le_div_of_nonneg_right (hTollSum a z hz) hvpos.le
        _ = ((cost.mean 0).coefficient : ℝ) * (site₂.δ ^ (-1 : ℝ) / (v : ℝ)) := by ring
    have hM0 : meanObservationPrice g_fn z m_exit live₁.δ ≤
        (((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * (h ^ (-2 * par₂.β) * live₁.δ ^ (-3 / 2 : ℝ)) := by
      unfold meanObservationPrice
      have hBaseNN : 0 ≤ ((cost.mean 0).coefficient : ℝ) * (site₂.δ ^ (-1 : ℝ) / (v : ℝ)) :=
        mul_nonneg (cost.mean 0).coefficient.2 (div_nonneg (Real.rpow_nonneg hδ₂pos.le _) hvpos.le)
      have hsumBd : (∑ j : Fin (m_exit + 3), live₁.δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ g_fn) z‖) ≤
          ((m_exit + 3 : ℕ) : ℝ) * (((cost.mean 0).coefficient : ℝ) * (site₂.δ ^ (-1 : ℝ) / (v : ℝ))) := by
        calc
          _ ≤ ∑ _j : Fin (m_exit + 3), ((cost.mean 0).coefficient : ℝ) * (site₂.δ ^ (-1 : ℝ) / (v : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ hderivTerm j
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hvalBd2 : ‖g_fn z‖ ≤ ((m_exit + 3 : ℕ) : ℝ) * (((cost.mean 0).coefficient : ℝ) * (site₂.δ ^ (-1 : ℝ) / (v : ℝ))) := by
        have h1v : site₂.δ ^ (-1 : ℝ) ≤ site₂.δ ^ (-1 : ℝ) / (v : ℝ) :=
          (le_div_iff₀ hvpos).mpr (mul_le_of_le_one_right (Real.rpow_nonneg hδ₂pos.le _) hv1)
        have hm1 : (1 : ℝ) ≤ ((m_exit + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m_exit + 3 by omega)
        exact hvalBd.trans ((mul_le_mul_of_nonneg_left h1v (cost.mean 0).coefficient.2).trans
          (le_mul_of_one_le_left hBaseNN hm1))
      calc
        max ‖g_fn z‖ (∑ j : Fin (m_exit + 3), live₁.δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ g_fn) z‖)
            ≤ ((m_exit + 3 : ℕ) : ℝ) * (((cost.mean 0).coefficient : ℝ) * (site₂.δ ^ (-1 : ℝ) / (v : ℝ))) :=
              max_le hvalBd2 hsumBd
        _ = (((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * (site₂.δ ^ (-1 : ℝ) / (v : ℝ)) := by ring
        _ ≤ (((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * (h ^ (-2 * par₂.β) * live₁.δ ^ (-3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hδ₂_div_v (mul_nonneg (Nat.cast_nonneg _) (cost.mean 0).coefficient.2)
    have hC0 : A_tight * ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * (h ^ (-2 * par₂.β) * live₁.δ ^ (-3 / 2 : ℝ))) =
        ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
          h ^ (-2 * ((L_A : ℝ) * τ₁ + par₂.β))) * live₁.δ ^ (-9 / 2 : ℝ) := by
      have hLδ : live₁.δ = site₁.δ := rfl
      rw [hLδ]
      dsimp only [A_tight]
      have hδexp : site₁.δ ^ (-3 : ℝ) * site₁.δ ^ (-3 / 2 : ℝ) = site₁.δ ^ (-9 / 2 : ℝ) := by
        rw [← Real.rpow_add hδ₁pos]; congr 1; ring
      have hexpH : h ^ (-2 * (L_A : ℝ) * τ₁) * h ^ (-2 * par₂.β) = h ^ (-2 * ((L_A : ℝ) * τ₁ + par₂.β)) := by
        rw [← Real.rpow_add hp]; congr 1; ring
      calc
        (site₁.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ₁)) *
            ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * (h ^ (-2 * par₂.β) * site₁.δ ^ (-3 / 2 : ℝ)))
            = ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
                (h ^ (-2 * (L_A : ℝ) * τ₁) * h ^ (-2 * par₂.β))) * (site₁.δ ^ (-3 : ℝ) * site₁.δ ^ (-3 / 2 : ℝ)) := by ring
        _ = _ := by rw [hexpH, hδexp]
    calc
      A_tight * meanObservationPrice g_fn z m_exit live₁.δ
          ≤ A_tight * ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) * (h ^ (-2 * par₂.β) * live₁.δ ^ (-3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hM0 hApos.le
      _ = ((((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)) *
            h ^ (-2 * ((L_A : ℝ) * τ₁ + par₂.β))) * live₁.δ ^ (-9 / 2 : ℝ) := hC0
      _ ≤ (cost.meanMovement 2 : ℝ) * h ^ (-(1 / 40 : ℝ)) * live₁.δ ^ (-9 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hmovCap (Real.rpow_nonneg hδ₁pos.le _)
  have hread : ∀ a z, z ∈ live₁.obs a →
      ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ l, NormalMeanReading live₁.G (live₁.chart a) live₁.slope (means_fine l) O (read l) := by
    intro a z hz
    have hzt : z ∈ (live₁.chart a).target :=
      nativeOuterCutoff_support_in_chart (live₁.atlas.supportCutoff a) (live₁.center a) live₁.scale hz
    let charts_scaled := fun l ↦ scaleChart (ch₀ l) A_tight
    have hsupp : ∀ l, tsupport (means_fine l).field ⊆ (live₁.chart (own l)).symm '' (charts_scaled l).support :=
      fun l ↦ (tsupport_smul_subset_right (fun _ : M ↦ A_tight) _).trans (hSupp₀ l)
    have hgerm : ∀ l y, y ∈ (charts_scaled l).domain →
        (means_fine l).field ∘ ((live₁.chart (own l)).symm : X → M) =ᶠ[𝓝 y] (charts_scaled l).position := by
      intro l y hy
      filter_upwards [hGerm₀ l y hy] with x hx
      change A_tight • (means₀ l).field ((live₁.chart (own l)).symm x) = (scaleChart (ch₀ l) A_tight).position x
      rw [scale_position]
      exact congrArg (A_tight • ·) hx
    have hann : ∀ l y, y ∈ (charts_scaled l).domain →
        ∀ q' ∈ ((charts_scaled l).row y).ker, (charts_scaled l).forcing y q' = 0 := by
      intro l y hy q' hq'
      change A_tight * (ch₀ l).forcing y q' = 0
      rw [hKern₀ l y hy q' hq', mul_zero]
    obtain ⟨O, read, hO, hzO, _, hreads⟩ := exists_observer_normal_readings_of_placed
      (hG_smooth.of_le (by simp)) (fun l ↦ live₁.chart (own l)) (fun l ↦ hmax (own l))
      rnk charts_scaled means_fine hsupp hgerm hann (live₁.chart a) (hmax a) z hzt
    exact ⟨O, read, hO, hzO, hreads⟩
  have hfine : live₁.δ ≤ (d₂_last : ℝ) := by
    have hd₂Eq : (d₂_last : ℝ) = Real.sqrt (h ^ (blockExponent stage + 2 * par₂.β)) :=
      (band_endpoints par₂ (stage2RefinementDepth_pos stage)).2
    rw [hd₂Eq, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    change h ^ (blockExponent stage + 2 * par₁.β) ≤ _
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    have hβ₂ : par₂.β ≤ blockExponent stage / 8192 := (stage2RefinementParameters_spec n stage m_exit).2.2
    linarith only [blockExponent_pos stage, par₁.beta_pos, hβ₂]
  have hstrain : ∀ a z, z ∈ live₁.obs a → ∀ k ≤ quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2,
      ∀ u_v w_v : X, Nonempty (QuarticComponentJet (fun y ↦
        chartBilinCoefficient (live₁.chart a) (mixedFourthZeroTensor live₁ X₀ (Y₀.appendModes P) (Z₀.appendModes R)).val u_v w_v y -
          quarticPacketComponent (live₁.chart a) u_v w_v (linearStrain (I := IM) live₁.slope live₁.G
            (finiteNormalMean Finset.univ means_fine).field) y) z k live₁.δ
        (((cost.meanError 2 : ℝ) * h ^ (1 / 8 : ℝ)) * (‖u_v‖ * ‖w_v‖))) := by
    intro a z hz k hk u_v w_v
    have hbaseEq : quarticFeedbackBase m_exit (nativeGridFeedbackDepth n stage) 2 = m_exit := by
      simp [quarticFeedbackBase]
    rw [hbaseEq] at hk
    have hzt : z ∈ (live₁.chart a).target :=
      nativeOuterCutoff_support_in_chart (live₁.atlas.supportCutoff a) (live₁.center a) live₁.scale hz
    let Q_fn := fun y : X ↦
      chartBilinCoefficient (live₁.chart a) (mixedFourthZeroTensor live₁ X₀ (Y₀.appendModes P) (Z₀.appendModes R)).val u_v w_v y -
        quarticPacketComponent (live₁.chart a) u_v w_v (linearStrain (I := IM) live₁.slope live₁.G
          (finiteNormalMean Finset.univ means_fine).field) y
    let R_fn := quarticPacketComponent (live₁.chart a) u_v w_v (T (Fin.last (stage2RefinementDepth stage))).val
    have heqOn : EqOn Q_fn ((A_tight * r ^ stage2RefinementDepth stage) • R_fn) (live₁.chart a).target := by
      intro y hy
      dsimp only [Q_fn, R_fn, Pi.smul_apply, smul_eq_mul]
      rw [mixedFourthZeroTensor_right_append site₁ phase wave X₀ Y₀ Z₀ P R
        (scaleRightWeight_mean_zero _ rfl) hXleft hYleft (scaleRightWeight_hasRightComponent _ _) hRright a y u_v w_v hy]
      have hstep₁ : ∀ i : Fin (stage2RefinementDepth stage),
          T i.succ = renormalize ((family i).defect site₁ (T i.castSucc)) r := hstep
      have htel := arbitrary_target_band_telescope site₁ phase wave
        (renormalize (mixedFourthZeroTensor live₁ X₀ Y₀ Z₀) A_tight) T family r A_tight hrpos hApos
        hT0 hstep₁ a y u_v w_v
      dsimp only at htel
      have hmul : A_tight * quarticPacketComponent ((site₁.withMaterialPhases phase wave).chart a) u_v w_v
          (renormalize (mixedFourthZeroTensor live₁ X₀ Y₀ Z₀) A_tight).val y =
          chartBilinCoefficient (live₁.chart a) (mixedFourthZeroTensor live₁ X₀ Y₀ Z₀).val u_v w_v y := by
        change A_tight * (A_tight⁻¹ * chartBilinCoefficient (live₁.chart a) (mixedFourthZeroTensor live₁ X₀ Y₀ Z₀).val u_v w_v y) = _
        rw [mul_inv_cancel_left₀ hApos.ne']
      rw [hmul] at htel
      exact htel
    obtain ⟨hreg, hbd⟩ := PhysicalBand.final_price site₂ (T (Fin.last (stage2RefinementDepth stage)))
      m_exit d₂_last hterm a z hz k hk u_v w_v
    obtain ⟨jet⟩ := residual_component (live₁.chart a).open_target hzt Q_fn R_fn k live₁.δ (d₂_last : ℝ)
      (A_tight * r ^ stage2RefinementDepth stage) (‖u_v‖ * ‖w_v‖) hδ₁pos.le hfine
      (mul_nonneg hApos.le (pow_nonneg hrpos.le _)) heqOn hreg hbd
    have herr_paid : A_tight * r ^ stage2RefinementDepth stage ≤ (cost.meanError 2 : ℝ) * h ^ (1 / 8 : ℝ) := by
      have h1err : A_tight * r ^ stage2RefinementDepth stage ≤ h ^ (1 / 8 : ℝ) :=
        stage2_tight_error_paid hp h1 par₁.fine_width hLA
      exact h1err.trans (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) herr1)
    exact ⟨⟨jet.window, jet.isOpen, jet.mem, jet.reg, jet.bound.trans
      (mul_le_mul_of_nonneg_right herr_paid (mul_nonneg (norm_nonneg u_v) (norm_nonneg w_v)))⟩⟩
  let H : CommonGridFourthNormalMeans cost site₁ phase wave stage m_exit X₀ (Y₀.appendModes P) (Z₀.appendModes R) :=
    ⟨cnt, means_fine, hmov, hread, hstrain⟩
  exact ⟨⟨H⟩, ⟨materialGridMeanData_of_fourthMeans (q := q_codim) stress dual basis site₁ phase wave
    stage m_exit rates cost X₀ (Y₀.appendModes P) (Z₀.appendModes R) H⟩⟩

/-- **Acyclic Stage-2 End-to-End Unconditional Producer (`PaidMaterialRoomCover` → `P` on `Sum.inr`
+ `MixedPrimaryCover` + Stage-2 `CommonGridFourthNormalMeans` & `MaterialGridMeanData ... 2` ON `site₁`)**:
Zero `PrepaidRoomStepLeaf` assumption, zero `m_high ↔ par` circularity, zero `N_high > grade`
obstruction! Consumes `A₀, A₁` (`RegisteredSplitStage`) at the strictly pre-state acyclically
chosen `m_high := historyGrade depth₂ m_exit need₂ 0`, feeds `split_fourth_zero_tensor_tight_priced`
at `m_high` into `paid_rooms_step_data` on `site₂` (same failed state, same `reference`, same
`v = √(h^e)`), and outputs:
- `P` on `Sum.inr` (`P.weight.mean = 0`, `HasOnlyRightLabels P`, `HasRightComponent P`)
- `φ_R, tune_R`, `MixedPrimaryCover` on `site₁` (`mergeLeftRightPhases φ_L φ_R`), occupied-letter count
  bound, AND right-register slot-1 `observedVelocityWindow` on `site₂`!
- **BOTH `CommonGridFourthNormalMeans` AND `MaterialGridMeanData ... stage m_exit ... U (A₀.output.appendModes P) (A₁.output.appendModes R) 2` ON `site₁`**! -/
theorem stage2_fine_primary_and_mean_of_paid_rooms
    {stage m_exit q_codim kFrame count arityCap overlap : ℕ} {Cut₀ Cut₁ : Type*} {S : Type}
    [Fintype Cut₀] [DecidableEq Cut₀] [Fintype Cut₁] [DecidableEq Cut₁]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (dv : Test → ℕ) (power : Test → Pos)
    (μ₀ : ∀ k, Measure (NativeMarkSource 96 k)) [∀ k, (μ₀ k).IsAddHaarMeasure]
    (K₀ : ∀ k, Set (NativeMarkSource 96 k))
    (compactK : ∀ k, IsCompact (K₀ k)) (convexK : ∀ k, Convex ℝ (K₀ k))
    (insideK : ∀ k, (0 : NativeMarkSource 96 k) ∈ interior (K₀ k))
    (rowFee inverseFee templateCap visGap highSlow c freq right angular spatial₀ Rad L α : ℝ)
    (hinvNN : 0 ≤ inverseFee) (hvisPos : 0 < visGap) (hc : 0 < c) (hfreqNN : 0 ≤ freq)
    (hRadNN : 0 ≤ Rad) (hα : 0 < α)
    (hloss0 : (cost.mean 0).loss = 0)
    (hmean0Pos : 0 < ((cost.mean 0).coefficient : ℝ))
    (hmov2Pos : 0 < (cost.meanMovement 2 : ℝ))
    (herr2 : 1 ≤ (cost.meanError 2 : ℝ))
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) :
    let depth₂ := stage2RefinementDepth stage
    let depthₛ := nativeGridFeedbackDepth n stage
    let J_vel := quarticFeedbackOrder m_exit depthₛ
    let par₂ := stage2RefinementParameters n stage m_exit
    ∃ (q₂ cap₂ : ℕ) (need₂ : ℕ → ℕ) (material₂ angularOrder₂ : ℕ),
      let m_high := stage2HighOrder stage m_exit need₂
      let par₁ := pricedGridParameters (κ := Key) (q := q_codim) stress dual basis atlas win stage m_high rawRates cost
      let grade₂ := historyGrade depth₂ m_exit need₂
      let rate := splitHarmonicFourthGramRate (q := q_codim) stress dual basis atlas win stage m_high rawRates
        cost fixed₀ growth₀ fixed₁ growth₁
      let L_A := splitFourthTightLoss rate
      let roomCap := normalRegionCount n (Fintype.card idx) overlap
      let countRate := samplingGridCountRate n ((depth₂ * roomCap) * count * cap₂) 2 dv power
      ∃ limit : Pos,
        ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
          (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
          (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
          (μ_sc ρ_sc : ℝ) (mp : 0 < μ_sc) (unit : μ_sc ≤ 1)
          (p : PhysicalIterationState (n := n) (M := M))
          (phaseInit : idx → Key → X → ℝ) (tuneInit : idx → Key → ℝ)
          (Q order : ℕ),
          PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ_sc L α ρ_sc stage Q p →
          order ≤ Q →
          PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale : ℝ) * μ_sc) stage p →
          (blocks stage).ε = blockExponent stage / 2048 →
          p.amplitude ≤ (limit : ℝ) →
          m_high ≤ order → J_vel + 1 + 1 ≤ order →
          let site₁ := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_sc mp unit stage
            par₁.β par₁.beta_pos.le par₁.fine_width p phaseInit tuneInit
          let site₂ := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ_sc mp unit stage
            par₂.β par₂.beta_pos.le par₂.fine_width p phaseInit tuneInit
          let h := site₁.amplitude
          let τ₁ := par₁.β + par₁.η
          let τ₂ := par₂.β + par₂.η
          let u : Pos := ⟨33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
            div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site₁.positive _)) (by norm_num)⟩
          let meshFine₁ : Pos := ⟨Real.sqrt (h ^ (blockExponent stage + 2 * par₁.β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₁.positive _)⟩
          let meshFine₂ : Pos := ⟨Real.sqrt (h ^ (blockExponent stage + 2 * par₂.β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₁.positive _)⟩
          let A_tight := site₁.δ ^ (-3 : ℝ) * h ^ (-2 * (L_A : ℝ) * τ₁)
          let r := h ^ (blockExponent stage / 4096)
          let s := fun i : Fin depth₂ ↦ r ^ i.val
          let chartBud := returnedVelocityAtlasBudget site₁.atlas site₁.window site₁.closed site₁.inside m_exit depthₛ
          ∀ (phase : Key → M → ℝ) (wave : Key → ℝ),
          let live₁ := site₁.withMaterialPhases phase wave
          ∀ (_ : cost.primary.loss =
              cost.primaryCount.loss + ((quarticFeedbackOrder m_high depthₛ : ℕ) : ℝ≥0))
            (_ : ((8 * (quarticFeedbackBase m_high depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
            (_ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
            (_ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
            (U : Weight) (coverU : MixedPrimaryCover live₁ U)
            (_ : coverU.countRate ≤ cost.primaryCount.coefficient)
            (_ : (coverU.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * τ₁)
            (_ : HasOnlyLeftLabels U)
            (_ : ∀ a z, z ∈ site₁.obs a →
              live₁.observedVelocityWindow U a (quarticFeedbackSourceOrder m_high depthₛ 2) meshFine₁
                ((prepaidGridBook (κ := Key) («ι» := idx) (q := q_codim) (M := M) stress dual basis m_high depthₛ
                  (fun i ↦ (rawRates i).buffered)
                  (cost.physicalAtlasPrices atlas win.window win.closed win.inside stage m_high)
                  (nativeGridCountRate idx n)).2 0) τ₁ 0 z)
            (A₀ : RegisteredSplitStage (q := q_codim) stress dual basis site₁ phase wave stage m_high rawRates cost
              U U U 0 Cut₀)
            (_ : HistoryFineReceipts (q := q_codim) stress dual basis site₁ phase wave stage m_high rawRates cost A₀)
            (_ : roomPaletteBound site₁ phase wave A₀.spectrum coverU)
            (_ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card idx * 2 ^ n)
            (origin₀ : idx → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
            (_ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
            (_ : ∀ c, A₀.spectrum.body c =
              site₁.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
            (_ : HistoryHarmonicReceipts (q := q_codim) (t := (0 : Fin 2)) stress dual basis site₁ phase wave
              stage m_high rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
            (A₁ : RegisteredSplitStage (q := q_codim) stress dual basis site₁ phase wave stage m_high rawRates
              (splitHarmonicMiddleBook (q := q_codim) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀)
              U A₀.output U 1 Cut₁)
            (_ : HistoryFineReceipts (q := q_codim) stress dual basis site₁ phase wave stage m_high rawRates
              (splitHarmonicMiddleBook (q := q_codim) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀) A₁)
            (_ : roomPaletteBound site₁ phase wave A₁.spectrum coverU)
            (_ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card idx * 2 ^ n)
            (origin₁ : idx → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
            (_ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
            (_ : ∀ c, A₁.spectrum.body c =
              site₁.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
            (_ : HistoryHarmonicReceipts (q := q_codim) (t := (1 : Fin 2)) stress dual basis site₁ phase wave
              stage m_high rawRates
              (splitHarmonicMiddleBook (q := q_codim) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀)
              A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁)
            (_ : HasOnlyLeftLabels A₀.output)
            (cover₂ : PaidMaterialRoomCover (S := S) par₂ site₂ u stress met μ₀ K₀ kFrame count arityCap overlap
              order material₂ angularOrder₂ rowFee inverseFee templateCap visGap highSlow c freq right
              angular spatial₀ Rad)
            (_ : MaterialPhaseCollar site₁.atlas site₁.window)
            (massB intensityB shapeB frequencyB : ℝ≥0),
            1 ≤ massB → 1 ≤ intensityB → 1 ≤ shapeB →
            let priceP := sampledPrimarySeedRate countRate (massB * intensityB) shapeB frequencyB chartBud J_vel
            let L_P : ℝ≥0 := ⟨(priceP.loss : ℝ) * τ₂ / τ₁,
              div_nonneg (mul_nonneg priceP.loss.2 (add_nonneg par₂.beta_pos.le par₂.eta_pos.le))
                (add_nonneg par₁.beta_pos.le par₁.eta_pos.le)⟩
            ∃ (T : Fin (depth₂ + 1) → Tensor) (family : Fin depth₂ → PhysicalBand n M)
              (φ_R : Key → M → ℝ) (tune_R : Key → ℝ),
              T 0 = renormalize (mixedFourthZeroTensor live₁ U A₀.output A₁.output) A_tight ∧
              (∀ i : Fin depth₂, T i.succ = renormalize ((family i).defect site₂ (T i.castSucc)) r) ∧
              let P := scaleRightWeight (Real.sqrt A_tight) (PhysicalBand.total family s)
              let live₁_both := site₁.withMaterialPhases (mergeLeftRightPhases phase φ_R) (mergeLeftRightWaves wave tune_R)
              P.weight.mean = 0 ∧ HasOnlyRightLabels P ∧ HasRightComponent P ∧
              (∃ coverP : MixedPrimaryCover live₁_both P,
                (∀ j, coverP.primary j = Sum.inr j.val) ∧
                coverP.countRate = countRate.coefficient ∧
                (coverP.loss : ℝ) = (countRate.loss : ℝ) * τ₂ ∧
                (∀ b z, z ∈ site₁.obs b →
                  ((P.occupiedLetters {(site₁.chart b).symm z}).card : ℝ) ≤
                    (countRate.coefficient : ℝ) * h ^ (-((countRate.loss : ℝ) * τ₂))) ∧
                ∀ (i : Fin 3) b z, z ∈ site₁.obs b →
                  live₁_both.observedVelocityWindow P b
                    (quarticFeedbackSourceOrder m_exit depthₛ i) meshFine₂
                    ⟨priceP.coefficient, L_P + L_A⟩ τ₁ 1 z) ∧
              ∀ (R : Weight), HasRightComponent R →
                Nonempty (CommonGridFourthNormalMeans cost site₁ phase wave stage m_exit
                  U (A₀.output.appendModes P) (A₁.output.appendModes R)) ∧
                Nonempty (MaterialGridMeanData (q := q_codim) stress dual basis site₁ phase wave stage m_exit
                  rawRates cost U (A₀.output.appendModes P) (A₁.output.appendModes R) 2) := by
  intro depth₂ depthₛ J_vel par₂
  have hdepth₂ : 0 < depth₂ := stage2RefinementDepth_pos stage
  obtain ⟨hAngle₂, hEnough₂, hβ₂Le⟩ := stage2RefinementParameters_spec n stage m_exit
  -- Step 1: Acyclically build `(q₂, cap₂, need₂, grade₂, m_high)` purely from `par₂`!
  obtain ⟨q₂, cap₂, _, _, _, hLeafBuilder₂⟩ :=
    paid_rooms_step_data (S := S) (M := M) (idx := idx) (kFrame := kFrame) (count := count)
      (arityCap := arityCap) (overlap := overlap) (J_vel := J_vel) atlas win par₂ hdepth₂ hAngle₂ hEnough₂
      stress met μ₀ K₀ compactK convexK insideK rowFee inverseFee templateCap visGap highSlow c freq
      right angular spatial₀ Rad L α 1 hinvNN hvisPos hc hfreqNN hRadNN hα zero_le_one
      (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) (fun _ ↦ half_pos hmean0Pos)
  let need₂ : ℕ → ℕ := fun J₀ ↦ max (J₀ + q₂ + n + 1) (m_exit + 3) + q₂
  let grade₂ := historyGrade depth₂ m_exit need₂
  let gradeOut₂ : Fin depth₂ → ℕ := fun t ↦ grade₂ t.succ
  let material₂ : ℕ := historyMaterialDepth n q₂ m_exit gradeOut₂ (fun _ ↦ q₂)
  let angularOrder₂ : ℕ := Finset.univ.sup fun t : Fin depth₂ ↦ gradeOut₂ t + q₂ + n + 1
  -- Step 2: Now `m_high` and `par₁` are fixed ONCE (100% acyclic!)
  let m_high := stage2HighOrder stage m_exit need₂
  let par₁ := pricedGridParameters (κ := Key) (q := q_codim) stress dual basis atlas win stage m_high rawRates cost
  let rate := splitHarmonicFourthGramRate (q := q_codim) stress dual basis atlas win stage m_high rawRates
    cost fixed₀ growth₀ fixed₁ growth₁
  let L_A := splitFourthTightLoss rate
  obtain ⟨bill, atom, error, normal, ratio, slowBase, credit, old, limLeaf₂,
    hatomNN, _, hcreditNN, hEntry₂, hDataOf₂⟩ :=
    hLeafBuilder₂ gradeOut₂ material₂ angularOrder₂ le_rfl (fun t ↦
      Finset.le_sup (f := fun i : Fin depth₂ ↦ gradeOut₂ i + q₂ + n + 1) (Finset.mem_univ t))
  let quote₂ := fun t : Fin depth₂ ↦
    earlyLayerQuote atlas win (gradeOut₂ t) (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap₂ 2 (atom t) (error t)
  obtain ⟨hLast₂, hHigh₂⟩ := history_grade depth₂ m_exit need₂
  obtain ⟨limGrid₂, hGrid₂⟩ := installed_grid_at (S := S) (M := M) (idx := idx) par₂ hAngle₂ 2 credit hcreditNN
  obtain ⟨limRef₂, hRef₂⟩ := refinement_gate stage quote₂ (fun _ ↦ limGrid₂)
  let limTight := splitHarmonicFourthTightCap (q := q_codim) stress dual basis atlas win stage m_high
    rawRates cost fixed₀ growth₀ fixed₁ growth₁ 1 one_pos
  let C_mov : ℝ := ((m_exit + 3 : ℕ) : ℝ) * ((cost.mean 0).coefficient : ℝ)
  let limMov := stage2MovementCap C_mov (cost.meanMovement 2 : ℝ) hmov2Pos
  obtain ⟨limDraw₂, hDraw₂⟩ :=
    stage0_primary_draw_cover_and_velocity (M := M) (idx := idx) (Test := Test)
      par₂ dv power hdepth₂ count cap₂ overlap m_exit freq slowBase atom hatomNN
  let limA := min (limLeaf₂ : ℝ) (min (limRef₂ : ℝ) (limTight : ℝ))
  let limB := min (limMov : ℝ) (limDraw₂ : ℝ)
  let limit : Pos := ⟨min limA limB,
    lt_min (lt_min limLeaf₂.property (lt_min limRef₂.property limTight.property))
      (lt_min limMov.property limDraw₂.property)⟩
  refine ⟨q₂, cap₂, need₂, material₂, angularOrder₂, limit, ?_⟩
  intro centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phaseInit tuneInit Q order
    hCorr hleQ hStd hEps hleLim hStart hOrdVel site₁ site₂ h τ₁ τ₂ u meshFine₁ meshFine₂ A_tight
    r s chartBud phase wave live₁ hinit hres hgrowth₀ hgrowth₁ U coverU hcharged hloss hUleft hvelU
    A₀ hfine₀ hrooms₀ hoverlap₀ origin₀ mesh₀ idx₀ hunique₀ hbody₀ hharm₀
    A₁ hfine₁ hrooms₁ hoverlap₁ origin₁ mesh₁ idx₁ hunique₁ hbody₁ hharm₁
    hA0left cover₂ collar massB intensityB shapeB frequencyB hM hI hS priceP L_P
  have hleLeaf₂ : p.amplitude ≤ (limLeaf₂ : ℝ) := hleLim.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hleRef₂ : p.amplitude ≤ (limRef₂ : ℝ) := hleLim.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hleTight : p.amplitude ≤ (limTight : ℝ) := hleLim.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hleMov : p.amplitude ≤ (limMov : ℝ) := hleLim.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleDraw₂ : p.amplitude ≤ (limDraw₂ : ℝ) := hleLim.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Step 3: Get tight normalized fourth-order tensor on `site₁` (identical `Priced` on `site₂` at `v = √(h^e)`!)
  let v : Pos := ⟨Real.sqrt (h ^ blockExponent stage), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₁.positive _)⟩
  have hpriced_high :
      Priced site₁ (renormalize (mixedFourthZeroTensor live₁ U A₀.output A₁.output) A_tight)
        (quarticFeedbackSourceOrder m_high depthₛ 2) v 1 :=
    (split_fourth_zero_tensor_tight_priced (q := q_codim) stress dual basis site₁ phase wave stage m_high
      rawRates cost hloss0 hinit hres fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁ hleTight
      U coverU hcharged hloss rfl hvelU
      A₀ hfine₀ hrooms₀ hoverlap₀ origin₀ mesh₀ idx₀ hunique₀ hbody₀ hharm₀
      A₁ hfine₁ hrooms₁ hoverlap₁ origin₁ mesh₁ idx₁ hunique₁ hbody₁ hharm₁).1
  have hpriced_init₂ :
      Priced site₂ (renormalize (mixedFourthZeroTensor live₁ U A₀.output A₁.output) A_tight)
        (grade₂ 0) v 1 :=
    initial_layer_price hpriced_high (stage2HighOrder_le_sourceOrder n stage m_exit need₂)
  -- Step 4: Run Stage-2 refinement tower on `site₂` consuming `paid_rooms_step_data`!
  obtain ⟨hunitH, hrHalf, hslots⟩ := hRef₂ h p.positive hleRef₂
  have hrpos : 0 < r := Real.rpow_pos_of_pos site₁.positive _
  let d₂ := fun i : Fin (depth₂ + 1) ↦ (⟨bandWidth par₂ depth₂ h i.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₁.positive _)⟩ : Pos)
  have hhead₂ : d₂ 0 = v := Subtype.ext (band_endpoints (h := h) par₂ hdepth₂).1
  letI := cover₂.finiteRoom
  obtain ⟨hInside32, hStepData₂⟩ :=
    hDataOf₂ centers scale hs blocks g F₀ sm μ_sc ρ_sc mp unit p phaseInit tuneInit Q order
      hCorr hleQ hStd hEps hleLeaf₂ hOrdVel cover₂
  let keepBand₂ : Fin depth₂ → Tensor → PhysicalBand n M → Prop := fun t _ layer ↦
    Nonempty (LocalNormals S site₂ layer (m_exit + 2) v (((cost.mean 0).coefficient : ℝ) / 2)) ∧
    let d := d₂ t.succ
    let step : Pos := ⟨(d : ℝ) * h ^ par₂.β, mul_pos d.property (Real.rpow_pos_of_pos site₁.positive _)⟩
    ∃ address : Fin layer.count → cover₂.Room × (ℕ × ℕ × (Fin n → ℤ)), Injective address ∧
      ∀ pt, let a := address pt
      layer.wavelength pt = (d : ℝ) ^ 2 ∧ a.2.1 < count ∧ a.2.2.1 < cap₂ ∧
      ∃ (wt : ℝ) (body : Set M) (f g : M → Y),
        wt ∈ Ioc (0 : ℝ) (((step : ℝ) / d) ^ n * atom t) ∧
        layer.primary.realPosition pt = Real.sqrt wt • f ∧
        layer.primary.imagPosition pt = Real.sqrt wt • g ∧
        IsClosed body ∧ body ⊆ site₂.window (cover₂.owner a.1) ∧
        tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
        (∀ x ∈ body, ‖site₂.chart (cover₂.owner a.1) x - physicalLatticeSite (step : ℝ) a.2.2.2‖ ≤
          (d : ℝ) * (2 / h ^ par₂.β)) ∧
        SlowPairDrawKeep par₂ site₂ t J_vel freq (slowBase t) cover₂.owner cover₂.center a.1 a.2 wt body f g
  obtain ⟨T, family, hT0, _, hGood₂, hTstep, hTerm₂⟩ :=
    realize_bands_from hdepth₂ site₂ (renormalize (mixedFourthZeroTensor live₁ U A₀.output A₁.output) A_tight)
      r hrpos 1 grade₂ d₂ keepBand₂ (hhead₂.symm ▸ hpriced_init₂) (by
        intro t Q_cur hQ
        have hQ1 : Priced site₂ Q_cur (grade₂ t.castSucc) (d₂ t.castSucc) 1 := by
          split_ifs at hQ <;> exact hQ
        have hcarry : grade₂ t.castSucc ≤ order := (hHigh₂ t).2.2.2.trans hStart
        have hbud : 8 * (grade₂ t.succ + 1) + 1 + 1 ≤ order := (hHigh₂ t).2.2.1.trans hcarry
        obtain ⟨hSumMask, hRoomData⟩ := hStepData₂ t (grade₂ t.castSucc) Q_cur 1
          (hHigh₂ t).2.1 ((hHigh₂ t).1.trans hcarry) hbud le_rfl hQ1
        obtain ⟨layer, hAddr, hNorm, hSolved⟩ :=
          measured_layer (S := S) atlas win par₂ m_exit count cap₂ overlap gradeOut₂
            bill atom error normal (fun _ ↦ ((cost.mean 0).coefficient : ℝ) / 2) ratio old limLeaf₂
            hEntry₂ site₂ rfl rfl rfl hleLeaf₂ t (hatomNN t) cover₂.owner cover₂.center u hInside32
            (fun i ↦ (materialSquarePartition cover₂.amplitudeBase i : M → ℝ)) hSumMask cover₂.bumpOverlap
            Q_cur (grade₂ t.castSucc) order 1 credit credit L α le_rfl
            (SlowPairDrawKeep par₂ site₂ t J_vel freq (slowBase t) cover₂.owner cover₂.center)
            hQ1 hRoomData
        have hwidth : (d₂ t.succ : ℝ) ≤ Real.sqrt (h ^ blockExponent stage) :=
          (band_range par₂ hdepth₂ p.positive hunitH t.succ.val (Nat.le_of_lt_succ t.succ.isLt)).2.2.1
        have happlied := hGrid₂ atlas win centers scale hs blocks g F₀ sm μ_sc L α ρ_sc mp unit hα
          p phaseInit tuneInit Q hCorr order hleQ hStd hEps (hslots t).1 (grade₂ t.succ) hbud
          (quote₂ t) Q_cur (d₂ t.succ) layer hwidth hSolved
        refine ⟨layer, ⟨hNorm, hAddr⟩, fun j ↦ (happlied j).increase (hslots t).2⟩)
  have hTerm₂' : Priced site₂ (T (Fin.last depth₂)) m_exit (d₂ (Fin.last depth₂)) 1 := by
    dsimp only [grade₂] at hTerm₂
    rwa [hLast₂] at hTerm₂
  -- Step 5: Right-register draw package (`P` on `Sum.inr`) & Stage-2 mean transfer onto `site₁`!
  obtain ⟨φ_R, tune_R, _, _, cover₀, _, hrate₀, hloss₀, hvel₀⟩ :=
    hDraw₂ site₂ hleDraw₂ collar (Fintype.equivFin cover₂.Room).symm cover₂.owner cover₂.center
      (fun i ↦ (closedBall_subset_ball (by linarith only [u.property])).trans (hInside32 i))
      cover₂.bumpOverlap (fun i ↦ closedBall (cover₂.center i) (16 * (u : ℝ)))
      (fun i ↦ isCompact_closedBall _ _) (fun _ ↦ count) (fun _ ↦ cap₂)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) family
      (fun t ↦ retained_of_measured_address par₂ site₂ t (atom t) freq (slowBase t)
        cover₂.owner cover₂.center (family t) (hGood₂ t).2)
      massB intensityB shapeB frequencyB hM hI hS
  let P := scaleRightWeight (Real.sqrt A_tight) (PhysicalBand.total family s)
  let cover₀_site₁ : MixedPrimaryCover site₁ (PhysicalBand.total family s) :=
    { source := cover₀.source, body := cover₀.body, primary := cover₀.primary,
      closed := cover₀.closed, realBody := cover₀.realBody, imagBody := cover₀.imagBody,
      label := cover₀.label, countRate := cover₀.countRate, loss := cover₀.loss, count := cover₀.count }
  let coverP_site₁ := scaleRightWeight_cover (Real.sqrt A_tight) cover₀_site₁
  let live₁_both := site₁.withMaterialPhases (mergeLeftRightPhases phase φ_R) (mergeLeftRightWaves wave tune_R)
  let coverP : MixedPrimaryCover live₁_both P := historyInstalledCover _ _ coverP_site₁
  have hLA : (L_A : ℝ) * τ₁ < blockExponent stage / 300 := by
    have heq := splitFourthTightLoss_eq (q := q_codim) stress dual basis atlas win stage m_high rawRates cost
      (splitHarmonicExtra (q := q_codim) stress dual basis atlas win stage m_high rawRates cost 0 fixed₀ growth₀)
      (splitHarmonicExtra (q := q_codim) stress dual basis atlas win stage m_high rawRates
        (splitHarmonicMiddleBook (q := q_codim) stress dual basis atlas win stage m_high rawRates cost fixed₀ growth₀)
        1 fixed₁ growth₁)
    dsimp only [L_A, rate, splitHarmonicFourthGramRate]
    rw [heq]
    exact pricedGridParameters_fourth_tight_loss_bound (q := q_codim) stress dual basis atlas win
      stage m_high rawRates cost
  have h2loss_small : 2 * ((L_A : ℝ) * τ₁ + par₂.β) ≤ 1 / 80 := by
    have he := blockExponent_le stage
    linarith only [hLA, hβ₂Le, he]
  have hmovPaid : C_mov * h ^ (-2 * ((L_A : ℝ) * τ₁ + par₂.β)) ≤ (cost.meanMovement 2 : ℝ) * h ^ (-(1 / 40 : ℝ)) :=
    stage2MovementCap_spec hmov2Pos site₁.positive hleMov h2loss_small
  refine ⟨T, family, φ_R, tune_R, hT0, hTstep,
    scaleRightWeight_mean_zero _ rfl, scaleRightWeight_hasOnlyRightLabels _ _,
    scaleRightWeight_hasRightComponent _ _, ?_, ?_⟩
  · refine ⟨coverP, fun _ ↦ rfl, hrate₀, hloss₀, ?_, ?_⟩
    · intro b z hz
      have hocc := scaleRightWeight_occupiedLetters_le_active (Real.sqrt A_tight) cover₀_site₁ b z hz
      rw [show cover₀_site₁.countRate = _ from hrate₀, show (cover₀_site₁.loss : ℝ) = _ from hloss₀] at hocc
      exact hocc
    · intro i b z hz
      have hP0im : ∀ j, ContMDiff IM IY ∞ ((PhysicalBand.total family s).weight.imagField j) := by
        intro j
        have sn : ∀ t : Fin depth₂, 0 ≤ s t := fun t ↦ pow_nonneg hrpos.le _
        have hraw : (PhysicalBand.total family s).weight.imagField j =
            ((PhysicalBand.raw family).reweight (PhysicalBand.mass family s)).imagPosition j :=
          congrArg (fun Q ↦ Q.imagPosition j) (PhysicalBand.positions family s sn)
        rw [hraw]
        exact ((PhysicalBand.raw family).reweight (PhysicalBand.mass family s)).imagSmooth j
      obtain ⟨O, fees, hO, hzO, hsubO, htab, hpays⟩ := hvel₀ i b z hz
      have hτ₁pos : 0 < τ₁ := add_pos par₁.beta_pos par₁.eta_pos
      have hLPeq : (L_P : ℝ) * τ₁ = (priceP.loss : ℝ) * τ₂ := by
        change ((priceP.loss : ℝ) * τ₂ / τ₁) * τ₁ = _
        exact div_mul_cancel₀ _ hτ₁pos.ne'
      have hpays₁ : ({ coefficient := priceP.coefficient, loss := L_P } : ForcingSeedRate).Pays
          (site₁.withMaterialPhases φ_R tune_R).amplitude (site₁.withMaterialPhases φ_R tune_R).δ τ₁ 0
          (∑ a, fees a) := by
        refine ⟨hpays.1, hpays.2.trans_eq ?_⟩
        simp only [ForcingSeedRate.value, MixedPhysicalSite.withMaterialPhases, Nat.cast_zero,
          mul_zero, zero_div, Real.rpow_zero, mul_one, neg_mul, hLPeq]
        rfl
      have hvel₁ : (site₁.withMaterialPhases φ_R tune_R).observedVelocityWindow
          (PhysicalBand.total family s) b (quarticFeedbackSourceOrder m_exit depthₛ i) meshFine₂
          ⟨priceP.coefficient, L_P⟩ τ₁ 0 z :=
        ⟨O, fees, hO, hzO, hsubO, htab, hpays₁⟩
      exact scaleRightWeight_observedVelocityWindow_scale_promote site₁ phase φ_R wave tune_R
        (PhysicalBand.total family s) rfl rfl hP0im L_A τ₁ b
        (quarticFeedbackSourceOrder m_exit depthₛ i) meshFine₂ ⟨priceP.coefficient, L_P⟩ z hvel₁
  · intro R hRright
    exact localNormals_stage2_mean_of_site_transfer (stage := stage) (m_par := m_high) (m_exit := m_exit)
      (q_codim := q_codim) stress dual basis atlas win rawRates cost centers scale hs (blocks stage)
      g F₀ sm μ_sc mp unit p phaseInit tuneInit phase wave L_A hLA hmovPaid herr2
      U A₀.output A₁.output R hUleft hA0left hRright T family hrHalf hT0 hTstep hTerm₂'
      (fun i ↦ Classical.choice (hGood₂ i).1)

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
#print axioms repeatGroundCoefficient_one_sheetPolynomial_eq_nativeSheetEntry
#print axioms proj_opNorm_le_one
#print axioms nativeSamplingUnitBall_geometry
#print axioms PaidMaterialRoomCover
#print axioms SlowPairDrawKeep
#print axioms paid_rooms_step_data
#print axioms prepaidRoomStepLeaf_of_paid_rooms
#print axioms stage0_primary_layer_and_draw_of_paid_rooms
#print axioms stage2RefinementParameters
#print axioms stage2RefinementParameters_spec
#print axioms localNormals_stage2_mean_of_site_transfer
#print axioms stage2_fine_primary_and_mean_of_paid_rooms

end CriticalEmbedding.Feedback.Neon2RoomStepLeaf
