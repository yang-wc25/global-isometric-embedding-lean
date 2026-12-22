import CriticalEmbedding.Feedback.Neon2MainRoomTransportMenu
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-!
# Zero-`Coefficients/` Room-Level Sub-Ball Mean Solver, Guard-Factored Square-Root & Placed Normal Mean (`Neon2MainTransportRoomBridge`)

Pure zero-`Coefficients/` bridge connecting `Neon2MainRoomTransportMenu` and
`PhysicalNormalMeanJets` directly to the unified transport assembler (`Neon2MainTransportAssemble`):

1. **Section 1 — Single-Room Compact-Configuration Positive Weight & Gram Inverse Prices**
   (`exists_singleRoom_subBall_mean_prices`):
   Proves pure Stage-A constants `(reserve, C_wt, C_gram, C_off, C_resp)` on the compact
   cone-margin set `roomMarginSet V count d_ker M₀ γ ⊆ roomSignedSet V count d_ker` delivering
   ALL FOUR weighted jet bounds (`roomPosWeight`, `roomGramMap`, `roomOffsetMean`, `roomRespMean`),
   exact kernel-projection identities, AND the strict positivity floor
   `1 ≤ C * roomPosWeight (raw x) j + m_sq * roomGramMap (raw x) j H` for all `m_sq ∈ [0, 1]`
   and `‖H‖ ≤ bound`!
2. **Section 2 — Guard-Factored Smooth Square-Root Amplitude Jets**
   (`exists_sqrt_on_floor_price` & `guard_factored_sqrt_amplitude_jets`):
   Given smooth `guard : E n → ℝ` and `σ : E n → ℝ` with `1 / 2 ≤ σ x` everywhere on open `O`,
   `amp x := guard x * Real.sqrt (σ x)` is `C^∞` on `O`, satisfies `(amp x)^2 = (guard x)^2 * σ x`,
   vanishes wherever `guard x = 0`, and carries a pure Stage-A `WeightedJetBound N w O amp`!
3. **Section 3 — Arbitrary Kernel-Annihilating Placed Normal Mean**
   (`exists_placed_normalMean_of_annihilates`):
   Realizes ANY smooth covector field `w : E n → StrongDual ℝ S` on `«D».domain` annihilating
   `(«D».row z).ker` as a compactly supported `QuarticMeanField n M` with exact `NormalMeanReading`,
   exact `linearStrain` identity, AND `RealizedNormalMean.placed_native_velocity` jet pricing!
4. **Section 4 — Guard-Factored Positive Neumann Solver**
   (`guarded_room_neumann_positive_sqrt_solve`):
   Combines `subBall_neumann_positive_solve` + `guard_factored_sqrt_amplitude_jets` so any room
   cover satisfying `guard i x = 1` on `tsupport (mask i)` (`mask i ^ 2 = guard i ^ 2 * mask i ^ 2`)
   yields `C^∞` square-root amplitudes `amp ⟨i, j⟩ x := guard i x * Real.sqrt (σ_tot ⟨i, j⟩ x)` with
   `σ_tot ≥ 1 / 2` EVERYWHERE on `O`, zero boundary singularity near `∂(supp guard)`, exact
   `K`-step continuum residual `≤ (C_R * C_S * θ)^K * B₀`, AND uniform `(J_out + 1)` jet bounds!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge

open CriticalEmbedding.Phase1
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback.Neon2MainRoomTransportMenu

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Single-Room Positive-Weight & Gram-Inverse Compact Configuration Prices -/

section RoomMeanPrices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Single-room mean configuration: `count` averaged stress covectors plus the trivialized
kernel projection `V →L[ℝ] E d_ker`. -/
abbrev RoomCfg (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (count d_ker : ℕ) :=
  (Fin count → V) × (V →L[ℝ] E d_ker)

/-- Projected kernel vectors of a single-room configuration. -/
def roomVec {count d_ker : ℕ} (κ : RoomCfg V count d_ker) (j : Fin count) : E d_ker :=
  κ.2 (κ.1 j)

/-- Open set of single-room configurations whose projected columns positively span `E d_ker`. -/
def roomSignedSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (count d_ker : ℕ) :
    Set (RoomCfg V count d_ker) :=
  {κ | ∀ u : E d_ker, u ≠ 0 → ∃ j : Fin count, 0 < inner ℝ (roomVec κ j) u}

/-- Compact set of bounded single-room configurations with uniform unit-sphere cone margin `γ`. -/
def roomMarginSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (count d_ker : ℕ)
    (M₀ γ : ℝ) : Set (RoomCfg V count d_ker) :=
  {κ | ‖κ‖ ≤ M₀ ∧ ∀ u : E d_ker, ‖u‖ = 1 → ∃ j : Fin count, γ ≤ inner ℝ (roomVec κ j) u}

/-- Positive zero-moment exponential weight for column `j`. -/
def roomPosWeight {count d_ker : ℕ} (κ : RoomCfg V count d_ker) (j : Fin count) : ℝ :=
  Real.exp (inner ℝ (roomVec κ j) (matrixExponentialMomentInverse (roomVec κ) 0))

/-- Linear minimum-norm Gram inverse map `V →L[ℝ] ℝ` for column `j`. -/
def roomGramMap {count d_ker : ℕ} (κ : RoomCfg V count d_ker) (j : Fin count) : V →L[ℝ] ℝ :=
  (innerSL ℝ (roomVec κ j)).comp ((matrixExponentialHessian (roomVec κ) 0).inverse.comp κ.2)

/-- Zero-projected unmasked offset covector `∑ j, roomPosWeight κ j • κ.1 j`. -/
def roomOffsetMean {count d_ker : ℕ} (κ : RoomCfg V count d_ker) : V :=
  ∑ j : Fin count, roomPosWeight κ j • κ.1 j

/-- Unmasked linear leading response operator `H ↦ (∑ j, roomGramMap κ j H • κ.1 j) - H`. -/
def roomRespMean {count d_ker : ℕ} (κ : RoomCfg V count d_ker) : V →L[ℝ] V :=
  (∑ j : Fin count, (roomGramMap κ j).smulRight (κ.1 j)) - ContinuousLinearMap.id ℝ V

omit [FiniteDimensional ℝ V] in
private theorem roomVec_smooth (count d_ker : ℕ) (j : Fin count) :
    ContDiff ℝ ∞ (fun κ : RoomCfg V count d_ker => roomVec κ j) := by
  have h1 : ContDiff ℝ ∞ (fun κ : RoomCfg V count d_ker => κ.2) := contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun κ : RoomCfg V count d_ker => κ.1 j) :=
    contDiff_pi.mp contDiff_fst j
  exact h1.clm_apply h2

private theorem roomSignedSet_open (count d_ker : ℕ) (_hPos : 0 < count) :
    IsOpen (roomSignedSet V count d_ker) := by
  let S_sphere : Set (E d_ker) := Metric.sphere (0 : E d_ker) 1
  have hComp : IsCompact S_sphere := isCompact_sphere (0 : E d_ker) 1
  let U : Set (RoomCfg V count d_ker × E d_ker) :=
    ⋃ j : Fin count, {p : RoomCfg V count d_ker × E d_ker | 0 < inner ℝ (roomVec p.1 j) p.2}
  have hOpenU : IsOpen U :=
    isOpen_iUnion fun j => isOpen_lt continuous_const
      (((roomVec_smooth (V := V) count d_ker j).continuous.comp continuous_fst).inner continuous_snd)
  have hEq : roomSignedSet V count d_ker =
      {κ : RoomCfg V count d_ker | ∀ u ∈ S_sphere, (κ, u) ∈ U} := by
    ext κ
    constructor
    · intro h u hu
      have huNorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hu0 : u ≠ 0 := by
        intro h0; simp [h0] at huNorm
      obtain ⟨j, hj⟩ := h u hu0
      exact mem_iUnion.mpr ⟨j, hj⟩
    · intro h u hu
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hUnit : (‖u‖⁻¹ : ℝ) • u ∈ S_sphere := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
          inv_mul_cancel₀ hn.ne']
      obtain ⟨j, hj⟩ := mem_iUnion.mp (h _ hUnit)
      refine ⟨j, ?_⟩
      change 0 < inner ℝ (roomVec κ j) (‖u‖⁻¹ • u) at hj
      rw [real_inner_smul_right] at hj
      have h2 := mul_pos hn hj
      rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h2
  rw [hEq]
  rw [isOpen_iff_mem_nhds]
  intro κ hκ
  have hTube := generalized_tube_lemma isCompact_singleton hComp hOpenU (by
    rintro ⟨κ', u⟩ ⟨hκ', hu⟩
    rcases mem_singleton_iff.mp hκ' with rfl
    exact hκ u hu)
  obtain ⟨W, V', hWopen, _, hκW, hSV', hWV'⟩ := hTube
  exact Filter.mem_of_superset (hWopen.mem_nhds (singleton_subset_iff.mp hκW)) fun κ' hκ' u hu =>
    hWV' (mk_mem_prod hκ' (hSV' hu))

private theorem roomMarginSet_compact (count d_ker : ℕ) (M₀ γ : ℝ) :
    IsCompact (roomMarginSet V count d_ker M₀ γ) := by
  let margins : Set (RoomCfg V count d_ker) :=
    ⋂ u : {w : E d_ker // ‖w‖ = 1},
      ⋃ j : Fin count, {κ : RoomCfg V count d_ker | γ ≤ inner ℝ (roomVec κ j) u.1}
  have hClosed : IsClosed margins :=
    isClosed_iInter fun u => isClosed_iUnion_of_finite fun j =>
      isClosed_le continuous_const ((roomVec_smooth (V := V) count d_ker j).continuous.inner continuous_const)
  have hEq : roomMarginSet V count d_ker M₀ γ =
      Metric.closedBall (0 : RoomCfg V count d_ker) M₀ ∩ margins := by
    ext κ
    simp only [roomMarginSet, margins, mem_ofPred_eq, mem_inter_iff, mem_closedBall,
      dist_zero_right, mem_iInter, mem_iUnion, Subtype.forall]
  rw [hEq]
  exact (isCompact_closedBall _ _).inter_right hClosed

omit [FiniteDimensional ℝ V] in
private theorem roomMarginSet_subset (count d_ker : ℕ) (M₀ γ : ℝ) (hγ : 0 < γ) :
    roomMarginSet V count d_ker M₀ γ ⊆ roomSignedSet V count d_ker := by
  intro κ hκ u hu
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hUnit : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨j, hj⟩ := hκ.2 _ hUnit
  refine ⟨j, ?_⟩
  have h1 : 0 < ‖u‖⁻¹ * inner ℝ (roomVec κ j) u := by
    simpa only [real_inner_smul_right] using hγ.trans_le hj
  have h2 := mul_pos hn h1
  rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h2

private theorem roomPosWeight_smooth (count d_ker : ℕ) (hPos : 0 < count) (j : Fin count) :
    ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => roomPosWeight κ j) (roomSignedSet V count d_ker) := by
  have : Nonempty (Fin count) := ⟨⟨0, hPos⟩⟩
  have hRoot := matrixExponentialMomentInverse_contDiffOn (roomSignedSet V count d_ker)
    (roomSignedSet_open (V := V) count d_ker hPos)
    (fun κ => roomVec κ) (fun _ => (0 : E d_ker))
    (fun l => (roomVec_smooth (V := V) count d_ker l).contDiffOn) contDiffOn_const
    (fun κ hκ => hκ)
  exact (((roomVec_smooth (V := V) count d_ker j).contDiffOn).inner ℝ hRoot).exp

private theorem roomGramMap_smooth (count d_ker : ℕ) (hPos : 0 < count) (j : Fin count) :
    ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => roomGramMap κ j) (roomSignedSet V count d_ker) := by
  let W := roomSignedSet V count d_ker
  have hOpenW : IsOpen W := roomSignedSet_open (V := V) count d_ker hPos
  have hTerm (l : Fin count) : ContDiffOn ℝ ∞
      (fun κ : RoomCfg V count d_ker => InnerProductSpace.rankOne ℝ (roomVec κ l) (roomVec κ l)) W := by
    let rankOneLin : E d_ker →L[ℝ] E d_ker →L[ℝ] (E d_ker →L[ℝ] E d_ker) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x =>
            LinearMap.toContinuousLinearMap
              { toFun := fun y => InnerProductSpace.rankOne ℝ x y
                map_add' := fun y₁ y₂ => by
                  ext v; simp [InnerProductSpace.rankOne_apply, inner_add_left, add_smul]
                map_smul' := fun c y => by
                  ext v; simp [InnerProductSpace.rankOne_apply, real_inner_smul_left, smul_smul, mul_comm] }
          map_add' := fun x₁ x₂ => by
            ext y v; simp [InnerProductSpace.rankOne_apply, smul_add]
          map_smul' := fun c x => by
            ext y v; simp [InnerProductSpace.rankOne_apply, smul_comm] }
    have hV : ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => roomVec κ l) W :=
      (roomVec_smooth (V := V) count d_ker l).contDiffOn
    exact (rankOneLin.contDiff.comp_contDiffOn hV).clm_apply hV
  have hGram : ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => matrixExponentialHessian (roomVec κ) 0) W :=
    (ContDiffOn.sum (s := Finset.univ) fun l _ => hTerm l).congr fun κ _ => by
      simp only [matrixExponentialHessian, inner_zero_right, Real.exp_zero, one_smul]
  have hInv : ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => (matrixExponentialHessian (roomVec κ) 0).inverse) W := by
    intro κ hκ
    have hReg := hGram.contDiffAt (hOpenW.mem_nhds hκ)
    have hI := (matrixExponentialHessian_isInvertible (roomVec κ) hκ 0).contDiffAt_map_inverse (n := ∞)
    exact (hI.comp κ hReg).contDiffWithinAt
  have hDualJ : ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => innerSL ℝ (roomVec κ j)) W :=
    (innerSL ℝ).contDiff.comp_contDiffOn (roomVec_smooth (V := V) count d_ker j).contDiffOn
  exact hDualJ.clm_comp (hInv.clm_comp contDiffOn_snd)

private theorem roomOffsetMean_smooth (count d_ker : ℕ) (hPos : 0 < count) :
    ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => roomOffsetMean κ) (roomSignedSet V count d_ker) := by
  unfold roomOffsetMean
  refine ContDiffOn.sum fun j _ => (roomPosWeight_smooth (V := V) count d_ker hPos j).smul ?_
  exact (contDiff_pi.mp contDiff_fst j).contDiffOn

private theorem roomRespMean_smooth (count d_ker : ℕ) (hPos : 0 < count) :
    ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => roomRespMean κ) (roomSignedSet V count d_ker) := by
  unfold roomRespMean
  refine (ContDiffOn.sum fun j _ => ?_).sub contDiffOn_const
  have hCol : ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => κ.1 j) (roomSignedSet V count d_ker) :=
    (contDiff_pi.mp contDiff_fst j).contDiffOn
  exact ((((ContinuousLinearMap.smulRightL ℝ V V).toLinearMap.toContinuousLinearMap).contDiff.comp_contDiffOn
    (roomGramMap_smooth (V := V) count d_ker hPos j)).clm_apply hCol).congr fun _ _ =>
      ContinuousLinearMap.ext fun _ => rfl

/-- Generic pullback jet bound from compact `K ⊆ W` (`IsOpen W`) along slow-derivative `raw : E n → P`. -/
theorem exists_compact_pullback_weightedJet_price {P Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n N : ℕ) {W K : Set P} (hOpenW : IsOpen W) (hCompK : IsCompact K) (hKW : K ⊆ W)
    (g : P → Y) (hg : ContDiffOn ℝ ∞ g W) (L : ℝ) (hL : 1 ≤ L) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (U : Set (E n)), IsOpen U →
      ∀ (b v : Pos), (v : ℝ) ≤ (b : ℝ) → ∀ raw : E n → P,
      ContDiffOn ℝ ∞ raw U → MapsTo raw U K →
      (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ U, (b : ℝ) ^ j * ‖iteratedFDeriv ℝ j raw x‖ ≤ L) →
      ContDiffOn ℝ ∞ (g ∘ raw) U ∧ WeightedJetBound N v U (g ∘ raw) fee := by
  obtain ⟨A, hA, hPrice⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => K)
    (fun _ => hCompK) (fun _ : Unit => g)
    (fun _ x hx => hg.contDiffAt (hOpenW.mem_nhds (hKW hx))) 0 N
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine ⟨(N.factorial : ℝ) * A * L ^ N, by positivity, ?_⟩
  intro U hOpenU b v hvb raw hRaw hInto hSlow
  have hMaps : MapsTo raw U W := fun _ hx => hKW (hInto hx)
  have hReg : ContDiffOn ℝ ∞ (g ∘ raw) U := hg.comp hRaw hMaps
  refine ⟨hReg, by positivity, fun j hj x hx => ?_⟩
  have hOuter (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i g W (raw x)‖ ≤ A := by
    rw [iteratedFDerivWithin_of_isOpen i hOpenW (hMaps hx)]
    simpa only [Nat.add_zero] using hPrice () i (hi.trans hj) (raw x) (hInto hx)
  have hInner (i : ℕ) (hp : 1 ≤ i) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i raw U x‖ ≤ (L / (b : ℝ)) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hOpenU hx, div_pow]
    apply (le_div_iff₀ (pow_pos b.property i)).mpr
    calc
      ‖iteratedFDeriv ℝ i raw x‖ * (b : ℝ) ^ i = (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i raw x‖ := mul_comm _ _
      _ ≤ L := hSlow i hp (hi.trans hj) x hx
      _ ≤ L ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hL hp
  have hChain := norm_iteratedFDerivWithin_comp_le hg hRaw (n := j) (by simp)
    hOpenW.uniqueDiffOn hOpenU.uniqueDiffOn hMaps hx hOuter hInner
  rw [iteratedFDerivWithin_of_isOpen j hOpenU hx] at hChain
  calc
    (v : ℝ) ^ j * ‖iteratedFDeriv ℝ j (g ∘ raw) x‖
        ≤ (b : ℝ) ^ j * ((j.factorial : ℝ) * A * (L / (b : ℝ)) ^ j) :=
          mul_le_mul (pow_le_pow_left₀ v.property.le hvb j) hChain (norm_nonneg _) (pow_nonneg b.property.le j)
    _ = (j.factorial : ℝ) * A * L ^ j := by
          rw [div_pow]; field_simp [b.property.ne']
    _ ≤ (N.factorial : ℝ) * A * L ^ N :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hA)
            (pow_le_pow_right₀ hL hj) (pow_nonneg hL0 j) (mul_nonneg (Nat.cast_nonneg _) hA)

/-- **Pure Stage-A Single-Room Sub-Ball Depth-0 Mean Solver & Positivity Reserve Prices**:
Produces Stage-A `reserve > 0` (independent of order `N`!) and for each `(N, slowPrice)` produces
`(C_wt, C_gram, C_off, C_resp)` bounding ALL FOUR depth-0 mean maps on ANY room `O` with
exact projection cancellation AND strict positivity floor `≥ 1`! -/
theorem exists_singleRoom_subBall_mean_prices (n count d_ker : ℕ) (hPos : 0 < count)
    (M₀ γ : ℝ) (hγ : 0 < γ) :
    ∃ reserve : ℝ, 0 < reserve ∧
      ∀ (N : ℕ) (slowPrice : ℝ), 1 ≤ slowPrice →
        ∃ C_wt C_gram C_off C_resp : ℝ,
          0 ≤ C_wt ∧ 0 ≤ C_gram ∧ 0 ≤ C_off ∧ 0 ≤ C_resp ∧
          ∀ (O : Set (E n)), IsOpen O →
          ∀ (bslow v : Pos), (v : ℝ) ≤ (bslow : ℝ) →
          ∀ raw : E n → RoomCfg V count d_ker,
            ContDiffOn ℝ ∞ raw O →
            (∀ x ∈ O, ‖raw x‖ ≤ M₀) →
            (∀ x ∈ O, ∀ u : E d_ker, ‖u‖ = 1 → ∃ j : Fin count, γ ≤ inner ℝ (roomVec (raw x) j) u) →
            (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ O, (bslow : ℝ) ^ j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice) →
            (∀ j : Fin count, ContDiffOn ℝ ∞ (fun x => roomPosWeight (raw x) j) O ∧
              WeightedJetBound N v O (fun x => roomPosWeight (raw x) j) C_wt) ∧
            (∀ j : Fin count, ContDiffOn ℝ ∞ (fun x => roomGramMap (raw x) j) O ∧
              WeightedJetBound N v O (fun x => roomGramMap (raw x) j) C_gram) ∧
            (ContDiffOn ℝ ∞ (fun x => roomOffsetMean (raw x)) O ∧
              WeightedJetBound N v O (fun x => roomOffsetMean (raw x)) C_off) ∧
            (ContDiffOn ℝ ∞ (fun x => roomRespMean (raw x)) O ∧
              WeightedJetBound N v O (fun x => roomRespMean (raw x)) C_resp) ∧
            (∀ x ∈ O, (raw x).2 (roomOffsetMean (raw x)) = 0 ∧
              ∀ H : V, (raw x).2 (roomRespMean (raw x) H) = 0) ∧
            (∀ (bound C m_sq : ℝ), 0 ≤ bound → reserve * (1 + bound) ≤ C → 0 ≤ m_sq → m_sq ≤ 1 →
              ∀ x ∈ O, ∀ j : Fin count, ∀ H : V, ‖H‖ ≤ bound →
                1 ≤ C * roomPosWeight (raw x) j + m_sq * roomGramMap (raw x) j H) := by
  let K := roomMarginSet V count d_ker M₀ γ
  let W := roomSignedSet V count d_ker
  have hOpenW : IsOpen W := roomSignedSet_open (V := V) count d_ker hPos
  have hCompK : IsCompact K := roomMarginSet_compact (V := V) count d_ker M₀ γ
  have hKW : K ⊆ W := roomMarginSet_subset (V := V) count d_ker M₀ γ hγ
  have hInvSm (j : Fin count) : ContDiffOn ℝ ∞ (fun κ : RoomCfg V count d_ker => (roomPosWeight κ j)⁻¹) W :=
    (roomPosWeight_smooth (V := V) count d_ker hPos j).inv (fun _ _ => (Real.exp_pos _).ne')
  obtain ⟨Q, hQ, hInvPrice⟩ := exists_compact_coefficient_jet_price (fun _ : Fin count => K)
    (fun _ => hCompK) (fun j (κ : RoomCfg V count d_ker) => (roomPosWeight κ j)⁻¹)
    (fun j x hx => (hInvSm j).contDiffAt (hOpenW.mem_nhds (hKW hx))) 0 0
  obtain ⟨R, hR, hGramPrice⟩ := exists_compact_coefficient_jet_price (fun _ : Fin count => K)
    (fun _ => hCompK) (fun j (κ : RoomCfg V count d_ker) => roomGramMap κ j)
    (fun j x hx => (roomGramMap_smooth (V := V) count d_ker hPos j).contDiffAt (hOpenW.mem_nhds (hKW hx))) 0 0
  refine ⟨(1 + Q) * (1 + R), by positivity, fun N slowPrice hSlow1 => ?_⟩
  choose Cw hCw0 hCwSpec using fun j : Fin count =>
    exists_compact_pullback_weightedJet_price n N hOpenW hCompK hKW
      (fun κ => roomPosWeight κ j) (roomPosWeight_smooth (V := V) count d_ker hPos j) slowPrice hSlow1
  choose Cg hCg0 hCgSpec using fun j : Fin count =>
    exists_compact_pullback_weightedJet_price n N hOpenW hCompK hKW
      (fun κ => roomGramMap κ j) (roomGramMap_smooth (V := V) count d_ker hPos j) slowPrice hSlow1
  obtain ⟨C_off, hCoff0, hOffSpec⟩ :=
    exists_compact_pullback_weightedJet_price n N hOpenW hCompK hKW
      (fun κ => roomOffsetMean κ) (roomOffsetMean_smooth (V := V) count d_ker hPos) slowPrice hSlow1
  obtain ⟨C_resp, hCresp0, hRespSpec⟩ :=
    exists_compact_pullback_weightedJet_price n N hOpenW hCompK hKW
      (fun κ => roomRespMean κ) (roomRespMean_smooth (V := V) count d_ker hPos) slowPrice hSlow1
  let C_wt : ℝ := ∑ j : Fin count, Cw j
  let C_gram : ℝ := ∑ j : Fin count, Cg j
  have hCwt0 : 0 ≤ C_wt := Finset.sum_nonneg fun j _ => hCw0 j
  have hCgram0 : 0 ≤ C_gram := Finset.sum_nonneg fun j _ => hCg0 j
  refine ⟨C_wt, C_gram, C_off, C_resp, hCwt0, hCgram0, hCoff0, hCresp0, ?_⟩
  intro O hOpenO bslow v hvb raw hRaw hNorm hMarg hSlow
  have hInto : MapsTo raw O K := fun x hx => ⟨hNorm x hx, hMarg x hx⟩
  refine ⟨fun j => ?_, fun j => ?_, hOffSpec O hOpenO bslow v hvb raw hRaw hInto hSlow,
    hRespSpec O hOpenO bslow v hvb raw hRaw hInto hSlow, fun x hx => ?_,
    fun bound C m_sq hBnd hC hm0 hm1 x hx j H hH => ?_⟩
  · have h1 := hCwSpec j O hOpenO bslow v hvb raw hRaw hInto hSlow
    have hLe : Cw j ≤ C_wt := Finset.single_le_sum (fun l _ => hCw0 l) (Finset.mem_univ j)
    exact ⟨h1.1, hCwt0, fun k hk y hy => (h1.2.2 k hk y hy).trans hLe⟩
  · have h1 := hCgSpec j O hOpenO bslow v hvb raw hRaw hInto hSlow
    have hLe : Cg j ≤ C_gram := Finset.single_le_sum (fun l _ => hCg0 l) (Finset.mem_univ j)
    exact ⟨h1.1, hCgram0, fun k hk y hy => (h1.2.2 k hk y hy).trans hLe⟩
  · have hSigned : ∀ u : E d_ker, u ≠ 0 → ∃ j : Fin count, 0 < inner ℝ (roomVec (raw x) j) u :=
      hKW (hInto hx)
    have : Nonempty (Fin count) := ⟨⟨0, hPos⟩⟩
    refine ⟨?_, fun H => ?_⟩
    · unfold roomOffsetMean
      rw [map_sum]
      simpa only [map_smul, roomVec, roomPosWeight, matrixExponentialMoment] using
        matrixExponentialMomentInverse_moment (roomVec (raw x)) hSigned 0
    · unfold roomRespMean
      rw [sub_apply, ContinuousLinearMap.id_apply, sum_apply, map_sub, map_sum]
      have hGramId : ∑ j : Fin count, (raw x).2 ((roomGramMap (raw x) j H) • (raw x).1 j) = (raw x).2 H := by
        simp only [map_smul]
        let Hess := matrixExponentialHessian (roomVec (raw x)) 0
        have hApply : ∀ u : E d_ker, Hess u = ∑ j : Fin count, inner ℝ (roomVec (raw x) j) u • roomVec (raw x) j := by
          intro u
          simp [Hess, matrixExponentialHessian, InnerProductSpace.rankOne_apply]
        calc
          ∑ j : Fin count, roomGramMap (raw x) j H • roomVec (raw x) j
              = Hess (Hess.inverse ((raw x).2 H)) := (hApply (Hess.inverse ((raw x).2 H))).symm
          _ = (raw x).2 H := (matrixExponentialHessian_isInvertible (roomVec (raw x)) hSigned 0).self_apply_inverse _
      simp only [ContinuousLinearMap.smulRight_apply, hGramId, sub_self]
  · have hwPos : 0 < roomPosWeight (raw x) j := Real.exp_pos _
    have hInvLe : (roomPosWeight (raw x) j)⁻¹ ≤ Q := by
      simpa only [Nat.add_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hwPos)] using hInvPrice j 0 le_rfl (raw x) (hInto hx)
    have hLinLe : ‖roomGramMap (raw x) j‖ ≤ R := by
      simpa only [Nat.add_zero, norm_iteratedFDeriv_zero] using hGramPrice j 0 le_rfl (raw x) (hInto hx)
    have hUnit : 1 ≤ Q * roomPosWeight (raw x) j := by
      calc
        (1 : ℝ) = (roomPosWeight (raw x) j)⁻¹ * roomPosWeight (raw x) j := (inv_mul_cancel₀ hwPos.ne').symm
        _ ≤ Q * roomPosWeight (raw x) j := mul_le_mul_of_nonneg_right hInvLe hwPos.le
    have hW1 : 1 ≤ (1 + Q) * roomPosWeight (raw x) j := by nlinarith only [hUnit, hwPos]
    have hPaid : (1 + R) * (1 + bound) ≤ C * roomPosWeight (raw x) j := by
      calc
        (1 + R) * (1 + bound) = (1 + R) * (1 + bound) * 1 := (mul_one _).symm
        _ ≤ (1 + R) * (1 + bound) * ((1 + Q) * roomPosWeight (raw x) j) :=
            mul_le_mul_of_nonneg_left hW1 (by positivity)
        _ = ((1 + Q) * (1 + R)) * (1 + bound) * roomPosWeight (raw x) j := by ring
        _ ≤ C * roomPosWeight (raw x) j := mul_le_mul_of_nonneg_right hC hwPos.le
    have hAb : |m_sq * roomGramMap (raw x) j H| ≤ R * bound := by
      rw [abs_mul, abs_of_nonneg hm0, ← Real.norm_eq_abs]
      have hG : ‖roomGramMap (raw x) j H‖ ≤ R * bound :=
        ((roomGramMap (raw x) j).le_opNorm H).trans (mul_le_mul hLinLe hH (norm_nonneg _) hR)
      calc
        m_sq * ‖roomGramMap (raw x) j H‖ ≤ 1 * (R * bound) :=
          mul_le_mul hm1 hG (norm_nonneg _) zero_le_one
        _ = R * bound := one_mul _
    have hMarg1 : 1 + R * bound ≤ (1 + R) * (1 + bound) := by nlinarith only [hR, hBnd]
    linarith only [hPaid, hMarg1, hAb, neg_abs_le (m_sq * roomGramMap (raw x) j H)]

end RoomMeanPrices

/-! ## Section 2: Guard-Factored Smooth Square-Root Amplitude Jets -/

section GuardFactoredSqrt

/-- Pure Stage-A weighted jet bound for `Real.sqrt ∘ σ` on any open set `O` where
`1 / 2 ≤ σ x` and `WeightedJetBound N w O σ B_σ`. -/
theorem exists_sqrt_on_floor_price (n N : ℕ) (B_σ : ℝ) (_hB : 0 ≤ B_σ) :
    ∃ C_sqrt : ℝ, 0 ≤ C_sqrt ∧
      ∀ (O : Set (E n)), IsOpen O → ∀ (w : Pos) (σ : E n → ℝ),
        ContDiffOn ℝ ∞ σ O →
        WeightedJetBound N w O σ B_σ →
        (∀ x ∈ O, (1 / 2 : ℝ) ≤ σ x) →
        ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) O ∧
        WeightedJetBound N w O (fun x => Real.sqrt (σ x)) C_sqrt := by
  let K_s : Set ℝ := Icc (1 / 2 : ℝ) (max (1 / 2 : ℝ) B_σ)
  let W_s : Set ℝ := Ioi (0 : ℝ)
  have hOpenW : IsOpen W_s := isOpen_Ioi
  have hCompK : IsCompact K_s := isCompact_Icc
  have hKW : K_s ⊆ W_s := fun t ht => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht.1
  have hSqrtSm : ContDiffOn ℝ ∞ Real.sqrt W_s := contDiffOn_id.sqrt fun t ht => ne_of_gt ht
  obtain ⟨fee, hFee0, hPull⟩ := exists_compact_pullback_weightedJet_price n N hOpenW hCompK hKW
    Real.sqrt hSqrtSm (max 1 B_σ) (le_max_left 1 B_σ)
  refine ⟨fee, hFee0, fun O hOpenO w σ hσSm hσJet hFloor => ?_⟩
  have hInto : MapsTo σ O K_s := fun x hx => by
    refine ⟨hFloor x hx, ?_⟩
    have h0 := hσJet.2 0 (Nat.zero_le N) x hx
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact ((le_abs_self (σ x)).trans h0).trans (le_max_right _ _)
  have hSlow (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ N) (x : E n) (hx : x ∈ O) :
      (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j σ x‖ ≤ max 1 B_σ :=
    (hσJet.2 j hj x hx).trans (le_max_right 1 B_σ)
  exact hPull O hOpenO w w le_rfl σ hσSm hInto hSlow

/-- **Guard-Factored Smooth Square-Root Amplitude Jets**:
For `amp x := guard x * Real.sqrt (σ x)` with `1 / 2 ≤ σ x` on open `O`, proves:
1. `ContDiffOn ℝ ∞ amp O`,
2. `∀ x ∈ O, (amp x) ^ 2 = (guard x) ^ 2 * σ x`,
3. `WeightedJetBound N w O amp ((2 : ℝ) ^ N * B_g * C_sqrt)`! -/
theorem guard_factored_sqrt_amplitude_jets {n N : ℕ} {O : Set (E n)} (hOpenO : IsOpen O)
    {w : Pos} {guard σ : E n → ℝ} {B_g C_sqrt : ℝ}
    (hgSm : ContDiffOn ℝ ∞ guard O) (_hσSm : ContDiffOn ℝ ∞ σ O)
    (hgJet : WeightedJetBound N w O guard B_g)
    (hSqrtSm : ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) O)
    (hSqrtJet : WeightedJetBound N w O (fun x => Real.sqrt (σ x)) C_sqrt)
    (hFloor : ∀ x ∈ O, (1 / 2 : ℝ) ≤ σ x) :
    let amp : E n → ℝ := fun x => guard x * Real.sqrt (σ x)
    ContDiffOn ℝ ∞ amp O ∧
    (∀ x ∈ O, amp x ^ 2 = guard x ^ 2 * σ x) ∧
    (∀ x, guard x = 0 → amp x = 0) ∧
    WeightedJetBound N w O amp ((2 : ℝ) ^ N * B_g * C_sqrt) := by
  intro amp
  have hAmpSm : ContDiffOn ℝ ∞ amp O := hgSm.mul hSqrtSm
  have hSq (x : E n) (hx : x ∈ O) : amp x ^ 2 = guard x ^ 2 * σ x := by
    dsimp only [amp]
    rw [mul_pow, Real.sq_sqrt (le_trans (by norm_num) (hFloor x hx))]
  have hZero (x : E n) (hx : guard x = 0) : amp x = 0 := by
    dsimp only [amp]; rw [hx, zero_mul]
  have hProd := ForcingJet.product hOpenO Subset.rfl
    (⟨hgSm, hgSm.of_le (by simp), hgJet⟩ : ForcingJet N w O O guard B_g)
    (⟨hSqrtSm, hSqrtSm.of_le (by simp), hSqrtJet⟩ : ForcingJet N w O O (fun x => Real.sqrt (σ x)) C_sqrt)
  refine ⟨hAmpSm, hSq, hZero, ?_⟩
  simpa only [amp, smul_eq_mul, mul_assoc] using hProd.budget.2

end GuardFactoredSqrt

/-! ## Section 3: Arbitrary Kernel-Annihilating Placed Normal Mean -/

section PlacedNormalMean

variable {n k : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- **General Kernel-Annihilating Placed Normal Mean**:
Realizes ANY smooth covector field `w : E n → StrongDual ℝ S` on `«D».domain` annihilating
`(«D».row z).ker` (no `MaterialPrimaryTable` needed!) as a compactly supported `QuarticMeanField`
with exact `NormalMeanReading`, exact `linearStrain` identity, AND `placed_native_velocity` jet pricing. -/
theorem exists_placed_normalMean_of_annihilates
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F) (hσ : σ ≠ 0)
    (w : E n → StrongDual ℝ S) (cut : E n → ℝ)
    (hw : ContDiffOn ℝ ∞ w «D».domain) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0)
    (hKills : ∀ z ∈ «D».domain, ∀ q ∈ («D».row z).ker, w z q = 0) :
    let H := «D».withPrimaryDifference w cut hw hc outside
    let row := fun u v z => -(cut z * w z («D».stress.symm (symmetricSquareProduct (E n) u v)))
    ∃ V : QuarticMeanField n M,
      tsupport V.field ⊆ e.symm '' «D».support ∧
      (∀ z ∈ «D».domain, V.field ∘ (e.symm : E n → M) =ᶠ[𝓝 z] H.position) ∧
      NormalMeanReading F e σ V «D».domain row ∧
      (∀ z ∈ «D».domain, ∀ u v : E n,
        quarticPacketComponent e u v (linearStrain (I := 𝓘(ℝ, E n)) σ F V.field) z = row u v z) ∧
      ∀ (J : ℕ) (v : Pos) (cost : RealizedNormalMean.SourcePrices H J v),
        ForcingJet J v «D».domain «D».domain (fderiv ℝ (V.field ∘ (e.symm : E n → M)))
          (cost.positionPrice H / (v : ℝ)) := by
  intro H row
  obtain ⟨V, hSupp, hGerm⟩ := H.exists_placed chart
  have hAnn : ∀ z ∈ «D».domain, ∀ q ∈ («D».row z).ker, H.forcing z q = 0 := by
    intro z hz q hq
    change -(cut z * w z q) = 0
    rw [hKills z hz q hq, mul_zero, neg_zero]
  have hReading : NormalMeanReading F e σ V «D».domain row :=
    NormalMeanReading.active H Subset.rfl (fun z hz => (hGerm z hz).self_of_nhds) hAnn
  refine ⟨V, hSupp, hGerm, hReading, hReading.eq_strain smooth chart hσ «D».openDomain, ?_⟩
  intro J v cost
  exact RealizedNormalMean.placed_native_velocity H cost V hAnn hGerm

end PlacedNormalMean

/-! ## Section 4: Guard-Factored Positive Neumann Solver -/

section GuardedNeumann

variable {n : ℕ} {I B M_sp : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup M_sp] [NormedSpace ℝ M_sp]

local notation "X" => E n

/-- **Guard-Factored `K`-Step Continuum Neumann Solver**:
Wraps `subBall_neumann_positive_solve` + `guard_factored_sqrt_amplitude_jets` so that for ANY
room family indexed by `I` with smooth `guard : I → X → ℝ` satisfying `guard a x = 1` on the
support of the linear correction (so `guard a ^ 2 * σ_tot a = t_tot a`), outputs:
- Smooth positive densities `σ_tot : I → X → ℝ` with `1 / 2 ≤ σ_tot a x` EVERYWHERE on `O`,
- Smooth square-root amplitudes `amp a x := guard a x * Real.sqrt (σ_tot a x)` with
  `amp a x ^ 2 = guard a x ^ 2 * σ_tot a x` and `WeightedJetBound (J_out + 1) w O (amp a)`,
- Smooth normal-mean field `M_tot : X → M_sp` with `WeightedJetBound (J_out + 1) w O M_tot`,
- Exact `K`-step continuum residual `≤ (C_R * C_S * θ) ^ K * (B_demand + C_R * θ * B_base)`! -/
theorem guarded_room_neumann_positive_sqrt_solve
    (O : Set X) (opO : IsOpen O) (w : Pos)
    (K J_out : ℕ) (hK : 1 ≤ K)
    (guard : I → X → ℝ) (B_g : ℝ)
    (hgSm : ∀ a, ContDiffOn ℝ ∞ (guard a) O)
    (hgJet : ∀ a, WeightedJetBound (J_out + 1) w O (guard a) B_g)
    (Solve_lin : (X → B) → (I → X → ℝ) × (X → M_sp))
    (L_mean : (X → M_sp) → (X → B))
    (Φ₀_g R_cont_g : (I → X → ℝ) → (X → B))
    (hSolve_add : ∀ T₁ T₂ a x,
      (Solve_lin (fun y => T₁ y - T₂ y)).1 a x = (Solve_lin T₁).1 a x - (Solve_lin T₂).1 a x)
    (hL_add : ∀ M₁ M₂ x, L_mean (fun y => M₁ y + M₂ y) x = L_mean M₁ x + L_mean M₂ x)
    (hL_zero : ∀ x, L_mean (fun _ => 0) x = 0)
    (hΦ_add : ∀ s₁ s₂ x, Φ₀_g (fun a y => s₁ a y + s₂ a y) x = Φ₀_g s₁ x + Φ₀_g s₂ x)
    (hΦ_zero : ∀ x, Φ₀_g (fun _ _ => 0) x = 0)
    (hR_add : ∀ s₁ s₂ x, R_cont_g (fun a y => s₁ a y + s₂ a y) x = R_cont_g s₁ x + R_cont_g s₂ x)
    (hR_zero : ∀ x, R_cont_g (fun _ _ => 0) x = 0)
    (C_S C_M C_R θ : ℝ) (hCS : 0 ≤ C_S) (hCM : 0 ≤ C_M) (hCR : 0 ≤ C_R) (hθ : 0 ≤ θ)
    (hExact : ∀ (T : X → B), ContDiffOn ℝ ∞ T O → ∀ x ∈ O,
      T x = L_mean (Solve_lin T).2 x + Φ₀_g (Solve_lin T).1 x)
    (hSolveSmooth : ∀ (T : X → B), ContDiffOn ℝ ∞ T O →
      (∀ a, ContDiffOn ℝ ∞ ((Solve_lin T).1 a) O) ∧ ContDiffOn ℝ ∞ ((Solve_lin T).2) O)
    (hSolveJet : ∀ j ≤ J_out + K, ∀ (T : X → B) (B_T : ℝ),
      ContDiffOn ℝ ∞ T O → WeightedJetBound j w O T B_T →
      (∀ a, WeightedJetBound j w O ((Solve_lin T).1 a) (C_S * B_T)) ∧
        WeightedJetBound j w O ((Solve_lin T).2) (C_M * B_T))
    (hRSmooth : ∀ (s : I → X → ℝ), (∀ a, ContDiffOn ℝ ∞ (s a) O) → ContDiffOn ℝ ∞ (R_cont_g s) O)
    (hRJet : ∀ j ≤ J_out + K, ∀ (s : I → X → ℝ) (B_s : ℝ),
      (∀ a, ContDiffOn ℝ ∞ (s a) O) → (∀ a, WeightedJetBound (j + 1) w O (s a) B_s) →
      WeightedJetBound j w O (R_cont_g s) (C_R * θ * B_s))
    (s_base : I → X → ℝ) (M_base : X → M_sp) (B_base B_Mbase : ℝ)
    (hBbase : 0 ≤ B_base)
    (hsBaseSm : ∀ a, ContDiffOn ℝ ∞ (s_base a) O) (hMBaseSm : ContDiffOn ℝ ∞ M_base O)
    (hsBaseJet : ∀ a, WeightedJetBound (J_out + K + 1) w O (s_base a) B_base)
    (hMBaseJet : WeightedJetBound (J_out + 1) w O M_base B_Mbase)
    (hBaseCancel : ∀ x ∈ O, L_mean M_base x + Φ₀_g s_base x = 0)
    (T_demand : X → B) (B_demand : ℝ)
    (hTdSm : ContDiffOn ℝ ∞ T_demand O)
    (hTdJet : WeightedJetBound (J_out + K) w O T_demand B_demand)
    (hFloor : ∀ a, ∀ x ∈ O, 1 ≤ s_base a x + (Solve_lin T_demand).1 a x)
    (hContr : C_R * C_S * θ ≤ 1 / 2)
    (hPosCap : C_R * C_S * θ * (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) ≤ 1 / 2)
    {C_sqrt : ℝ}
    (hSqrtPrice : ∀ σ : X → ℝ, ContDiffOn ℝ ∞ σ O →
      WeightedJetBound (J_out + 1) w O σ (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) →
      (∀ x ∈ O, (1 / 2 : ℝ) ≤ σ x) →
      ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) O ∧
      WeightedJetBound (J_out + 1) w O (fun x => Real.sqrt (σ x)) C_sqrt) :
    let B₀ : ℝ := B_demand + C_R * θ * B_base
    ∃ (σ_tot amp : I → X → ℝ) (M_tot : X → M_sp),
      (∀ a, ContDiffOn ℝ ∞ (σ_tot a) O) ∧
      (∀ a, ContDiffOn ℝ ∞ (amp a) O) ∧
      ContDiffOn ℝ ∞ M_tot O ∧
      (∀ a, ∀ x ∈ O, (1 / 2 : ℝ) ≤ σ_tot a x) ∧
      (∀ a, ∀ x ∈ O, amp a x ^ 2 = guard a x ^ 2 * σ_tot a x) ∧
      (∀ a x, guard a x = 0 → amp a x = 0) ∧
      WeightedJetBound J_out w O
        (fun x => T_demand x - (L_mean M_tot x + (Φ₀_g σ_tot x + R_cont_g σ_tot x)))
        ((C_R * C_S * θ) ^ K * B₀) ∧
      (∀ a, WeightedJetBound (J_out + 1) w O (amp a) ((2 : ℝ) ^ (J_out + 1) * B_g * C_sqrt)) ∧
      WeightedJetBound (J_out + 1) w O M_tot (B_Mbase + 2 * C_M * B₀) := by
  intro B₀
  obtain ⟨σ_tot, M_tot, hσSm, hMSm, hRes, hσJet, hMJet, hσPos⟩ :=
    subBall_neumann_positive_solve O opO w K J_out hK Solve_lin L_mean Φ₀_g R_cont_g
      hSolve_add hL_add hL_zero hΦ_add hΦ_zero hR_add hR_zero
      C_S C_M C_R θ hCS hCM hCR hθ hExact hSolveSmooth hSolveJet hRSmooth hRJet
      s_base M_base B_base B_Mbase hBbase hsBaseSm hMBaseSm hsBaseJet hMBaseJet hBaseCancel
      T_demand B_demand hTdSm hTdJet hFloor hContr hPosCap
  let amp : I → X → ℝ := fun a x => guard a x * Real.sqrt (σ_tot a x)
  have hAmpSpec (a : I) :=
    guard_factored_sqrt_amplitude_jets opO (hgSm a) (hσSm a) (hgJet a)
      (hSqrtPrice (σ_tot a) (hσSm a) (hσJet a) (hσPos a)).1
      (hSqrtPrice (σ_tot a) (hσSm a) (hσJet a) (hσPos a)).2
      (hσPos a)
  exact ⟨σ_tot, amp, M_tot, hσSm, fun a => (hAmpSpec a).1, hMSm, hσPos,
    fun a => (hAmpSpec a).2.1, fun a => (hAmpSpec a).2.2.1, hRes,
    fun a => (hAmpSpec a).2.2.2, hMJet⟩

end GuardedNeumann

#print axioms exists_compact_pullback_weightedJet_price
#print axioms exists_singleRoom_subBall_mean_prices
#print axioms exists_sqrt_on_floor_price
#print axioms guard_factored_sqrt_amplitude_jets
#print axioms exists_placed_normalMean_of_annihilates
#print axioms guarded_room_neumann_positive_sqrt_solve

end CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
