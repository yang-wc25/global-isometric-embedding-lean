import CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
import CriticalEmbedding.Feedback.Neon2MainForwardWave

/-!
# Generic Zero-`Coefficients/` Single-Band Transport Solver (`Neon2MainSingleBandSolver`)

Layer 2 generic single-band solver working identically for Band 0 (`site` on `site.demand`,
`w = t / 128`, `d = d₀`, left labels `Sum.inl`) AND Band 1 (`{ site with demand := T_unit }`,
`w = d₀`, `d = d₁`, right labels `Sum.inr`) — 100% zero-`Coefficients/` and zero-`cbk`!

1. **`exists_uniform_room_subBall_mean_prices`**:
   Aggregates `exists_singleRoom_subBall_mean_prices` across all `1 ≤ count ≤ sheetsCap`, producing
   ONE Stage-A `(reserve, C_wt, C_gram, C_off, C_resp)` working uniformly for every room `i : R_idx`.
2. **`build_band_singleLetter_weight_and_cover`**:
   Packages the discrete room-sheet-lattice-atom placements `⟨i, a, m, l⟩` into an actual zero-mean
   injective single-letter `MixedPhysicalWeight Reg n M` + `MixedPrimaryCover`, proving exact
   Hermitian tensor equality `∑ u, (1/2) • (inducedMetric Re_u + inducedMetric Im_u) = ∑ i, H_room i`
   and per-room support closure inside `closure ((site.chart (owner i)).symm '' Q_cut i)`.
3. **`solve_singleBand_transport_primary_and_mean`**:
   Chains `manifold_transport_neumann_closure` → `build_band_singleLetter_weight_and_cover` →
   per-room `room_hermitian_quadrature_error` + `multiRoom_window_tensor_overlap_bound` →
   `transport_stage0_meanData_of_neumann_and_room_quadrature` + `transport_primary_stage0_prices` +
   `transport_primary_letterAttenuatedVelocityWindow`, delivering ALL Band-0 / Band-1 certificates
   consumed by `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainSingleBandSolver

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2TransportPacketAssembly
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainTransportBandSolver
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainForwardWave

private local instance sbsDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance sbsDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance sbsFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance sbsFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Uniform-Count Sub-Ball Mean Solver Prices -/

section UniformRoomMeanPrices

/-- Aggregates `exists_singleRoom_subBall_mean_prices` across all `1 ≤ count ≤ sheetsCap`. -/
theorem exists_uniform_room_subBall_mean_prices {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n d_ker sheetsCap : ℕ) (M₀ γ : ℝ) (hγ : 0 < γ) :
    ∃ reserve : ℝ, 0 < reserve ∧
      ∀ (N : ℕ) (slowPrice : ℝ), 1 ≤ slowPrice →
        ∃ C_wt C_gram C_off C_resp : ℝ,
          0 ≤ C_wt ∧ 0 ≤ C_gram ∧ 0 ≤ C_off ∧ 0 ≤ C_resp ∧
          ∀ (count : ℕ), 0 < count → count ≤ sheetsCap →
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
  classical
  choose resAt hResPos hAt using fun k : Fin sheetsCap =>
    exists_singleRoom_subBall_mean_prices (V := V) n (k.val + 1) d_ker (Nat.succ_pos k.val) M₀ γ hγ
  let reserve : ℝ := 1 + ∑ k : Fin sheetsCap, resAt k
  have hResPosTot : 0 < reserve := by
    have hSum : 0 ≤ ∑ k : Fin sheetsCap, resAt k := Finset.sum_nonneg fun k _ => (hResPos k).le
    dsimp only [reserve]; linarith
  refine ⟨reserve, hResPosTot, fun N slowPrice hSlow1 => ?_⟩
  choose cw cg co cr hcw hcg hco hcr hSpec using fun k : Fin sheetsCap => hAt k N slowPrice hSlow1
  let C_wt : ℝ := ∑ k : Fin sheetsCap, cw k
  let C_gram : ℝ := ∑ k : Fin sheetsCap, cg k
  let C_off : ℝ := ∑ k : Fin sheetsCap, co k
  let C_resp : ℝ := ∑ k : Fin sheetsCap, cr k
  have hCwt0 : 0 ≤ C_wt := Finset.sum_nonneg fun k _ => hcw k
  have hCgram0 : 0 ≤ C_gram := Finset.sum_nonneg fun k _ => hcg k
  have hCoff0 : 0 ≤ C_off := Finset.sum_nonneg fun k _ => hco k
  have hCresp0 : 0 ≤ C_resp := Finset.sum_nonneg fun k _ => hcr k
  refine ⟨C_wt, C_gram, C_off, C_resp, hCwt0, hCgram0, hCoff0, hCresp0, ?_⟩
  intro count hPos hLe O opO bslow v hvb raw hRaw hNorm hMarg hSlow
  obtain ⟨kVal, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
  let k : Fin sheetsCap := ⟨kVal, by omega⟩
  have hResLe : resAt k ≤ reserve :=
    (Finset.single_le_sum (fun u _ => (hResPos u).le) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
  have hCwLe : cw k ≤ C_wt := Finset.single_le_sum (fun u _ => hcw u) (Finset.mem_univ k)
  have hCgLe : cg k ≤ C_gram := Finset.single_le_sum (fun u _ => hcg u) (Finset.mem_univ k)
  have hCoLe : co k ≤ C_off := Finset.single_le_sum (fun u _ => hco u) (Finset.mem_univ k)
  have hCrLe : cr k ≤ C_resp := Finset.single_le_sum (fun u _ => hcr u) (Finset.mem_univ k)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hSpec k O opO bslow v hvb raw hRaw hNorm hMarg hSlow
  refine ⟨fun j => ⟨(h1 j).1, hCwt0, fun r' hr x hx => ((h1 j).2.2 r' hr x hx).trans hCwLe⟩,
    fun j => ⟨(h2 j).1, hCgram0, fun r' hr x hx => ((h2 j).2.2 r' hr x hx).trans hCgLe⟩,
    ⟨h3.1, hCoff0, fun r' hr x hx => (h3.2.2 r' hr x hx).trans hCoLe⟩,
    ⟨h4.1, hCresp0, fun r' hr x hx => (h4.2.2 r' hr x hx).trans hCrLe⟩,
    h5, fun bound C m_sq hBnd hC hm0 hm1 x hx j H hH =>
      h6 bound C m_sq hBnd ((mul_le_mul_of_nonneg_right hResLe (by linarith)).trans hC) hm0 hm1 x hx j H hH⟩

end UniformRoomMeanPrices

/-! ## Section 2: Single-Letter Band Weight, Cover & Hermitian Tensor Identity -/

section BandWeightAndCover

variable {n : ℕ} {J M «ι» R_idx : Type*}
  [Fintype J] [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [Fintype R_idx]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Packages per-room discrete placements `B_placed i a m l : FixedGaussianMaterial site` into an
actual zero-mean injective single-letter `MixedPhysicalWeight Reg n M` + `MixedPrimaryCover`,
with exact Hermitian tensor identification `H_tot = ∑ i, H_room i`. -/
theorem build_band_singleLetter_weight_and_cover
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (owner : R_idx → «ι») (count : R_idx → ℕ)
    (sites : R_idx → Finset (Fin n → ℤ)) (L_at : ℕ)
    (d : Pos)
    (B_placed : ∀ (i : R_idx), Fin (count i) → ↥(sites i) → Fin L_at → FixedGaussianMaterial site)
    (hPlacedSrc : ∀ i a m l, (B_placed i a m l).source = owner i)
    (hPlacedW : ∀ i a m l, (B_placed i a m l).width = d)
    (mag : ∀ (i : R_idx), Fin (count i) → ↥(sites i) → Fin L_at → ℝ)
    (keyOf : (Σ (i : R_idx) (a : Fin (count i)) (m : ↥(sites i)), Fin L_at) → Reg)
    (hKeyInj : Function.Injective keyOf)
    (countRate loss : ℝ≥0)
    (hOcc : ∀ b z, z ∈ site.obs b →
      let Idx := Σ (i : R_idx) (a : Fin (count i)) (m : ↥(sites i)), Fin L_at
      let occ := Finset.univ.filter (fun idx : Idx =>
        let B := B_placed idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
        (site.chart b).symm z ∈ B.chart.symm '' B.body)
      (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(loss : ℝ))) :
    let Idx := Σ (i : R_idx) (a : Fin (count i)) (m : ↥(sites i)), Fin L_at
    let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let B_at (idx : Idx) := B_placed idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
    let magAt (idx : Idx) := mag idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
    ∃ (W : Weight) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W),
      ∃ hCnt : W.weight.count = Fintype.card Idx,
      let idxOf (u : Fin W.weight.count) : Idx := eIdx.symm ⟨u.val, hCnt ▸ u.isLt⟩
      W.weight.mean = 0 ∧
      (∀ u, ContMDiff IM IY ∞ (W.weight.imagField u)) ∧
      (∀ u, W.weight.wavelength u = (d : ℝ) ^ 2) ∧
      (∀ u, W.weight.realField u = magAt (idxOf u) • (B_at (idxOf u)).onManifold (B_at (idxOf u)).nativeReal) ∧
      (∀ u, W.weight.imagField u = magAt (idxOf u) • (B_at (idxOf u)).onManifold (B_at (idxOf u)).nativeImag) ∧
      (∀ u, W.label u = Finsupp.single (keyOf (idxOf u)) 1) ∧
      Function.Injective (fun u => keyOf (idxOf u)) ∧
      (∀ u, cover.source u = owner (idxOf u).1) ∧
      (∀ u, cover.body u = (B_at (idxOf u)).body) ∧
      (∀ u, cover.primary u = keyOf (idxOf u)) ∧
      cover.countRate = countRate ∧ cover.loss = loss ∧
      (∑ u : Fin W.weight.count,
          (1 / 2 : ℝ) • (inducedMetric (I := IM) (W.weight.realField u) +
            inducedMetric (I := IM) (W.weight.imagField u))) =
        ∑ i : R_idx, ∑ a : Fin (count i), ∑ m : ↥(sites i), ∑ l : Fin L_at,
          scaledGaussianHermitianTensor (B_at ⟨i, a, m, l⟩) (magAt ⟨i, a, m, l⟩) := by
  classical
  intro Idx eIdx B_at magAt
  let N_tot := Fintype.card Idx
  let W : Weight :=
    { weight :=
        { count := N_tot
          mean := 0
          realField := fun u => magAt (eIdx.symm u) • (B_at (eIdx.symm u)).onManifold (B_at (eIdx.symm u)).nativeReal
          imagField := fun u => magAt (eIdx.symm u) • (B_at (eIdx.symm u)).onManifold (B_at (eIdx.symm u)).nativeImag
          meanSmooth := contMDiff_const
          realSmooth := fun u =>
            (show ContDiff ℝ ∞ (fun v : Y => magAt (eIdx.symm u) • v) from
              contDiff_id.const_smul _).contMDiff.comp (B_at (eIdx.symm u)).real_spec.1
          wavelength := fun _ => (d : ℝ) ^ 2 }
      label := fun u => Finsupp.single (keyOf (eIdx.symm u)) 1 }
  let live := site.withMaterialPhases phase wave
  have hChartEq (s : «ι») : live.chart s = site.chart s := rfl
  have hBchartEq (idx : Idx) : (B_at idx).chart = site.chart (owner idx.1) := by
    change site.chart (B_at idx).source = site.chart (owner idx.1)
    rw [hPlacedSrc idx.1 idx.2.1 idx.2.2.1 idx.2.2.2]
  let cover : MixedPrimaryCover live W :=
    { source := fun u => owner (eIdx.symm u).1
      body := fun u => (B_at (eIdx.symm u)).body
      primary := fun u => keyOf (eIdx.symm u)
      closed := fun u => by
        have hC := (B_at (eIdx.symm u)).closedBody
        rwa [hBchartEq] at hC
      realBody := fun u => by
        have hR := (tsupport_smul_subset_right (fun _ : M => magAt (eIdx.symm u)) _).trans (B_at (eIdx.symm u)).real_spec.2.1
        rwa [hBchartEq] at hR
      imagBody := fun u => by
        have hI := (tsupport_smul_subset_right (fun _ : M => magAt (eIdx.symm u)) _).trans (B_at (eIdx.symm u)).imag_spec.2.1
        rwa [hBchartEq] at hI
      label := fun _ => Or.inl rfl
      countRate := countRate
      loss := loss
      count := fun b z hz => by
        have hCard : (activeIntegerPacketModes live.chart (fun u => owner (eIdx.symm u).1)
            (fun u => (B_at (eIdx.symm u)).body) b z).card =
            (Finset.univ.filter (fun idx : Idx => (site.chart b).symm z ∈ (B_at idx).chart.symm '' (B_at idx).body)).card := by
          refine Finset.card_bij (fun u _ => eIdx.symm u) (fun u hu => ?_)
            (fun u₁ _ u₂ _ h => eIdx.symm.injective h) (fun idx hidx => ⟨eIdx idx, ?_, eIdx.symm_apply_apply idx⟩)
          · have h2 := (Finset.mem_filter.mp hu).2
            rw [hChartEq, ← hBchartEq] at h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h2 := (Finset.mem_filter.mp hidx).2
            simpa only [Equiv.symm_apply_apply, hChartEq, ← hBchartEq] using h2
        rw [hCard]
        exact hOcc b z hz }
  have hSumEq :
      (∑ u : Fin W.weight.count,
          (1 / 2 : ℝ) • (inducedMetric (I := IM) (W.weight.realField u) +
            inducedMetric (I := IM) (W.weight.imagField u))) =
        ∑ i : R_idx, ∑ a : Fin (count i), ∑ m : ↥(sites i), ∑ l : Fin L_at,
          scaledGaussianHermitianTensor (B_at ⟨i, a, m, l⟩) (magAt ⟨i, a, m, l⟩) := by
    have hEq1 : (∑ u : Fin N_tot,
        scaledGaussianHermitianTensor (B_at (eIdx.symm u)) (magAt (eIdx.symm u))) =
        ∑ idx : Idx, scaledGaussianHermitianTensor (B_at idx) (magAt idx) :=
      Fintype.sum_equiv eIdx.symm _ _ fun _ => rfl
    change (∑ u : Fin N_tot, scaledGaussianHermitianTensor (B_at (eIdx.symm u)) (magAt (eIdx.symm u))) = _
    rw [hEq1, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sigma]
  have _ := hPlacedW
  exact ⟨W, cover, rfl, rfl, fun u =>
      (show ContDiff ℝ ∞ (fun v : Y => magAt (eIdx.symm u) • v) from
        contDiff_id.const_smul _).contMDiff.comp (B_at (eIdx.symm u)).imag_spec.1,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    hKeyInj.comp eIdx.symm.injective, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, hSumEq⟩

end BandWeightAndCover

/-! ## Section 3: Complete Single-Band Transport Primary & Mean Solver -/

section SingleBandTransportSolver

variable {n q : ℕ} {M «ι» R_idx J_grid : Type*} {S₀ S_grid F_sp : Type} {J : Type*}
  [Fintype J] [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [Fintype R_idx] [Fintype J_grid] [DecidableEq J_grid]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
  [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
  [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem outer_nativePacketBound_scale {e : OpenPartialHomeomorph M X} {z : X} {g : ℕ} {δ B : ℝ}
    {f : M → Y} (hSm : ContMDiff IM IY ∞ f) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (hz : z ∈ e.target) (hBd : NativePacketBound e z g δ f B) (c : ℝ) :
    NativePacketBound e z g δ (c • f) (|c| * B) := by
  refine ⟨?_, ?_⟩
  · change ‖c • f (e.symm z)‖ ≤ |c| * B
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hBd.1 (abs_nonneg c)
  · intro j hj
    have hAt : ContDiffAt ℝ (j + 1) (f ∘ (e.symm : X → M)) z :=
      ((hSm.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
        (e.open_target.mem_nhds hz)).of_le (by simp)
    have hEq : (c • f) ∘ (e.symm : X → M) = fun x => c • (f ∘ (e.symm : X → M)) x := rfl
    change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) ((c • f) ∘ (e.symm : X → M)) e.target z‖ ≤ |c| * B
    rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz, hEq,
      iteratedFDeriv_const_smul_apply' hAt, norm_smul, Real.norm_eq_abs]
    have hjB := hBd.2 j hj
    rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz] at hjB
    calc
      δ ^ j * (|c| * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z‖)
          = |c| * (δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z‖) := by ring
      _ ≤ |c| * B := mul_le_mul_of_nonneg_left hjB (abs_nonneg c)

private def outer_quarticComponentJet_scale_linearStrain {site : MixedPhysicalSite Reg «ι» n M}
    {f : M → Y} (hSm : ContMDiff IM IY ∞ f) (c : ℝ) {b : «ι»} {z : X} {k : ℕ} {fee : ℝ} {u v : X}
    (hJet : QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference f) y)
      z k site.δ fee) :
    QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference (c • f)) y)
      z k site.δ (|c| * fee) := by
  have hLin : ∀ y, quarticPacketComponent (site.chart b) u v
      (linearStrain (I := IM) site.σ site.reference (c • f)) y =
      c * quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference f) y := by
    intro y
    change site.σ⁻¹ *
        (inner ℝ (actualVelocity (I := IM) site.reference ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u))
                 (actualVelocity (I := IM) (c • f) ((site.chart b).symm y) (inverseChartTangent (site.chart b) y v)) +
         inner ℝ (actualVelocity (I := IM) (c • f) ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u))
                 (actualVelocity (I := IM) site.reference ((site.chart b).symm y) (inverseChartTangent (site.chart b) y v))) =
      c * (site.σ⁻¹ *
        (inner ℝ (actualVelocity (I := IM) site.reference ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u))
                 (actualVelocity (I := IM) f ((site.chart b).symm y) (inverseChartTangent (site.chart b) y v)) +
         inner ℝ (actualVelocity (I := IM) f ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u))
                 (actualVelocity (I := IM) site.reference ((site.chart b).symm y) (inverseChartTangent (site.chart b) y v))))
    have vel : actualVelocity (I := IM) (c • f) ((site.chart b).symm y) =
        c • actualVelocity (I := IM) f ((site.chart b).symm y) :=
      ambientDerivative_const_rescale f hSm c ((site.chart b).symm y)
    rw [vel]
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  refine
    { window := hJet.window
      isOpen := hJet.isOpen
      mem := hJet.mem
      reg := (hJet.reg.const_smul c).congr (fun y _ => hLin y) (hLin z)
      bound := ?_ }
  rw [iteratedFDerivWithin_of_isOpen k hJet.isOpen hJet.mem]
  have hAt : ContDiffAt ℝ k (fun y => quarticPacketComponent (site.chart b) u v
      (linearStrain (I := IM) site.σ site.reference f) y) z :=
    hJet.reg.contDiffAt (hJet.isOpen.mem_nhds hJet.mem)
  have hFun : (fun y => quarticPacketComponent (site.chart b) u v
      (linearStrain (I := IM) site.σ site.reference (c • f)) y) =
      fun y => c • quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference f) y := funext hLin
  rw [hFun, iteratedFDeriv_const_smul_apply' hAt, norm_smul, Real.norm_eq_abs]
  have hB := hJet.bound
  rw [iteratedFDerivWithin_of_isOpen k hJet.isOpen hJet.mem] at hB
  calc
    site.δ ^ k * (|c| * ‖iteratedFDeriv ℝ k (fun y => quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference f) y) z‖)
        = |c| * (site.δ ^ k * ‖iteratedFDeriv ℝ k (fun y => quarticPacketComponent (site.chart b) u v
            (linearStrain (I := IM) site.σ site.reference f) y) z‖) := by ring
    _ ≤ |c| * fee := mul_le_mul_of_nonneg_left hB (abs_nonneg c)

/-- **Generic Single-Band Transport Primary & Mean Solver (`solve_singleBand_transport_primary_and_mean`)**:
Works identically for BOTH Band 0 (`site` on `site.demand`, `w = t / 128`, `d = d₀`) and Band 1
(`{ site with demand := T_unit }`, `w = d₀`, `d = d₁`) with ANY placed `FixedGaussianMaterial`s
`B_placed` (specifically our exact zero-`H₂` forward outer waves `B_outer`)! -/
theorem solve_singleBand_transport_primary_and_mean
    -- Cutoff, frequency cap & grid parameters
    (χ : X → ℝ) (M_ξ : ℝ) (hMξ : 0 ≤ M_ξ)
    (j_grid : S_grid ≃ₗ[ℝ] SymmetricSquare X)
    (β_grid : Module.Basis J_grid ℝ (StrongDual ℝ X)) (basis_grid : Module.Basis J_grid ℝ F_sp)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r_stage m_grade : ℕ) (par : PhysicalFeedbackParameters n r_stage)
    (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (V_aux Z_aux : Weight)
    -- Scales
    (w d r_step : Pos) (ν : ℝ)
    -- Room cover & geometry
    (owner : R_idx → «ι») (count : R_idx → ℕ) (d_ker : ℕ)
    (O : R_idx → Set X) (opO : ∀ i, IsOpen (O i)) (hOobs : ∀ i, O i ⊆ site.obs (owner i))
    (c_room : R_idx → X) (R_g R_pad_g : ℝ) (hRg : 0 ≤ R_g) (hRpadg : 0 ≤ R_pad_g)
    (guard : R_idx → X → ℝ) (B_g : ℝ) (hBg0 : 0 ≤ B_g)
    (hgSm : ∀ i, ContDiff ℝ ∞ (guard i)) (hgSupp : ∀ i, tsupport (guard i) ⊆ O i)
    (hgSuppBall : ∀ i, tsupport (guard i) ⊆ closedBall (c_room i) (R_g * (w : ℝ)))
    (hgWin : ∀ i, closure ((site.chart (owner i)).symm '' tsupport (guard i)) ⊆ site.window (owner i))
    (partSq : R_idx → M → ℝ) (B_p : ℝ) (hBp0 : 0 ≤ B_p)
    (hpSum : ∀ x : M, ∑ i : R_idx, partSq i x = 1)
    (hpIcc : ∀ i x, 0 ≤ partSq i x ∧ partSq i x ≤ 1)
    (hpSm : ∀ i, ContDiffOn ℝ ∞ (fun x => partSq i ((site.chart (owner i)).symm x)) (O i))
    (hpInGuard : ∀ i, ∀ x ∈ O i, partSq i ((site.chart (owner i)).symm x) ≠ 0 → guard i x = 1)
    (hpOff : ∀ i (y : M), y ∉ (site.chart (owner i)).symm '' tsupport (guard i) → partSq i y = 0)
    (rank : R_idx → ℕ)
    (D_at : ∀ i, NormalMeanChart S₀ (rank i) site.G (site.chart (owner i)) site.slope)
    (hDdom : ∀ i, (D_at i).domain = O i) (hDsupp : ∀ i, (D_at i).support = tsupport (guard i))
    (raw : ∀ i, X → RoomCfg (StrongDual ℝ S₀) (count i) d_ker)
    (hRawCol : ∀ i a, ContDiffOn ℝ ∞ (fun x => (raw i x).1 a) (O i))
    (hKerAnn : ∀ i, ∀ x ∈ O i, ∀ v : StrongDual ℝ S₀, (raw i x).2 v = 0 →
      ∀ q' ∈ ((D_at i).row x).ker, v q' = 0)
    -- Scale inequalities, orders & demand bounds
    (hw1 : (w : ℝ) ≤ 1) (hdw : (d : ℝ) ≤ (w : ℝ)) (hrd : (r_step : ℝ) ≤ (d : ℝ))
    (hd1 : (d : ℝ) ≤ 1) (hBand : site.δ ≤ (d : ℝ) ^ 2)
    (hδw : (site.withMaterialPhases phase wave).δ ≤ (w : ℝ))
    (hδd : (site.withMaterialPhases phase wave).δ ≤ (d : ℝ))
    (hWider : Real.sqrt site.δ ≤ (w : ℝ)) (hδ1 : site.δ ≤ 1)
    (hCoarseW : Real.sqrt (site.amplitude ^ blockExponent r_stage) ≤ (w : ℝ))
    (hwInvLe : (w : ℝ)⁻¹ ≤ (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))
    (K J_obs J_out N_Y m_prim Q_ord : ℕ) (hK : 1 ≤ K) (hObsLeNeu : J_obs ≤ J_out)
    (hObsOrd : quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 2 ≤ J_obs)
    (hNY : N_Y ≤ J_obs)
    (hgJet : ∀ i, WeightedJetBound (J_out + K + 1) w (O i) (guard i) B_g)
    (hpJet : ∀ i, WeightedJetBound (J_out + K + 1) w (O i) (fun x => partSq i ((site.chart (owner i)).symm x)) B_p)
    -- Mean solver & demand prices
    (C_wt C_gram C_off C_resp : ℝ) (hCwt : 0 ≤ C_wt) (hCgram : 0 ≤ C_gram) (hCoff : 0 ≤ C_off) (hCresp : 0 ≤ C_resp)
    (hRawWt : ∀ i a, ContDiffOn ℝ ∞ (fun x => roomPosWeight (raw i x) a) (O i) ∧
      WeightedJetBound (J_out + K + 1) w (O i) (fun x => roomPosWeight (raw i x) a) C_wt)
    (hRawGram : ∀ i a, ContDiffOn ℝ ∞ (fun x => roomGramMap (raw i x) a) (O i) ∧
      WeightedJetBound (J_out + K + 1) w (O i) (fun x => roomGramMap (raw i x) a) C_gram)
    (hRawOff : ∀ i, ContDiffOn ℝ ∞ (fun x => roomOffsetMean (raw i x)) (O i) ∧
      WeightedJetBound (J_out + K + 1) w (O i) (fun x => roomOffsetMean (raw i x)) C_off)
    (hRawResp : ∀ i, ContDiffOn ℝ ∞ (fun x => roomRespMean (raw i x)) (O i) ∧
      WeightedJetBound (J_out + K + 1) w (O i) (fun x => roomRespMean (raw i x)) C_resp)
    (hRawProj : ∀ i, ∀ x ∈ O i, (raw i x).2 (roomOffsetMean (raw i x)) = 0 ∧
      ∀ H : StrongDual ℝ S₀, (raw i x).2 (roomRespMean (raw i x) H) = 0)
    (M_reader M_readInv : ℝ) (hMread : 0 ≤ M_reader) (hMreadInv : 0 ≤ M_readInv)
    (hReaderBd : ∀ i, ‖normalMeanStressReader (D_at i).stress‖ ≤ M_reader)
    (hReadInvBd : ∀ i, ‖integerFeedbackStressRead (D_at i).stress‖ ≤ M_readInv)
    (C_scale B_demand : ℝ) (hCscale : 0 ≤ C_scale) (hBdem : 0 ≤ B_demand)
    (hDemandSm : ∀ b : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart b) site.demand.val) (site.chart b).target)
    (hDemandJet : ∀ b : «ι», WeightedJetBound (J_out + K) w (site.obs b)
      (chartTensorField (site.chart b) site.demand.val) B_demand)
    (hFloorRaw : ∀ i, ∀ x ∈ O i, ∀ a : Fin (count i), ∀ m_sq : ℝ, 0 ≤ m_sq → m_sq ≤ 1 →
      ∀ H : StrongDual ℝ S₀, ‖H‖ ≤ M_readInv * B_demand →
        1 ≤ C_scale * roomPosWeight (raw i x) a + m_sq * roomGramMap (raw i x) a H)
    -- Per-room continuum transport operators `Φ_cut_chart` and discrete room placements `B_placed`
    (Φ_cut_chart : ∀ i : R_idx, (Fin (count i) → X → ℝ) → X → ChartForm X)
    (hΦcutSymm : ∀ i s_i x u v, Φ_cut_chart i s_i x u v = Φ_cut_chart i s_i x v u)
    (hΦcutAdd : ∀ i s₁ s₂,
      (∀ a, ContDiffOn ℝ ∞ (s₁ a) (O i)) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) (O i)) →
      ∀ x, Φ_cut_chart i (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart i s₁ x + Φ_cut_chart i s₂ x)
    (hΦcutZero : ∀ i x, Φ_cut_chart i (fun _ _ => 0) x = 0)
    (hQwin : ∀ i, closure ((site.chart (owner i)).symm '' closedBall (c_room i) ((R_g + R_pad_g) * (w : ℝ))) ⊆
      site.window (owner i))
    (hΦcutSm : ∀ i s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) →
      ContDiffOn ℝ ∞ (Φ_cut_chart i s_i) (site.chart (owner i)).target)
    (hΦcutSupp : ∀ i s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) →
      tsupport (Φ_cut_chart i s_i) ⊆ closedBall (c_room i) ((R_g + R_pad_g) * (w : ℝ)))
    (C_room θ : ℝ) (hCroom : 0 ≤ C_room) (hθ : 0 ≤ θ)
    (hΦcutDiff : ∀ i, ∀ j ≤ J_out + K, ∀ (s_i : Fin (count i) → X → ℝ) (B_s : ℝ), 0 ≤ B_s →
      (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) → (∀ a, WeightedJetBound (j + 1) w (O i) (s_i a) B_s) →
      WeightedJetBound j w (site.chart (owner i)).target
        (fun x => Φ_cut_chart i s_i x -
          (guard i x ^ 2) • ∑ a : Fin (count i), s_i a x • normalMeanStressReader (D_at i).stress ((raw i x).1 a))
        (C_room * θ * B_s))
    -- Overlap price & active room overlaps
    (C_ov : ℝ) (hCov : 0 ≤ C_ov)
    (hOverlapPrice_j : ∀ j ≤ J_out + K, ∀ (s b : «ι») (T : Tensor),
      ContDiffOn ℝ ∞ (chartTensorField (site.chart s) T) (site.chart s).target →
      closure {x : M | T x ≠ 0} ⊆ site.window s →
      ∀ (δ : Pos), (δ : ℝ) ≤ 1 →
      ∀ (L : ℝ), WeightedJetBound j δ (site.chart s).target (chartTensorField (site.chart s) T) L →
      WeightedJetBound j δ (site.obs b) (chartTensorField (site.chart b) T) (C_ov * L))
    (overlap_cut overlap_guard : ℕ)
    (hOverlapCut : ∀ x : M,
      (Finset.univ.filter (fun i : R_idx =>
        x ∈ closure ((site.chart (owner i)).symm ''
          (closedBall (c_room i) ((R_g + R_pad_g) * (w : ℝ)) ∪ tsupport (guard i))))).card ≤ overlap_cut)
    (hOverlapGuard : ∀ x : M,
      (Finset.univ.filter (fun i : R_idx =>
        x ∈ (site.chart (owner i)).symm '' tsupport (guard i))).card ≤ overlap_guard)
    -- Neumann contraction, positivity cap, sqrt jet price & base normal-mean prices
    (hContr :
      let C_S := (2 : ℝ) ^ (2 * (J_out + K + 1)) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      C_R * C_S * θ ≤ 1 / 2)
    (hPosCap :
      let C_S := (2 : ℝ) ^ (2 * (J_out + K + 1)) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      C_R * C_S * θ * (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) ≤ 1 / 2)
    {C_sqrt : ℝ} (hCsqrt : 0 ≤ C_sqrt)
    (hSqrtPrice :
      let C_S := (2 : ℝ) ^ (2 * (J_out + K + 1)) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      ∀ i (σ : X → ℝ), ContDiffOn ℝ ∞ σ (O i) →
        WeightedJetBound (J_out + 1) w (O i) σ (B_base + 2 * C_S * (B_demand + C_R * θ * B_base)) →
        (∀ x ∈ O i, (1 / 2 : ℝ) ≤ σ x) →
        ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) (O i) ∧
        WeightedJetBound (J_out + 1) w (O i) (fun x => Real.sqrt (σ x)) C_sqrt)
    (baseCost : ∀ i : R_idx, RealizedNormalMean.SourcePrices (D_at i) J_out w)
    (B_pos : ℝ) (hBpos : 0 ≤ B_pos)
    (hBposLe :
      let J_max := J_out + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ * B_base
      let B_force_base := M_reader * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
      let B_force_step := M_reader * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * M_readInv)
      let B_force_max := max B_force_base (B_force_step * B₀)
      ∀ i : R_idx,
        2 ^ (J_out + 1) * (2 ^ (J_out + 1) * (baseCost i).frame * 1) *
          halfCoefficientJetBudget (J_out + 1) (baseCost i).lower
            (‖bilinearEntries n‖ * ∑ l, (baseCost i).row l) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos)
    -- Discrete lattice sites, moment rules, placed outer waves `B_placed`, letter keys, and quadrature error
    (L_at : ℕ)
    (B_placed : ∀ (i : R_idx), Fin (count i) →
      ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (c_room i) (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport _) (hgSuppBall i))
        r_step) →
      Fin L_at → FixedGaussianMaterial site)
    (hPlacedMeta : ∀ i a m l,
      let B := B_placed i a m l
      B.source = owner i ∧ B.center = physicalLatticeSite (r_step : ℝ) m.val ∧ B.width = d ∧
      ‖B.frequency‖ ≤ M_ξ ∧ B.cutoff = (fun y => χ (site.amplitude ^ ν • y)))
    (P_prof : ℝ≥0)
    (hPlacedProf : ∀ i a m l,
      ForcingJet (m_prim + 3) ⟨1, one_pos⟩ univ univ
        (fun y => GaussianPrimary.envelope y • (B_placed i a m l).realShape y) (P_prof : ℝ) ∧
      ForcingJet (m_prim + 3) ⟨1, one_pos⟩ univ univ
        (fun y => GaussianPrimary.envelope y • (B_placed i a m l).imagShape y) (P_prof : ℝ))
    (C_att_fn : ℕ → ℕ → ℝ) (hCattNN : ∀ N_att P_mom, N_att + 1 ≤ Q_ord → 0 ≤ C_att_fn N_att P_mom)
    (hPlacedAtt : ∀ N_att P_mom, N_att + 1 ≤ Q_ord → ∀ i a m l, ∀ y : X,
      ForcingJet (N_att + 1) ⟨1, one_pos⟩ univ {y}
        (fun u => GaussianPrimary.envelope u • (B_placed i a m l).realShape u) (C_att_fn N_att P_mom / (1 + ‖y‖) ^ P_mom) ∧
      ForcingJet (N_att + 1) ⟨1, one_pos⟩ univ {y}
        (fun u => GaussianPrimary.envelope u • (B_placed i a m l).imagShape u) (C_att_fn N_att P_mom / (1 + ‖y‖) ^ P_mom))
    (wtRule : ∀ (i : R_idx), Fin (count i) →
      ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (c_room i) (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport _) (hgSuppBall i))
        r_step) →
      Fin L_at → ℝ)
    (hWtNN : ∀ i a m l, 0 ≤ wtRule i a m l) (hWtLe1 : ∀ i a m l, wtRule i a m l ≤ 1)
    (hAtomInQ : ∀ (i : R_idx) (a : Fin (count i))
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (c_room i) (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport _) (hgSuppBall i))
        r_step))
      (l : Fin L_at),
      (B_placed i a m l).body ⊆ closedBall (c_room i) ((R_g + R_pad_g) * (w : ℝ)))
    (err_room : ℝ) (hErrRoomNN : 0 ≤ err_room)
    (hRoomQuad :
      let J_max := J_out + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ * B_base
      ∀ (i : R_idx) (σ_i amp_i : Fin (count i) → X → ℝ),
        (∀ a, ContDiffOn ℝ ∞ (σ_i a) (O i)) →
        (∀ a, WeightedJetBound (J_out + 1) w (O i) (σ_i a) (B_base + 2 * C_S * B₀)) →
        (∀ a, ∀ x ∈ O i, (1 / 2 : ℝ) ≤ σ_i a x) →
        (∀ a, ∀ x ∈ O i, amp_i a x ^ 2 = guard i x ^ 2 * σ_i a x) →
        (∀ a x, guard i x = 0 → amp_i a x = 0) →
        (∀ a, WeightedJetBound (J_out + 1) w (O i) (amp_i a) ((2 : ℝ) ^ (J_out + 1) * B_g * C_sqrt)) →
        let sites_i := physicalLatticeSites (tsupport (guard i))
          ((isCompact_closedBall (c_room i) (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport _) (hgSuppBall i))
          r_step
        let mag_i := fun (a : Fin (count i)) (m : ↥sites_i) (l : Fin L_at) =>
          Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * wtRule i a m l) * amp_i a (physicalLatticeSite (r_step : ℝ) m.val)
        let H_room : Tensor := ∑ a : Fin (count i), ∑ m : ↥sites_i, ∑ l : Fin L_at,
          scaledGaussianHermitianTensor (B_placed i a m l) (mag_i a m l)
        ContDiffOn ℝ ∞ (chartTensorField (site.chart (owner i)) H_room) (site.chart (owner i)).target ∧
        WeightedJetBound J_obs d (site.chart (owner i)).target
          (fun x => Φ_cut_chart i σ_i x - chartTensorField (site.chart (owner i)) H_room x) err_room)
    -- Global injective letter keys, phase/wave matching, occupancy & primary prices
    (keyOf : (Σ (i : R_idx) (a : Fin (count i))
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (c_room i) (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport _) (hgSuppBall i))
        r_step)), Fin L_at) → Reg)
    (hKeyInj : Function.Injective keyOf)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (hPhaseWave :
      ∀ i a m l,
        let pos := physicalLatticeSite (r_step : ℝ) m.val
        let B := B_placed i a m l
        keyOwner (keyOf ⟨i, a, m, l⟩) = owner i ∧
        keyCenter (keyOf ⟨i, a, m, l⟩) = pos ∧
        keyScale (keyOf ⟨i, a, m, l⟩) = d ∧
        wave (keyOf ⟨i, a, m, l⟩) = (d : ℝ) ^ 2 ∧
        ∃ Ω : Set X, IsOpen Ω ∧ B.body ⊆ Ω ∧ Ω ⊆ (site.chart (owner i)).target ∧
          EqOn (phase (keyOf ⟨i, a, m, l⟩) ∘ ((site.chart (owner i)).symm : X → M))
            (GaussianPrimary.phase B.frequency pos) Ω)
    (countRate : ℝ≥0)
    (hOcc : ∀ b z, z ∈ site.obs b →
      let Idx := Σ (i : R_idx) (a : Fin (count i))
        (m : ↥(physicalLatticeSites (tsupport (guard i))
          ((isCompact_closedBall (c_room i) (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport _) (hgSuppBall i))
          r_step)), Fin L_at
      let occ := Finset.univ.filter (fun idx : Idx =>
        let B := B_placed idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
        (site.chart b).symm z ∈ B.chart.symm '' B.body)
      (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)))
    (hStepRatio : (r_step : ℝ) / (d : ℝ) ≤ site.amplitude ^ par.β)
    -- `sourceProjection` & Stage-0 primary/mean absorption budgets
    (S_ord : ℕ) (buffer_eff : Pos) (E_str : ℝ≥0)
    (hProj :
      ∀ i a m l,
        let B := B_placed i a m l
        ∀ x ∈ B.body, ∀ u v : X,
          ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
            ForcingJet m_prim ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩ V {x}
              (B.spatialSite.sourceProjection site.reference site.σ u v)
              (((B.width : ℝ) ^ 2 * ((B.width : ℝ) / buffer_eff) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖)))
    (hRatio : (d : ℝ) ^ 2 * ((d : ℝ) / buffer_eff) ^ S_ord ≤ site.amplitude ^ (2 : ℝ))
    (B_mean_hi : ℝ≥0) (τ : ℝ)
    (hPaidPos :
      let overlap := (K + 1) * overlap_guard
      let B_room := (normalMeanChartPrice site J_out : ℝ) * B_pos
      let B_tot := (overlap : ℝ) * B_room
      site.amplitude * (((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 3 : ℕ) : ℝ) * B_tot * (w : ℝ)⁻¹) ≤
        (rawCost.meanMovement 0 : ℝ) * (site.amplitude ^ ((1 : ℝ) - 1 / 40) *
          (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ)))
    (hPaidErr :
      let J_max := J_out + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * M_readInv
      let C_R := (overlap_cut : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ * B_base
      let q_n := C_R * C_S * θ
      site.amplitude * ((overlap_cut : ℝ) * (C_ov * err_room) + q_n ^ K * B₀) ≤
        (rawCost.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hMeanCoeff :
      (((K + 1) * overlap_guard : ℕ) : ℝ) * ((normalMeanChartPrice site J_out : ℝ) * B_pos) ≤
        ((rawCost.mean 0).coefficient : ℝ))
    (hBoughtHi :
      (((K + 1) * overlap_guard : ℕ) : ℝ) * (normalMeanChartPrice site J_out : ℝ) * B_pos ≤
        (B_mean_hi : ℝ))
    (hVelAbsorb :
      let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside (m_prim + 2)
      let P_tr := packetTransitionPrice T (m_prim + 2) * spatialPrimaryNativePrice (m_prim + 2) M_ξ (P_prof : ℝ)
      let M_mag : ℝ := (2 : ℝ) ^ (J_out + 1) * B_g * C_sqrt
      ((countRate : ℝ) * M_mag * P_tr) * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (hErrAbsorb :
      let Q_str := (gaussianProjectionFactor site.atlas site.window site.closed site.inside m_prim : ℝ) * (E_str : ℝ)
      let M_mag : ℝ := (2 : ℝ) ^ (J_out + 1) * B_g * C_sqrt
      ((countRate : ℝ) * M_mag * Q_str) * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    let live := site.withMaterialPhases phase wave
    let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
    let loss_cov : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    let M_mag : ℝ := (2 : ℝ) ^ (J_out + 1) * B_g * C_sqrt
    let Idx := Σ (i : R_idx) (a : Fin (count i))
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (c_room i) (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport _) (hgSuppBall i))
        r_step)), Fin L_at
    ∃ (W : Weight) (cover : MixedPrimaryCover live W)
      (md : MaterialGridMeanData (q := q) j_grid β_grid basis_grid site phase wave r_stage m_grade
        rawRates rawCost W V_aux Z_aux 0)
      (eW : Fin W.weight.count ≃ Idx),
      W.weight.mean = 0 ∧
      (∀ u, ContMDiff IM IY ∞ (W.weight.imagField u)) ∧
      (∀ u, W.label u = Finsupp.single (keyOf (eW u)) 1 ∧ cover.primary u = keyOf (eW u) ∧
        cover.source u = owner (eW u).1 ∧
        cover.body u = primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
          (physicalLatticeSite (r_step : ℝ) (eW u).2.2.1.val) d) ∧
      cover.countRate = countRate ∧ cover.loss = loss_cov ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (QuarticWeightPrices 0 (0 : Tensor) W.weight site.reference (site.chart b) z m_prim
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m_prim
          site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ))) ∧
      (∀ b z, md.value b z =
        ((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 3 : ℕ) : ℝ) *
          ((((K + 1) * overlap_guard : ℕ) : ℝ) * ((normalMeanChartPrice site J_out : ℝ) * B_pos)) * (w : ℝ)⁻¹) ∧
      (∀ b z, z ∈ site.obs b → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
        ∀ k ≤ N_Y, (w : ℝ) ^ k *
          ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md.summands).field ∘
            ((live.chart b).symm : X → M)) z‖ ≤ mf) ∧
      (∀ (N_att P_mom : ℕ), N_att + 1 ≤ Q_ord → ∀ (rate_target : ForcingSeedRate) (C_att : ℝ),
        let chart := returnedVelocityChartPrice
          (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_att) N_att
        let unitVal := M_mag * C_att_fn N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)
        (countRate : ℝ) * ((chart : ℝ) * unitVal) ≤ (rate_target.coefficient : ℝ) →
        (loss_cov : ℝ) ≤ (rate_target.loss : ℝ) * τ →
        (chart : ℝ) * unitVal ≤ C_att * (rate_target.coefficient : ℝ) →
        ∀ (key : Reg) (b : «ι») (z : X), z ∈ site.obs b →
          LetterAttenuatedVelocityWindow live W b N_att P_mom d rate_target τ 0
            keyOwner keyCenter keyScale key C_att z) := by
  classical
  intro live meanRate₀_hi loss_cov M_mag Idx
  let Q_cut (i : R_idx) : Set X := closedBall (c_room i) ((R_g + R_pad_g) * (w : ℝ))
  -- 1. Multi-chart continuum Neumann closure
  obtain ⟨σ_tot, amp, V_step, D_step, cost_step, hσSm, hσJet, hAmpSm, hσPos, hAmpSq, hAmpZero, hAmpJet,
      hΦcutSmAll, hStepSpec, hNeuBd⟩ :=
    manifold_transport_neumann_closure site owner count d_ker O opO hOobs guard B_g hBg0
      hgSm hgSupp hgWin partSq B_p hBp0 hpSum hpIcc hpSm hpInGuard hpOff rank D_at
      hDdom hDsupp raw hRawCol hKerAnn w K J_out hK hgJet hpJet
      C_wt C_gram C_off C_resp hCwt hCgram hCoff hCresp hRawWt hRawGram hRawOff hRawResp hRawProj
      M_reader M_readInv hMread hMreadInv hReaderBd hReadInvBd C_scale hCscale
      (symTensorOfSection site.demand) B_demand hBdem hDemandSm hDemandJet hFloorRaw
      Φ_cut_chart hΦcutSymm hΦcutAdd hΦcutZero Q_cut hQwin hΦcutSm hΦcutSupp
      C_room θ hCroom hθ hΦcutDiff C_ov hCov
      (fun j hj s b T hSm hSupp L hJet => hOverlapPrice_j j hj s b T hSm hSupp w hw1 L hJet)
      overlap_cut hOverlapCut hContr hPosCap hSqrtPrice baseCost
  -- 2. Build discrete single-letter primary `W` and `MixedPrimaryCover`
  let sites (i : R_idx) := physicalLatticeSites (tsupport (guard i))
    ((isCompact_closedBall (c_room i) (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport _) (hgSuppBall i))
    r_step
  let mag_fn (i : R_idx) (a : Fin (count i)) (m : ↥(sites i)) (l : Fin L_at) : ℝ :=
    Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * wtRule i a m l) * amp i a (physicalLatticeSite (r_step : ℝ) m.val)
  have hLossEq : (loss_cov : ℝ) = 2 * (n : ℝ) * par.β := by
    change ((n : ℝ) * 2) * par.β = 2 * (n : ℝ) * par.β
    ring
  have hMmag0 : 0 ≤ M_mag := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hBg0) hCsqrt
  have hOccCov : ∀ b z, z ∈ site.obs b →
      let occ := Finset.univ.filter (fun idx : Idx =>
        let B := B_placed idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
        (site.chart b).symm z ∈ B.chart.symm '' B.body)
      (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(loss_cov : ℝ)) := by
    intro b z hz; rw [hLossEq]; exact hOcc b z hz
  obtain ⟨W, cover, hCnt, hMean0, hImagSm, hWaveEq, hRealEq, hImagEq, hLabEq, hKeyInjU,
      hCovSrc, hCovBody, hCovPrim, hCovRate, hCovLoss, hHermEq⟩ :=
    build_band_singleLetter_weight_and_cover site phase wave owner count sites L_at
      d B_placed (fun i a m l => (hPlacedMeta i a m l).1) (fun i a m l => (hPlacedMeta i a m l).2.2.1)
      mag_fn keyOf hKeyInj countRate loss_cov hOccCov
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let idxOf (u : Fin W.weight.count) : Idx := eIdx.symm ⟨u.val, hCnt ▸ u.isLt⟩
  let B_u (u : Fin W.weight.count) : FixedGaussianMaterial site :=
    B_placed (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2
  have hBodyEq (i : R_idx) (a : Fin (count i)) (m : ↥(sites i)) (l : Fin L_at) :
      (B_placed i a m l).body =
        primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) m.val) d := by
    have hm := hPlacedMeta i a m l
    dsimp only [FixedGaussianMaterial.body]
    rw [hm.2.2.2.2, hm.2.1, hm.2.2.1]
  have hChartEqB (i : R_idx) (a : Fin (count i)) (m : ↥(sites i)) (l : Fin L_at) :
      (B_placed i a m l).chart = site.chart (owner i) := by
    change site.chart (B_placed i a m l).source = site.chart (owner i)
    rw [(hPlacedMeta i a m l).1]
  -- 3. Multi-chart room quadrature residual `Φ_cut σ_tot - H_tot`
  let Φ_cut_room (i : R_idx) : Tensor :=
    (symRoomChartFormLift (site.chart (owner i)) (Φ_cut_chart i (σ_tot i)) (hΦcutSymm i (σ_tot i))).val
  let Φ_cut_tot : symTensorSubmodule n M :=
    ∑ i : R_idx, symRoomChartFormLift (site.chart (owner i)) (Φ_cut_chart i (σ_tot i)) (hΦcutSymm i (σ_tot i))
  let H_room (i : R_idx) : Tensor :=
    ∑ a : Fin (count i), ∑ m : ↥(sites i), ∑ l : Fin L_at,
      scaledGaussianHermitianTensor (B_placed i a m l) (mag_fn i a m l)
  let D_room (i : R_idx) : Tensor := Φ_cut_room i - H_room i
  have hQuadRoom (i : R_idx) :=
    hRoomQuad i (σ_tot i) (amp i) (hσSm i) (hσJet i) (hσPos i) (hAmpSq i) (hAmpZero i) (hAmpJet i)
  have hHroomSuppQ (i : R_idx) :
      closure {x : M | H_room i x ≠ 0} ⊆ closure ((site.chart (owner i)).symm '' Q_cut i) := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_contra hNot
    apply hx
    dsimp only [H_room]
    have hZeroTerm (a : Fin (count i)) (m : ↥(sites i)) (l : Fin L_at) :
        scaledGaussianHermitianTensor (B_placed i a m l) (mag_fn i a m l) x = 0 := by
      by_contra hNe
      let B := B_placed i a m l
      have hBsupp : closure {y : M | scaledGaussianHermitianTensor B (mag_fn i a m l) y ≠ 0} ⊆ B.chart.symm '' B.body := by
        refine closure_minimal ?_ B.closedBody
        intro y hy
        by_contra hNy
        apply hy
        have hReZ : (mag_fn i a m l • B.onManifold B.nativeReal) =ᶠ[𝓝 y] (fun _ : M => (0 : Y)) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hNy (B.real_spec.2.1 h))] with q hq
          simp [hq]
        have hImZ : (mag_fn i a m l • B.onManifold B.nativeImag) =ᶠ[𝓝 y] (fun _ : M => (0 : Y)) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hNy (B.imag_spec.2.1 h))] with q hq
          simp [hq]
        ext v₁ v₂
        change (1 / 2 : ℝ) *
            (inner ℝ (mfderiv IM IY (mag_fn i a m l • B.onManifold B.nativeReal) y v₁)
                     (mfderiv IM IY (mag_fn i a m l • B.onManifold B.nativeReal) y v₂) +
             inner ℝ (mfderiv IM IY (mag_fn i a m l • B.onManifold B.nativeImag) y v₁)
                     (mfderiv IM IY (mag_fn i a m l • B.onManifold B.nativeImag) y v₂)) = 0
        rw [hReZ.mfderiv_eq, hImZ.mfderiv_eq]
        simp only [mfderiv_const, ContinuousLinearMap.zero_apply]
        change (1 / 2 : ℝ) * (inner ℝ (0 : Y) (0 : Y) + inner ℝ (0 : Y) (0 : Y)) = 0
        simp
      have hxInB : x ∈ (site.chart (owner i)).symm '' B.body := by
        have h1 := hBsupp (subset_closure hNe)
        rwa [hChartEqB i a m l] at h1
      exact hNot (subset_closure (Set.image_mono (hAtomInQ i a m l) hxInB))
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l _ => hZeroTerm a m l
  have hPhiRoomSpec (i : R_idx) :=
    room_chartForm_lift_tensorSection_spec (site.chart (owner i))
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i)) _ _)
      (Φ_cut_chart i (σ_tot i)) (hΦcutSm i (σ_tot i) (hσSm i)) (hΦcutSupp i (σ_tot i) (hσSm i))
      ((hQwin i).trans (site.inside (owner i)))
  have hDroomSupp (i : R_idx) :
      closure {x : M | D_room i x ≠ 0} ⊆
        closure ((site.chart (owner i)).symm '' (Q_cut i ∪ tsupport (guard i))) := by
    have hSub : closure {x : M | D_room i x ≠ 0} ⊆ closure ((site.chart (owner i)).symm '' Q_cut i) := by
      refine closure_minimal ?_ isClosed_closure
      intro x hx
      by_cases h1 : Φ_cut_room i x ≠ 0
      · exact hPhiRoomSpec i |>.1 (subset_closure h1)
      · push_neg at h1
        have h2 : H_room i x ≠ 0 := by
          intro h2; apply hx; change Φ_cut_room i x - H_room i x = 0; rw [h1, h2]; ext v₁ v₂; simp
        exact hHroomSuppQ i (subset_closure h2)
    exact hSub.trans (closure_mono (Set.image_mono subset_union_left))
  have hDroomWin (i : R_idx) : closure {x : M | D_room i x ≠ 0} ⊆ site.window (owner i) := by
    refine closure_minimal ?_ (site.closed (owner i))
    intro x hx
    by_cases h1 : Φ_cut_room i x ≠ 0
    · exact hQwin i ((hPhiRoomSpec i).1 (subset_closure h1))
    · push_neg at h1
      have h2 : H_room i x ≠ 0 := by
        intro h2; apply hx; change Φ_cut_room i x - H_room i x = 0; rw [h1, h2]; ext v₁ v₂; simp
      exact hQwin i (hHroomSuppQ i (subset_closure h2))
  have hDroomSmAny (i : R_idx) (b : «ι») :
      ContDiffOn ℝ ∞ (chartTensorField (site.chart b) (D_room i)) (site.chart b).target := by
    have hiA := nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i)) (site.center (owner i)) site.scale
    have hbA := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have h1 := room_chartForm_lift_tensorSection_contDiffOn_any (site.chart (owner i)) (site.chart b) hiA hbA
      (Φ_cut_chart i (σ_tot i)) (hΦcutSm i (σ_tot i) (hσSm i)) (hΦcutSupp i (σ_tot i) (hσSm i))
      ((hQwin i).trans (site.inside (owner i)))
    have h2 : ContDiffOn ℝ ∞ (chartTensorField (site.chart b) (H_room i)) (site.chart b).target := by
      dsimp only [H_room]
      rw [chartTensorField_sum]
      have hFun : (∑ a : Fin (count i), chartTensorField (site.chart b)
          (∑ m : ↥(sites i), ∑ l : Fin L_at, scaledGaussianHermitianTensor (B_placed i a m l) (mag_fn i a m l))) =
          fun y => ∑ a : Fin (count i), ∑ m : ↥(sites i), ∑ l : Fin L_at,
            chartTensorField (site.chart b) (scaledGaussianHermitianTensor (B_placed i a m l) (mag_fn i a m l)) y := by
        funext y
        simp only [Finset.sum_apply, chartTensorField_sum]
      rw [hFun]
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun m _ => ContDiffOn.sum fun l _ => ?_
      let B := B_placed i a m l
      change ContDiffOn ℝ ∞ (chartTensorField (site.chart b)
        ((1 / 2 : ℝ) • (inducedMetric (I := IM) (mag_fn i a m l • B.onManifold B.nativeReal) +
          inducedMetric (I := IM) (mag_fn i a m l • B.onManifold B.nativeImag)))) (site.chart b).target
      rw [chartTensorField_smul, chartTensorField_add]
      have hReSm : ContMDiff IM IY ∞ (mag_fn i a m l • B.onManifold B.nativeReal) :=
        (show ContDiff ℝ ∞ (fun v : Y => mag_fn i a m l • v) from contDiff_id.const_smul _).contMDiff.comp B.real_spec.1
      have hImSm : ContMDiff IM IY ∞ (mag_fn i a m l • B.onManifold B.nativeImag) :=
        (show ContDiff ℝ ∞ (fun v : Y => mag_fn i a m l • v) from contDiff_id.const_smul _).contMDiff.comp B.imag_spec.1
      exact ((chartTensorField_inducedMetric_contDiffOn (site.chart b) hbA hReSm).add
        (chartTensorField_inducedMetric_contDiffOn (site.chart b) hbA hImSm)).const_smul (1 / 2 : ℝ)
    exact (h1.sub h2).congr fun x _ => rfl
  have hDroomJetSrc (i : R_idx) :
      WeightedJetBound J_obs d (site.chart (owner i)).target
        (chartTensorField (site.chart (owner i)) (D_room i)) err_room := by
    refine ⟨(hQuadRoom i).2.1, fun k hk x hx => ?_⟩
    have hEv : chartTensorField (site.chart (owner i)) (D_room i) =ᶠ[𝓝 x]
        fun y => Φ_cut_chart i (σ_tot i) y - chartTensorField (site.chart (owner i)) (H_room i) y := by
      filter_upwards [(site.chart (owner i)).open_target.mem_nhds hx] with y hy
      change chartTensorField (site.chart (owner i)) (Φ_cut_room i) y -
          chartTensorField (site.chart (owner i)) (H_room i) y = _
      dsimp only [Φ_cut_room, symRoomChartFormLift]
      rw [(hPhiRoomSpec i).2.2 hy]
    rw [(hEv.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (hQuadRoom i).2.2 k hk x hx
  have hQuadObs (b : «ι») :
      WeightedJetBound J_obs d (site.obs b)
        (chartTensorField (site.chart b)
          (Φ_cut_tot.val - ∑ u : Fin W.weight.count,
            (1 / 2 : ℝ) • (inducedMetric (I := IM) (W.weight.realField u) +
              inducedMetric (I := IM) (W.weight.imagField u))))
        ((overlap_cut : ℝ) * (C_ov * err_room)) := by
    have hSumDiff : Φ_cut_tot.val - ∑ u : Fin W.weight.count,
        (1 / 2 : ℝ) • (inducedMetric (I := IM) (W.weight.realField u) +
          inducedMetric (I := IM) (W.weight.imagField u)) = ∑ i : R_idx, D_room i := by
      rw [hHermEq]
      dsimp only [Φ_cut_tot, Φ_cut_room, H_room, D_room]
      rw [Submodule.coe_sum]
      funext x
      apply ContinuousLinearMap.ext; intro v₁
      apply ContinuousLinearMap.ext; intro v₂
      simp only [Pi.sub_apply, Finset.sum_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
        Finset.sum_sub_distrib]
    rw [hSumDiff]
    exact multiRoom_window_tensor_overlap_bound site D_room
      (fun i => closure ((site.chart (owner i)).symm '' (Q_cut i ∪ tsupport (guard i))))
      (fun _ => isClosed_closure) hDroomSupp hDroomSmAny J_obs d C_ov err_room hCov hErrRoomNN
      (fun i b' => hOverlapPrice_j J_obs (by omega) (owner i) b' (D_room i)
        (hDroomSmAny i (owner i)) (hDroomWin i) d hd1 err_room (hDroomJetSrc i))
      overlap_cut hOverlapCut b
  -- 4. Stage-0 `MaterialGridMeanData` & arbitrary-order `hMean0_hi`
  obtain ⟨md, hMdVal, hMean0Hi⟩ :=
    transport_stage0_meanData_of_neumann_and_room_quadrature (q := q) j_grid β_grid basis_grid
      site phase wave r_stage m_grade rawRates rawCost W V_aux Z_aux hMean0 hImagSm
      (fun u => keyOf (idxOf u)) hKeyInjU hLabEq owner rank K J_obs J_out N_Y hObsLeNeu hObsOrd hNY
      V_step D_step w d hw1 hδw hδd hWider hδ1 hCoarseW hwInvLe cost_step B_pos hBpos
      (fun step i => (hStepSpec step i).2.2.2.2.2.le.trans (hBposLe i))
      (fun step i => by
        rw [(hStepSpec step i).2.1]
        exact subset_closure.trans (hgWin i))
      (fun step i => by rw [(hStepSpec step i).2.1]; exact (hStepSpec step i).2.2.1)
      (fun step i z hz => (hStepSpec step i).2.2.2.1 z ((hStepSpec step i).1 ▸ hz))
      (fun step i z hz => (hStepSpec step i).2.2.2.2.1 z ((hStepSpec step i).1 ▸ hz))
      overlap_guard (fun step x => by
        have hEq : (Finset.univ.filter fun i : R_idx => x ∈ (site.chart (owner i)).symm '' (D_step step i).support) =
            Finset.univ.filter fun i : R_idx => x ∈ (site.chart (owner i)).symm '' tsupport (guard i) := by
          ext i; simp [(hStepSpec step i).2.1]
        rw [hEq]; exact hOverlapGuard x)
      Φ_cut_tot hDemandSm hΦcutSmAll _ _ _ le_rfl hNeuBd hQuadObs B_mean_hi τ
      hPaidPos hPaidErr hMeanCoeff hBoughtHi
  -- 5. Stage-0 primary prices (`QuarticWeightPrices` + `Stage0MarginPrices`) via `outerWave_observed_native_bound`
  have hMagAmpBd (i : R_idx) (a : Fin (count i)) (m : ↥(sites i)) (l : Fin L_at) :
      |mag_fn i a m l| ≤ M_mag * site.amplitude ^ ((n : ℝ) * par.β / 2) := by
    have hAmp0 : |amp i a (physicalLatticeSite (r_step : ℝ) m.val)| ≤ M_mag := by
      have hmIn : physicalLatticeSite (r_step : ℝ) m.val ∈ O i :=
        hgSupp i ((mem_physicalLatticeSites (tsupport (guard i)) _ r_step m.val).mp m.property)
      have h0 := (hAmpJet i a).2 0 (Nat.zero_le _) _ hmIn
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    have hSqrt : Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * wtRule i a m l) ≤
        site.amplitude ^ ((n : ℝ) * par.β / 2) := by
      have hPowLe : ((r_step : ℝ) / (d : ℝ)) ^ n * wtRule i a m l ≤ (site.amplitude ^ par.β) ^ n := by
        have h1 : ((r_step : ℝ) / (d : ℝ)) ^ n ≤ (site.amplitude ^ par.β) ^ n :=
          pow_le_pow_left₀ (div_nonneg r_step.property.le d.property.le) hStepRatio n
        calc
          ((r_step : ℝ) / (d : ℝ)) ^ n * wtRule i a m l
              ≤ ((r_step : ℝ) / (d : ℝ)) ^ n * 1 :=
                mul_le_mul_of_nonneg_left (hWtLe1 i a m l) (pow_nonneg (div_nonneg r_step.property.le d.property.le) n)
          _ = ((r_step : ℝ) / (d : ℝ)) ^ n := mul_one _
          _ ≤ (site.amplitude ^ par.β) ^ n := h1
      have hRhsEq : Real.sqrt ((site.amplitude ^ par.β) ^ n) = site.amplitude ^ ((n : ℝ) * par.β / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul site.positive.le,
          ← Real.rpow_mul site.positive.le]
        congr 1; ring
      rw [← hRhsEq]
      exact Real.sqrt_le_sqrt hPowLe
    dsimp only [mag_fn]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul hAmp0 hSqrt (Real.sqrt_nonneg _) hMmag0
  have hMagLeM (u : Fin W.weight.count) : |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| ≤ M_mag := by
    have hPow1 : site.amplitude ^ ((n : ℝ) * par.β / 2) ≤ 1 :=
      Real.rpow_le_one site.positive.le site.small
        (div_nonneg (mul_nonneg (Nat.cast_nonneg n) par.beta_pos.le) (by norm_num))
    exact (hMagAmpBd _ _ _ _).trans ((mul_le_mul_of_nonneg_left hPow1 hMmag0).trans_eq (mul_one _))
  let T_tr := site.atlas.integerPacketTransitionCost site.window site.closed site.inside (m_prim + 2)
  let P_tr := packetTransitionPrice T_tr (m_prim + 2) * spatialPrimaryNativePrice (m_prim + 2) M_ξ (P_prof : ℝ)
  have hPtrNN : 0 ≤ P_tr := by
    have hT0 : 0 ≤ T_tr := zero_le_one.trans
      (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside (m_prim + 2)).1
    dsimp only [P_tr]; unfold packetTransitionPrice spatialPrimaryNativePrice; positivity
  let Q_str : ℝ := (gaussianProjectionFactor site.atlas site.window site.closed site.inside m_prim : ℝ) * (E_str : ℝ)
  have hQstrNN : 0 ≤ Q_str :=
    mul_nonneg (gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m_prim).2.1
      (NNReal.coe_nonneg _)
  have hStage0Both (b : «ι») (z : X) (hz : z ∈ site.obs b) :
      Nonempty (QuarticWeightPrices 0 (0 : Tensor) W.weight site.reference (site.chart b) z m_prim
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1) ∧
      Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m_prim
        site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ)) := by
    let occ := Finset.univ.filter (fun u : Fin W.weight.count =>
      (site.chart b).symm z ∈ (B_u u).chart.symm '' (B_u u).body)
    let pPrice : Fin W.weight.count → ℝ := fun u =>
      if u ∈ occ then |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| * P_tr else 0
    let ePrice : ℕ → Fin W.weight.count → ℝ := fun _ u =>
      if u ∈ occ then |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| * (Q_str * site.amplitude ^ (2 : ℝ)) else 0
    have hzTgt : z ∈ (site.chart b).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    have hChartB : site.chart b ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _
    have hOccU : (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
      have hCard : occ.card = (Finset.univ.filter fun idx : Idx =>
          (site.chart b).symm z ∈ (B_placed idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).chart.symm ''
            (B_placed idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).body).card := by
        refine Finset.card_bij (fun u _ => idxOf u) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
          (fun u₁ _ u₂ _ h => Fin.ext (by simpa using congrArg Fin.val (eIdx.symm.injective h)))
          (fun idx hidx => ⟨⟨(eIdx idx).val, hCnt.symm ▸ (eIdx idx).isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hId : idxOf ⟨(eIdx idx).val, hCnt.symm ▸ (eIdx idx).isLt⟩ = idx := by
                dsimp only [idxOf]; simpa only [Fin.eta] using eIdx.symm_apply_apply idx
              dsimp only [B_u]; rw [hId]; exact (Finset.mem_filter.mp hidx).2⟩,
            by dsimp only [idxOf]; simpa only [Fin.eta] using eIdx.symm_apply_apply idx⟩)
      rw [hCard]; exact hOcc b z hz
    have hNat (u : Fin W.weight.count) :
        NativePacketBound (site.chart b) z (m_prim + 2) site.δ (W.weight.realField u) (pPrice u) := by
      have hm := hPlacedMeta (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2
      have hBase := (outerWave_observed_native_bound site (B_u u) (m_prim + 2)
        (by rw [hm.2.2.1]; exact hd1) (by rw [hm.2.2.1]; exact hBand) M_ξ hm.2.2.2.1 P_prof
        (hPlacedProf _ _ _ _).1 (hPlacedProf _ _ _ _).2 b z hz).1
      have hSc := outer_nativePacketBound_scale (B_u u).real_spec.1 hChartB hzTgt hBase
        (mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2)
      rw [hRealEq u]
      by_cases hu : u ∈ occ
      · have hMem : (site.chart b).symm z ∈ (B_u u).chart.symm '' (B_u u).body := (Finset.mem_filter.mp hu).2
        simp only [pPrice, hu, ↓reduceIte]
        simpa only [hMem, ↓reduceIte] using hSc
      · have hNot : (site.chart b).symm z ∉ (B_u u).chart.symm '' (B_u u).body := fun h =>
          hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        simp only [pPrice, hu, ↓reduceIte]
        simpa only [hNot, ↓reduceIte, mul_zero] using hSc
    have hVelSum : ∑ u : Fin W.weight.count, pPrice u ≤
        ((countRate : ℝ) * M_mag * P_tr) * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by
      have hSumEq : ∑ u : Fin W.weight.count, pPrice u =
          ∑ u ∈ occ, |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| * P_tr := by
        dsimp only [pPrice]; rw [← Finset.sum_filter]; congr 1; ext u; simp
      have hPow : site.amplitude ^ (-(2 * (n : ℝ) * par.β)) * site.amplitude ^ ((n : ℝ) * par.β / 2) =
          site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by
        rw [← Real.rpow_add site.positive]; congr 1; ring
      rw [hSumEq]
      calc
        ∑ u ∈ occ, |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| * P_tr
            ≤ ∑ _u ∈ occ, (M_mag * site.amplitude ^ ((n : ℝ) * par.β / 2)) * P_tr :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hMagAmpBd _ _ _ _) hPtrNN
        _ = (occ.card : ℝ) * ((M_mag * P_tr) * site.amplitude ^ ((n : ℝ) * par.β / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((countRate : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β))) *
              ((M_mag * P_tr) * site.amplitude ^ ((n : ℝ) * par.β / 2)) :=
              mul_le_mul_of_nonneg_right hOccU (mul_nonneg (mul_nonneg hMmag0 hPtrNN) (Real.rpow_nonneg site.positive.le _))
        _ = ((countRate : ℝ) * M_mag * P_tr) *
              (site.amplitude ^ (-(2 * (n : ℝ) * par.β)) * site.amplitude ^ ((n : ℝ) * par.β / 2)) := by ring
        _ = ((countRate : ℝ) * M_mag * P_tr) * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by rw [hPow]
    have hStr (k : ℕ) (hk : k ≤ m_prim) (u : Fin W.weight.count) (v₁ v₂ : X) :
        Nonempty (QuarticComponentJet (fun y => quarticPacketComponent (site.chart b) v₁ v₂
          (linearStrain (I := IM) site.σ site.reference (W.weight.realField u)) y)
          z k site.δ (ePrice k u * (‖v₁‖ * ‖v₂‖))) := by
      have hm := hPlacedMeta (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2
      obtain ⟨hBase⟩ := universal_transport_linearStrain_jet site (B_u u) m_prim S_ord buffer_eff E_str
        (hProj _ _ _ _) (by rw [hm.2.2.1]; exact hRatio) b z hz k hk v₁ v₂
      have hSc := outer_quarticComponentJet_scale_linearStrain (B_u u).real_spec.1
        (mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2) hBase
      rw [hRealEq u]
      refine ⟨?_⟩
      by_cases hu : u ∈ occ
      · have hMem : (site.chart b).symm z ∈ (B_u u).chart.symm '' (B_u u).body := (Finset.mem_filter.mp hu).2
        simp only [ePrice, hu, ↓reduceIte]
        have hEq : |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| *
            ((gaussianProjectionFactor site.atlas site.window site.closed site.inside m_prim : ℝ) *
              (E_str : ℝ) * site.amplitude ^ (2 : ℝ) * (‖v₁‖ * ‖v₂‖)) =
            |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| *
              (Q_str * site.amplitude ^ (2 : ℝ)) * (‖v₁‖ * ‖v₂‖) := by dsimp only [Q_str]; ring
        simpa only [hMem, ↓reduceIte, hEq] using hSc
      · have hNot : (site.chart b).symm z ∉ (B_u u).chart.symm '' (B_u u).body := fun h =>
          hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        simp only [ePrice, hu, ↓reduceIte]
        simpa only [hNot, ↓reduceIte, zero_mul, mul_zero] using hSc
    have hErrSum (k : ℕ) (_ : k ≤ m_prim) : ∑ u : Fin W.weight.count, ePrice k u ≤
        ((countRate : ℝ) * M_mag * Q_str) * site.amplitude ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) :=
      transport_active_strain_sum_of_mode_bound par site.positive hMmag0
        hQstrNN occ hOccU (fun u => |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2|)
        (fun u => hMagAmpBd _ _ _ _)
    exact ⟨⟨transport_quarticWeightPrices_stage0 site par W.weight m_prim b z hMean0
        (fun u => by rw [hWaveEq u]; exact pow_ne_zero 2 d.property.ne')
        pPrice hNat ((countRate : ℝ) * M_mag * P_tr) hVelSum hVelAbsorb ePrice hStr
        ((countRate : ℝ) * M_mag * Q_str) hErrSum hErrAbsorb⟩,
      ⟨transport_stage0MarginPrices site par W.weight m_prim b z hMean0
        (fun u => by rw [hWaveEq u]; exact pow_ne_zero 2 d.property.ne')
        pPrice hNat ((countRate : ℝ) * M_mag * P_tr) hVelSum hVelAbsorb ePrice hStr
        ((countRate : ℝ) * M_mag * Q_str) hErrSum hErrAbsorb⟩⟩
  let eW : Fin W.weight.count ≃ Idx := (finCongr hCnt).trans eIdx.symm
  refine ⟨W, cover, md, eW, hMean0, hImagSm,
    fun u => ⟨hLabEq u, hCovPrim u, hCovSrc u, (hCovBody u).trans (hBodyEq _ _ _ _)⟩,
    hCovRate, hCovLoss, fun b z hz => (hStage0Both b z hz).1, fun b z hz => (hStage0Both b z hz).2, hMdVal, hMean0Hi, ?_⟩
  -- 6. Arbitrary-`(N_att, P_mom)` `LetterAttenuatedVelocityWindow` (for `N_att + 1 ≤ Q_ord`)
  intro N_att P_mom hNattQ rate_target C_att chart unitVal hCoeff hLoss hAtt key b z hz
  have hUnitNN : 0 ≤ unitVal := by
    have h1 := hCattNN N_att P_mom hNattQ
    have h2 : 0 ≤ 1 + (2 : ℝ) ^ N_att * M_ξ := add_nonneg zero_le_one (mul_nonneg (pow_nonneg (by norm_num) _) hMξ)
    exact mul_nonneg (mul_nonneg hMmag0 h1) h2
  let unitCost : ℝ≥0 := ⟨unitVal, hUnitNN⟩
  let countRateF : ForcingSeedRate := ⟨cover.countRate, rate_target.loss⟩
  have hInWin (u : Fin W.weight.count) :
      (live.chart (cover.source u)).symm '' cover.body u ⊆ site.window (cover.source u) := by
    rw [hCovSrc u, hCovBody u]
    have h1 := (B_u u).window
    have hSrcB := (hPlacedMeta (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2).1
    change (site.chart (B_u u).source).symm '' (B_u u).body ⊆ site.window (B_u u).source at h1
    rw [hSrcB] at h1
    exact h1
  have hNative (u : Fin W.weight.count) (p : X) (hp : p ∈ cover.body u) :
      let e := live.chart (cover.source u)
      let T := WeightCarrierTable.integer W.weight W.label (live.phase (cover.source u)) (live.wavelength (cover.source u))
      let c := site.amplitude ^ (-(0 : ℝ≥0) * τ) * (unitCost : ℝ) /
        (1 + dist p (keyCenter (keyOf (idxOf u))) / (keyScale (keyOf (idxOf u)) : ℝ)) ^ P_mom
      ∃ O_loc : Set X, IsOpen O_loc ∧ p ∈ O_loc ∧ O_loc ⊆ e.target ∧
        ForcingJet N_att d O_loc {p} (fun y => (fullIntegerVelocityOperators T e y (some u)).1) c ∧
        ForcingJet N_att d O_loc {p} (fun y => (fullIntegerVelocityOperators T e y (some u)).2) c := by
    intro e T c
    have hm := hPlacedMeta (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2
    have hPW := hPhaseWave (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2
    obtain ⟨Ω, opΩ, hBodyΩ, hΩTgt, hPhΩ⟩ := hPW.2.2.2.2
    have hBchart : (B_u u).chart = e := by
      change site.chart (B_u u).source = site.chart (cover.source u)
      rw [hm.1, hCovSrc u]
    have hpB : p ∈ (B_u u).body := (hCovBody u) ▸ hp
    have hJets := outerWave_attenuated_native_velocity site (B_u u) N_att P_mom
      (by rw [hm.2.2.1]; exact hd1) (C_att_fn N_att P_mom)
      (fun y => (hPlacedAtt N_att P_mom hNattQ _ _ _ _ y).1)
      (fun y => (hPlacedAtt N_att P_mom hNattQ _ _ _ _ y).2)
      W.weight u (keyOf (idxOf u)) T (live.phase (cover.source u)) (live.wavelength (cover.source u))
      Ω opΩ hBodyΩ (by rw [hBchart]; dsimp only [e]; change Ω ⊆ (site.chart (cover.source u)).target; rw [hCovSrc u]; exact hΩTgt)
      (by
        change materialIntegerPhase (W.label u) (live.phase (cover.source u)) (live.wavelength (cover.source u)) = _
        rw [hLabEq u])
      (hImagSm u) (by rw [hm.2.2.1]; exact hPW.2.2.2.1)
      (by
        change EqOn (phase (keyOf (idxOf u)) ∘ ((site.chart (cover.source u)).symm : X → M))
          (GaussianPrimary.phase (B_u u).frequency (B_u u).center) Ω
        rw [hCovSrc u, hm.2.1]; exact hPhΩ)
      (mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2)
      (fun y _ => by rw [hRealEq u]; rfl) (fun y _ => by rw [hImagEq u]; rfl) p hpB
    have hFeeLe : |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| *
        (C_att_fn N_att P_mom / (1 + dist p (B_u u).center / ((B_u u).width : ℝ)) ^ P_mom) *
        (1 + (2 : ℝ) ^ N_att * ‖(B_u u).frequency‖) ≤ c := by
      have hDenPos : 0 < (1 + dist p (physicalLatticeSite (r_step : ℝ) (idxOf u).2.2.1.val) / (d : ℝ)) ^ P_mom :=
        pow_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg d.property.le)) P_mom
      have hFac : 1 + (2 : ℝ) ^ N_att * ‖(B_u u).frequency‖ ≤ 1 + (2 : ℝ) ^ N_att * M_ξ := by
        have h1 : (2 : ℝ) ^ N_att * ‖(B_u u).frequency‖ ≤ (2 : ℝ) ^ N_att * M_ξ :=
          mul_le_mul_of_nonneg_left hm.2.2.2.1 (by positivity)
        linarith only [h1]
      have hCeq : c = unitVal / (1 + dist p (physicalLatticeSite (r_step : ℝ) (idxOf u).2.2.1.val) / (d : ℝ)) ^ P_mom := by
        change site.amplitude ^ (-(0 : ℝ) * τ) * unitVal /
          (1 + dist p (keyCenter (keyOf (idxOf u))) / (keyScale (keyOf (idxOf u)) : ℝ)) ^ P_mom = _
        rw [hPW.2.1, hPW.2.2.1, neg_zero, zero_mul, Real.rpow_zero, one_mul]
      rw [hCeq, hm.2.1, hm.2.2.1]
      have hLhsEq : |mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| *
          (C_att_fn N_att P_mom / (1 + dist p (physicalLatticeSite (r_step : ℝ) (idxOf u).2.2.1.val) / (d : ℝ)) ^ P_mom) *
          (1 + (2 : ℝ) ^ N_att * ‖(B_u u).frequency‖) =
          (|mag_fn (idxOf u).1 (idxOf u).2.1 (idxOf u).2.2.1 (idxOf u).2.2.2| *
            C_att_fn N_att P_mom * (1 + (2 : ℝ) ^ N_att * ‖(B_u u).frequency‖)) /
            (1 + dist p (physicalLatticeSite (r_step : ℝ) (idxOf u).2.2.1.val) / (d : ℝ)) ^ P_mom := by ring
      rw [hLhsEq]
      refine div_le_div_of_nonneg_right ?_ hDenPos.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hMagLeM u) (hCattNN N_att P_mom hNattQ)) hFac
        (add_nonneg zero_le_one (mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _)))
        (mul_nonneg hMmag0 (hCattNN N_att P_mom hNattQ))
    refine ⟨Ω, opΩ, hBodyΩ hpB, by dsimp only [e]; change Ω ⊆ (site.chart (cover.source u)).target; rw [hCovSrc u]; exact hΩTgt, ?_, ?_⟩
    · rw [← hBchart, ← hm.2.2.1]; exact hJets.1.increase hFeeLe
    · rw [← hBchart, ← hm.2.2.1]; exact hJets.2.increase hFeeLe
  obtain ⟨O_obs, fees, opObs, hzObs, hObsTgt, hTab, hPays, hAttBound⟩ :=
    primary_attenuated_observed_velocity_of_native_jets site phase wave W cover hMean0
      (fun u => keyOf (idxOf u)) hKeyInjU hLabEq keyOwner keyCenter keyScale
      (fun u => (hPhaseWave _ _ _ _).1.trans (hCovSrc u).symm) hInWin N_att P_mom d hd1 τ
      countRateF unitCost chart 0 le_rfl (by rw [hCovLoss]; exact hLoss) le_rfl hNative b z hz
  have hRateLe : (countRateF.times ⟨chart * unitCost, 0⟩).value site.amplitude live.δ τ 0 ≤
      rate_target.value site.amplitude live.δ τ 0 := by
    have hCoeff' : ((countRateF.times ⟨chart * unitCost, 0⟩).coefficient : ℝ) ≤ (rate_target.coefficient : ℝ) := by
      change (cover.countRate : ℝ) * ((chart : ℝ) * unitVal) ≤ (rate_target.coefficient : ℝ)
      rw [hCovRate]; exact hCoeff
    have hLossEq' : (countRateF.times ⟨chart * unitCost, 0⟩).loss = rate_target.loss := by
      change rate_target.loss + 0 = rate_target.loss; exact add_zero _
    dsimp only [ForcingSeedRate.value]
    rw [hLossEq']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff' (Real.rpow_nonneg site.positive.le _))
      (Real.rpow_nonneg (Real.rpow_pos_of_pos site.positive _).le _)
  refine ⟨O_obs, fees, opObs, hzObs, hObsTgt, hTab, ⟨hPays.1, hPays.2.trans hRateLe⟩, ?_⟩
  have h1 := hAttBound key
  simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] at h1
  refine h1.trans ?_
  have hPow1 : (1 : ℝ) ≤ site.amplitude ^ (-(rate_target.loss : ℝ) * τ) := by
    have hExp : -(rate_target.loss : ℝ) * τ ≤ 0 := by
      have h0 : (0 : ℝ) ≤ (cover.loss : ℝ) := cover.loss.property
      linarith only [h0, hLoss, hCovLoss]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge site.positive site.small hExp
  dsimp only [ForcingSeedRate.value]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
  calc
    ((chart * unitCost : ℝ≥0) : ℝ) = (chart : ℝ) * unitVal := by push_cast; rfl
    _ ≤ C_att * (rate_target.coefficient : ℝ) := hAtt
    _ = C_att * ((rate_target.coefficient : ℝ) * 1) := by ring
    _ ≤ C_att * ((rate_target.coefficient : ℝ) * site.amplitude ^ (-(rate_target.loss : ℝ) * τ)) := by
          by_cases hrc : (rate_target.coefficient : ℝ) = 0
          · rw [hrc]; simp
          · have hrcPos : 0 < (rate_target.coefficient : ℝ) :=
              lt_of_le_of_ne rate_target.coefficient.property (Ne.symm hrc)
            have hLhs : 0 ≤ (chart : ℝ) * unitVal := mul_nonneg chart.property hUnitNN
            have hCatt0 : 0 ≤ C_att := nonneg_of_mul_nonneg_left (hLhs.trans hAtt) hrcPos
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow1 rate_target.coefficient.property) hCatt0

end SingleBandTransportSolver

#print axioms exists_uniform_room_subBall_mean_prices
#print axioms build_band_singleLetter_weight_and_cover
#print axioms solve_singleBand_transport_primary_and_mean

end CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
