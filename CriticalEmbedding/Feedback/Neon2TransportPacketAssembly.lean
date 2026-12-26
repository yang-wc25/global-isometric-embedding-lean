import CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
import CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
import CriticalEmbedding.Feedback.Neon2TransportMenuJets
import CriticalEmbedding.Feedback.Neon2NeumannMeanRefinement
import CriticalEmbedding.Feedback.Neon2SubBallQuadrature
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets
import CriticalEmbedding.Endpoint.GaussianGrowingTail

/-!
# Zero-`Coefficients/` Transport Packet Assembly (`Neon2TransportPacketAssembly`)

Assembles the heavy analytical transport-primary machinery completely WITHOUT importing any
`Coefficients/` modules (so GHA compiles in ~2 min), ready for thin consumption by
`Neon2TwoBandTransportPrimaries.lean`:

1. **Section 1 — Universal-Box Stage-A `sourceProjection` & `linearStrain` `h^2` Jets**:
   - `universal_transport_sourceProjection_jet`: pure Stage-A replacement of
     `global_transport_sourceProjection_jet` using `universal_nativeTaylor_lowered_price`
     (ZERO late-room `IsCompact K`!), scaling linearly by `M_fs ≥ 1`.
   - `universal_transport_linearStrain_jet`: plugs `universal_transport_sourceProjection_jet`
     directly into `PhysicalSpatialPrimaryBudgets.spatialPrimary_projection_row`, outputting the
     exact `QuarticComponentJet` on `linearStrain` consumed by Band-0
     `quarticWeightPrices_stage0_of_native_and_strain` and Band-1 `stage0MarginPrices_of_native_and_strain`.
   - `transport_order_exponent_reserve`: pure Stage-A exponent & cap inequalities proving
     `((d/b)^(Q+1) ≤ (d/b)^S * d^2)`, `(d^2 * (d/b)^S ≤ h^2)`, and `(ρ^(N_cut+1) ≤ (d/b)^S)`
     simultaneously for BOTH Band-0 (`d = d₀`) and Band-1 (`d = d₁`).

2. **Section 2 — Pointwise Gaussian Envelope Schwartz Decay & Injective Single-Letter Support**:
   - `transport_gaussian_envelope_decay` & `gaussian_scaled_envelope_attenuated_jet`:
     `(1 + dist z c / d) ^ P * (d^k * ‖D^k (y ↦ envelope ((y - c) / d)) z‖) ≤ C_env` for all `k ≤ N`.
   - `single_letter_filter_card_le_one` & `single_letter_attenuated_sum_le`:
     for injective single-letter primary labels, the attenuated mode sum over
     `key ∈ (W.label a).support` has cardinality `≤ 1` (ZERO `h^(-2*n*β)` overlap factor!).

3. **Section 3 — Continuum Neumann Transport & Discrete-to-Continuum Quadrature Cap**:
   - `transport_neumann_and_quadrature_cap`: unified Stage-A amplitude cap simultaneously paying
     the Neumann contraction `C_R * C_S * θ ≤ 1 / 2`, Neumann residual `≤ (1/2) * h^(9/4)`, and
     rescaled joint angular-spatial quadrature error `≤ (1/2) * h^(9/4)`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Function Filter Metric MeasureTheory MvPolynomial Matrix Manifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace NNReal Manifold ComplexOrder MatrixOrder

namespace CriticalEmbedding.Feedback.Neon2TransportPacketAssembly

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2NeumannMeanRefinement
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev tpaMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tpaMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tpaMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] tpaMapNorm tpaMapSeminorm tpaMapSpace

private abbrev tpaMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tpaMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := tpaMapNorm A B
  infer_instance

attribute [local instance 2300] tpaMapOpNorm tpaMapTopology

local notation "Pos" => {r : ℝ // 0 < r}

/-! ## Section 1: Stage-A Universal-Box `sourceProjection` & `linearStrain` `h^2` Jets -/

section UniversalStrainJets

variable {n k : ℕ} {M S τ «ι» P₀ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype τ] [Fintype «ι»]
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

/-- **Pure Stage-A Universal-Box `sourceProjection` Jet**:
Eliminates the late-room `IsCompact K` parameter from `global_transport_sourceProjection_jet` by
consuming `universal_nativeTaylor_lowered_price`! The Stage-A constant `added_univ ≥ 0` depends
ONLY on `(basis, j, S_ord, dDeg, Q, m, M_H, c_pd, M_ξ, χ, cG, G₀, H₀, R₀, R_B, F₀, E₀)` and
scales linearly with the normalized history cap `M_fs ≥ 1`. -/
theorem universal_transport_sourceProjection_jet
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (S_ord dDeg Q m : ℕ) (hmQ : m + 1 ≤ Q)
    (M_H c_pd M_ξ : ℝ) (hc : 0 < c_pd)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (cG G₀ H₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (hR₀ : 0 ≤ R₀) (hRB : 0 ≤ R_B) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) :
    ∃ added_univ : ℝ, 0 ≤ added_univ ∧
      ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (hm : 0 < site.slope)
        (b d obs cut : Pos) (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ b)
        (hobs : (obs : ℝ) ≤ (d : ℝ) ^ 2) (hcut1 : (cut : ℝ) ≤ 1)
        (steps : ℕ) (hReserve : ((d : ℝ) / b) ^ (Q + 1) ≤ ((d : ℝ) / b) ^ steps * (d : ℝ) ^ 2)
        (η : E n → ℝ) (frame : E n → E k →L[ℝ] E (criticalDim n)) (str : E n → E k →L[ℝ] E k)
        (O : Set (E n)) (opO : IsOpen O) (hOtarget : O ⊆ (site.chart i).target) (α : ℝ),
        let «G» := (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart i).symm : E n → M))
        PhysicalShapeRowSource site.slope α «G» frame str O →
        PhysicalSourceRowGeometry j site.slope «G» frame str O O b b (Q + 1) cG G₀ R₀ R_B F₀ E₀ →
        ForcingJet (Q + 1) b O O (site.slope⁻¹ • ShapeResponse.rawHessian «G») H₀ →
        ∀ (K Ω : Set P₀) (T : NativeMaterialBuffer K Ω)
          (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
          (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (z : P₀ → E n) (buf weight : P₀ → ℝ) (p : P₀) (hp : p ∈ K),
          z p ∈ O → buf p = (b : ℝ) →
          (hSymm : (H p).transpose = H p) →
          (hHX : (WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ) →
        ∀ (M_fs : ℝ), 1 ≤ M_fs →
          (∀ u : Fin fs.length, ∀ l : Fin n,
            ((fs.get u p) l).totalDegree ≤ dDeg ∧ polyCutNorm dDeg ((fs.get u p) l) ≤ M_fs) →
        ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
          fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs →
          (∀ u : Fin vs.length, ∀ a, (vs.get u a).totalDegree ≤ dDeg) →
        let U := Fin fs.length × Fin 3
        let capD := n * (dDeg + 1)
        let rows := fun (u : U) a =>
          markedReceiverRow basis j site.slope «G» frame str H ξ (fs.get u.1) dDeg a u.2
        let grade₁ := fun u : U => positiveGrade fs u.1
        let shift₁ := fun u : U => u.2.val
        ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n capD Q))) (ℝ × P₀) n,
          A.mark = globalNativeTaylorMark Q capD T rows z grade₁ buf weight ξ H →
          A.cutoff = χ → A.coordinate = frozenCoordinate →
          A.grade = nativeSlotGrade (n := n) capD Q shift₁ →
          A.powers = nativeSlotPowers (J := U) capD Q →
        ∀ target : primaryCutoffBody (fun y => A.cutoff ((cut : ℝ) • y)) (z p) d ⊆ (site.chart i).target,
        ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((cut : ℝ) • y)) (z p) d ⊆ site.window i,
        let h := (d : ℝ) / buf p
        let B := (A.material site i (h, p) (z p) d cut target window).spatialSite
        let gain := (d : ℝ) ^ 2 * h ^ steps
        have hPos : (phaseImaginaryWeight (H p)).PosDef := by
          have hMem := compactHessXi_subset_omegaHess n hc hHX
          simpa only [omegaHess, mem_ofPred_eq, hessVecToSymMatrix_of_symm (H p) hSymm] using hMem.1
        PositiveForwardMaterial site i j site.slope «G» frame str
          (H p) hSymm hPos (ξ p) vs χ η (cut : ℝ) (z p) d →
        ∀ x ∈ O, ((cut : ℝ) • primaryOffset (z p) d x ∈ tsupport A.cutoff → segment ℝ (z p) x ⊆ O) →
        ∀ u v : E n, ∀ previous : ℝ,
          let cov := covectorChannel false (pulledPrimary (H p) hSymm hPos (ξ p) (z p) d vs)
          let θ := observationCut χ (z p) d cut
          let V₀ := reconstructedPosition j site.slope «G» cov frame str
          (∃ U₀ : Set (E n), IsOpen U₀ ∧ x ∈ U₀ ∧
            ForcingJet m obs U₀ {x}
              (fun y => θ y * (site.slope⁻¹ * incrementsCoordinateMetricVariation «G» V₀ y u v) +
                2 * cutoffStress j θ cov y (j.symm (symmetricSquareProduct (E n) u v)))
              (gain * (previous * ‖u‖ * ‖v‖))) →
          ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧ V ⊆ B.chart.target ∧
            ForcingJet m obs V {x} (B.sourceProjection site.reference site.σ u v)
              (gain * ((previous + M_fs * added_univ) * ‖u‖ * ‖v‖)) := by
  classical
  obtain ⟨S₀, hS₀, hPayS⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet_of_divided_hessian
    (k := k) j (Q + 1) H₀ R₀ R_B F₀ E₀ hH₀ hR₀ hRB hF₀ hE₀
  obtain ⟨F₁, hF₁, hPay⟩ := universal_nativeTaylor_lowered_price (k := k) (M := M) (P := P₀) («ι» := «ι»)
    basis j S_ord dDeg Q (m + 1) hmQ M_H c_pd M_ξ hc χ compactχ smoothχ
    cG G₀ H₀ S₀ hcG hG₀ hH₀ hS₀
  let added_univ : ℝ := (2 * (2 ^ (Q + 1) + 2 ^ Q) + (2 : ℝ) ^ (m + 1)) * H₀ * F₁
  refine ⟨added_univ, by dsimp only [added_univ]; positivity, ?_⟩
  intro site i hm b d obs cut hb1 hdb hobs hcut1 steps hReserve η frame str O opO hOtarget α
    «G» hShape hGeo hHess K Ω T H ξ fs hLen z buf weight p hp hzP hBuf hSymm hHX
    M_fs hMfs hDegNorm vs hSame hDeg U capD rows grade₁ shift₁ A
    hMark hCut hCoord hGrade hPow target window h B gain hPos forward x hx hTravel u v previous
    cov θ V₀ hJoint
  have hSyn := hPayS b hb1 site.slope cG G₀ «G» frame str O O opO Subset.rfl hGeo (by
    intro y hy
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Pi.smul_apply] using
      hHess.budget.2.2 0 (Nat.zero_le _) y hy)
  have hμ1 : site.slope ≤ 1 := (le_abs_self site.slope).trans site.slope_le
  have hMfsNN : 0 ≤ M_fs := zero_le_one.trans hMfs
  let ell : Pos := ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩
  have hPosJet := hPay b site.slope hm hμ1 «G» frame str O O opO Subset.rfl R₀ R_B F₀ E₀
    hGeo hHess hSyn K Ω T H ξ fs hLen z buf weight p hp hzP hSymm hHX M_fs hMfs hDegNorm
    d cut ell hBuf hdb hb1 le_rfl hcut1 vs hSame hDeg
    site i {x} (singleton_subset_iff.mpr hx) A hMark hCut hCoord hGrade hPow target window
    (fun y hy hAct => by rcases mem_singleton_iff.mp hy with rfl; exact hTravel hAct) false
  obtain ⟨U₀, opU₀, hxU₀, hTable⟩ := hJoint
  have hInside : ({x} : Set (E n)) ⊆ O ∩ U₀ := singleton_subset_iff.mpr ⟨hx, hxU₀⟩
  let node := forward.placed.spatialSite
  have hChart : node.chart = B.chart := congrArg site.chart forward.source
  have hFitNode : O ⊆ node.chart.target := by rw [hChart]; exact hOtarget
  have hEqn := fixedGaussian_joint_cutoff_projection node site.reference site.smooth site.scale
    site.slope hm j frame str α O opO hFitNode θ cov
    (observationCut_smooth χ smoothχ (z p) d cut).contDiffOn
    (covectorChannel_smooth false _ (pulledPrimary_smooth (H p) hSymm hPos (ξ p) (z p) d vs)).contDiffOn
    hGeo.frameSmooth hGeo.strengthSmooth
  dsimp only at hEqn
  have hNormRef : (site.scale : ℝ)⁻¹ • (site.reference ∘ (node.chart.symm : E n → M)) = «G» := by
    rw [hChart]; rfl
  rw [hNormRef] at hEqn
  have hOuterEq : (fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y) =
      (fun y => θ y • V₀ y) := by
    funext y; rw [hCut]; rfl
  have hTableRestr : ForcingJet m obs (O ∩ U₀) {x}
      (fun y => θ y * (site.slope⁻¹ * incrementsCoordinateMetricVariation «G» V₀ y u v) +
        2 * cutoffStress j θ cov y (j.symm (symmetricSquareProduct (E n) u v)))
      (gain * (previous * ‖u‖ * ‖v‖)) :=
    ⟨hTable.smooth.mono inter_subset_right, hTable.budget.1.mono inter_subset_right,
      hTable.budget.2.1, fun k hk y hy => hTable.budget.2.2 k hk y hy⟩
  have hJointComb : ForcingJet m obs (O ∩ U₀) {x}
      (fun y => node.sourceProjection site.reference ((site.scale : ℝ) * site.slope) u v y +
        site.slope⁻¹ * incrementsCoordinateMetricVariation «G»
          ((fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y) - node.localReal) y u v)
      (gain * (previous * ‖u‖ * ‖v‖)) := by
    apply ForcingJet.congr (opO.inter opU₀) hInside hTableRestr
    intro y hy
    rw [hOuterEq]
    exact hEqn hShape hGeo.immersion hGeo.normal forward.realField y hy.1 u v
  have hHessLoc : ForcingJet m obs (O ∩ U₀) {x} (site.slope⁻¹ • ShapeResponse.rawHessian «G») H₀ := by
    have hhm : m ≤ Q + 1 := by omega
    have hobsB : (obs : ℝ) ≤ (b : ℝ) :=
      hobs.trans ((pow_le_of_le_one d.property.le (hdb.trans hb1) (by decide)).trans hdb)
    have hCh := hHess.change_width (v := obs) (U' := O ∩ U₀) (Z' := {x}) hhm
      inter_subset_left (hInside.trans inter_subset_left)
    simpa only [max_eq_left ((div_le_one b.property).mpr hobsB), one_pow, one_mul] using hCh
  have hBeq : (A.material site i ((d : ℝ) / (b : ℝ), p) (z p) d cut target window).spatialSite = B := by
    dsimp only [B, h]; rw [hBuf]
  have hBwidth : B.width = d := rfl
  have hBchart : B.chart = site.chart i := rfl
  have hPosRestr : ForcingJet (m + 1) ell (O ∩ U₀) {x}
      (B.localReal - fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y)
      ((M_fs * F₁) * ((d : ℝ) ^ 2 * ((d : ℝ) / b) ^ (Q + 1))) := by
    have h1 := hPosJet.1
    dsimp only at h1
    simp only [Bool.false_eq_true, ↓reduceIte, hBuf] at h1
    rw [hBeq] at h1
    exact ⟨h1.smooth.mono inter_subset_left, h1.budget.1.mono inter_subset_left,
      h1.budget.2.1, fun k hk y hy => h1.budget.2.2 k hk y hy⟩
  have hLowRestr : ForcingJet (m + 1) ell (O ∩ U₀) {x}
      (primaryLowered «G» (B.localReal - fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y))
      (site.slope * ((2 ^ (Q + 1) + 2 ^ Q) * H₀ * ((M_fs * F₁) * ((d : ℝ) ^ 2 * ((d : ℝ) / b) ^ (Q + 1))))) := by
    have h2 := hPosJet.2
    dsimp only at h2
    simp only [Bool.false_eq_true, ↓reduceIte, hBuf] at h2
    rw [hBeq] at h2
    exact ⟨h2.smooth.mono inter_subset_left, h2.budget.1.mono inter_subset_left,
      h2.budget.2.1, fun k hk y hy => h2.budget.2.2 k hk y hy⟩
  have hFin := fixedGaussian_sourceProjection_at_joint_square_reserve B node hChart
    site.reference site.smooth site.scale site.slope hm
    (fun y => A.cutoff ((cut : ℝ) • primaryOffset (z p) d y) • V₀ y) x u v m Q steps b obs
    (by rwa [hBwidth]) hb1 (by rwa [hBwidth]) (O ∩ U₀) (opO.inter opU₀) ⟨hx, hxU₀⟩
    (inter_subset_left.trans hOtarget) (M_fs * F₁) H₀ previous (mul_nonneg hMfsNN hF₁) hH₀
    (by simpa only [hBwidth] using hReserve)
    (by simpa only [hBwidth] using hPosRestr)
    (by simpa only [hBwidth, hBchart] using hLowRestr)
    (by simpa only [hBchart] using hHessLoc)
    (by simpa only [gain, h, hBuf, hBwidth, hBchart] using hJointComb)
  refine ⟨O ∩ U₀, opO.inter opU₀, ⟨hx, hxU₀⟩, inter_subset_left.trans hOtarget, ?_⟩
  have hσEq : (site.scale : ℝ) * site.slope = site.σ := rfl
  have hAddEq : (2 * (2 ^ (Q + 1) + 2 ^ Q) + (2 : ℝ) ^ (m + 1)) * H₀ * (M_fs * F₁) = M_fs * added_univ := by
    dsimp only [added_univ]; ring
  rw [hAddEq] at hFin
  simpa only [gain, h, hBuf, hBwidth, hσEq] using hFin

/-- **Direct Bridge from `sourceProjection` `ForcingJet` to `QuarticComponentJet` on `linearStrain`**:
Turns any `ForcingJet m site.δ` bound on `B.spatialSite.sourceProjection` with gain
`d^2 * (d/b)^S ≤ h^2` directly into the exact `QuarticComponentJet` on `linearStrain` required by
`quarticWeightPrices_stage0_of_native_and_strain` (Band 0) and `stage0MarginPrices_of_native_and_strain`
(Band 1), via `PhysicalSpatialPrimaryBudgets.spatialPrimary_projection_row`! -/
theorem universal_transport_linearStrain_jet
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (B : FixedGaussianMaterial site)
    (m S_ord : ℕ) (buffer : Pos) (E_str : ℝ≥0)
    (hProj : ∀ x ∈ B.body, ∀ u v : E n,
      ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
        ForcingJet m ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩ V {x}
          (B.spatialSite.sourceProjection site.reference site.σ u v)
          (((B.width : ℝ) ^ 2 * ((B.width : ℝ) / buffer) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖)))
    (hRatio : (B.width : ℝ) ^ 2 * ((B.width : ℝ) / buffer) ^ S_ord ≤ site.amplitude ^ (2 : ℝ))
    (b : «ι») (z : E n) (hz : z ∈ site.obs b) (k : ℕ) (hk : k ≤ m) (u v : E n) :
    let price := gaussianProjectionFactor site.atlas site.window site.closed site.inside m *
      E_str * site.amplitude ^ (2 : ℝ)
    let charge := if (site.chart b).symm z ∈ B.chart.symm '' B.body then price else 0
    Nonempty (QuarticComponentJet (fun y => quarticPacketComponent (site.chart b) u v
      (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference (B.onManifold B.nativeReal)) y)
      z k site.δ (charge * (‖u‖ * ‖v‖))) := by
  let gain : ℝ := (B.width : ℝ) ^ 2 * ((B.width : ℝ) / buffer) ^ S_ord
  have hGainPos : 0 < gain :=
    mul_pos (pow_pos B.width.property 2) (pow_pos (div_pos B.width.property buffer.property) S_ord)
  let row : E n → E n → E n → ℝ := fun u' v' y =>
    gain⁻¹ * B.spatialSite.sourceProjection site.reference site.σ u' v' y
  have hExact : ∀ x ∈ B.body, ∀ u' v',
      B.spatialSite.sourceProjection site.reference site.σ u' v' =ᶠ[𝓝 x] (gain • row u' v') := by
    intro x _ u' v'
    refine Filter.EventuallyEq.of_eq (funext fun y => ?_)
    change B.spatialSite.sourceProjection site.reference site.σ u' v' y =
      gain * (gain⁻¹ * B.spatialSite.sourceProjection site.reference site.σ u' v' y)
    rw [← mul_assoc, mul_inv_cancel₀ hGainPos.ne', one_mul]
  have hSmooth : ∀ x ∈ B.body, ∀ u' v', ContDiffAt ℝ m (row u' v') x := by
    intro x hx u' v'
    obtain ⟨V, opV, hxV, hJet⟩ := hProj x hx u' v'
    have hAt : ContDiffAt ℝ m (B.spatialSite.sourceProjection site.reference site.σ u' v') x :=
      hJet.budget.1.contDiffAt (opV.mem_nhds hxV)
    exact hAt.const_smul gain⁻¹
  have hJets : ∀ x ∈ B.body, ∀ r ≤ m, ∀ u' v',
      site.δ ^ r * ‖iteratedFDeriv ℝ r (row u' v') x‖ ≤ (E_str : ℝ) * ‖u'‖ * ‖v'‖ := by
    intro x hx r hr u' v'
    obtain ⟨V, opV, hxV, hJet⟩ := hProj x hx u' v'
    have hAt : ContDiffAt ℝ r (B.spatialSite.sourceProjection site.reference site.σ u' v') x :=
      (hJet.budget.1.contDiffAt (opV.mem_nhds hxV)).of_le (by exact_mod_cast hr)
    have hSc := iteratedFDeriv_const_smul_apply' (a := gain⁻¹) hAt
    have hBound := hJet.budget.2.2 r hr x (mem_singleton x)
    change site.δ ^ r * ‖iteratedFDeriv ℝ r (fun y => gain⁻¹ •
        B.spatialSite.sourceProjection site.reference site.σ u' v' y) x‖ ≤ _
    rw [hSc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGainPos.le)]
    calc
      site.δ ^ r * (gain⁻¹ * ‖iteratedFDeriv ℝ r (B.spatialSite.sourceProjection site.reference site.σ u' v') x‖)
        = gain⁻¹ * (site.δ ^ r * ‖iteratedFDeriv ℝ r (B.spatialSite.sourceProjection site.reference site.σ u' v') x‖) := by ring
      _ ≤ gain⁻¹ * (gain * ((E_str : ℝ) * ‖u'‖ * ‖v'‖)) :=
          mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hGainPos.le)
      _ = (E_str : ℝ) * ‖u'‖ * ‖v'‖ := by rw [← mul_assoc, inv_mul_cancel₀ hGainPos.ne', one_mul]
  exact spatialPrimary_projection_row B m S_ord buffer E_str row hExact hSmooth hJets hRatio b z hz k hk u v

/-- **Pre-State Transport Order & Exponent Reserve (Simultaneously Valid for Band 0 and Band 1)**:
With `b = (33 / 128) * h ^ (e / 2 - e / 640)`, ANY width `d` in the two-band window
`√(h ^ (e + 2 * β)) ≤ d ≤ √(h ^ e)` (covering BOTH Band-0 `d₀ = √(h ^ e)` AND Band-1
`d₁ = √(h ^ (e + 2 * β))`), and cutoff scale `ρ = h ^ par.β`, choosing Stage-A integer orders
`S_ord`, `Q_ord`, and `N_cut` yields ONE Stage-A amplitude cap `cap_exp ≤ 1` under which:
1. `d ≤ b` and `b ≤ 1`,
2. `((d / b) ^ (Q_ord + 1) ≤ (d / b) ^ S_ord * d ^ 2)` (square reserve for `universal_transport_sourceProjection_jet`),
3. `d ^ 2 * (d / b) ^ S_ord ≤ h ^ 2` (exact `spatialPrimary_projection_row` ratio),
4. `ρ ^ (N_cut + 1) ≤ (d / b) ^ S_ord` (cutoff stress matches transport error)! -/
theorem transport_order_exponent_reserve (n stage m : ℕ) (par : PhysicalFeedbackParameters n stage) :
    let e := blockExponent stage
    let S_ord : ℕ := Nat.ceil ((2560 : ℝ) / e) + 1
    let Q_ord : ℕ := S_ord + Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) + m + 2
    let N_cut : ℕ := Nat.ceil (((S_ord : ℝ) * (e / 640 + par.β)) / par.β) + 1
    m + 1 ≤ Q_ord ∧
    ∃ cap_exp : Pos, (cap_exp : ℝ) ≤ 1 ∧
      ∀ (h : ℝ), 0 < h → h ≤ (cap_exp : ℝ) →
      ∀ (d : Pos), Real.sqrt (h ^ (e + 2 * par.β)) ≤ (d : ℝ) → (d : ℝ) ≤ Real.sqrt (h ^ e) →
      ∀ (b : Pos), (b : ℝ) = (33 / 128 : ℝ) * h ^ (e / 2 - e / 640) →
        (d : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) ≤ 1 ∧
        ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord * (d : ℝ) ^ 2 ∧
        (d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord ≤ h ^ (2 : ℝ) ∧
        (h ^ par.β) ^ (N_cut + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord := by
  intro e S_ord Q_ord N_cut
  have hePos : 0 < e := blockExponent_pos stage
  have hβPos : 0 < par.β := par.beta_pos
  have hmQ : m + 1 ≤ Q_ord := by dsimp only [Q_ord]; omega
  -- Elementary cap helper: `C * h ^ α ≤ 1` for `α > 0`
  have mkCap (C α : ℝ) (hα : 0 < α) :
      ∃ c : Pos, (c : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (c : ℝ) → C * h ^ α ≤ 1 := by
    let B : ℝ := max 1 C
    have hB1 : 1 ≤ B := le_max_left 1 C
    have hBpos : 0 < B := zero_lt_one.trans_le hB1
    let cv : ℝ := B⁻¹ ^ (α⁻¹)
    have hcvPos : 0 < cv := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
    have hcv1 : cv ≤ 1 :=
      Real.rpow_le_one (inv_nonneg.mpr hBpos.le) (inv_le_one_of_one_le₀ hB1) (inv_nonneg.mpr hα.le)
    refine ⟨⟨cv, hcvPos⟩, hcv1, fun h hh hle => ?_⟩
    have hPow : h ^ α ≤ B⁻¹ := by
      calc
        h ^ α ≤ cv ^ α := Real.rpow_le_rpow hh.le hle hα.le
        _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [cv]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
        _ = B⁻¹ := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hh.le _)).trans
      ((mul_le_mul_of_nonneg_left hPow hBpos.le).trans_eq (mul_inv_cancel₀ hBpos.ne'))
  obtain ⟨c1, hc1, hC1⟩ := mkCap (128 / 33 : ℝ) (e / 1280) (by positivity)
  refine ⟨hmQ, c1, hc1, fun h hh hle d hdLo hdHi b hb => ?_⟩
  have hh1 : h ≤ 1 := hle.trans hc1
  have hbPos : 0 < (b : ℝ) := b.property
  have hSqrtLe : (d : ℝ) ≤ h ^ (e / 2) := by
    calc
      (d : ℝ) ≤ Real.sqrt (h ^ e) := hdHi
      _ = (h ^ e) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = h ^ (e * (1 / 2)) := (Real.rpow_mul hh.le e (1 / 2)).symm
      _ = h ^ (e / 2) := by congr 1; ring
  have hSqrtGe : h ^ (e / 2 + par.β) ≤ (d : ℝ) := by
    calc
      h ^ (e / 2 + par.β) = h ^ ((e + 2 * par.β) * (1 / 2)) := by congr 1; ring
      _ = (h ^ (e + 2 * par.β)) ^ (1 / 2 : ℝ) := Real.rpow_mul hh.le _ _
      _ = Real.sqrt (h ^ (e + 2 * par.β)) := (Real.sqrt_eq_rpow _).symm
      _ ≤ (d : ℝ) := hdLo
  have hDsqGe : h ^ (e + 2 * par.β) ≤ (d : ℝ) ^ 2 := by
    calc
      h ^ (e + 2 * par.β) = Real.sqrt (h ^ (e + 2 * par.β)) ^ 2 :=
        (Real.sq_sqrt (Real.rpow_nonneg hh.le _)).symm
      _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdLo 2
  have hDsqLe : (d : ℝ) ^ 2 ≤ h ^ e := by
    calc
      (d : ℝ) ^ 2 ≤ Real.sqrt (h ^ e) ^ 2 := pow_le_pow_left₀ d.property.le hdHi 2
      _ = h ^ e := Real.sq_sqrt (Real.rpow_nonneg hh.le _)
  have hDivHi : (d : ℝ) / (b : ℝ) ≤ h ^ (e / 1280) := by
    have hFrac : (d : ℝ) / (b : ℝ) ≤ (128 / 33 : ℝ) * h ^ (e / 640) := by
      rw [hb]
      calc
        (d : ℝ) / ((33 / 128 : ℝ) * h ^ (e / 2 - e / 640))
            ≤ h ^ (e / 2) / ((33 / 128 : ℝ) * h ^ (e / 2 - e / 640)) :=
              div_le_div_of_nonneg_right hSqrtLe (by positivity)
        _ = (128 / 33 : ℝ) * (h ^ (e / 2) / h ^ (e / 2 - e / 640)) := by ring
        _ = (128 / 33 : ℝ) * h ^ (e / 640) := by
            rw [← Real.rpow_sub hh]; congr 2; ring
    have hSplit : h ^ (e / 640) = h ^ (e / 1280) * h ^ (e / 1280) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    calc
      (d : ℝ) / (b : ℝ) ≤ (128 / 33 : ℝ) * h ^ (e / 640) := hFrac
      _ = ((128 / 33 : ℝ) * h ^ (e / 1280)) * h ^ (e / 1280) := by rw [hSplit]; ring
      _ ≤ 1 * h ^ (e / 1280) :=
          mul_le_mul_of_nonneg_right (hC1 h hh hle) (Real.rpow_nonneg hh.le _)
      _ = h ^ (e / 1280) := one_mul _
  have hDivLo : h ^ (e / 640 + par.β) ≤ (d : ℝ) / (b : ℝ) := by
    have hFracLo : (128 / 33 : ℝ) * h ^ (e / 640 + par.β) ≤ (d : ℝ) / (b : ℝ) := by
      rw [hb]
      calc
        (128 / 33 : ℝ) * h ^ (e / 640 + par.β)
            = (128 / 33 : ℝ) * (h ^ (e / 2 + par.β) / h ^ (e / 2 - e / 640)) := by
              rw [← Real.rpow_sub hh]; congr 2; ring
        _ = h ^ (e / 2 + par.β) / ((33 / 128 : ℝ) * h ^ (e / 2 - e / 640)) := by ring
        _ ≤ (d : ℝ) / ((33 / 128 : ℝ) * h ^ (e / 2 - e / 640)) :=
            div_le_div_of_nonneg_right hSqrtGe (by positivity)
    calc
      h ^ (e / 640 + par.β) = 1 * h ^ (e / 640 + par.β) := (one_mul _).symm
      _ ≤ (128 / 33 : ℝ) * h ^ (e / 640 + par.β) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hh.le _)
      _ ≤ (d : ℝ) / (b : ℝ) := hFracLo
  have hdb : (d : ℝ) ≤ (b : ℝ) := by
    have hDiv1 : (d : ℝ) / (b : ℝ) ≤ 1 :=
      hDivHi.trans (Real.rpow_le_one hh.le hh1 (by positivity))
    exact (div_le_one hbPos).mp hDiv1
  have hb1 : (b : ℝ) ≤ 1 := by
    rw [hb]
    have hPow1 : h ^ (e / 2 - e / 640) ≤ 1 := Real.rpow_le_one hh.le hh1 (by linarith)
    calc
      (33 / 128 : ℝ) * h ^ (e / 2 - e / 640) ≤ (33 / 128 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hPow1 (by norm_num)
      _ ≤ 1 := by norm_num
  have hRes : ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord * (d : ℝ) ^ 2 := by
    let diff : ℕ := Q_ord + 1 - S_ord
    have hSplitPow : Q_ord + 1 = S_ord + diff := by dsimp only [diff, Q_ord]; omega
    rw [hSplitPow, pow_add]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg d.property.le hbPos.le) S_ord)
    have hDiffGe : (1280 : ℝ) * (e + 2 * par.β) / e ≤ (diff : ℝ) := by
      have h1 : (1280 : ℝ) * (e + 2 * par.β) / e ≤
          (Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) ≤ diff := by
        dsimp only [diff, Q_ord]; omega
      exact h1.trans (Nat.cast_le.mpr h2)
    have hExpGe : e + 2 * par.β ≤ (diff : ℝ) * (e / 1280) := by
      have hMul := mul_le_mul_of_nonneg_right hDiffGe (show 0 ≤ e / 1280 by positivity)
      calc
        e + 2 * par.β = ((1280 : ℝ) * (e + 2 * par.β) / e) * (e / 1280) := by
          field_simp [hePos.ne']
        _ ≤ (diff : ℝ) * (e / 1280) := hMul
    calc
      ((d : ℝ) / (b : ℝ)) ^ diff
          ≤ (h ^ (e / 1280)) ^ diff :=
            pow_le_pow_left₀ (div_nonneg d.property.le hbPos.le) hDivHi diff
      _ = h ^ ((diff : ℝ) * (e / 1280)) := by
            rw [← Real.rpow_natCast (h ^ (e / 1280)), ← Real.rpow_mul hh.le, mul_comm]
      _ ≤ h ^ (e + 2 * par.β) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpGe
      _ ≤ (d : ℝ) ^ 2 := hDsqGe
  have hRat : (d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord ≤ h ^ (2 : ℝ) := by
    have hDsq1 : (d : ℝ) ^ 2 ≤ 1 := hDsqLe.trans (Real.rpow_le_one hh.le hh1 hePos.le)
    have hSGe : (2560 : ℝ) / e ≤ (S_ord : ℝ) := by
      have h1 : (2560 : ℝ) / e ≤ (Nat.ceil ((2560 : ℝ) / e) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ((2560 : ℝ) / e) ≤ S_ord := by dsimp only [S_ord]; omega
      exact h1.trans (Nat.cast_le.mpr h2)
    have hExp2 : (2 : ℝ) ≤ (S_ord : ℝ) * (e / 1280) := by
      have hMul := mul_le_mul_of_nonneg_right hSGe (show 0 ≤ e / 1280 by positivity)
      calc
        (2 : ℝ) = ((2560 : ℝ) / e) * (e / 1280) := by field_simp [hePos.ne']; ring
        _ ≤ (S_ord : ℝ) * (e / 1280) := hMul
    have hPowS : ((d : ℝ) / (b : ℝ)) ^ S_ord ≤ h ^ (2 : ℝ) := by
      calc
        ((d : ℝ) / (b : ℝ)) ^ S_ord
            ≤ (h ^ (e / 1280)) ^ S_ord :=
              pow_le_pow_left₀ (div_nonneg d.property.le hbPos.le) hDivHi S_ord
        _ = h ^ ((S_ord : ℝ) * (e / 1280)) := by
              rw [← Real.rpow_natCast (h ^ (e / 1280)), ← Real.rpow_mul hh.le, mul_comm]
        _ ≤ h ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExp2
    exact (mul_le_of_le_one_left (pow_nonneg (div_nonneg d.property.le hbPos.le) S_ord) hDsq1).trans hPowS
  have hCut : (h ^ par.β) ^ (N_cut + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord := by
    have hNGe : ((S_ord : ℝ) * (e / 640 + par.β)) / par.β ≤ ((N_cut + 1 : ℕ) : ℝ) := by
      have h1 : ((S_ord : ℝ) * (e / 640 + par.β)) / par.β ≤
          (Nat.ceil (((S_ord : ℝ) * (e / 640 + par.β)) / par.β) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (((S_ord : ℝ) * (e / 640 + par.β)) / par.β) ≤ N_cut + 1 := by
        dsimp only [N_cut]; omega
      exact h1.trans (Nat.cast_le.mpr h2)
    have hExpCut : (S_ord : ℝ) * (e / 640 + par.β) ≤ ((N_cut + 1 : ℕ) : ℝ) * par.β := by
      have hMul := mul_le_mul_of_nonneg_right hNGe hβPos.le
      rwa [div_mul_cancel₀ _ hβPos.ne'] at hMul
    calc
      (h ^ par.β) ^ (N_cut + 1)
          = h ^ (((N_cut + 1 : ℕ) : ℝ) * par.β) := by
            rw [← Real.rpow_natCast (h ^ par.β), ← Real.rpow_mul hh.le, mul_comm]
      _ ≤ h ^ ((S_ord : ℝ) * (e / 640 + par.β)) :=
            Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpCut
      _ = (h ^ (e / 640 + par.β)) ^ S_ord := by
            rw [← Real.rpow_natCast (h ^ (e / 640 + par.β)), ← Real.rpow_mul hh.le, mul_comm]
      _ ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord :=
            pow_le_pow_left₀ (Real.rpow_nonneg hh.le _) hDivLo S_ord
  exact ⟨hdb, hb1, hRes, hRat, hCut⟩

end UniversalStrainJets

/-! ## Section 2: Pointwise Gaussian Envelope Schwartz Decay & Injective Single-Letter Support -/

section GaussianAttenuation

local notation "oneWidth" => (⟨1, one_pos⟩ : Pos)

/-- The isotropic Gaussian envelope `y ↦ exp(-(1/2) * ‖y‖^2)` as a `SchwartzMap (E n) ℝ`. -/
def transportGaussianEnvelopeSchwartz (n : ℕ) : SchwartzMap (E n) ℝ :=
  GaussianPrimary.polynomialGaussian
    (fun _ : E n => (1 : ℝ))
    (fun y : E n => (1 / 2 : ℝ) * inner ℝ y y)
    (Function.HasTemperateGrowth.const (1 : ℝ))
    ((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).mul
      ((innerSL ℝ).bilinear_hasTemperateGrowth
        (ContinuousLinearMap.id ℝ (E n)).hasTemperateGrowth
        (ContinuousLinearMap.id ℝ (E n)).hasTemperateGrowth))
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y => by rw [real_inner_self_eq_norm_sq])

theorem transportGaussianEnvelopeSchwartz_apply (n : ℕ) (y : E n) :
    transportGaussianEnvelopeSchwartz n y = GaussianPrimary.envelope y := by
  change (1 : ℝ) * Real.exp (-((1 / 2 : ℝ) * inner ℝ y y)) = Real.exp ((-(1 / 2 : ℝ)) * ‖y‖ ^ 2)
  rw [one_mul, real_inner_self_eq_norm_sq]
  congr 1
  ring

/-- Arbitrary polynomial-moment decay `(1 + ‖y‖) ^ P` of all derivatives `l ≤ L` of
`GaussianPrimary.envelope` on `E n`. -/
theorem transport_gaussian_envelope_decay (n P L : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ l ≤ L, ∀ y : E n,
        (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ l (GaussianPrimary.envelope (n := n)) y‖ ≤ C := by
  let g : SchwartzMap (E n) ℝ := transportGaussianEnvelopeSchwartz n
  have hg_eq : (g : E n → ℝ) = GaussianPrimary.envelope :=
    funext (transportGaussianEnvelopeSchwartz_apply n)
  let C : ℝ := 1 + (2 : ℝ) ^ P *
    ∑ l ∈ Finset.range (L + 1), (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (L + 1),
      (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g) :=
    Finset.sum_nonneg fun l _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun l hl y => ?_⟩
  have h1p : (1 + ‖y‖) ^ P ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) := by
    by_cases hy : ‖y‖ ≤ 1
    · calc
        (1 + ‖y‖) ^ P ≤ (2 : ℝ) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = (2 : ℝ) ^ P * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) P)) (by positivity)
    · push Not at hy
      calc
        (1 + ‖y‖) ^ P ≤ (2 * ‖y‖) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = (2 : ℝ) ^ P * ‖y‖ ^ P := mul_pow 2 ‖y‖ P
        _ ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have h0 : ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖ ≤ SchwartzMap.seminorm ℝ 0 l g := by
    simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 l g y
  have hP : ‖y‖ ^ P * ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖ ≤ SchwartzMap.seminorm ℝ P l g :=
    SchwartzMap.le_seminorm ℝ P l g y
  have hmem : l ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
  have hle_sum : SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g ≤
      ∑ j ∈ Finset.range (L + 1), (SchwartzMap.seminorm ℝ 0 j g + SchwartzMap.seminorm ℝ P j g) :=
    Finset.single_le_sum (fun j _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hmem
  rw [← hg_eq]
  calc
    (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖
        ≤ ((2 : ℝ) ^ P * (1 + ‖y‖ ^ P)) * ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖ :=
          mul_le_mul_of_nonneg_right h1p (norm_nonneg _)
    _ = (2 : ℝ) ^ P * (‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖ +
          ‖y‖ ^ P * ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖) := by ring
    _ ≤ (2 : ℝ) ^ P * (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 hP) (by positivity)
    _ ≤ (2 : ℝ) ^ P * ∑ j ∈ Finset.range (L + 1),
          (SchwartzMap.seminorm ℝ 0 j g + SchwartzMap.seminorm ℝ P j g) :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
    _ ≤ C := by dsimp only [C]; linarith

/-- Pointwise attenuated `ForcingJet` for `GaussianPrimary.envelope` at width `1` on singleton `{y}`:
`(1 + ‖y‖)^P` decays the jet budget cleanly! -/
theorem gaussian_envelope_forcingJet_at_offset (n P L : ℕ) :
    ∃ C_env : ℝ, 0 < C_env ∧
      ∀ y : E n, ForcingJet L oneWidth univ {y} (GaussianPrimary.envelope (n := n))
        (C_env / (1 + ‖y‖) ^ P) := by
  obtain ⟨C_env, hCpos, hDec⟩ := transport_gaussian_envelope_decay n P L
  refine ⟨C_env, hCpos, fun y => ?_⟩
  have hDenPos : 0 < (1 + ‖y‖) ^ P := pow_pos (by positivity) P
  refine ⟨GaussianPrimary.envelope_smooth.contDiffOn,
    GaussianPrimary.envelope_smooth.contDiffOn.of_le (by simp),
    div_nonneg hCpos.le hDenPos.le, fun k hk x hx => ?_⟩
  rcases mem_singleton_iff.mp hx with rfl
  change (1 : ℝ) ^ k * ‖iteratedFDeriv ℝ k (GaussianPrimary.envelope (n := n)) x‖ ≤
    C_env / (1 + ‖x‖) ^ P
  rw [one_pow, one_mul, le_div_iff₀ hDenPos, mul_comm]
  exact hDec k hk x

/-- Pointwise attenuated `ForcingJet` for the scaled Gaussian envelope
`x ↦ GaussianPrimary.envelope (GaussianPrimary.offset c d x)` at physical scale `d` on singleton
`{z}`, decaying by `(1 + dist z c / d) ^ (-P)`! -/
theorem gaussian_scaled_envelope_attenuated_jet (n P L : ℕ) :
    ∃ C_env : ℝ, 0 < C_env ∧
      ∀ (c : E n) (d : Pos) (O : Set (E n)) (z : E n),
        ForcingJet L d O {z} (fun x => GaussianPrimary.envelope (GaussianPrimary.offset c (d : ℝ) x))
          (C_env / (1 + dist z c / (d : ℝ)) ^ P) := by
  obtain ⟨C_env, hCpos, hDec⟩ := transport_gaussian_envelope_decay n P L
  refine ⟨C_env, hCpos, fun c d O z => ?_⟩
  have hdPos : 0 < (d : ℝ) := d.property
  have hAff : ContDiff ℝ ∞ (GaussianPrimary.offset c (d : ℝ)) :=
    (contDiff_id.sub contDiff_const).const_smul (d : ℝ)⁻¹
  have hSm : ContDiff ℝ ∞ (fun x => GaussianPrimary.envelope (GaussianPrimary.offset c (d : ℝ) x)) :=
    GaussianPrimary.envelope_smooth.comp hAff
  have hNormOff : ‖GaussianPrimary.offset c (d : ℝ) z‖ = dist z c / (d : ℝ) := by
    rw [GaussianPrimary.offset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdPos.le),
      ← dist_eq_norm, div_eq_inv_mul]
  have hDenPos : 0 < (1 + dist z c / (d : ℝ)) ^ P := pow_pos (by positivity) P
  refine ⟨hSm.contDiffOn, hSm.contDiffOn.of_le (by simp),
    div_nonneg hCpos.le hDenPos.le, fun k hk x hx => ?_⟩
  rcases mem_singleton_iff.mp hx with rfl
  have hFunEq : (fun y : E n => GaussianPrimary.envelope (GaussianPrimary.offset c (d : ℝ) y)) =
      (fun y : E n => GaussianPrimary.envelope ((-(d : ℝ)⁻¹ • c) + (d : ℝ)⁻¹ • y)) := by
    funext y
    congr 1
    rw [GaussianPrimary.offset, smul_sub, sub_eq_add_neg, add_comm, ← neg_smul]
  have hAffJet := affine_material_source_jet isOpen_univ k
    (GaussianPrimary.envelope_smooth.contDiffOn.of_le (by simp))
    (-(d : ℝ)⁻¹ • c) (d : ℝ)⁻¹ x (mem_univ _)
  have hArgEq : (-(d : ℝ)⁻¹ • c) + (d : ℝ)⁻¹ • x = GaussianPrimary.offset c (d : ℝ) x := by
    rw [GaussianPrimary.offset, smul_sub, sub_eq_add_neg, add_comm, ← neg_smul]
  rw [hFunEq, hAffJet, hArgEq, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hdPos.le) k)]
  have hCancel : (d : ℝ) ^ k * ((d : ℝ)⁻¹ ^ k *
      ‖iteratedFDeriv ℝ k (GaussianPrimary.envelope (n := n)) (GaussianPrimary.offset c (d : ℝ) x)‖) =
      ‖iteratedFDeriv ℝ k (GaussianPrimary.envelope (n := n)) (GaussianPrimary.offset c (d : ℝ) x)‖ := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hdPos.ne', one_pow, one_mul]
  rw [hCancel, le_div_iff₀ hDenPos, mul_comm, ← hNormOff]
  exact hDec k hk (GaussianPrimary.offset c (d : ℝ) x)

/-- Pointwise attenuated `ForcingJet` for `GaussianPrimary.positionAmplitude a c d` on `{z}`:
combines `gaussian_envelope_forcingJet_at_offset`, `ForcingJet.product`, and
`gaussianPrimary_positionAmplitude_slow`! -/
theorem gaussian_positionAmplitude_attenuated_jet (n P L : ℕ) :
    ∃ C_env : ℝ, 0 < C_env ∧
      ∀ (c : E n) (d : Pos) (a : E n → E (criticalDim n)) (U Q : Set (E n)) (z : E n),
        IsOpen Q → MapsTo (GaussianPrimary.offset c (d : ℝ)) U Q → z ∈ U →
        ∀ M_a : ℝ,
        ForcingJet L oneWidth Q {GaussianPrimary.offset c (d : ℝ) z} a M_a →
        ForcingJet L d U {z} (GaussianPrimary.positionAmplitude a c (d : ℝ))
          ((d : ℝ) ^ 2 * ((2 : ℝ) ^ L * (C_env / (1 + dist z c / (d : ℝ)) ^ P) * M_a)) := by
  obtain ⟨C_env, hCpos, hEnv⟩ := gaussian_envelope_forcingJet_at_offset n P L
  refine ⟨C_env, hCpos, fun c d a U Q z opQ hMaps hzU M_a hA => ?_⟩
  have hOffZ : GaussianPrimary.offset c (d : ℝ) z ∈ Q := hMaps hzU
  have hNormOff : ‖GaussianPrimary.offset c (d : ℝ) z‖ = dist z c / (d : ℝ) := by
    rw [GaussianPrimary.offset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le),
      ← dist_eq_norm, div_eq_inv_mul]
  have hEnvQ : ForcingJet L oneWidth Q {GaussianPrimary.offset c (d : ℝ) z}
      (GaussianPrimary.envelope (n := n)) (C_env / (1 + dist z c / (d : ℝ)) ^ P) := by
    rw [← hNormOff]
    have hE0 := hEnv (GaussianPrimary.offset c (d : ℝ) z)
    exact ⟨hE0.smooth.mono (subset_univ Q), hE0.budget.1.mono (subset_univ Q), hE0.budget.2⟩
  have hProd := ForcingJet.product opQ (singleton_subset_iff.mpr hOffZ) hEnvQ hA
  have hImg : GaussianPrimary.offset c (d : ℝ) '' {z} = {GaussianPrimary.offset c (d : ℝ) z} :=
    Set.image_singleton
  rw [← hImg] at hProd
  exact gaussianPrimary_positionAmplitude_slow L d c a U Q {z} opQ hMaps
    (singleton_subset_iff.mpr hzU) _ hProd

/-- **Injective Single-Letter Support Cardinality (`≤ 1`)**:
When every primary mode `a : ι` carries a distinct single-letter label `Finsupp.single (keyOf a) 1`,
the filter `{a | key ∈ (label a).support}` has cardinality at most `1` — ZERO `h ^ (-2*n*β)`
overlap blowup! -/
theorem single_letter_filter_card_le_one {«ι» Key : Type*} [Fintype «ι»] [DecidableEq Key]
    (keyOf : «ι» → Key) (hInj : Function.Injective keyOf)
    (label : «ι» → Key →₀ ℤ) (hLab : ∀ a, label a = Finsupp.single (keyOf a) 1) (key : Key) :
    (Finset.univ.filter (fun a : «ι» => key ∈ (label a).support)).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  have ha' : key ∈ (Finsupp.single (keyOf a) (1 : ℤ)).support := by
    rw [← hLab a]; exact (Finset.mem_filter.mp ha).2
  have hb' : key ∈ (Finsupp.single (keyOf b) (1 : ℤ)).support := by
    rw [← hLab b]; exact (Finset.mem_filter.mp hb).2
  have hka : key = keyOf a := by simpa [Finsupp.support_single] using ha'
  have hkb : key = keyOf b := by simpa [Finsupp.support_single] using hb'
  exact hInj (hka.symm.trans hkb)

/-- **Zero-Overlap Single-Letter Attenuated Sum Bound**:
For any injective single-letter primary label, the attenuated sum over
`Finset.univ.filter (fun a => key ∈ (label a).support)` inherits the exact per-mode bound `B`
with factor `1` (ZERO overlap penalty!). -/
theorem single_letter_attenuated_sum_le {«ι» Key : Type*} [Fintype «ι»] [DecidableEq Key]
    (keyOf : «ι» → Key) (hInj : Function.Injective keyOf)
    (label : «ι» → Key →₀ ℤ) (hLab : ∀ a, label a = Finsupp.single (keyOf a) 1)
    (key : Key) (w B : ℝ) (hB : 0 ≤ B) (fee : «ι» → ℝ)
    (hEach : ∀ a : «ι», key ∈ (label a).support → w * fee a ≤ B) :
    w * (∑ a ∈ Finset.univ.filter (fun a : «ι» => key ∈ (label a).support), fee a) ≤ B := by
  classical
  let S := Finset.univ.filter (fun a : «ι» => key ∈ (label a).support)
  have hCard : S.card ≤ 1 := single_letter_filter_card_le_one keyOf hInj label hLab key
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hCard with h0 | h1
  · have hEmpty : S = ∅ := Finset.card_eq_zero.mp h0
    change w * ∑ a ∈ S, fee a ≤ B
    rw [hEmpty, Finset.sum_empty, mul_zero]
    exact hB
  · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp h1
    have haMem : a ∈ S := haEq ▸ Finset.mem_singleton_self a
    change w * ∑ a ∈ S, fee a ≤ B
    rw [haEq, Finset.sum_singleton]
    exact hEach a (Finset.mem_filter.mp haMem).2

end GaussianAttenuation

/-! ## Section 3: Continuum Neumann Transport & Discrete-to-Continuum Quadrature Cap -/

section NeumannAndQuadratureCap

/-- **Unified Stage-A Neumann + Quadrature Amplitude Cap**:
For ANY Stage-A target exponent `α_tgt > 0` (e.g., `α_tgt = 9 / 4` for Band 0 and
`α_tgt = 9 / 4 + 4 * e` for Band 1!), dimension ceiling `D_max`, sub-ball constant `0 < c_sub ≤ 1/2`,
and Stage-A constants `C_R, C_S, B₀, M_quad, A_q, E_q ≥ 0`, yields ONE Stage-A amplitude cap
`cap_nq ≤ 1` under which ALL FOUR conditions hold simultaneously for all `0 < h ≤ cap_nq`,
`d ≤ √(h ^ e)`, `b = (33 / 128) * h ^ (e / 2 - e / 640)`, and `ρ_sub = c_sub * h ^ γ`:
1. `C_R * C_S * (d / b) ≤ 1 / 2` (exact contraction for `neumann_depth0_transport_mean_solve`),
2. `(C_R * C_S * (d / b)) ^ K_neu * B₀ ≤ (1 / 2) * h ^ α_tgt` (Neumann residual),
3. `A_q * M_quad * ρ_sub ^ (P_tgt + 1) + E_q * M_quad * (h ^ par.β) ^ N_sp ≤ (1 / 2) * h ^ α_tgt`
   (rescaled joint angular-spatial quadrature error),
4. `∀ d_dim ≤ D_max, c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ d_dim` (sub-ball measure floor)! -/
theorem transport_neumann_and_quadrature_cap
    (n stage D_max : ℕ) (par : PhysicalFeedbackParameters n stage)
    (α_tgt c_sub C_R C_S B₀ M_quad A_q E_q : ℝ)
    (hα : 0 < α_tgt) (hcPos : 0 < c_sub) (hcHalf : c_sub ≤ 1 / 2)
    (hCR : 0 ≤ C_R) (hCS : 0 ≤ C_S) (hB₀ : 0 ≤ B₀) (hMq : 0 ≤ M_quad)
    (hAq : 0 ≤ A_q) (hEq : 0 ≤ E_q) :
    let e := blockExponent stage
    let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
    let K_neu : ℕ := Nat.ceil (α_tgt / (e / 1280)) + 1
    let P_tgt : ℕ := Nat.ceil (α_tgt / γ) + 1
    let N_sp : ℕ := Nat.ceil (α_tgt / par.β) + 1
    1 ≤ K_neu ∧
    ∃ cap_nq : Pos, (cap_nq : ℝ) ≤ 1 ∧
      ∀ (h : ℝ), 0 < h → h ≤ (cap_nq : ℝ) →
      ∀ (d : Pos), (d : ℝ) ≤ Real.sqrt (h ^ e) →
      ∀ (b : Pos), (b : ℝ) = (33 / 128 : ℝ) * h ^ (e / 2 - e / 640) →
        let ρ_sub : ℝ := c_sub * h ^ γ
        C_R * C_S * ((d : ℝ) / (b : ℝ)) ≤ 1 / 2 ∧
        (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu * B₀ ≤ (1 / 2 : ℝ) * h ^ α_tgt ∧
        A_q * M_quad * ρ_sub ^ (P_tgt + 1) + E_q * M_quad * (h ^ par.β) ^ N_sp ≤
          (1 / 2 : ℝ) * h ^ α_tgt ∧
        ∀ d_dim ≤ D_max, c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ d_dim := by
  intro e γ K_neu P_tgt N_sp
  have hePos : 0 < e := blockExponent_pos stage
  have hβPos : 0 < par.β := par.beta_pos
  have hγPos : 0 < γ := by dsimp only [γ]; positivity
  have hK1 : 1 ≤ K_neu := by dsimp only [K_neu]; omega
  -- Elementary cap helper: `C * h ^ α ≤ 1` for `α > 0`
  have mkCap (C α : ℝ) (hαPos : 0 < α) :
      ∃ c : Pos, (c : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (c : ℝ) → C * h ^ α ≤ 1 := by
    let B : ℝ := max 1 C
    have hB1 : 1 ≤ B := le_max_left 1 C
    have hBpos : 0 < B := zero_lt_one.trans_le hB1
    let cv : ℝ := B⁻¹ ^ (α⁻¹)
    have hcvPos : 0 < cv := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
    have hcv1 : cv ≤ 1 :=
      Real.rpow_le_one (inv_nonneg.mpr hBpos.le) (inv_le_one_of_one_le₀ hB1) (inv_nonneg.mpr hαPos.le)
    refine ⟨⟨cv, hcvPos⟩, hcv1, fun h hh hle => ?_⟩
    have hPow : h ^ α ≤ B⁻¹ := by
      calc
        h ^ α ≤ cv ^ α := Real.rpow_le_rpow hh.le hle hαPos.le
        _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [cv]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
        _ = B⁻¹ := by rw [inv_mul_cancel₀ hαPos.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hh.le _)).trans
      ((mul_le_mul_of_nonneg_left hPow hBpos.le).trans_eq (mul_inv_cancel₀ hBpos.ne'))
  obtain ⟨c1, hc1, hC1⟩ := mkCap ((128 / 33 : ℝ) * max 1 (C_R * C_S)) (e / 1280) (by positivity)
  obtain ⟨c2, hc2, hC2⟩ := mkCap (2 : ℝ) (e / 1280) (by positivity)
  obtain ⟨c3, hc3, hC3⟩ := mkCap (2 * B₀) (e / 1280) (by positivity)
  obtain ⟨c4, hc4, hC4⟩ := mkCap (4 * (A_q * M_quad)) γ hγPos
  obtain ⟨c5, hc5, hC5⟩ := mkCap (4 * (E_q * M_quad)) par.β hβPos
  let capV : ℝ := min (min (min (min (c1 : ℝ) (c2 : ℝ)) (c3 : ℝ)) (c4 : ℝ)) (c5 : ℝ)
  have hCapPos : 0 < capV := by
    dsimp only [capV]
    exact lt_min (lt_min (lt_min (lt_min c1.property c2.property) c3.property) c4.property) c5.property
  have hCapLe1 : capV ≤ 1 :=
    ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)).trans hc1
  refine ⟨hK1, ⟨capV, hCapPos⟩, hCapLe1, ?_⟩
  intro h hh hle d hdHi b hb ρ_sub
  have hle1 : h ≤ (c1 : ℝ) := hle.trans ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hle2 : h ≤ (c2 : ℝ) := hle.trans ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hle3 : h ≤ (c3 : ℝ) := hle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hle4 : h ≤ (c4 : ℝ) := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle5 : h ≤ (c5 : ℝ) := hle.trans (min_le_right _ _)
  have hh1 : h ≤ 1 := hle.trans hCapLe1
  have hSqrtLe : (d : ℝ) ≤ h ^ (e / 2) := by
    calc
      (d : ℝ) ≤ Real.sqrt (h ^ e) := hdHi
      _ = (h ^ e) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = h ^ (e * (1 / 2)) := (Real.rpow_mul hh.le e (1 / 2)).symm
      _ = h ^ (e / 2) := by congr 1; ring
  have hFrac : (d : ℝ) / (b : ℝ) ≤ (128 / 33 : ℝ) * h ^ (e / 640) := by
    rw [hb]
    calc
      (d : ℝ) / ((33 / 128 : ℝ) * h ^ (e / 2 - e / 640))
          ≤ h ^ (e / 2) / ((33 / 128 : ℝ) * h ^ (e / 2 - e / 640)) :=
            div_le_div_of_nonneg_right hSqrtLe (by positivity)
      _ = (128 / 33 : ℝ) * (h ^ (e / 2) / h ^ (e / 2 - e / 640)) := by ring
      _ = (128 / 33 : ℝ) * h ^ (e / 640) := by
          rw [← Real.rpow_sub hh]; congr 2; ring
  have hThetaLe : C_R * C_S * ((d : ℝ) / (b : ℝ)) ≤ h ^ (e / 1280) := by
    have hSplit : h ^ (e / 640) = h ^ (e / 1280) * h ^ (e / 1280) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hM1 := hC1 h hh hle1
    calc
      C_R * C_S * ((d : ℝ) / (b : ℝ))
          ≤ max 1 (C_R * C_S) * ((128 / 33 : ℝ) * h ^ (e / 640)) :=
            mul_le_mul (le_max_right 1 _) hFrac (div_nonneg d.property.le b.property.le) (by positivity)
      _ = ((128 / 33 : ℝ) * max 1 (C_R * C_S) * h ^ (e / 1280)) * h ^ (e / 1280) := by
            rw [hSplit]; ring
      _ ≤ 1 * h ^ (e / 1280) :=
            mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg hh.le _)
      _ = h ^ (e / 1280) := one_mul _
  have hContr : C_R * C_S * ((d : ℝ) / (b : ℝ)) ≤ 1 / 2 := by
    have hM2 := hC2 h hh hle2
    linarith
  have hNeuRes : (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu * B₀ ≤ (1 / 2 : ℝ) * h ^ α_tgt := by
    have hKGe : α_tgt / (e / 1280) + 1 ≤ (K_neu : ℝ) := by
      dsimp only [K_neu]; push_cast
      linarith [Nat.le_ceil (α_tgt / (e / 1280))]
    have hExpK : α_tgt + e / 1280 ≤ (K_neu : ℝ) * (e / 1280) := by
      have hMul := mul_le_mul_of_nonneg_right hKGe (show 0 ≤ e / 1280 by positivity)
      calc
        α_tgt + e / 1280 = (α_tgt / (e / 1280) + 1) * (e / 1280) := by
          field_simp [hePos.ne']
        _ ≤ (K_neu : ℝ) * (e / 1280) := hMul
    have hPowK : (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu ≤ h ^ α_tgt * h ^ (e / 1280) := by
      calc
        (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu
            ≤ (h ^ (e / 1280)) ^ K_neu :=
              pow_le_pow_left₀ (mul_nonneg (mul_nonneg hCR hCS) (div_nonneg d.property.le b.property.le)) hThetaLe K_neu
        _ = h ^ ((K_neu : ℝ) * (e / 1280)) := by
              rw [← Real.rpow_natCast (h ^ (e / 1280)), ← Real.rpow_mul hh.le, mul_comm]
        _ ≤ h ^ (α_tgt + e / 1280) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpK
        _ = h ^ α_tgt * h ^ (e / 1280) := Real.rpow_add hh α_tgt (e / 1280)
    have hM3 := hC3 h hh hle3
    calc
      (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu * B₀
          ≤ (h ^ α_tgt * h ^ (e / 1280)) * B₀ := mul_le_mul_of_nonneg_right hPowK hB₀
      _ = (1 / 2 : ℝ) * ((2 * B₀ * h ^ (e / 1280)) * h ^ α_tgt) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 * h ^ α_tgt) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM3 (Real.rpow_nonneg hh.le _)) (by norm_num)
      _ = (1 / 2 : ℝ) * h ^ α_tgt := by ring
  have hQuadRes :
      A_q * M_quad * ρ_sub ^ (P_tgt + 1) + E_q * M_quad * (h ^ par.β) ^ N_sp ≤
        (1 / 2 : ℝ) * h ^ α_tgt := by
    have hTermA : A_q * M_quad * ρ_sub ^ (P_tgt + 1) ≤ (1 / 4 : ℝ) * h ^ α_tgt := by
      have hc1Le : c_sub ≤ 1 := hcHalf.trans (by norm_num)
      have hcPow : c_sub ^ (P_tgt + 1) ≤ 1 := pow_le_one₀ hcPos.le hc1Le
      have hPGe : α_tgt / γ + 1 ≤ ((P_tgt + 1 : ℕ) : ℝ) := by
        dsimp only [P_tgt]; push_cast
        linarith [Nat.le_ceil (α_tgt / γ)]
      have hExpP : α_tgt + γ ≤ ((P_tgt + 1 : ℕ) : ℝ) * γ := by
        have hMul := mul_le_mul_of_nonneg_right hPGe hγPos.le
        calc
          α_tgt + γ = (α_tgt / γ + 1) * γ := by field_simp [hγPos.ne']
          _ ≤ ((P_tgt + 1 : ℕ) : ℝ) * γ := hMul
      have hρPow : ρ_sub ^ (P_tgt + 1) ≤ h ^ α_tgt * h ^ γ := by
        calc
          ρ_sub ^ (P_tgt + 1)
              = c_sub ^ (P_tgt + 1) * (h ^ γ) ^ (P_tgt + 1) := mul_pow _ _ _
          _ ≤ 1 * (h ^ γ) ^ (P_tgt + 1) :=
                mul_le_mul_of_nonneg_right hcPow (pow_nonneg (Real.rpow_nonneg hh.le _) _)
          _ = h ^ (((P_tgt + 1 : ℕ) : ℝ) * γ) := by
                rw [one_mul, ← Real.rpow_natCast (h ^ γ), ← Real.rpow_mul hh.le, mul_comm]
          _ ≤ h ^ (α_tgt + γ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpP
          _ = h ^ α_tgt * h ^ γ := Real.rpow_add hh α_tgt γ
      have hM4 := hC4 h hh hle4
      calc
        A_q * M_quad * ρ_sub ^ (P_tgt + 1)
            ≤ A_q * M_quad * (h ^ α_tgt * h ^ γ) :=
              mul_le_mul_of_nonneg_left hρPow (mul_nonneg hAq hMq)
        _ = (1 / 4 : ℝ) * ((4 * (A_q * M_quad) * h ^ γ) * h ^ α_tgt) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 * h ^ α_tgt) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM4 (Real.rpow_nonneg hh.le _)) (by norm_num)
        _ = (1 / 4 : ℝ) * h ^ α_tgt := by ring
    have hTermE : E_q * M_quad * (h ^ par.β) ^ N_sp ≤ (1 / 4 : ℝ) * h ^ α_tgt := by
      have hNGe : α_tgt / par.β + 1 ≤ (N_sp : ℝ) := by
        dsimp only [N_sp]; push_cast
        linarith [Nat.le_ceil (α_tgt / par.β)]
      have hExpN : α_tgt + par.β ≤ (N_sp : ℝ) * par.β := by
        have hMul := mul_le_mul_of_nonneg_right hNGe hβPos.le
        calc
          α_tgt + par.β = (α_tgt / par.β + 1) * par.β := by field_simp [hβPos.ne']
          _ ≤ (N_sp : ℝ) * par.β := hMul
      have hβPow : (h ^ par.β) ^ N_sp ≤ h ^ α_tgt * h ^ par.β := by
        calc
          (h ^ par.β) ^ N_sp
              = h ^ ((N_sp : ℝ) * par.β) := by
                rw [← Real.rpow_natCast (h ^ par.β), ← Real.rpow_mul hh.le, mul_comm]
          _ ≤ h ^ (α_tgt + par.β) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpN
          _ = h ^ α_tgt * h ^ par.β := Real.rpow_add hh α_tgt par.β
      have hM5 := hC5 h hh hle5
      calc
        E_q * M_quad * (h ^ par.β) ^ N_sp
            ≤ E_q * M_quad * (h ^ α_tgt * h ^ par.β) :=
              mul_le_mul_of_nonneg_left hβPow (mul_nonneg hEq hMq)
        _ = (1 / 4 : ℝ) * ((4 * (E_q * M_quad) * h ^ par.β) * h ^ α_tgt) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 * h ^ α_tgt) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM5 (Real.rpow_nonneg hh.le _)) (by norm_num)
        _ = (1 / 4 : ℝ) * h ^ α_tgt := by ring
    linarith
  have hSubFloor : ∀ d_dim ≤ D_max, c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ d_dim :=
    (subBall_exponent_reserve par D_max hcPos hcHalf hh hh1).2.2.2.2
  exact ⟨hContr, hNeuRes, hQuadRes, hSubFloor⟩

/-- **General-Ratio Continuum Neumann + Joint Angular-Spatial Quadrature Cap**:
Identical to `transport_neumann_and_quadrature_cap` for ANY wavelength-to-width ratio
`(d : ℝ) / (b : ℝ) ≤ C_rat * h ^ θ_exp` (`C_rat > 0`, `θ_exp > 0`), simultaneously covering:
- **Band 0**: `d = d₀`, `b = (33/128) * h^(e/2 - e/640)`, `C_rat = 128/33`, `θ_exp = e/640`, and
- **Band 1**: `d = d₁ = √(h^(e + 2*β))`, `b = d₀ = √(h^e)`, `C_rat = 1`, `θ_exp = par.β`! -/
theorem transport_neumann_and_quadrature_cap_any_ratio
    (n stage D_max : ℕ) (par : PhysicalFeedbackParameters n stage)
    (C_rat θ_exp α_tgt c_sub C_R C_S B₀ M_quad A_q E_q : ℝ)
    (_hCrat : 0 < C_rat) (hθ : 0 < θ_exp)
    (hα : 0 < α_tgt) (hcPos : 0 < c_sub) (hcHalf : c_sub ≤ 1 / 2)
    (hCR : 0 ≤ C_R) (hCS : 0 ≤ C_S) (hB₀ : 0 ≤ B₀) (hMq : 0 ≤ M_quad)
    (hAq : 0 ≤ A_q) (hEq : 0 ≤ E_q) :
    let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
    let K_neu : ℕ := Nat.ceil (α_tgt / (θ_exp / 2)) + 1
    let P_tgt : ℕ := Nat.ceil (α_tgt / γ) + 1
    let N_sp : ℕ := Nat.ceil (α_tgt / par.β) + 1
    1 ≤ K_neu ∧
    ∃ cap_nq : Pos, (cap_nq : ℝ) ≤ 1 ∧
      ∀ (h : ℝ), 0 < h → h ≤ (cap_nq : ℝ) →
      ∀ (d b : Pos), (d : ℝ) / (b : ℝ) ≤ C_rat * h ^ θ_exp →
        let ρ_sub : ℝ := c_sub * h ^ γ
        C_R * C_S * ((d : ℝ) / (b : ℝ)) ≤ 1 / 2 ∧
        (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu * B₀ ≤ (1 / 2 : ℝ) * h ^ α_tgt ∧
        A_q * M_quad * ρ_sub ^ (P_tgt + 1) + E_q * M_quad * (h ^ par.β) ^ N_sp ≤
          (1 / 2 : ℝ) * h ^ α_tgt ∧
        ∀ d_dim ≤ D_max, c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ d_dim := by
  intro γ K_neu P_tgt N_sp
  have hθ2 : 0 < θ_exp / 2 := half_pos hθ
  have hβPos : 0 < par.β := par.beta_pos
  have hγPos : 0 < γ := by dsimp only [γ]; positivity
  have hK1 : 1 ≤ K_neu := by dsimp only [K_neu]; omega
  have mkCap (C α : ℝ) (hαPos : 0 < α) :
      ∃ c : Pos, (c : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (c : ℝ) → C * h ^ α ≤ 1 := by
    let B : ℝ := max 1 C
    have hB1 : 1 ≤ B := le_max_left 1 C
    have hBpos : 0 < B := zero_lt_one.trans_le hB1
    let cv : ℝ := B⁻¹ ^ (α⁻¹)
    have hcvPos : 0 < cv := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
    have hcv1 : cv ≤ 1 :=
      Real.rpow_le_one (inv_nonneg.mpr hBpos.le) (inv_le_one_of_one_le₀ hB1) (inv_nonneg.mpr hαPos.le)
    refine ⟨⟨cv, hcvPos⟩, hcv1, fun h hh hle => ?_⟩
    have hPow : h ^ α ≤ B⁻¹ := by
      calc
        h ^ α ≤ cv ^ α := Real.rpow_le_rpow hh.le hle hαPos.le
        _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [cv]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
        _ = B⁻¹ := by rw [inv_mul_cancel₀ hαPos.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hh.le _)).trans
      ((mul_le_mul_of_nonneg_left hPow hBpos.le).trans_eq (mul_inv_cancel₀ hBpos.ne'))
  obtain ⟨c1, hc1, hC1⟩ := mkCap (C_rat * max 1 (C_R * C_S)) (θ_exp / 2) hθ2
  obtain ⟨c2, hc2, hC2⟩ := mkCap (2 : ℝ) (θ_exp / 2) hθ2
  obtain ⟨c3, hc3, hC3⟩ := mkCap (2 * B₀) (θ_exp / 2) hθ2
  obtain ⟨c4, hc4, hC4⟩ := mkCap (4 * (A_q * M_quad)) γ hγPos
  obtain ⟨c5, hc5, hC5⟩ := mkCap (4 * (E_q * M_quad)) par.β hβPos
  let capV : ℝ := min (min (min (min (c1 : ℝ) (c2 : ℝ)) (c3 : ℝ)) (c4 : ℝ)) (c5 : ℝ)
  have hCapPos : 0 < capV := by
    dsimp only [capV]
    exact lt_min (lt_min (lt_min (lt_min c1.property c2.property) c3.property) c4.property) c5.property
  have hCapLe1 : capV ≤ 1 :=
    ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)).trans hc1
  refine ⟨hK1, ⟨capV, hCapPos⟩, hCapLe1, ?_⟩
  intro h hh hle d b hFrac ρ_sub
  have hle1 : h ≤ (c1 : ℝ) := hle.trans ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hle2 : h ≤ (c2 : ℝ) := hle.trans ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hle3 : h ≤ (c3 : ℝ) := hle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hle4 : h ≤ (c4 : ℝ) := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle5 : h ≤ (c5 : ℝ) := hle.trans (min_le_right _ _)
  have hh1 : h ≤ 1 := hle.trans hCapLe1
  have hThetaLe : C_R * C_S * ((d : ℝ) / (b : ℝ)) ≤ h ^ (θ_exp / 2) := by
    have hSplit : h ^ θ_exp = h ^ (θ_exp / 2) * h ^ (θ_exp / 2) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hM1 := hC1 h hh hle1
    calc
      C_R * C_S * ((d : ℝ) / (b : ℝ))
          ≤ max 1 (C_R * C_S) * (C_rat * h ^ θ_exp) :=
            mul_le_mul (le_max_right 1 _) hFrac (div_nonneg d.property.le b.property.le) (by positivity)
      _ = (C_rat * max 1 (C_R * C_S) * h ^ (θ_exp / 2)) * h ^ (θ_exp / 2) := by
            rw [hSplit]; ring
      _ ≤ 1 * h ^ (θ_exp / 2) :=
            mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg hh.le _)
      _ = h ^ (θ_exp / 2) := one_mul _
  have hContr : C_R * C_S * ((d : ℝ) / (b : ℝ)) ≤ 1 / 2 := by
    have hM2 := hC2 h hh hle2
    linarith
  have hNeuRes : (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu * B₀ ≤ (1 / 2 : ℝ) * h ^ α_tgt := by
    have hKGe : α_tgt / (θ_exp / 2) + 1 ≤ (K_neu : ℝ) := by
      dsimp only [K_neu]; push_cast
      linarith [Nat.le_ceil (α_tgt / (θ_exp / 2))]
    have hExpK : α_tgt + θ_exp / 2 ≤ (K_neu : ℝ) * (θ_exp / 2) := by
      have hMul := mul_le_mul_of_nonneg_right hKGe hθ2.le
      calc
        α_tgt + θ_exp / 2 = (α_tgt / (θ_exp / 2) + 1) * (θ_exp / 2) := by
          field_simp [hθ2.ne']
        _ ≤ (K_neu : ℝ) * (θ_exp / 2) := hMul
    have hPowK : (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu ≤ h ^ α_tgt * h ^ (θ_exp / 2) := by
      calc
        (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu
            ≤ (h ^ (θ_exp / 2)) ^ K_neu :=
              pow_le_pow_left₀ (mul_nonneg (mul_nonneg hCR hCS) (div_nonneg d.property.le b.property.le)) hThetaLe K_neu
        _ = h ^ ((K_neu : ℝ) * (θ_exp / 2)) := by
              rw [← Real.rpow_natCast (h ^ (θ_exp / 2)), ← Real.rpow_mul hh.le, mul_comm]
        _ ≤ h ^ (α_tgt + θ_exp / 2) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpK
        _ = h ^ α_tgt * h ^ (θ_exp / 2) := Real.rpow_add hh α_tgt (θ_exp / 2)
    have hM3 := hC3 h hh hle3
    calc
      (C_R * C_S * ((d : ℝ) / (b : ℝ))) ^ K_neu * B₀
          ≤ (h ^ α_tgt * h ^ (θ_exp / 2)) * B₀ := mul_le_mul_of_nonneg_right hPowK hB₀
      _ = (1 / 2 : ℝ) * ((2 * B₀ * h ^ (θ_exp / 2)) * h ^ α_tgt) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 * h ^ α_tgt) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM3 (Real.rpow_nonneg hh.le _)) (by norm_num)
      _ = (1 / 2 : ℝ) * h ^ α_tgt := by ring
  have hQuadRes :
      A_q * M_quad * ρ_sub ^ (P_tgt + 1) + E_q * M_quad * (h ^ par.β) ^ N_sp ≤
        (1 / 2 : ℝ) * h ^ α_tgt := by
    have hTermA : A_q * M_quad * ρ_sub ^ (P_tgt + 1) ≤ (1 / 4 : ℝ) * h ^ α_tgt := by
      have hc1Le : c_sub ≤ 1 := hcHalf.trans (by norm_num)
      have hcPow : c_sub ^ (P_tgt + 1) ≤ 1 := pow_le_one₀ hcPos.le hc1Le
      have hPGe : α_tgt / γ + 1 ≤ ((P_tgt + 1 : ℕ) : ℝ) := by
        dsimp only [P_tgt]; push_cast
        linarith [Nat.le_ceil (α_tgt / γ)]
      have hExpP : α_tgt + γ ≤ ((P_tgt + 1 : ℕ) : ℝ) * γ := by
        have hMul := mul_le_mul_of_nonneg_right hPGe hγPos.le
        calc
          α_tgt + γ = (α_tgt / γ + 1) * γ := by field_simp [hγPos.ne']
          _ ≤ ((P_tgt + 1 : ℕ) : ℝ) * γ := hMul
      have hρPow : ρ_sub ^ (P_tgt + 1) ≤ h ^ α_tgt * h ^ γ := by
        calc
          ρ_sub ^ (P_tgt + 1)
              = c_sub ^ (P_tgt + 1) * (h ^ γ) ^ (P_tgt + 1) := mul_pow _ _ _
          _ ≤ 1 * (h ^ γ) ^ (P_tgt + 1) :=
                mul_le_mul_of_nonneg_right hcPow (pow_nonneg (Real.rpow_nonneg hh.le _) _)
          _ = h ^ (((P_tgt + 1 : ℕ) : ℝ) * γ) := by
                rw [one_mul, ← Real.rpow_natCast (h ^ γ), ← Real.rpow_mul hh.le, mul_comm]
          _ ≤ h ^ (α_tgt + γ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpP
          _ = h ^ α_tgt * h ^ γ := Real.rpow_add hh α_tgt γ
      have hM4 := hC4 h hh hle4
      calc
        A_q * M_quad * ρ_sub ^ (P_tgt + 1)
            ≤ A_q * M_quad * (h ^ α_tgt * h ^ γ) :=
              mul_le_mul_of_nonneg_left hρPow (mul_nonneg hAq hMq)
        _ = (1 / 4 : ℝ) * ((4 * (A_q * M_quad) * h ^ γ) * h ^ α_tgt) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 * h ^ α_tgt) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM4 (Real.rpow_nonneg hh.le _)) (by norm_num)
        _ = (1 / 4 : ℝ) * h ^ α_tgt := by ring
    have hTermE : E_q * M_quad * (h ^ par.β) ^ N_sp ≤ (1 / 4 : ℝ) * h ^ α_tgt := by
      have hNGe : α_tgt / par.β + 1 ≤ (N_sp : ℝ) := by
        dsimp only [N_sp]; push_cast
        linarith [Nat.le_ceil (α_tgt / par.β)]
      have hExpN : α_tgt + par.β ≤ (N_sp : ℝ) * par.β := by
        have hMul := mul_le_mul_of_nonneg_right hNGe hβPos.le
        calc
          α_tgt + par.β = (α_tgt / par.β + 1) * par.β := by field_simp [hβPos.ne']
          _ ≤ (N_sp : ℝ) * par.β := hMul
      have hβPow : (h ^ par.β) ^ N_sp ≤ h ^ α_tgt * h ^ par.β := by
        calc
          (h ^ par.β) ^ N_sp
              = h ^ ((N_sp : ℝ) * par.β) := by
                rw [← Real.rpow_natCast (h ^ par.β), ← Real.rpow_mul hh.le, mul_comm]
          _ ≤ h ^ (α_tgt + par.β) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpN
          _ = h ^ α_tgt * h ^ par.β := Real.rpow_add hh α_tgt par.β
      have hM5 := hC5 h hh hle5
      calc
        E_q * M_quad * (h ^ par.β) ^ N_sp
            ≤ E_q * M_quad * (h ^ α_tgt * h ^ par.β) :=
              mul_le_mul_of_nonneg_left hβPow (mul_nonneg hEq hMq)
        _ = (1 / 4 : ℝ) * ((4 * (E_q * M_quad) * h ^ par.β) * h ^ α_tgt) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 * h ^ α_tgt) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM5 (Real.rpow_nonneg hh.le _)) (by norm_num)
        _ = (1 / 4 : ℝ) * h ^ α_tgt := by ring
    linarith
  have hSubFloor : ∀ d_dim ≤ D_max, c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ d_dim :=
    (subBall_exponent_reserve par D_max hcPos hcHalf hh hh1).2.2.2.2
  exact ⟨hContr, hNeuRes, hQuadRes, hSubFloor⟩

end NeumannAndQuadratureCap

#print axioms universal_transport_sourceProjection_jet
#print axioms universal_transport_linearStrain_jet
#print axioms transport_order_exponent_reserve
#print axioms transport_gaussian_envelope_decay
#print axioms gaussian_envelope_forcingJet_at_offset
#print axioms gaussian_scaled_envelope_attenuated_jet
#print axioms gaussian_positionAmplitude_attenuated_jet
#print axioms single_letter_filter_card_le_one
#print axioms single_letter_attenuated_sum_le
#print axioms transport_neumann_and_quadrature_cap
#print axioms transport_neumann_and_quadrature_cap_any_ratio

end CriticalEmbedding.Feedback.Neon2TransportPacketAssembly
