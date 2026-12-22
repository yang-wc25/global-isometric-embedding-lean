import CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver

/-!
# Zero-`Coefficients/` Open-Domain Room Transport Menu & Flattened Homotopy Mark Path (`Neon2MainRoomMarkPath`)

Pure zero-`Coefficients/` bridge connecting `Neon2ContinuumTransportMenu`, `Neon2TransportMenuJets`,
`Neon2MainTransportMarkBox`, `Neon2MainContinuumKernel`, and `Neon2MainRoomTransportSolver`:

1. **Section 1 — Open-Domain Room Transport Menu (`exists_room_transport_menu_open`)**:
   - `canonical_whitened_material_smooth_any_open`: localizes `canonical_whitened_material_smooth`
     at every point `p₀ ∈ Ω` using `exists_native_whitened_window`, eliminating the impossible
     global whitened window `V` (`Ω_core`, `hCentered`, `hInside`) completely!
   - `exists_room_transport_menu_open`: drop-in replacement for `exists_global_room_transport_menu`
     on ALL of `O ×ˢ Ω_ang` using the canonical **orthonormal basis** of `(«D».row x₀).ker`
     (`‖basis a‖ = 1`, `‖(basis.coord a).toContinuousLinearMap‖ ≤ 1`).
2. **Section 2 — Grade-Matched `JetBudget` for `nativeTaylorCoefficient`**:
   - `exists_compact_pullback_jetBudget`: general-domain Faà di Bruno pullback from any compact
     `K ⊆ W` (`IsOpen W`) along slow `raw : E_dom → P`.
   - `room_markedReceiverRow_lifts`: public separated decomposition of `markedReceiverRow` into
     `normalSynthesisMap(x)` applied to a `p`-only covector (for `s = 0, 1`) and a `p`-only linear
     combination of `x`-only geometric vectors (for `s = 2`).
   - `exists_markedReceiverRow_taylorCoeff_jet_bound`: pure Stage-A constant `C_tc ≥ 0` upgrading
     unit-space `(u, p)` `JetBudget K_j 1` of `(H, ξ)` and grade-matched `fs` into
     `JetBudget K_j 1` of `b ^ v.1.2.val • channelRead im (nativeTaylorCoefficient ...)` with exact
     grade factor `(1 + gap⁻¹) ^ positiveGrade`!
3. **Section 3 — Globally Smooth Homotopy Mark Path & `F_unit` Quadrature Price**:
   - `exists_room_flattened_homotopy_path`: blends the pure-monomial `s ∈ [0, 1]` flattened mark
     path `q_local s (p, z)` first in `Ang` (`ψ_ang = 1` on a neighborhood of `K_ang`, supported in
     `Ω_ang`) and then in `E n` (`η = 1` on `O`, supported in `O_big`) inside `compactMarkBox`,
     simultaneously delivering ALL inputs of BOTH `room_continuum_transport_spec` (`hqSm`, `hqBox`,
     `hqSpace`, `hqDeriv` with `θ_tr = (d / b) * (1 + gap⁻¹)`, `q_path 0 = q_local 0` on `K_ang ×ˢ O`)
     AND `room_hermitian_quadrature_error` (`width = d`, `weight = 1` everywhere, and pure Stage-A
     `M_room` bound on `F_unit` with ZERO bump derivatives)!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Matrix MvPolynomial Manifold IsManifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace NNReal ENNReal ComplexOrder MatrixOrder

namespace CriticalEmbedding.Feedback.Neon2MainRoomMarkPath

private lemma eucl_sum_apply {𝕜 I α : Type*} [RCLike 𝕜] [Fintype I]
    (s : Finset α) (f : α → EuclideanSpace 𝕜 I) (i : I) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver
open CriticalEmbedding.Feedback.Neon2TransportSubBallKernels
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainTransportBandSolver
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver

private local instance rmpDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance rmpDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance rmpFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rmpFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Open-Domain Room Transport Menu (ZERO Global Whitened Window `V`) -/

section OpenRoomTransportMenu

/-- **Localized Whitened Material Smoothness on ANY Open Domain**:
Because `SmoothColumnOn Ω f` is local, `exists_native_whitened_window` at each `p₀ ∈ Ω`
completely eliminates the global whitened window `V` (`hCentered`, `hInside`) from
`canonical_whitened_material_smooth`! -/
theorem canonical_whitened_material_smooth_any_open {n : ℕ} {κ ν Z : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ν]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Ω : Set Z) (opΩ : IsOpen Ω) (O : Set (E n)) (opO : IsOpen O)
    (s : ℕ) (H : Z → Matrix (Fin n) (Fin n) ℂ) (center : Z → E n)
    (car conn : Z → E n → Matrix κ ν ℂ) (dir : Z → Fin n → E n → Matrix κ ν ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (b : Z → ℂ)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (hCentO : MapsTo center Ω O)
    (symm : ∀ p ∈ Ω, (H p).transpose = H p) (pos : ∀ p ∈ Ω, (phaseImaginaryWeight (H p)).PosDef)
    (sc : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z × E n => car p.1 p.2 a i) (Ω ×ˢ O))
    (sg : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z × E n => conn p.1 p.2 a i) (Ω ×ˢ O))
    (sd : ∀ l a i, ContDiffOn ℝ ∞ (fun p : Z × E n => dir p.1 l p.2 a i) (Ω ×ˢ O))
    (hL : ∀ a i, ContDiffOn ℝ ∞ (fun p => L p a i) Ω)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun p => B p i) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hRange : ∀ p ∈ Ω, (Complex.I • car p (center p)).mulVecLin.range = (L p).mulVecLin.ker)
    (positive : ∀ p ∈ Ω, (twoColumnGram (nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p))).PosDef)
    (reserve : ∀ p ∈ Ω, ∀ u ≤ 3 * s + n, ∀ v ≤ 3 * s + n,
      let U := nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
      ((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
        ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U) ≠ 0) :
    let Q := fun p => nativeWhitenedOperator (H p) (center p) (car p) (conn p) (dir p) (b p)
    let R := fun p => canonicalCarrierRightInverse (Complex.I • car p (center p)) (L p)
    let U := fun p => nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
    ∀ j ≤ s, ∀ f ∈ materialCoefficients Q R L B 1 U b j, SmoothColumnOn Ω f := by
  intro Q R U j hj f hf i e p₀ hp₀
  obtain ⟨U₀, V₀, opU₀, opV₀, hp₀U, hU₀Ω, hCentU, hInsideU⟩ :=
    exists_native_whitened_window Ω opΩ O opO H center hH hc symm pos p₀ hp₀ (hCentO hp₀)
  have hLoc := canonical_whitened_material_smooth U₀ opU₀ O V₀ opV₀ s H center car conn dir L B b
    (fun r c => (hH r c).mono hU₀Ω) (hc.mono hU₀Ω)
    (fun p hp => symm p (hU₀Ω hp)) (fun p hp => pos p (hU₀Ω hp))
    hCentU hInsideU
    (fun a l => (sc a l).mono (prod_mono hU₀Ω Subset.rfl))
    (fun a l => (sg a l).mono (prod_mono hU₀Ω Subset.rfl))
    (fun l a r => (sd l a r).mono (prod_mono hU₀Ω Subset.rfl))
    (fun a l => (hL a l).mono hU₀Ω) (fun l => (hB l).mono hU₀Ω) (hb.mono hU₀Ω)
    (fun p hp => hRange p (hU₀Ω hp)) (fun p hp => positive p (hU₀Ω hp))
    (fun p hp => reserve p (hU₀Ω hp)) j hj f hf
  exact ((hLoc i e).contDiffAt (opU₀.mem_nhds hp₀U)).contDiffWithinAt

variable {n k : ℕ} {M τ Θ : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]

/-- **Open-Domain Room Transport Menu with Canonical Orthonormal Kernel Basis**:
Replaces `exists_global_room_transport_menu` on ALL of `Ω := O ×ˢ Ω_ang` (ZERO global whitened
window `V` / `Ω_core`!) and uses the canonical orthonormal basis `basis` of `(«D».row x₀).ker`,
so `‖(basis a : S)‖ = 1` and `‖(basis.coord a).toContinuousLinearMap‖ ≤ 1` uniformly! -/
theorem exists_room_transport_menu_open
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    (full : Module.Basis τ ℝ S) («D» : NormalMeanChart S k F e μ)
    (hDimS : Module.finrank ℝ S = n + k)
    (x₀ : E n) (O K_room : Set (E n)) (opO : IsOpen O) (hx₀ : x₀ ∈ O)
    (hsub : O ⊆ «D».domain) (ckRoom : IsCompact K_room) (hKroom : K_room ⊆ O)
    (hSmall : ∀ z ∈ O,
      ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1)
    (Ω_ang K_ang : Set Θ) (opAng : IsOpen Ω_ang) (ckAng : IsCompact K_ang) (hKang : K_ang ⊆ Ω_ang)
    (α : ℝ) (hShape : PhysicalShapeRowSource μ α (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (hImm : ∀ x ∈ «D».domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) x))
    (order q : ℕ)
    (H : E n × Θ → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Θ → StrongDual ℝ (E n))
    (bRight : E n × Θ → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Θ → Fin 2 → S)
    (buf weight : E n × Θ → ℝ)
    (sH : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) (O ×ˢ Ω_ang))
    (sξ : ContDiffOn ℝ ∞ ξ (O ×ˢ Ω_ang))
    (sb : ∀ i, ContDiffOn ℝ ∞ (fun p => bRight p i) (O ×ˢ Ω_ang))
    (sl : ∀ i, ContDiffOn ℝ ∞ (fun p => lLeft p i) (O ×ˢ Ω_ang))
    (sBuf : ContDiffOn ℝ ∞ buf (O ×ˢ Ω_ang)) (sWeight : ContDiffOn ℝ ∞ weight (O ×ˢ Ω_ang))
    (hSample : ∀ p ∈ O ×ˢ Ω_ang,
      NativePhysicalSampleAt «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p) (H p))
    (hOrdinary : ∀ p ∈ O ×ˢ Ω_ang,
      Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker = 2)
    (hReserve : ∀ p ∈ O ×ˢ Ω_ang,
      let pair := nativePhysicalPair «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
      ∀ u ≤ 3 * order + n, ∀ v ≤ 3 * order + n,
        ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
          ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0)
    (χ : E n → ℝ) (regχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ) :
    let Ω := O ×ˢ Ω_ang
    let graph := purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hsub hSmall
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ (bOrth : OrthonormalBasis (Fin n) ℝ («D».row x₀).ker),
      let basis := bOrth.toBasis
      (∀ a : Fin n, ‖(basis a : S)‖ = 1) ∧
      (∀ a : Fin n, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 1) ∧
      let rows := fun p : E n × Θ => nativeGraphRows «D» graph basis p.1
      let car := fun p : E n × Θ => physicalKernelSymbol «D».stress (rows p) (ξ p)
      let con := fun p : E n × Θ => physicalConnectionMatrix «D».stress (F ∘ (e.symm : E n → M)) (rows p)
      let dir := fun (p : E n × Θ) i => physicalKernelSymbol «D».stress (rows p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
      let L : E n × Θ → Matrix (Fin 2) (Fin n) ℂ := fun p i a => (nativeGraphLeft «D» graph basis (lLeft p) i a : ℂ)
      let B := fun p : E n × Θ => nativeRightColumn (bRight p)
      let U := fun p : E n × Θ => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
      let R := fun p : E n × Θ => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
      let Qop := fun p : E n × Θ => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (buf p : ℂ)
      let fs := materialCoefficients Qop R L B 1 U (fun p => (buf p : ℂ)) order
      fs.length = order + 1 ∧
      (∀ f ∈ fs, SmoothColumnOn Ω f) ∧
      (∀ p (hp : p ∈ Ω),
        let W := physicalCoframe (H p) (hSample p hp).2.2.1 (hSample p hp).2.2.2.2.1
        let β := nativeGraphFrame «D» graph basis p.1 hp.1
        let L_p : Matrix (Fin 2) (Fin n) ℂ := fun i a =>
          (actualLeftCoordinates («D».row p.1) β (lLeft p) (fun j => ((hSample p hp).2.1 j).1) i a : ℂ)
        let T_p := (physicalStressArrays «D».stress (F ∘ (e.symm : E n → M)) (materialKernelRows «D» p.1 β) (ξ p)).inCoframe
          W (nativeRoot (H p))
        let Op := T_p.operators 1 (whitenedHessian (H p)) (W p.1)
        let M₀ := Complex.I • physicalKernelSymbol «D».stress (materialKernelRows «D» p.1 β) (ξ p) p.1
        let pair := nativePhysicalPair «D».stress («D».metric p.1) e₀.toBasis
          («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
        let vs := transportCoefficients Op M₀ L_p (nativeRightColumn (bRight p)) 1
          (realMatrixC (nativeRoot (H p)) * pair.1) order (canonicalCarrierRightInverse M₀ L_p)
        fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs ∧
        vs.length = order + 1 ∧ GradedCoefficients vs ∧ CoefficientsVanish Op vs) ∧
      (∀ (hpos : 0 < fs.length) (p : E n × Θ), p ∈ Ω →
        fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = fun i => C (nativeRightColumn (bRight p) i)) ∧
      ∃ (T : NativeMaterialBuffer (K_room ×ˢ K_ang) Ω)
        (A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot (Fin fs.length × Fin 3) n (n * (3 * order + 1)) q)))
          (ℝ × (E n × Θ)) n),
        A.mark = globalNativeTaylorMark q (n * (3 * order + 1)) T
          (fun (u : Fin fs.length × Fin 3) a =>
            markedReceiverRow full «D».stress μ (F ∘ (e.symm : E n → M)) «D».frame
              (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get u.1) (3 * order) a u.2)
          Prod.fst (fun u => positiveGrade fs u.1) buf weight ξ H ∧
        A.parameters = Icc (0 : ℝ) 1 ×ˢ (K_room ×ˢ K_ang) ∧ A.cutoff = χ ∧ A.coordinate = frozenCoordinate ∧
        A.grade = nativeSlotGrade (n := n) (n * (3 * order + 1)) q (fun u : Fin fs.length × Fin 3 => u.2.val) ∧
        A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (n * (3 * order + 1)) q := by
  classical
  let Z₀ := E n × Θ
  let Ω : Set Z₀ := O ×ˢ Ω_ang
  have opΩ : IsOpen Ω := opO.prod opAng
  let K : Set Z₀ := K_room ×ˢ K_ang
  have hKΩ : K ⊆ Ω := prod_mono hKroom hKang
  let «G» := F ∘ (e.symm : E n → M)
  let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
  let graph := purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hsub hSmall
  have hKerDim : Module.finrank ℝ («D».row x₀).ker = n := by
    have hr := («D».row x₀).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr («D».onto x₀ (hsub hx₀)), finrank_top, finrank_euclideanSpace_fin, hDimS] at hr
    omega
  let bOrth : OrthonormalBasis (Fin n) ℝ («D».row x₀).ker :=
    (stdOrthonormalBasis ℝ («D».row x₀).ker).reindex (finCongr hKerDim)
  let basis : Module.Basis (Fin n) ℝ («D».row x₀).ker := bOrth.toBasis
  have hBasisNorm (a : Fin n) : ‖(basis a : S)‖ = 1 := by
    change ‖(bOrth a : («D».row x₀).ker)‖ = 1
    exact bOrth.orthonormal.1 a
  have hCoordNorm (a : Fin n) : ‖(basis.coord a).toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, Real.norm_eq_abs]
    change |bOrth.toBasis.repr v a| ≤ ‖v‖
    rw [bOrth.coe_toBasis_repr_apply, bOrth.repr_apply_apply]
    exact (abs_real_inner_le_norm (bOrth a) v).trans (by rw [bOrth.orthonormal.1 a, one_mul])
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let rows := fun p : Z₀ => nativeGraphRows «D» graph basis p.1
  let car := fun p : Z₀ => physicalKernelSymbol «D».stress (rows p) (ξ p)
  let con := fun p : Z₀ => physicalConnectionMatrix «D».stress «G» (rows p)
  let dir := fun (p : Z₀) i => physicalKernelSymbol «D».stress (rows p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
  let L : Z₀ → Matrix (Fin 2) (Fin n) ℂ := fun p i a => (nativeGraphLeft «D» graph basis (lLeft p) i a : ℂ)
  let B := fun p : Z₀ => nativeRightColumn (bRight p)
  let U := fun p : Z₀ => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
  let R := fun p : Z₀ => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
  let Qop := fun p : Z₀ => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (buf p : ℂ)
  let fs := materialCoefficients Qop R L B 1 U (fun p => (buf p : ℂ)) order
  have hLen : fs.length = order + 1 := materialCoefficients_length ..
  have hCentO : MapsTo (Prod.fst : Z₀ → E n) Ω O := fun p hp => hp.1
  have hGdom : graph.domain ⊆ «D».domain := hsub
  have hSymbol : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => car p.1 p.2 a i) (Ω ×ˢ O) := fun a i =>
    (nativeGraphSymbol_joint «D» graph basis Ω Prod.fst ξ contDiffOn_fst hCentO sξ a i).mono
      (prod_mono Subset.rfl hsub)
  have hConn : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => con p.1 p.2 a i) (Ω ×ˢ O) := fun a i =>
    (nativeGraphConnection_joint «D» graph basis Ω Prod.fst contDiffOn_fst hCentO «G»
      (fun y hy => (hShape.regular y hy).contDiffWithinAt) hImm a i).mono (prod_mono Subset.rfl hsub)
  have hDir (l : Fin n) : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => dir p.1 l p.2 a i) (Ω ×ˢ O) := fun a i =>
    (nativeGraphSymbol_joint «D» graph basis Ω Prod.fst (fun _ => InnerProductSpace.toDual ℝ (E n) (e₀ l))
      contDiffOn_fst hCentO contDiffOn_const a i).mono (prod_mono Subset.rfl hsub)
  have hLsmooth (i : Fin 2) (a : Fin n) : ContDiffOn ℝ ∞ (fun p => L p i a) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (nativeGraphLeft_smooth «D» graph basis Ω lLeft sl i a)
  have hBsmooth : ∀ i, ContDiffOn ℝ ∞ (fun p => B p i) Ω :=
    nativeRightColumn_smoothOn Ω bRight sb
  have hRange (p : Z₀) (hp : p ∈ Ω) :
      (Complex.I • car p p.1).mulVecLin.range = (L p).mulVecLin.ker := by
    have hSamp := hSample p hp
    let β := nativeGraphFrame «D» graph basis p.1 hp.1
    have hDimβ : Module.finrank ℝ («D».row p.1).ker = n := by
      have hr := («D».row p.1).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr («D».onto p.1 (hsub hp.1)), finrank_top, finrank_euclideanSpace_fin, hDimS] at hr
      omega
    have hRowEq : rows p = materialKernelRows «D» p.1 β := nativeGraphRows_same «D» graph basis p.1 hp.1
    have hLeftEq : L p = fun i a => (actualLeftCoordinates («D».row p.1) β (lLeft p)
        (fun i => (hSamp.2.1 i).1) i a : ℂ) := by
      ext i a
      exact congrArg Complex.ofReal (congrFun (congrFun
        (nativeGraphLeft_same «D» graph basis p.1 hp.1 (lLeft p) (fun i => (hSamp.2.1 i).1)) i) a)
    dsimp only [car]
    rw [hRowEq, hLeftEq]
    exact marked_ordinary_cokernel «D» p.1 (hsub hp.1) (ξ p) (bRight p) (lLeft p) (H p) hSamp β hDimβ (hOrdinary p hp)
  have hGram (p : Z₀) (hp : p ∈ Ω) :=
    nativeGraph_projected_pair «D» graph basis hGdom p.1 hp.1 (ξ p) (bRight p) (lLeft p) (H p) (hSample p hp)
  have hFsSmooth : ∀ f ∈ fs, SmoothColumnOn Ω f :=
    canonical_whitened_material_smooth_any_open Ω opΩ O opO order H Prod.fst car con dir L B
      (fun p => (buf p : ℂ)) sH contDiffOn_fst hCentO
      (fun p hp => (hSample p hp).2.2.1) (fun p hp => (hSample p hp).2.2.2.2.1)
      hSymbol hConn hDir hLsmooth hBsmooth
      (Complex.ofRealCLM.contDiff.comp_contDiffOn sBuf) hRange (fun p hp => (hGram p hp).2.1)
      (fun p hp u hu v hv => by
        have hG' := hGram p hp
        change ((u : ℝ) + 1) * spectralPlus (gramCross (U p)) (gramDet (U p)) +
          ((v : ℝ) + 1) * spectralMinus (gramCross (U p)) (gramDet (U p)) ≠ 0
        rw [hG'.2.2.1, hG'.2.2.2]
        exact hReserve p hp u hu v hv)
      order le_rfl
  have hLastEq : ∀ (hpos : 0 < fs.length) (p : Z₀), p ∈ Ω →
      fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = fun i => C (nativeRightColumn (bRight p) i) := by
    intro hpos p hp
    have hSamp := hSample p hp
    have hIdx : fs.length - 1 < (fs.map (fun f => f p)).length := by rw [List.length_map]; omega
    have hGet : fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = (fs.map (fun f => f p))[fs.length - 1]'hIdx := by
      simp [List.getElem_map]
    rw [hGet]
    have hSame := native_whitened_same_physical_list H Prod.fst car con dir R L B
      (fun p => (buf p : ℂ)) order p hSamp.2.2.1 hSamp.2.2.2.2.1
    let Wp := physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1
    obtain ⟨rest, hRest⟩ := whitened_seed_retained
      (stressOperators 1 (whitenedHessian (H p)) (Wp p.1)
        (sourceCoordinates Wp (car p)) (sourceCoordinates Wp (con p))
        (directionCoordinates Wp (nativeRoot (H p)) (dir p)))
      (Complex.I • car p p.1) (L p) (bRight p) (U p) order (R p)
    let v₀ : Fin n → MvPolynomial (Fin n) ℂ := fun i => C (nativeRightColumn (bRight p) i)
    have hEqList : fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) (rest ++ [v₀]) := by
      rw [← hRest]; exact hSame
    have hLenR : (rest ++ [v₀]).length = fs.length := by
      have h1 : (fs.map (fun f => f p)).length = (normalizeHistory (buf p : ℂ) (rest ++ [v₀])).length :=
        congrArg List.length hEqList
      rw [List.length_map, normalizeHistory_length] at h1
      exact h1.symm
    have hLastGet : (normalizeHistory (buf p : ℂ) (rest ++ [v₀])).get
        ⟨rest.length, by rw [normalizeHistory_length]; simp⟩ = v₀ := by
      have h1 := normalizeHistory_get (buf p : ℂ) (rest ++ [v₀]) ⟨rest.length, by simp⟩
      have hlen : (rest ++ [v₀]).length = rest.length + 1 := by simp
      have hpg : positiveGrade (rest ++ [v₀]) ⟨rest.length, by simp⟩ = 0 := by
        dsimp only [positiveGrade]; omega
      have hval : (rest ++ [v₀]).get ⟨rest.length, by simp⟩ = v₀ := by simp
      simpa only [hpg, pow_zero, one_smul, hval] using h1
    have hIdxEq : fs.length - 1 = rest.length := by
      have hlen : (rest ++ [v₀]).length = rest.length + 1 := by simp
      omega
    have hElemEq : (fs.map (fun f => f p))[fs.length - 1]'hIdx =
        (normalizeHistory (buf p : ℂ) (rest ++ [v₀]))[rest.length]'(by rw [normalizeHistory_length]; simp) := by
      simp only [hEqList, hIdxEq]
    exact hElemEq.trans hLastGet
  let J₀ := Fin fs.length × Fin 3
  let cap := n * (3 * order + 1)
  let row := fun (u : J₀) a =>
    markedReceiverRow full «D».stress μ «G» «D».frame idStr H ξ (fs.get u.1) (3 * order) a u.2
  let grade := fun u : J₀ => positiveGrade fs u.1
  let shift := fun u : J₀ => u.2.val
  have hShapeO : PhysicalShapeRowSource μ α «G» «D».frame idStr O :=
    ⟨hShape.positive, fun y hy => hShape.regular y (hsub hy), fun y hy z => hShape.floor y (hsub hy) z⟩
  have hRowSmooth : ∀ u a, SmoothCoefficientsOn (Ω ×ˢ O) (row u a) := fun u a =>
    markedReceiverRow_regular full «D».stress μ α «G» «D».frame idStr H ξ (fs.get u.1) (3 * order)
      Ω O opO hShapeO (fun y hy => hImm y (hsub hy)) («D».frameSmooth.mono hsub) contDiffOn_const
      (fun x hx v => «D».normal x (hsub hx) v)
      sH (fun p hp => (hSample p hp).2.2.1) (fun p hp => (hSample p hp).2.2.2.2.1)
      sξ (hFsSmooth _ (fs.get_mem u.1)) a u.2
  obtain ⟨T, A, hMark, hParams, hCut, hCoord, hGrade, hPow⟩ :=
    exists_globalNativeTaylorMenu q cap K Ω O (ckRoom.prod ckAng) hKΩ opΩ opO
      row hRowSmooth Prod.fst contDiffOn_fst hCentO grade shift buf weight ξ H
      sBuf sWeight sξ sH (fun p hp => (hSample p (hKΩ hp)).2.2.1)
      (fun p hp => (hSample p (hKΩ hp)).2.2.2.2.1) χ regχ compactχ
  refine ⟨bOrth, hBasisNorm, hCoordNorm, hLen, hFsSmooth, ?_, hLastEq, T, A,
    hMark, hParams, hCut, hCoord, hGrade, hPow⟩
  intro p hp
  have hSamp := hSample p hp
  let β := nativeGraphFrame «D» graph basis p.1 hp.1
  have hDimβ : Module.finrank ℝ («D».row p.1).ker = n := by
    have hr := («D».row p.1).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr («D».onto p.1 (hsub hp.1)), finrank_top, finrank_euclideanSpace_fin, hDimS] at hr
    omega
  have hRowEq : rows p = materialKernelRows «D» p.1 β := nativeGraphRows_same «D» graph basis p.1 hp.1
  have hLeftEq : L p = fun i a => (actualLeftCoordinates («D».row p.1) β (lLeft p)
      (fun i => (hSamp.2.1 i).1) i a : ℂ) := by
    ext i a
    exact congrArg Complex.ofReal (congrFun (congrFun
      (nativeGraphLeft_same «D» graph basis p.1 hp.1 (lLeft p) (fun i => (hSamp.2.1 i).1)) i) a)
  have hSame := native_whitened_same_physical_list H Prod.fst car con dir R L B
    (fun p => (buf p : ℂ)) order p hSamp.2.2.1 hSamp.2.2.2.2.1
  have hG' := hGram p hp
  have hCanc := canonical_transport_cancellations «D» order p.1 (hsub hp.1) (ξ p) (bRight p) (lLeft p)
    (H p) hSamp β hDimβ (hOrdinary p hp) (hReserve p hp)
  have hUEq : U p = realMatrixC (nativeRoot (H p)) *
      (nativePhysicalPair «D».stress («D».metric p.1) e₀.toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)).1 := hG'.1
  refine ⟨?_, hCanc.1, hCanc.2.1, hCanc.2.2⟩
  have hSame' : fs.map (fun f => f p) = normalizeHistory (buf p : ℂ)
      (transportCoefficients
        (stressOperators 1 (whitenedHessian (H p)) ((physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) p.1)
          (sourceCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (car p))
          (sourceCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (con p))
          (directionCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (nativeRoot (H p)) (dir p)))
        (Complex.I • car p p.1) (L p) (B p) 1 (U p) order (R p)) := hSame
  dsimp only [car, con, dir, R, B] at hSame'
  rw [hUEq, hRowEq, hLeftEq] at hSame'
  simpa only [PrimaryStressArrays.inCoframe, PrimaryStressArrays.operators, physicalStressArrays] using hSame'

end OpenRoomTransportMenu

/-! ## Section 2: General Compact Pullback & Grade-Matched `nativeTaylorCoefficient` `JetBudget` -/

section TaylorCoeffJets

/-- General-domain Faà di Bruno pullback `JetBudget` from compact `K ⊆ W` (`IsOpen W`) along any
smooth `raw : E_dom → P` (`JetBudget N w Ω Z raw L`, `1 ≤ L`). -/
theorem exists_compact_pullback_jetBudget {E_dom P Y : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : ℕ) {W K : Set P} (hOpenW : IsOpen W) (hCompK : IsCompact K) (hKW : K ⊆ W)
    (g : P → Y) (hg : ContDiffOn ℝ ∞ g W) (L : ℝ) (hL : 1 ≤ L) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (w : Pos) {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ raw : E_dom → P,
      ContDiffOn ℝ ∞ raw Ω → MapsTo raw Ω W → MapsTo raw Z K →
      JetBudget N w Ω Z raw L →
      JetBudget N w Ω Z (g ∘ raw) fee := by
  have hContSum : ContinuousOn (fun p : P => ∑ j ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ j g p‖) K := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    refine ContinuousOn.norm ?_
    intro p hp
    exact ((hg.contDiffAt (hOpenW.mem_nhds (hKW hp))).iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M_g, hMg⟩ := hCompK.exists_bound_of_continuousOn hContSum
  let C_g : ℝ := max 0 M_g
  have hCg0 : 0 ≤ C_g := le_max_left _ _
  let fee : ℝ := (N.factorial : ℝ) * C_g * L ^ N
  refine ⟨fee, by dsimp only [fee]; positivity, ?_⟩
  intro w Ω Z opΩ hZΩ raw hRawSm hRawW hRawK hRawJet
  have hCompSm : ContDiffOn ℝ ∞ (g ∘ raw) Ω := hg.comp hRawSm hRawW
  refine ⟨hCompSm.of_le (by simp), by dsimp only [fee]; positivity, fun j hj x hx => ?_⟩
  have hRawAt : ContDiffAt ℝ ∞ raw x := hRawSm.contDiffAt (opΩ.mem_nhds (hZΩ hx))
  have hgAt : ContDiffAt ℝ ∞ g (raw x) := hg.contDiffAt (hOpenW.mem_nhds (hKW (hRawK hx)))
  have hOut (l : ℕ) (hl : l ≤ j) : ‖iteratedFDeriv ℝ l g (raw x)‖ ≤ C_g := by
    have hMg' : ∑ m ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ m g (raw x)‖ ≤ M_g := by
      have h := hMg (raw x) (hRawK hx)
      rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
    have h1 : ‖iteratedFDeriv ℝ l g (raw x)‖ ≤ ∑ m ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ m g (raw x)‖ :=
      Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m g (raw x)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans hj)))
    exact (h1.trans hMg').trans (le_max_right 0 M_g)
  have hIn (l : ℕ) (hl1 : 1 ≤ l) (hlj : l ≤ j) :
      ‖iteratedFDeriv ℝ l raw x‖ ≤ (L * (w : ℝ)⁻¹) ^ l := by
    have h1 := hRawJet.2.2 l (hlj.trans hj) x hx
    have h2 : ‖iteratedFDeriv ℝ l raw x‖ ≤ L * ((w : ℝ)⁻¹) ^ l := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos w.property l), mul_comm]
      exact h1
    have hLpow : L ≤ L ^ l := by simpa only [pow_one] using pow_le_pow_right₀ hL hl1
    rw [mul_pow]
    exact h2.trans (mul_le_mul_of_nonneg_right hLpow (pow_nonneg (inv_nonneg.mpr w.property.le) l))
  have hChDirect := norm_iteratedFDerivWithin_comp_le hg hRawSm (n := j) (by simp)
    hOpenW.uniqueDiffOn opΩ.uniqueDiffOn hRawW (hZΩ hx)
    (fun l hl => by
      rw [iteratedFDerivWithin_of_isOpen l hOpenW (hRawW (hZΩ hx))]
      exact hOut l hl)
    (fun l hl1 hlj => by
      rw [iteratedFDerivWithin_of_isOpen l opΩ (hZΩ hx)]
      exact hIn l hl1 hlj)
  rw [iteratedFDerivWithin_of_isOpen j opΩ (hZΩ hx), mul_pow, inv_pow] at hChDirect
  have hFac : (j.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hPowL : L ^ j ≤ L ^ N := pow_le_pow_right₀ hL hj
  calc
    (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (g ∘ raw) x‖
        ≤ (w : ℝ) ^ j * ((j.factorial : ℝ) * C_g * (L ^ j * ((w : ℝ) ^ j)⁻¹)) :=
          mul_le_mul_of_nonneg_left hChDirect (pow_nonneg w.property.le j)
    _ = (j.factorial : ℝ) * C_g * L ^ j := by field_simp [(pow_pos w.property j).ne']
    _ ≤ (N.factorial : ℝ) * C_g * L ^ N := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hFac hCg0) hPowL (by positivity) (by positivity)

/-- `b^k`-scaled spatial derivative jet of any smooth `f : E n → V` evaluated at `c₀ + b • u`,
upgraded into unit-space `JetBudget K_j 1` on `E n × Ang`! -/
theorem spatial_iteratedFDeriv_eval_unit_jetBudget {n : ℕ} {Ang V : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : Pos} {O_big : Set (E n)} (opO : IsOpen O_big)
    {c₀ : E n} {f : E n → V} {k K_j : ℕ} {M_f : ℝ}
    (hf : ForcingJet (k + K_j) b O_big O_big f M_f)
    (word : Fin k → Fin n)
    {Ω_u Z_u : Set (E n × Ang)} (opΩ : IsOpen Ω_u) (hZΩ : Z_u ⊆ Ω_u)
    (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big) :
    JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
      (fun q : E n × Ang =>
        (b : ℝ) ^ k • iteratedFDeriv ℝ k f (c₀ + (b : ℝ) • q.1)
          (fun l : Fin k => EuclideanSpace.basisFun (Fin n) ℝ (word l))) M_f := by
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let ev : (E n [×k]→L[ℝ] V) →L[ℝ] V := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E n) V (fun l => e₀ (word l))
  have hEvNorm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]
    calc
      ‖T (fun l => e₀ (word l))‖ ≤ ‖T‖ * ∏ l : Fin k, ‖e₀ (word l)‖ := T.le_opNorm _
      _ = ‖T‖ := by simp [e₀]
  let φ : E n × Ang → E n := fun q => c₀ + (b : ℝ) • q.1
  have hφSm : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_fst.const_smul (b : ℝ))
  let L_aff : E n × Ang →L[ℝ] E n := (b : ℝ) • ContinuousLinearMap.fst ℝ (E n) Ang
  have hφEq : φ = fun q => c₀ + L_aff q := funext fun _ => rfl
  have hLnorm : ‖L_aff‖ ≤ (b : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ b.property.le fun q => ?_
    change ‖(b : ℝ) • q.1‖ ≤ (b : ℝ) * ‖q‖
    rw [norm_smul, Real.norm_of_nonneg b.property.le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le q) b.property.le
  have hIterSm : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k f) O_big := fun x hx =>
    ((hf.smooth.contDiffAt (opO.mem_nhds hx)).iteratedFDeriv_right (m := ∞) (i := k) (by simp)).contDiffWithinAt
  have hSm : ContDiffOn ℝ ∞ (fun q : E n × Ang => (b : ℝ) ^ k • ev (iteratedFDeriv ℝ k f (φ q))) Ω_u :=
    contDiffOn_const.smul (ev.contDiff.comp_contDiffOn (hIterSm.comp hφSm.contDiffOn hMaps))
  refine ⟨hSm.of_le (by simp), hf.budget.2.1, fun j hj q hq => ?_⟩
  rw [one_pow, one_mul]
  have hAt : ContDiffAt ℝ j (fun q' : E n × Ang => ev (iteratedFDeriv ℝ k f (φ q'))) q :=
    ((ev.contDiff.comp_contDiffOn (hIterSm.comp hφSm.contDiffOn hMaps)).contDiffAt
      (opΩ.mem_nhds (hZΩ hq))).of_le (by simp)
  change ‖iteratedFDeriv ℝ j (fun q' : E n × Ang => (b : ℝ) ^ k • ev (iteratedFDeriv ℝ k f (φ q'))) q‖ ≤ M_f
  rw [iteratedFDeriv_const_smul_apply' hAt, norm_smul, Real.norm_of_nonneg (pow_nonneg b.property.le k)]
  have hCompEv := ev.iteratedFDeriv_comp_left
    ((hIterSm.comp hφSm.contDiffOn hMaps).contDiffAt (opΩ.mem_nhds (hZΩ hq))) (i := j) (by simp)
  change (b : ℝ) ^ k * ‖iteratedFDeriv ℝ j (ev ∘ (iteratedFDeriv ℝ k f ∘ φ)) q‖ ≤ M_f
  rw [hCompEv]
  have hEvLe : ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q)‖ ≤
      ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q‖ := by
    calc
      _ ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hEvNorm (norm_nonneg _)
      _ = _ := one_mul _
  -- Compute `iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q` via linear pullback `L_aff`
  have hAffEq : iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q =
      (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)).compContinuousLinearMap (fun _ : Fin j => L_aff) := by
    have hD : ContDiffAt ℝ (j : ℕ∞ω) (iteratedFDeriv ℝ k f) (φ q) :=
      (hIterSm.contDiffAt (opO.mem_nhds (hMaps (hZΩ hq)))).of_le (by simp)
    let g_shift : E n → (E n [×k]→L[ℝ] V) := fun y => iteratedFDeriv ℝ k f (c₀ + y)
    have hgShiftAt : ContDiffAt ℝ j g_shift (L_aff q) := by
      have h1 : ContDiffAt ℝ j (fun y : E n => c₀ + y) (L_aff q) := (contDiff_const.add contDiff_id).contDiffAt
      have h2 : c₀ + L_aff q = φ q := rfl
      exact (h2 ▸ hD).comp (L_aff q) h1
    have hCompL : iteratedFDeriv ℝ j (g_shift ∘ L_aff) q =
        (iteratedFDeriv ℝ j g_shift (L_aff q)).compContinuousLinearMap (fun _ : Fin j => L_aff) := by
      obtain ⟨nbhd, nearby, reg⟩ := hgShiftAt.contDiffOn (m := (j : ℕ∞ω)) le_rfl (by simp)
      obtain ⟨O, hO, openO, pointO⟩ := _root_.mem_nhds_iff.mp nearby
      have openU : IsOpen (L_aff ⁻¹' O) := openO.preimage L_aff.continuous
      have pointU : q ∈ L_aff ⁻¹' O := pointO
      have chain := L_aff.iteratedFDerivWithin_comp_right (reg.mono hO) openO.uniqueDiffOn
        openU.uniqueDiffOn pointU (i := j) le_rfl
      rwa [iteratedFDerivWithin_of_isOpen j openU pointU,
        iteratedFDerivWithin_of_isOpen j openO pointO] at chain
    have hEqF : iteratedFDeriv ℝ k f ∘ φ = g_shift ∘ L_aff := funext fun _ => rfl
    rw [hEqF, hCompL]
    congr 1
    exact iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := iteratedFDeriv ℝ k f) j c₀ (L_aff q)
  have hNormComp : ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q‖ ≤
      (b : ℝ) ^ j * ‖iteratedFDeriv ℝ (j + k) f (φ q)‖ := by
    rw [hAffEq]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)) (fun _ : Fin j => L_aff)
    have hP : (∏ _i : Fin j, ‖L_aff‖) ≤ (b : ℝ) ^ j := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg L_aff) hLnorm j
    have hTow : ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)‖ = ‖iteratedFDeriv ℝ (j + k) f (φ q)‖ := by
      rw [norm_iteratedFDeriv_iteratedFDeriv]
    rw [← hTow]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)‖ * ∏ _i : Fin j, ‖L_aff‖ := h1
      _ ≤ ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)‖ * (b : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = (b : ℝ) ^ j * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (φ q)‖ := mul_comm _ _
  calc
    (b : ℝ) ^ k * ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f ∘ φ) q)‖
        ≤ (b : ℝ) ^ k * ((b : ℝ) ^ j * ‖iteratedFDeriv ℝ (j + k) f (φ q)‖) :=
          mul_le_mul_of_nonneg_left (hEvLe.trans hNormComp) (pow_nonneg b.property.le k)
    _ = (b : ℝ) ^ (j + k) * ‖iteratedFDeriv ℝ (j + k) f (φ q)‖ := by rw [pow_add]; ring
    _ ≤ M_f := hf.budget.2.2 (j + k) (by omega) (φ q) (hMaps (hZΩ hq))

section SeparatedMarkedReceiver

variable {n k : ℕ} {S τ : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]

local notation "X" => E n
local notation "Y" => E (criticalDim n)

/-- Public `ℂ`-linear rebase map on `MvPolynomial (Fin n) ℂ`. -/
def roomRebaseLinear (D₀ : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun := rebasePolynomial D₀ A
  map_add' u v := by
    simp only [rebasePolynomial, MvPolynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r f := rebasePolynomial_scale D₀ A r f

/-- Public `p`-only stress-reading linear map `S →ₗ[ℝ] MvPolynomial (Fin n) ℂ` for `slot ∈ {0, 1}`
(independent of `x` and `G`!). -/
def roomLowerStressRead (j : S ≃ₗ[ℝ] SymmetricSquare X) (H : Matrix (Fin n) (Fin n) ℂ)
    (ξ : StrongDual ℝ X) (col : Fin n → MvPolynomial (Fin n) ℂ) (s : Fin 3) :
    S →ₗ[ℝ] MvPolynomial (Fin n) ℂ where
  toFun v :=
    let T₀ := physicalStressArrays j (fun _ : X => (0 : Y)) (fun _ (_ : Unit) => v) ξ
    ![MvPolynomial.C Complex.I * ∑ i, MvPolynomial.C (T₀.carrier 0 () i) * col i,
      ∑ l, ∑ i, MvPolynomial.C (directionChange (nativeRoot H) (fun t => T₀.direction t 0) l () i) *
        envelopeRow 1 (whitenedHessian H) l (col i),
      0] s
  map_add' u v := by
    have hCar (i : Fin n) :
        physicalKernelSymbol j (fun _ (_ : Unit) => u + v) ξ 0 () i =
          physicalKernelSymbol j (fun _ (_ : Unit) => u) ξ 0 () i +
          physicalKernelSymbol j (fun _ (_ : Unit) => v) ξ 0 () i := by
      simp only [physicalKernelSymbol, map_add, Complex.ofReal_add]
    have hDir (l i : Fin n) :
        directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => u + v)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i =
        directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => u)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i +
        directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => v)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i := by
      simp only [directionChange, physicalKernelSymbol,
        map_add, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    fin_cases s
    · change MvPolynomial.C Complex.I * ∑ i, MvPolynomial.C (physicalKernelSymbol j (fun _ (_ : Unit) => u + v) ξ 0 () i) * col i =
        MvPolynomial.C Complex.I * ∑ i, MvPolynomial.C (physicalKernelSymbol j (fun _ (_ : Unit) => u) ξ 0 () i) * col i +
        MvPolynomial.C Complex.I * ∑ i, MvPolynomial.C (physicalKernelSymbol j (fun _ (_ : Unit) => v) ξ 0 () i) * col i
      simp_rw [hCar]
      simp only [map_add, add_mul, Finset.sum_add_distrib, mul_add]
    · change ∑ l, ∑ i, MvPolynomial.C (directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => u + v)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i) * envelopeRow 1 (whitenedHessian H) l (col i) =
        ∑ l, ∑ i, MvPolynomial.C (directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => u)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i) * envelopeRow 1 (whitenedHessian H) l (col i) +
        ∑ l, ∑ i, MvPolynomial.C (directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => v)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i) * envelopeRow 1 (whitenedHessian H) l (col i)
      simp_rw [hDir]
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    · change (0 : MvPolynomial (Fin n) ℂ) = 0 + 0
      simp only [add_zero]
  map_smul' r v := by
    have push (a : ℝ) (w : MvPolynomial (Fin n) ℂ) : a • w = C (a : ℂ) * w := by
      rw [← IsScalarTower.algebraMap_smul ℂ a w, smul_eq_C_mul]; rfl
    have hCar (i : Fin n) :
        physicalKernelSymbol j (fun _ (_ : Unit) => r • v) ξ 0 () i =
          (r : ℂ) * physicalKernelSymbol j (fun _ (_ : Unit) => v) ξ 0 () i := by
      simp only [physicalKernelSymbol, map_smul, smul_eq_mul, Complex.ofReal_mul]
    have hDir (l i : Fin n) :
        directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => r • v)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i =
        (r : ℂ) * directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => v)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i := by
      simp only [directionChange, physicalKernelSymbol, map_smul,
        smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    fin_cases s
    · change MvPolynomial.C Complex.I * ∑ i, MvPolynomial.C (physicalKernelSymbol j (fun _ (_ : Unit) => r • v) ξ 0 () i) * col i =
        r • (MvPolynomial.C Complex.I * ∑ i, MvPolynomial.C (physicalKernelSymbol j (fun _ (_ : Unit) => v) ξ 0 () i) * col i)
      simp_rw [hCar]
      rw [push, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    · change ∑ l, ∑ i, MvPolynomial.C (directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => r • v)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i) * envelopeRow 1 (whitenedHessian H) l (col i) =
        r • ∑ l, ∑ i, MvPolynomial.C (directionChange (nativeRoot H) (fun t => physicalKernelSymbol j (fun _ (_ : Unit) => v)
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ t)) 0) l () i) * envelopeRow 1 (whitenedHessian H) l (col i)
      simp_rw [hDir]
      rw [push, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    · change (0 : MvPolynomial (Fin n) ℂ) = r • 0
      simp only [smul_zero]

/-- **Public Separated Lifting Identity for `markedReceiverRow`**:
For `s ∈ {0, 1}`: `(WithLp.toLp 2 (fun a => read ((markedReceiverRow ... (p, x)).coeff e)))` equals
`normalSynthesisMap ... x (cov_p)` where `cov_p : StrongDual ℝ S` depends ONLY on `(H p, ξ p, col p)`.
For `s = 2`: it equals `∑ i, a_i(p) • (normalSynthesisMap ... x (homogeneousStress_i x) + μ • freeGramRightInverse (fderiv G x) (e₀ i))`! -/
theorem room_markedReceiverRow_separated {Z : Type*}
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (col : Z → Fin n → MvPolynomial (Fin n) ℂ) (D₀ : ℕ) (p : Z) (s : Fin 3)
    (e : Fin n →₀ ℕ) (read : ℂ →L[ℝ] ℝ) (x : X) :
    let rebase := roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H p))
    let extract : MvPolynomial (Fin n) ℂ →ₗ[ℝ] ℝ :=
      read.toLinearMap.comp (((MvPolynomial.lcoeff ℂ e).comp rebase).restrictScalars ℝ)
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
    (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
        read ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s (p, x)).coeff e)) : Y) =
      if s.val = 2 then
        ∑ i : Fin n, extract (col p i) •
          (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
            μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))
      else
        normalSynthesisMap j μ «G» frame strength x
          ((extract.comp (roomLowerStressRead j (H p) (ξ p) (col p) s)).toContinuousLinearMap) := by
  intro rebase extract e₀
  have hBase := markedReceiverRow_coefficient_lifts basis j μ «G» frame strength H ξ col D₀ p s e read x
  rw [hBase]
  by_cases hs : s.val = 2
  · rw [if_pos hs, if_pos hs]
    have hEq2 : s = (2 : Fin 3) := Fin.ext hs
    subst hEq2
    have hAlg (a : ℝ) (q : MvPolynomial (Fin n) ℂ) : a • q = MvPolynomial.C (a : ℂ) * q := by
      rw [← IsScalarTower.algebraMap_smul ℂ a q, smul_eq_C_mul]; rfl
    let homLin : S →ₗ[ℝ] MvPolynomial (Fin n) ℂ :=
      { toFun := fun v => ∑ i : Fin n,
          MvPolynomial.C ((homogeneousStress j «G» (fun _ => e₀ i) x v : ℝ) : ℂ) * col p i
        map_add' := fun u v => by simp [map_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hAlg, map_mul]; ring }
    have hNorm :
        normalSynthesisMap j μ «G» frame strength x
          ((read.toLinearMap.comp (((MvPolynomial.lcoeff ℂ e).comp
            (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H p)))).restrictScalars ℝ)).comp
              homLin).toContinuousLinearMap =
        ∑ i : Fin n, extract (col p i) •
          normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) := by
      simp_rw [← map_smul]
      rw [← map_sum]
      congr 1
      ext v
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, homLin, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.coe_sum', Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
      have hPush (i : Fin n) :
          MvPolynomial.C ((homogeneousStress j «G» (fun _ => e₀ i) x v : ℝ) : ℂ) * col p i =
            (homogeneousStress j «G» (fun _ => e₀ i) x v) • col p i :=
        (hAlg _ _).symm
      simp_rw [hPush]
      change extract (∑ i : Fin n, (homogeneousStress j «G» (fun _ => e₀ i) x v) • col p i) = _
      rw [map_sum extract]
      refine Finset.sum_congr rfl fun i _ => ?_
      change extract ((homogeneousStress j «G» (fun _ => e₀ i) x v) • col p i) =
        extract (col p i) * homogeneousStress j «G» (fun _ => e₀ i) x v
      rw [map_smul, smul_eq_mul, mul_comm]
    have hLhsNorm :
        normalSynthesisMap j μ «G» frame strength x
          ((read.toLinearMap.comp (((MvPolynomial.lcoeff ℂ e).comp
            (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H p)))).restrictScalars ℝ)).comp
              homLin).toContinuousLinearMap +
          μ • freeGramRightInverse (fderiv ℝ «G» x) (∑ i : Fin n, extract (col p i) • e₀ i) =
        ∑ i : Fin n, (extract (col p i) •
          normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
          extract (col p i) • (μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))) := by
      rw [hNorm, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_comm]
    refine (?_ : _ = _).trans (hLhsNorm.trans (Finset.sum_congr rfl fun i _ => (smul_add _ _ _).symm))
    refine congrArg (· + _) (congrArg (normalSynthesisMap j μ «G» frame strength x) ?_)
    ext v
    rfl
  · rw [if_neg hs]
    have hTan0 : (if s.val = 2 then ∑ i : Fin n, read ((rebase (col p i)).coeff e) • e₀ i else 0) = 0 := if_neg hs
    simp only [hs, ↓reduceIte, map_zero, smul_zero, add_zero]
    refine congrArg (normalSynthesisMap j μ «G» frame strength x) ?_
    ext v
    fin_cases s
    · rfl
    · rfl
    · exact (hs rfl).elim

private lemma jetBudget_finset_sum {E_dom V «ι» : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {w : Pos} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    (s : Finset «ι») {f : «ι» → E_dom → V} {M : ℝ}
    (hf : ∀ i : «ι», JetBudget K w Ω Z (f i) M) :
    JetBudget K w Ω Z (fun x => ∑ i ∈ s, f i x) ((s.card : ℝ) * M) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    jetBudget_sum opΩ hZΩ s f (fun _ => M) (fun i _ => hf i)

/-- **Pure Stage-A Grade-Matched `JetBudget K_j 1` for `b ^ v.1.2.val • nativeTaylorCoefficient`**:
Upgrades unit-space `(u, p)` `JetBudget K_j 1` of `(H, ξ)` (in `compactHessXi`) and grade-matched
`fs` (`≤ C_hist * (1 + gap⁻¹)^posGrade`) + `PhysicalSourceRowGeometry ... (Q_ord + K_j)` +
`ForcingJet (Q_ord + K_j) b` on `μ⁻¹ • rawHessian G` and `normalSynthesisMap` directly into
`JetBudget K_j 1` of the `b ^ v.1.2.val`-scaled `nativeTaylorCoefficient` with pure Stage-A constant
`C_tc * C_hist * (1 + gap⁻¹)^(positiveGrade fs v.1.1.1)`! -/
theorem exists_markedReceiverRow_taylorCoeff_jet_bound {Ang : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang] [FiniteDimensional ℝ Ang]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (D₀ Q_ord K_j : ℕ) (M_H c_pd M_ξ L_hx : ℝ) (hc : 0 < c_pd) (hLhx : 1 ≤ L_hx)
    (cG G₀ H₀ E₀ : ℝ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) (hE₀ : 0 ≤ E₀) :
    let cap := n * (D₀ + 1)
    ∃ C_tc : ℝ, 0 ≤ C_tc ∧
      ∀ (b : Pos) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ («G» : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
        (O_big : Set X), IsOpen O_big →
      ∀ R₀ R_B F₀ E₁ : ℝ,
        PhysicalSourceRowGeometry j μ «G» frame strength O_big O_big b b (Q_ord + K_j) cG G₀ R₀ R_B F₀ E₁ →
      ForcingJet (Q_ord + K_j) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
      ForcingJet (Q_ord + K_j) b O_big O_big (normalSynthesisMap j μ «G» frame strength) E₀ →
      ∀ (c₀ : X) (Ω_u Z_u : Set (X × Ang)), IsOpen Ω_u → Z_u ⊆ Ω_u →
      MapsTo (fun q : X × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big →
      ∀ (H : X × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : X × Ang → StrongDual ℝ X)
        (col : X × Ang → Fin n → MvPolynomial (Fin n) ℂ),
      (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
        (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
      (∀ q ∈ Z_u,
        (WithLp.toLp 2 (fun idx : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) idx.1 idx.2),
         ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n M_H c_pd M_ξ) →
      ContDiffOn ℝ ∞ (fun q : X × Ang =>
        (WithLp.toLp 2 (fun idx : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) idx.1 idx.2),
         ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
      JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u (fun q : X × Ang =>
        (WithLp.toLp 2 (fun idx : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) idx.1 idx.2),
         ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
      (∀ q ∈ Ω_u, ∀ i : Fin n, (col (c₀ + (b : ℝ) • q.1, q.2) i).totalDegree ≤ D₀) →
      ∀ M_col : ℝ, 0 ≤ M_col →
      (∀ i : Fin n, JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
        (fun q : X × Ang => polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)) M_col) →
      ∀ (s : Fin 3) (kOrd : Fin (Q_ord + 1)) (mon : Fin n → Fin (n * cap + Q_ord + 1)) (ri : Bool),
        let rowFn := fun (_ : Unit) a (px : (X × Ang) × X) =>
          markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s px
        let slot : NativeFrozenSlot Unit n cap Q_ord := (((), kOrd), mon)
        JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
          (fun q : X × Ang => (b : ℝ) ^ kOrd.val •
            (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
              channelRead ri (nativeTaylorCoefficient Q_ord cap rowFn Prod.fst (c₀ + (b : ℝ) • q.1, q.2) slot a)) : Y))
          (C_tc * M_col) := by
  classical
  intro cap
  -- Smooth `p`-only coefficient maps on `omegaHess n ×ˢ univ` (open) containing `compactHessXi n M_H c_pd M_ξ`
  let P_hx := HessVec n × StrongDual ℝ X
  let W_hx : Set P_hx := omegaHess n ×ˢ Set.univ
  let K_hx : Set P_hx := compactHessXi n M_H c_pd M_ξ
  have hWhxOpen : IsOpen W_hx := (isOpen_omegaHess n).prod isOpen_univ
  have hKhxComp : IsCompact K_hx := isCompact_compactHessXi n M_H c_pd M_ξ
  have hKhxSub : K_hx ⊆ W_hx := compactHessXi_subset_omegaHess n hc
  let H_sym (p : P_hx) : Matrix (Fin n) (Fin n) ℂ := hessVecToSymMatrix p.1
  have hHsymSm (r c : Fin n) : ContDiffOn ℝ ∞ (fun p : P_hx => H_sym p r c) W_hx := by
    have h1 : ContDiff ℝ ∞ (fun p : P_hx => p.1 (r, c)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (r, c) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun p : P_hx => p.1 (c, r)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (c, r) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp contDiff_fst
    exact ((h1.add h2).div_const 2).contDiffOn
  have hRootSm := (nativeRoot_material_entries H_sym W_hx hHsymSm
    (fun p _ => hessVecToSymMatrix_transpose p.1) (fun p hp => hp.1)).1
  have hWhSm := whitenedHessian_material_entries H_sym W_hx hHsymSm
    (fun p _ => hessVecToSymMatrix_transpose p.1) (fun p hp => hp.1)
  -- For each `(t, ri, i)`, `phi_a p v = channelRead ri ((rebase (D₀+1) (normPhys (H_sym p)) (cutSpaceEquiv v)).coeff (bme t))`
  let Bx := Fin n → Fin (cap + 1)
  let phi_a (t : Bx) (ri : Bool) (p : P_hx) : CutSpace n D₀ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((channelRead ri).toLinearMap.comp
        (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
          (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym p)))).restrictScalars ℝ |>.comp
          ((Submodule.subtype _).comp (cutSpaceEquiv n D₀).toLinearMap |>.restrictScalars ℝ)))
  have hPhiASm (t : Bx) (ri : Bool) : ContDiffOn ℝ ∞ (phi_a t ri) W_hx := by
    apply contDiffOn_clm_apply.mpr
    intro v
    have hReb := rebasePolynomial_smooth W_hx (D₀ + 1) (fun p => normalizedPhysicalMatrix (H_sym p))
      (fun _ => (cutSpaceEquiv n D₀ v).val) (fun r c => contDiffOn_const.mul (hRootSm r c))
      (SmoothCoefficientsOn.const _) (boundedMomentExponent cap t)
    exact (channelRead ri).contDiff.comp_contDiffOn hReb
  -- For each `(s, t, ri, i)`, `phi_cov s t ri i p : CutSpace n D₀ →L[ℝ] StrongDual ℝ S`
  let phi_cov (s : Fin 3) (t : Bx) (ri : Bool) (i : Fin n) (p : P_hx) : CutSpace n D₀ →L[ℝ] StrongDual ℝ S :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v =>
          LinearMap.toContinuousLinearMap
            (((channelRead ri).toLinearMap.comp
              (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
                (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym p)))).restrictScalars ℝ)).comp
              (roomLowerStressRead j (H_sym p) p.2 (fun l => if l = i then (cutSpaceEquiv n D₀ v).val else 0) s))
        map_add' := fun v₁ v₂ => by
          ext w
          let L_ext : MvPolynomial (Fin n) ℂ →ₗ[ℝ] ℝ :=
            (channelRead ri).toLinearMap.comp
              (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
                (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym p)))).restrictScalars ℝ)
          change L_ext (roomLowerStressRead j (H_sym p) p.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ (v₁ + v₂)).val else 0) s w) =
            L_ext (roomLowerStressRead j (H_sym p) p.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ v₁).val else 0) s w) +
            L_ext (roomLowerStressRead j (H_sym p) p.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ v₂).val else 0) s w)
          rw [← map_add]; congr 1
          have hAddV : (cutSpaceEquiv n D₀ (v₁ + v₂)).val =
              (cutSpaceEquiv n D₀ v₁).val + (cutSpaceEquiv n D₀ v₂).val := by
            rw [map_add, Submodule.coe_add]
          have hEnvAdd (m : ℝ) (Hm : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) (p₁ p₂ : MvPolynomial (Fin n) ℂ) :
              PrimaryGaussianTransport.envelopeRow m Hm l (p₁ + p₂) =
                PrimaryGaussianTransport.envelopeRow m Hm l p₁ + PrimaryGaussianTransport.envelopeRow m Hm l p₂ := by
            simp only [PrimaryGaussianTransport.envelopeRow, map_add, mul_add]; ring
          have hEnv0 (l : Fin n) : PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) l 0 = 0 := by
            simp [PrimaryGaussianTransport.envelopeRow]
          let T₀ := physicalStressArrays j (fun _ : X => (0 : Y)) (fun _ (_ : Unit) => w) p.2
          fin_cases s
          · change MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ (v₁ + v₂)).val else 0) =
              MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ v₁).val else 0) +
              MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ v₂).val else 0)
            simp only [hAddV, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_add]
          · change ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym p)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) l (if x = i then (cutSpaceEquiv n D₀ (v₁ + v₂)).val else 0) =
              ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym p)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) l (if x = i then (cutSpaceEquiv n D₀ v₁).val else 0) +
              ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym p)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) l (if x = i then (cutSpaceEquiv n D₀ v₂).val else 0)
            simp only [hAddV, apply_ite (PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) _),
              hEnv0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hEnvAdd, mul_add, Finset.sum_add_distrib]
          · change (0 : MvPolynomial (Fin n) ℂ) = 0 + 0
            simp only [add_zero]
        map_smul' := fun c v => by
          ext w
          let L_ext : MvPolynomial (Fin n) ℂ →ₗ[ℝ] ℝ :=
            (channelRead ri).toLinearMap.comp
              (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
                (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym p)))).restrictScalars ℝ)
          change L_ext (roomLowerStressRead j (H_sym p) p.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ (c • v)).val else 0) s w) =
            c • L_ext (roomLowerStressRead j (H_sym p) p.2
              (fun l => if l = i then (cutSpaceEquiv n D₀ v).val else 0) s w)
          rw [← map_smul]; congr 1
          have hC : (cutSpaceEquiv n D₀ (c • v)).val = (c : ℂ) • (cutSpaceEquiv n D₀ v).val := by
            rw [← Complex.coe_smul c v, map_smul, Submodule.coe_smul_of_tower]
          have hSmulR (q : MvPolynomial (Fin n) ℂ) : c • q = (c : ℂ) • q :=
            (IsScalarTower.algebraMap_smul ℂ c q).symm
          have hEnv (m : ℝ) (Hm : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) (q : MvPolynomial (Fin n) ℂ) :
              PrimaryGaussianTransport.envelopeRow m Hm l ((c : ℂ) • q) =
                (c : ℂ) • PrimaryGaussianTransport.envelopeRow m Hm l q := by
            simp only [PrimaryGaussianTransport.envelopeRow, smul_eq_C_mul, pderiv_C_mul]; ring
          have hEnv0 (l : Fin n) : PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) l 0 = 0 := by
            simp [PrimaryGaussianTransport.envelopeRow]
          let T₀ := physicalStressArrays j (fun _ : X => (0 : Y)) (fun _ (_ : Unit) => w) p.2
          fin_cases s
          · change MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ (c • v)).val else 0) =
              c • (MvPolynomial.C Complex.I * ∑ x, MvPolynomial.C (T₀.carrier 0 () x) * (if x = i then (cutSpaceEquiv n D₀ v).val else 0))
            simp only [hC, hSmulR, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_C_mul]
            ring
          · change ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym p)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) l (if x = i then (cutSpaceEquiv n D₀ (c • v)).val else 0) =
              c • ∑ l, ∑ x, MvPolynomial.C (directionChange (nativeRoot (H_sym p)) (fun t => T₀.direction t 0) l () x) *
                PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) l (if x = i then (cutSpaceEquiv n D₀ v).val else 0)
            simp only [hC, hSmulR, apply_ite (PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) _),
              hEnv0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hEnv, mul_smul_comm, ← Finset.smul_sum]
          · change (0 : MvPolynomial (Fin n) ℂ) = c • 0
            simp only [smul_zero] }
  have hPhiCovSm (s : Fin 3) (t : Bx) (ri : Bool) (i : Fin n) : ContDiffOn ℝ ∞ (phi_cov s t ri i) W_hx := by
    apply contDiffOn_clm_apply.mpr; intro v
    apply contDiffOn_clm_apply.mpr; intro w
    have hReb := rebasePolynomial_smooth W_hx (D₀ + 1) (fun p => normalizedPhysicalMatrix (H_sym p))
      (fun p => roomLowerStressRead j (H_sym p) p.2 (fun l => if l = i then (cutSpaceEquiv n D₀ v).val else 0) s w)
      (fun r c => contDiffOn_const.mul (hRootSm r c)) ?_ (boundedMomentExponent cap t)
    · exact (channelRead ri).contDiff.comp_contDiffOn hReb
    · let rowW := fun (_ : X) (_ : Unit) => w
      have hCar (l : Fin n) : ContDiffOn ℝ ∞ (fun p : P_hx => physicalKernelSymbol j rowW p.2 0 () l) W_hx :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_snd.clm_apply contDiffOn_const)
      have hDir (l r : Fin n) : ContDiffOn ℝ ∞ (fun p : P_hx =>
          directionChange (nativeRoot (H_sym p))
            (fun q => physicalKernelSymbol j rowW (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ q)) 0)
            r () l) W_hx :=
        ContDiffOn.sum fun q _ => (Complex.ofRealCLM.contDiff.comp_contDiffOn (hRootSm r q)).mul contDiffOn_const
      have hC1 (l : Fin n) : SmoothCoefficientsOn W_hx
          (fun p : P_hx => (MvPolynomial.C (physicalKernelSymbol j rowW p.2 0 () l) : MvPolynomial (Fin n) ℂ)) := by
        simpa only [smul_eq_C_mul, mul_one] using
          SmoothCoefficientsOn.scale (hCar l) (SmoothCoefficientsOn.const (1 : MvPolynomial (Fin n) ℂ))
      have hD1 (l r : Fin n) : SmoothCoefficientsOn W_hx
          (fun p : P_hx => (MvPolynomial.C (directionChange (nativeRoot (H_sym p))
            (fun q => physicalKernelSymbol j rowW (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ q)) 0)
            r () l) : MvPolynomial (Fin n) ℂ)) := by
        simpa only [smul_eq_C_mul, mul_one] using
          SmoothCoefficientsOn.scale (hDir l r) (SmoothCoefficientsOn.const (1 : MvPolynomial (Fin n) ℂ))
      fin_cases s
      · change SmoothCoefficientsOn W_hx (fun p : P_hx => MvPolynomial.C Complex.I *
          ∑ l : Fin n, MvPolynomial.C (physicalKernelSymbol j rowW p.2 0 () l) *
            (if l = i then (cutSpaceEquiv n D₀ v).val else 0))
        exact (SmoothCoefficientsOn.const _).mul (SmoothCoefficientsOn.sum Finset.univ _ fun l _ =>
          (hC1 l).mul (SmoothCoefficientsOn.const _))
      · change SmoothCoefficientsOn W_hx (fun p : P_hx =>
          ∑ r : Fin n, ∑ l : Fin n,
            MvPolynomial.C (directionChange (nativeRoot (H_sym p))
              (fun q => physicalKernelSymbol j rowW (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ q)) 0)
              r () l) *
            PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H_sym p)) r
              (if l = i then (cutSpaceEquiv n D₀ v).val else 0))
        exact SmoothCoefficientsOn.sum Finset.univ _ fun r _ =>
          SmoothCoefficientsOn.sum Finset.univ _ fun l _ =>
            (hD1 l r).mul
              (materialEnvelope_regular W_hx (fun p => whitenedHessian (H_sym p)) _ hWhSm
                (SmoothCoefficientsOn.const _) r)
      · change SmoothCoefficientsOn W_hx (fun _ : P_hx => (0 : MvPolynomial (Fin n) ℂ))
        exact SmoothCoefficientsOn.const 0
  -- Aggregate finite Stage-A pullback prices over `(t, ri)` and `(s, t, ri, i)`
  choose F_a hFa0 hFaSpec using fun p : Bx × Bool =>
    exists_compact_pullback_jetBudget (E_dom := X × Ang) K_j hWhxOpen hKhxComp hKhxSub
      (phi_a p.1 p.2) (hPhiASm p.1 p.2) L_hx hLhx
  choose F_cov hFcov0 hFcovSpec using fun p : (Fin 3 × Bx) × (Bool × Fin n) =>
    exists_compact_pullback_jetBudget (E_dom := X × Ang) K_j hWhxOpen hKhxComp hKhxSub
      (phi_cov p.1.1 p.1.2 p.2.1 p.2.2) (hPhiCovSm p.1.1 p.1.2 p.2.1 p.2.2) L_hx hLhx
  obtain ⟨M_Fa, hMFa⟩ := (Set.finite_range F_a).bddAbove
  obtain ⟨M_Fcov, hMFcov⟩ := (Set.finite_range F_cov).bddAbove
  let B_a : ℝ := max 0 M_Fa
  let B_cov : ℝ := max 0 M_Fcov
  have hBa0 : 0 ≤ B_a := le_max_left _ _
  have hBcov0 : 0 ≤ B_cov := le_max_left _ _
  obtain ⟨R_tan, C_chr, hRtan0, hCchr0, hGeoTan⟩ :=
    PhysicalSourceRowGeometry.tangent_and_constant_stress_jets_of_raw (k := k) j (Q_ord + K_j) cG G₀ H₀ hcG hG₀ hH₀
  let B_gvec : ℝ := (2 : ℝ) ^ (Q_ord + K_j) * E₀ * C_chr + R_tan
  -- Direct pure Stage-A bilinear norm for `apply : (StrongDual ℝ S →L[ℝ] Y) →L[ℝ] StrongDual ℝ S →L[ℝ] Y` (`‖·‖ ≤ 1`)
  let B_term : ℝ := max
    ((n : ℝ) * ((2 : ℝ) ^ K_j * ((2 : ℝ) ^ K_j * B_a) * B_gvec))
    ((n : ℝ) * ((2 : ℝ) ^ K_j * E₀ * ((2 : ℝ) ^ K_j * B_cov)))
  let C_tc : ℝ := (cap + 1 : ℝ) ^ n * ((max 1 (n : ℝ)) ^ Q_ord) * B_term
  refine ⟨C_tc, by dsimp only [C_tc, B_term, B_gvec]; positivity, ?_⟩
  intro b μ hμ hμ1 «G» frame strength O_big opO R₀ R_B F₀ E₁ hGeo hHess hSyn
    c₀ Ω_u Z_u opΩ hZΩ hMaps H ξ col hHsym hHXMem hHXSm hHXJet hColDeg M_col hMcol hColJet
    s kOrd mon ri rowFn slot
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let hxRaw : X × Ang → P_hx := fun q =>
    (WithLp.toLp 2 (fun idx : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) idx.1 idx.2),
     ξ (c₀ + (b : ℝ) • q.1, q.2))
  have hRawW : MapsTo hxRaw Ω_u W_hx := fun q hq => by
    refine ⟨?_, mem_univ _⟩
    change (phaseImaginaryWeight (hessVecToSymMatrix (hxRaw q).1)).PosDef
    have hEq : hessVecToSymMatrix (hxRaw q).1 = H (c₀ + (b : ℝ) • q.1, q.2) :=
      hessVecToSymMatrix_of_symm _ (hHsym q hq).1
    rw [hEq]; exact (hHsym q hq).2
  obtain ⟨hTanJet, hChrJet⟩ := hGeoTan b μ hμ hμ1 «G» frame strength O_big O_big opO Subset.rfl R₀ R_B F₀ E₁ hGeo hHess
  have hGvecJet (i : Fin n) :
      ForcingJet (Q_ord + K_j) b O_big O_big
        (fun x => normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
          μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i)) B_gvec := by
    have h1 := ForcingJet.bilinear opO Subset.rfl
      (ContinuousLinearMap.id ℝ (StrongDual ℝ S →L[ℝ] Y))
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => T.le_opNorm v)
      hSyn ((hChrJet (e₀ i)).increase (show C_chr * ‖e₀ i‖ ≤ C_chr by simp [e₀]))
    let evI : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y (e₀ i)
    have hEvI : ‖evI‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      rw [one_mul]; exact (T.le_opNorm (e₀ i)).trans (by simp [e₀])
    have h2 := ((ForcingJet.linear opO Subset.rfl evI hTanJet).increase
      ((mul_le_mul_of_nonneg_right hEvI hRtan0).trans_eq (one_mul _)))
    have h2s : ForcingJet (Q_ord + K_j) b O_big O_big
        (fun x => μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i)) R_tan :=
      (ForcingJet.scale opO Subset.rfl μ h2).increase
        (by rw [abs_of_pos hμ]; exact mul_le_of_le_one_left hRtan0 hμ1)
    exact ForcingJet.add opO Subset.rfl h1 h2s
  -- For any fixed `(t : Bx, word : Fin kOrd.val → Fin n)`, bound `b ^ kOrd * D_x^{kOrd}(row_vec)(c₀ + b•u)(word)`
  have hWordJet (t : Bx) (word : Fin kOrd.val → Fin n) :
      JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
        (fun q : X × Ang => (b : ℝ) ^ kOrd.val •
          iteratedFDeriv ℝ kOrd.val (fun x =>
            (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
              channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
                ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y))
            (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l)))
        (B_term * M_col) := by
    have hkLe : kOrd.val + K_j ≤ Q_ord + K_j := Nat.add_le_add_right (Nat.lt_succ_iff.mp kOrd.isLt) K_j
    by_cases hs : s.val = 2
    · -- Case `s = 2`: `∑ i, a_i(q) • (b^k • D_x^k G_vec_i (c₀ + b•u)(word))`
      have hTerm2 (i : Fin n) :
          JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
            (fun q : X × Ang =>
              phi_a t ri (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)) •
                ((b : ℝ) ^ kOrd.val • iteratedFDeriv ℝ kOrd.val
                  (fun x => normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
                    μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))
                  (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l))))
            ((2 : ℝ) ^ K_j * ((2 : ℝ) ^ K_j * B_a * M_col) * B_gvec) := by
        have hPa := jetBudget_increase
          (hFaSpec (t, ri) ⟨1, one_pos⟩ opΩ hZΩ hxRaw hHXSm hRawW hHXMem hHXJet)
          ((hMFa ⟨(t, ri), rfl⟩).trans (le_max_right 0 M_Fa))
        have hAi : JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
            (fun q => phi_a t ri (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)))
            ((2 : ℝ) ^ K_j * B_a * M_col) :=
          JetBudget.bilinear opΩ hZΩ (ContinuousLinearMap.id ℝ (CutSpace n D₀ →L[ℝ] ℝ))
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
              rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => T.le_opNorm v)
            hPa (hColJet i)
        have hGvLower : ForcingJet (kOrd.val + K_j) b O_big O_big
            (fun x => normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
              μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i)) B_gvec :=
          ⟨(hGvecJet i).smooth, (hGvecJet i).smooth.of_le (by simp), (hGvecJet i).budget.2.1,
            fun m hm => (hGvecJet i).budget.2.2 m (hm.trans hkLe)⟩
        have hGv := spatial_iteratedFDeriv_eval_unit_jetBudget opO hGvLower word opΩ hZΩ hMaps
        exact JetBudget.smul opΩ hZΩ hAi hGv
      have hSum2 := jetBudget_finset_sum opΩ hZΩ Finset.univ hTerm2
      have hBd2 : (n : ℝ) * ((2 : ℝ) ^ K_j * ((2 : ℝ) ^ K_j * B_a * M_col) * B_gvec) ≤ B_term * M_col := by
        have h1 : (n : ℝ) * ((2 : ℝ) ^ K_j * ((2 : ℝ) ^ K_j * B_a) * B_gvec) ≤ B_term := le_max_left _ _
        calc
          (n : ℝ) * ((2 : ℝ) ^ K_j * ((2 : ℝ) ^ K_j * B_a * M_col) * B_gvec)
              = ((n : ℝ) * ((2 : ℝ) ^ K_j * ((2 : ℝ) ^ K_j * B_a) * B_gvec)) * M_col := by ring
          _ ≤ B_term * M_col := mul_le_mul_of_nonneg_right h1 hMcol
      refine jetBudget_congr opΩ hZΩ (jetBudget_increase (by simpa [Fintype.card_fin] using hSum2) hBd2) fun q hq => ?_
      have hFunEq :
          (fun x => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y)) =
          fun x => ∑ i : Fin n,
            phi_a t ri (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)) •
              (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
                μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i)) := by
        funext x
        rw [room_markedReceiverRow_separated basis j μ «G» frame strength H ξ col D₀ (c₀ + (b : ℝ) • q.1, q.2) s
          (boundedMomentExponent cap t) (channelRead ri) x, if_pos hs]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine congrArg (· • (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
          μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))) ?_
        dsimp only [phi_a, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          Submodule.coe_subtype, LinearEquiv.coe_coe, H_sym]
        rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1, cutSpaceEquiv_polyCutVec (hColDeg q hq i)]
      rw [hFunEq]
      have hSmoothTerm (i : Fin n) : ContDiffAt ℝ kOrd.val
          (fun x => phi_a t ri (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)) •
            (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
              μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))) (c₀ + (b : ℝ) • q.1) :=
        (((hGvecJet i).smooth.contDiffAt (opO.mem_nhds (hMaps hq))).const_smul _).of_le (by simp)
      rw [iteratedFDeriv_fun_sum_apply (fun i _ => hSmoothTerm i), ContinuousMultilinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedFDeriv_const_smul_apply' (((hGvecJet i).smooth.contDiffAt (opO.mem_nhds (hMaps hq))).of_le (by simp)),
        ContinuousMultilinearMap.smul_apply, smul_comm]
    · -- Case `s ∈ {0, 1}`: `(b^k • D_x^k normalSynthesisMap(c₀ + b•u)(word)) (∑ i, phi_cov ... i (hxRaw q) (polyCutVec (col i)))`
      have hSynLower : ForcingJet (kOrd.val + K_j) b O_big O_big (normalSynthesisMap j μ «G» frame strength) E₀ :=
        ⟨hSyn.smooth, hSyn.smooth.of_le (by simp), hSyn.budget.2.1, fun m hm => hSyn.budget.2.2 m (hm.trans hkLe)⟩
      have hSynUnit := spatial_iteratedFDeriv_eval_unit_jetBudget opO hSynLower word opΩ hZΩ hMaps
      have hTerm01 (i : Fin n) :
          JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
            (fun q : X × Ang =>
              ((b : ℝ) ^ kOrd.val • iteratedFDeriv ℝ kOrd.val (normalSynthesisMap j μ «G» frame strength)
                (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l)))
                (phi_cov s t ri i (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i))))
            ((2 : ℝ) ^ K_j * E₀ * ((2 : ℝ) ^ K_j * B_cov * M_col)) := by
        have hPc := jetBudget_increase
          (hFcovSpec ((s, t), (ri, i)) ⟨1, one_pos⟩ opΩ hZΩ hxRaw hHXSm hRawW hHXMem hHXJet)
          ((hMFcov ⟨((s, t), (ri, i)), rfl⟩).trans (le_max_right 0 M_Fcov))
        have hCovI : JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
            (fun q => phi_cov s t ri i (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)))
            ((2 : ℝ) ^ K_j * B_cov * M_col) :=
          JetBudget.bilinear opΩ hZΩ (ContinuousLinearMap.id ℝ (CutSpace n D₀ →L[ℝ] StrongDual ℝ S))
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
              rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => T.le_opNorm v)
            hPc (hColJet i)
        exact JetBudget.bilinear opΩ hZΩ (ContinuousLinearMap.id ℝ (StrongDual ℝ S →L[ℝ] Y))
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
            rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => T.le_opNorm v)
          hSynUnit hCovI
      have hSum01 := jetBudget_finset_sum opΩ hZΩ Finset.univ hTerm01
      have hBd01 : (n : ℝ) * ((2 : ℝ) ^ K_j * E₀ * ((2 : ℝ) ^ K_j * B_cov * M_col)) ≤ B_term * M_col := by
        have h1 : (n : ℝ) * ((2 : ℝ) ^ K_j * E₀ * ((2 : ℝ) ^ K_j * B_cov)) ≤ B_term := le_max_right _ _
        calc
          (n : ℝ) * ((2 : ℝ) ^ K_j * E₀ * ((2 : ℝ) ^ K_j * B_cov * M_col))
              = ((n : ℝ) * ((2 : ℝ) ^ K_j * E₀ * ((2 : ℝ) ^ K_j * B_cov))) * M_col := by ring
          _ ≤ B_term * M_col := mul_le_mul_of_nonneg_right h1 hMcol
      refine jetBudget_congr opΩ hZΩ (jetBudget_increase (by simpa [Fintype.card_fin] using hSum01) hBd01) fun q hq => ?_
      let covSum : StrongDual ℝ S :=
        ∑ i : Fin n, phi_cov s t ri i (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i))
      have hCovEq : covSum =
          (((channelRead ri).toLinearMap.comp
            (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
              (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H (c₀ + (b : ℝ) • q.1, q.2))))).restrictScalars ℝ)).comp
            (roomLowerStressRead j (H (c₀ + (b : ℝ) • q.1, q.2)) (ξ (c₀ + (b : ℝ) • q.1, q.2))
              (col (c₀ + (b : ℝ) • q.1, q.2)) s)).toContinuousLinearMap := by
        ext w
        let L_ext : MvPolynomial (Fin n) ℂ →ₗ[ℝ] ℝ :=
          (channelRead ri).toLinearMap.comp
            (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
              (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H (c₀ + (b : ℝ) • q.1, q.2))))).restrictScalars ℝ)
        have hH : H_sym (hxRaw q) = H (c₀ + (b : ℝ) • q.1, q.2) :=
          hessVecToSymMatrix_of_symm _ (hHsym q hq).1
        have hCovAt (i : Fin n) :
            phi_cov s t ri i (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)) w =
              L_ext (roomLowerStressRead j (H (c₀ + (b : ℝ) • q.1, q.2)) (ξ (c₀ + (b : ℝ) • q.1, q.2))
                (fun l => if l = i then (cutSpaceEquiv n D₀ (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i))).val else 0) s w) := by
          change ((channelRead ri).toLinearMap.comp
            (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
              (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H_sym (hxRaw q))))).restrictScalars ℝ))
            (roomLowerStressRead j (H_sym (hxRaw q)) (ξ (c₀ + (b : ℝ) • q.1, q.2))
              (fun l => if l = i then (cutSpaceEquiv n D₀ (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i))).val else 0) s w) = _
          rw [hH]
        have hSumC : ∑ i : Fin n,
            roomLowerStressRead j (H (c₀ + (b : ℝ) • q.1, q.2)) (ξ (c₀ + (b : ℝ) • q.1, q.2))
              (fun l => if l = i then (cutSpaceEquiv n D₀ (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i))).val else 0) s w =
            roomLowerStressRead j (H (c₀ + (b : ℝ) • q.1, q.2)) (ξ (c₀ + (b : ℝ) • q.1, q.2))
              (col (c₀ + (b : ℝ) • q.1, q.2)) s w := by
          have hCut (i : Fin n) : (cutSpaceEquiv n D₀ (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i))).val =
              col (c₀ + (b : ℝ) • q.1, q.2) i := cutSpaceEquiv_polyCutVec (hColDeg q hq i)
          simp_rw [hCut]
          let T₀ := physicalStressArrays j (fun _ : X => (0 : Y)) (fun _ (_ : Unit) => w) (ξ (c₀ + (b : ℝ) • q.1, q.2))
          fin_cases s
          · change ∑ i : Fin n, MvPolynomial.C Complex.I * ∑ l : Fin n, MvPolynomial.C (T₀.carrier 0 () l) *
                (if l = i then col (c₀ + (b : ℝ) • q.1, q.2) i else 0) =
              MvPolynomial.C Complex.I * ∑ l : Fin n, MvPolynomial.C (T₀.carrier 0 () l) * col (c₀ + (b : ℝ) • q.1, q.2) l
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          · change ∑ i : Fin n, ∑ l : Fin n, ∑ r : Fin n,
                MvPolynomial.C (directionChange (nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2))) (fun t => T₀.direction t 0) l () r) *
                  PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2))) l
                    (if r = i then col (c₀ + (b : ℝ) • q.1, q.2) i else 0) =
              ∑ l : Fin n, ∑ r : Fin n,
                MvPolynomial.C (directionChange (nativeRoot (H (c₀ + (b : ℝ) • q.1, q.2))) (fun t => T₀.direction t 0) l () r) *
                  PrimaryGaussianTransport.envelopeRow 1 (whitenedHessian (H (c₀ + (b : ℝ) • q.1, q.2))) l
                    (col (c₀ + (b : ℝ) • q.1, q.2) r)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            have hEnv0 (m : ℝ) (Hm : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) :
                PrimaryGaussianTransport.envelopeRow m Hm l 0 = 0 := by
              simp [PrimaryGaussianTransport.envelopeRow]
            simp only [apply_ite (PrimaryGaussianTransport.envelopeRow 1 _ l), hEnv0, mul_ite, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · change ∑ _i : Fin n, (0 : MvPolynomial (Fin n) ℂ) = 0
            simp only [Finset.sum_const_zero]
        change (∑ i : Fin n, phi_cov s t ri i (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i))) w =
          L_ext (roomLowerStressRead j (H (c₀ + (b : ℝ) • q.1, q.2)) (ξ (c₀ + (b : ℝ) • q.1, q.2))
            (col (c₀ + (b : ℝ) • q.1, q.2)) s w)
        rw [ContinuousLinearMap.sum_apply]
        simp_rw [hCovAt]
        rw [← map_sum L_ext]
        exact congrArg L_ext hSumC
      have hFunEq :
          (fun x => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y)) =
          (ContinuousLinearMap.apply ℝ Y covSum) ∘ (normalSynthesisMap j μ «G» frame strength) := by
        funext x
        rw [room_markedReceiverRow_separated basis j μ «G» frame strength H ξ col D₀ (c₀ + (b : ℝ) • q.1, q.2) s
          (boundedMomentExponent cap t) (channelRead ri) x, if_neg hs, ← hCovEq]
        rfl
      have hDerivEq :
          iteratedFDeriv ℝ kOrd.val
            (fun x => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
              channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
                ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y))
            (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l)) =
          iteratedFDeriv ℝ kOrd.val (normalSynthesisMap j μ «G» frame strength)
            (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l)) covSum := by
        rw [hFunEq, (ContinuousLinearMap.apply ℝ Y covSum).iteratedFDeriv_comp_left
          (hSyn.smooth.contDiffAt (opO.mem_nhds (hMaps hq))) (i := kOrd.val) (by simp)]
        rfl
      change ∑ i : Fin n, ((b : ℝ) ^ kOrd.val •
          iteratedFDeriv ℝ kOrd.val (normalSynthesisMap j μ «G» frame strength) (c₀ + (b : ℝ) • q.1)
            (fun l => e₀ (word l)))
          (phi_cov s t ri i (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i))) =
        (b : ℝ) ^ kOrd.val •
          iteratedFDeriv ℝ kOrd.val
            (fun x => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
              channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
                ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y))
            (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l))
      rw [hDerivEq]
      change ∑ i : Fin n, (b : ℝ) ^ kOrd.val •
          (iteratedFDeriv ℝ kOrd.val (normalSynthesisMap j μ «G» frame strength) (c₀ + (b : ℝ) • q.1)
            (fun l => e₀ (word l))
            (phi_cov s t ri i (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)))) =
        (b : ℝ) ^ kOrd.val •
          (iteratedFDeriv ℝ kOrd.val (normalSynthesisMap j μ «G» frame strength) (c₀ + (b : ℝ) • q.1)
            (fun l => e₀ (word l)) covSum)
      dsimp only [covSum]
      rw [map_sum, Finset.smul_sum]
  -- Assemble the finite double sum defining `nativeTaylorCoefficient` (`frozenRow` over `t : Bx`, `entryTaylor` over `word`)
  let α : Fin n →₀ ℕ := boundedMomentExponent (n * cap + Q_ord) mon
  let c_mon (t : Bx) (word : Fin kOrd.val → Fin n) : ℝ :=
    if α = boundedMomentExponent cap t + ∑ l : Fin kOrd.val, Finsupp.single (word l) 1 then
      ((kOrd.val.factorial : ℝ))⁻¹
    else 0
  have hCmonLe (t : Bx) (word : Fin kOrd.val → Fin n) : |c_mon t word| ≤ ((kOrd.val.factorial : ℝ))⁻¹ := by
    dsimp only [c_mon]
    split_ifs
    · rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    · rw [abs_zero]; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have hPairJet (tw : Bx × (Fin kOrd.val → Fin n)) :
      JetBudget K_j ⟨1, one_pos⟩ Ω_u Z_u
        (fun q : X × Ang => c_mon tw.1 tw.2 • ((b : ℝ) ^ kOrd.val •
          iteratedFDeriv ℝ kOrd.val (fun x =>
            (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
              channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
                ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap tw.1))) : Y))
            (c₀ + (b : ℝ) • q.1) (fun l => e₀ (tw.2 l))))
        (((kOrd.val.factorial : ℝ))⁻¹ * (B_term * M_col)) := by
    refine jetBudget_increase (JetBudget.const_smul opΩ hZΩ (c_mon tw.1 tw.2) (hWordJet tw.1 tw.2)) ?_
    exact mul_le_mul_of_nonneg_right (hCmonLe tw.1 tw.2) (by dsimp only [B_term, B_gvec]; positivity)
  have hDoubleSum := jetBudget_finset_sum opΩ hZΩ (Finset.univ : Finset (Bx × (Fin kOrd.val → Fin n))) hPairJet
  have hCardEq : ((Finset.univ : Finset (Bx × (Fin kOrd.val → Fin n))).card : ℝ) =
      (cap + 1 : ℝ) ^ n * (n : ℝ) ^ kOrd.val := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Bx,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have hFacLe : (n : ℝ) ^ kOrd.val * ((kOrd.val.factorial : ℝ))⁻¹ ≤ (max 1 (n : ℝ)) ^ Q_ord := by
    have h1 : (1 : ℝ) ≤ (kOrd.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos kOrd.val
    have h2 : (n : ℝ) ^ kOrd.val ≤ (max 1 (n : ℝ)) ^ Q_ord :=
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right 1 (n : ℝ)) kOrd.val).trans
        (pow_le_pow_right₀ (le_max_left 1 (n : ℝ)) (Nat.lt_succ_iff.mp kOrd.isLt))
    rw [← div_eq_mul_inv]
    exact (div_le_self (pow_nonneg (Nat.cast_nonneg n) kOrd.val) h1).trans h2
  have hTotBd :
      ((Finset.univ : Finset (Bx × (Fin kOrd.val → Fin n))).card : ℝ) *
        (((kOrd.val.factorial : ℝ))⁻¹ * (B_term * M_col)) ≤ C_tc * M_col := by
    rw [hCardEq]
    dsimp only [C_tc]
    have hBM : 0 ≤ B_term * M_col := by dsimp only [B_term, B_gvec]; positivity
    calc
      (cap + 1 : ℝ) ^ n * (n : ℝ) ^ kOrd.val * (((kOrd.val.factorial : ℝ))⁻¹ * (B_term * M_col))
          = (cap + 1 : ℝ) ^ n * ((n : ℝ) ^ kOrd.val * ((kOrd.val.factorial : ℝ))⁻¹) * (B_term * M_col) := by ring
      _ ≤ (cap + 1 : ℝ) ^ n * (max 1 (n : ℝ)) ^ Q_ord * (B_term * M_col) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFacLe (by positivity)) hBM
      _ = (cap + 1 : ℝ) ^ n * (max 1 (n : ℝ)) ^ Q_ord * B_term * M_col := by ring
  refine jetBudget_congr opΩ hZΩ (jetBudget_increase hDoubleSum hTotBd) fun q hq => ?_
  ext a
  rw [eucl_sum_apply]
  simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  -- Direct coordinate identification via `proj a` and `channelRead ri` commuting with `iteratedFDeriv`
  let prA : Y →L[ℝ] ℝ := EuclideanSpace.proj a
  have hPull (t : Bx) (word : Fin kOrd.val → Fin n) :
      (iteratedFDeriv ℝ kOrd.val (fun x =>
        (WithLp.toLp 2 (fun c' : Fin (criticalDim n) =>
          channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ c' s
            ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y))
        (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l))) a =
      channelRead ri (iteratedFDeriv ℝ kOrd.val (fun x =>
        (markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
          ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))
        (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l))) := by
    have hVecSm : ContDiffAt ℝ kOrd.val (fun x =>
        (WithLp.toLp 2 (fun c' : Fin (criticalDim n) =>
          channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ c' s
            ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y))
        (c₀ + (b : ℝ) • q.1) := by
      -- Follows from `room_markedReceiverRow_separated` and smoothness of `normalSynthesisMap`, `G_vec`
      by_cases hs : s.val = 2
      · have hEqF : (fun x => (WithLp.toLp 2 (fun c' : Fin (criticalDim n) =>
            channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ c' s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y)) =
            fun x => ∑ i : Fin n, phi_a t ri (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)) •
              (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
                μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i)) := by
          funext x
          rw [room_markedReceiverRow_separated basis j μ «G» frame strength H ξ col D₀ (c₀ + (b : ℝ) • q.1, q.2) s
            (boundedMomentExponent cap t) (channelRead ri) x, if_pos hs]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine congrArg (· • (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
            μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))) ?_
          dsimp only [phi_a, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.restrictScalars_apply,
            Submodule.coe_subtype, LinearEquiv.coe_coe, H_sym]
          rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1, cutSpaceEquiv_polyCutVec (hColDeg q hq i)]
        rw [hEqF]
        exact ContDiffAt.sum fun i _ =>
          (((hGvecJet i).smooth.contDiffAt (opO.mem_nhds (hMaps hq))).const_smul _).of_le (by simp)
      · have hEqF : (fun x => (WithLp.toLp 2 (fun c' : Fin (criticalDim n) =>
            channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ c' s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y)) =
            fun x => normalSynthesisMap j μ «G» frame strength x
              ((((channelRead ri).toLinearMap.comp
                (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
                  (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H (c₀ + (b : ℝ) • q.1, q.2))))).restrictScalars ℝ)).comp
                (roomLowerStressRead j (H (c₀ + (b : ℝ) • q.1, q.2)) (ξ (c₀ + (b : ℝ) • q.1, q.2))
                  (col (c₀ + (b : ℝ) • q.1, q.2)) s)).toContinuousLinearMap) := by
          funext x
          rw [room_markedReceiverRow_separated basis j μ «G» frame strength H ξ col D₀ (c₀ + (b : ℝ) • q.1, q.2) s
            (boundedMomentExponent cap t) (channelRead ri) x, if_neg hs]
        rw [hEqF]
        exact ((hSyn.smooth.contDiffAt (opO.mem_nhds (hMaps hq))).clm_apply contDiffAt_const).of_le (by simp)
    have hProjL := prA.iteratedFDeriv_comp_left hVecSm (i := kOrd.val) le_rfl
    have hLhsEq : (iteratedFDeriv ℝ kOrd.val (fun x =>
        (WithLp.toLp 2 (fun c' : Fin (criticalDim n) =>
          channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ c' s
            ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) : Y))
        (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l))) a =
        iteratedFDeriv ℝ kOrd.val (fun x =>
          channelRead ri ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
            ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t)))
        (c₀ + (b : ℝ) • q.1) (fun l => e₀ (word l)) := by
      have h1 := congrArg (fun M : X [×kOrd.val]→L[ℝ] ℝ => M (fun l => e₀ (word l))) hProjL
      exact h1.symm
    rw [hLhsEq]
    -- `channelRead ri` commutes with `iteratedFDeriv`
    have hComplexSm : ContDiffAt ℝ kOrd.val (fun x =>
        (markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
          ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t)) (c₀ + (b : ℝ) • q.1) := by
      have hPartSm (ri' : Bool) : ContDiffAt ℝ kOrd.val (fun x =>
          channelRead ri' ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
            ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) (c₀ + (b : ℝ) • q.1) := by
        by_cases hs : s.val = 2
        · have hEqF : (fun x => channelRead ri' ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) =
              fun x => (∑ i : Fin n, phi_a t ri' (hxRaw q) (polyCutVec D₀ (col (c₀ + (b : ℝ) • q.1, q.2) i)) •
                (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
                  μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))) a := by
            funext x
            have hSep := congrArg (fun v : Y => v a)
              (room_markedReceiverRow_separated basis j μ «G» frame strength H ξ col D₀ (c₀ + (b : ℝ) • q.1, q.2) s
                (boundedMomentExponent cap t) (channelRead ri') x)
            rw [if_pos hs] at hSep
            rw [PiLp.toLp_apply] at hSep
            rw [hSep]
            refine congrArg (fun v : Y => v a) (Finset.sum_congr rfl fun i _ => ?_)
            refine congrArg (· • (normalSynthesisMap j μ «G» frame strength x (homogeneousStress j «G» (fun _ => e₀ i) x) +
              μ • freeGramRightInverse (fderiv ℝ «G» x) (e₀ i))) ?_
            dsimp only [phi_a, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.restrictScalars_apply,
              Submodule.coe_subtype, LinearEquiv.coe_coe, H_sym]
            rw [hessVecToSymMatrix_of_symm _ (hHsym q hq).1, cutSpaceEquiv_polyCutVec (hColDeg q hq i)]
          rw [hEqF]
          exact prA.contDiff.contDiffAt.comp _ (ContDiffAt.sum fun i _ =>
            (((hGvecJet i).smooth.contDiffAt (opO.mem_nhds (hMaps hq))).const_smul _).of_le (by simp))
        · have hEqF : (fun x => channelRead ri' ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) =
              fun x => (normalSynthesisMap j μ «G» frame strength x
                ((((channelRead ri').toLinearMap.comp
                  (((MvPolynomial.lcoeff ℂ (boundedMomentExponent cap t)).comp
                    (roomRebaseLinear (D₀ + 1) (normalizedPhysicalMatrix (H (c₀ + (b : ℝ) • q.1, q.2))))).restrictScalars ℝ)).comp
                  (roomLowerStressRead j (H (c₀ + (b : ℝ) • q.1, q.2)) (ξ (c₀ + (b : ℝ) • q.1, q.2))
                    (col (c₀ + (b : ℝ) • q.1, q.2)) s)).toContinuousLinearMap)) a := by
            funext x
            have hSep := congrArg (fun v : Y => v a)
              (room_markedReceiverRow_separated basis j μ «G» frame strength H ξ col D₀ (c₀ + (b : ℝ) • q.1, q.2) s
                (boundedMomentExponent cap t) (channelRead ri') x)
            rw [if_neg hs] at hSep
            exact hSep
          rw [hEqF]
          exact prA.contDiff.contDiffAt.comp _
            (((hSyn.smooth.contDiffAt (opO.mem_nhds (hMaps hq))).clm_apply contDiffAt_const).of_le (by simp))
      have hFunC : (fun x => (markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
          ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t)) =
          fun x => Complex.ofRealCLM (channelRead false ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) +
            Complex.I • Complex.ofRealCLM (channelRead true ((markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap t))) := by
        funext x
        simp only [channelRead, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
          smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
      rw [hFunC]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hPartSm false)).add
        (((Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.contDiffAt).comp _ (hPartSm true))
    have hCh := (channelRead ri).iteratedFDeriv_comp_left hComplexSm (i := kOrd.val) le_rfl
    exact congrArg (fun M : X [×kOrd.val]→L[ℝ] ℝ => M (fun l => e₀ (word l))) hCh
  -- Expand `nativeTaylorCoefficient` and match sums
  have hNatEq :
      channelRead ri (nativeTaylorCoefficient Q_ord cap rowFn Prod.fst (c₀ + (b : ℝ) • q.1, q.2) slot a) =
        ∑ tw : Bx × (Fin kOrd.val → Fin n),
          c_mon tw.1 tw.2 * channelRead ri (iteratedFDeriv ℝ kOrd.val (fun x =>
            (markedReceiverRow basis j μ «G» frame strength H ξ col D₀ a s
              ((c₀ + (b : ℝ) • q.1, q.2), x)).coeff (boundedMomentExponent cap tw.1))
            (c₀ + (b : ℝ) • q.1) (fun l => e₀ (tw.2 l))) := by
    unfold nativeTaylorCoefficient frozenCoefficient frozenRow entryTaylor
    simp only [slot, rowFn, coeff_sum, coeff_C_mul, map_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hMonT : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ (t i).val) =
        monomial (boundedMomentExponent cap t) (1 : ℂ) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; rfl
    rw [hMonT, coeff_monomial_mul']
    have hTermProd (word : Fin kOrd.val → Fin n) :
        (∏ l : Fin kOrd.val, (MvPolynomial.X (word l) : MvPolynomial (Fin n) ℂ)) =
          monomial (∑ l : Fin kOrd.val, Finsupp.single (word l) 1) (1 : ℂ) := by
      induction (Finset.univ : Finset (Fin kOrd.val)) using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert x xs hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    split_ifs with hle
    · rw [one_mul, coeff_C_mul, coeff_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun word _ => ?_
      rw [coeff_C_mul, hTermProd word, coeff_monomial]
      by_cases hEqA : ∑ l : Fin kOrd.val, Finsupp.single (word l) 1 = α - boundedMomentExponent cap t
      · have hEqSum : α = boundedMomentExponent cap t + ∑ l : Fin kOrd.val, Finsupp.single (word l) 1 := by
          rw [hEqA, add_tsub_cancel_of_le hle]
        rw [if_pos hEqA, mul_one, show c_mon t word = ((kOrd.val.factorial : ℝ))⁻¹ from if_pos hEqSum]
        have hSc (z : ℂ) : ((kOrd.val.factorial : ℂ)⁻¹) * z =
            ((kOrd.val.factorial : ℝ)⁻¹ : ℝ) • z := by
          rw [Complex.real_smul]; simp
        rw [hSc, (channelRead ri).map_smul, smul_eq_mul]
      · have hNeSum : α ≠ boundedMomentExponent cap t + ∑ l : Fin kOrd.val, Finsupp.single (word l) 1 := by
          intro hEq; apply hEqA; rw [hEq, add_tsub_cancel_left]
        rw [if_neg hEqA, mul_zero, mul_zero, map_zero, show c_mon t word = 0 from if_neg hNeSum, zero_mul]
    · rw [map_zero]
      symm
      refine Finset.sum_eq_zero fun word _ => ?_
      have hNeSum : α ≠ boundedMomentExponent cap t + ∑ l : Fin kOrd.val, Finsupp.single (word l) 1 := by
        intro hEq; apply hle; change boundedMomentExponent cap t ≤ α; rw [hEq]; exact le_self_add
      rw [show c_mon t word = 0 from if_neg hNeSum, zero_mul]
  rw [hNatEq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun tw _ => ?_
  rw [hPull tw.1 tw.2]; ring

end SeparatedMarkedReceiver

end TaylorCoeffJets

/-! ## Section 3: Globally Smooth Homotopy Mark Path & `F_unit` Quadrature Price -/

section HomotopyMarkPath

variable {n : ℕ} {J Ang : Type*} [Fintype J]
  [NormedAddCommGroup Ang] [NormedSpace ℝ Ang] [FiniteDimensional ℝ Ang]

local notation "X" => E n

private theorem room_flattened_homotopy_funit_bound
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (Q_quad : ℕ) (L_loc B_g B_σ C_slot C_tail : ℝ)
    (hLloc : 1 ≤ L_loc) (hBg : 0 ≤ B_g) (hBσ : 0 ≤ B_σ)
    (hCslotPos : 0 < C_slot) (hCtailPos : 0 < C_tail)
    (hSlotM : ∀ i₁ i₂ : Fin n, ∀ m ∈ (univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).parameters, ∀ y : X, ∀ l ≤ Q_quad,
      ‖iteratedFDeriv ℝ l ((univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).fullSlot (EuclideanSpace.basisFun (Fin n) ℝ i₁)
        (EuclideanSpace.basisFun (Fin n) ℝ i₂)) (m, y)‖ ≤ C_slot * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))
    (hTailM : ∀ i₁ i₂ : Fin n, ∀ {h ν : ℝ}, h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν →
      ∀ m ∈ (univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).parameters, ∀ y : X, ∀ l ≤ Q_quad,
      ‖iteratedFDeriv ℝ l (fun t : (ℝ × MarkParam J n) × X =>
        ((univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
          M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).mark t.1.2).windowDifference χ coord (fun _ => 0) powers
          (EuclideanSpace.basisFun (Fin n) ℝ i₁) (EuclideanSpace.basisFun (Fin n) ℝ i₂) t.1.1 t.2) ((h ^ ν, m), y)‖ ≤
        h ^ (((0 : ℕ) : ℝ) * ν) * (C_tail * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)))
    {K_ang W_ang : Set Ang} {O : Set X} (opO : IsOpen O) (hWopen : IsOpen W_ang) (hKW : K_ang ⊆ W_ang)
    (c₀ : X) (b : Pos) (h ν : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) (hν : 0 ≤ ν)
    (q_local q_path : ℝ → Ang → X → MarkParam J n)
    (hqPathSm : ContDiff ℝ ∞ (fun p : (ℝ × Ang) × X => q_path p.1.1 p.1.2 p.2))
    (hqPathBox1 : ∀ p : Ang, ∀ z : X, q_path 1 p z ∈ (univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).parameters)
    (hqPathEqWO1 : ∀ {p : Ang}, p ∈ W_ang → ∀ {z : X}, z ∈ O → q_path 1 p z = q_local 1 p z)
    (hqJoint : ∀ p ∈ K_ang, ∀ u : X, c₀ + (b : ℝ) • u ∈ O → ∀ q ≤ Q_quad,
      ‖iteratedFDeriv ℝ q (fun trip : Ang × X => q_local 1 trip.1 (c₀ + (b : ℝ) • trip.2)) (p, u)‖ ≤ L_loc)
    (guard σ_s : X → ℝ) (hgSm : ContDiff ℝ ∞ guard) (hgSupp : tsupport guard ⊆ O)
    (hσSm : ContDiffOn ℝ ∞ σ_s O) (hgJet : WeightedJetBound Q_quad b O guard B_g)
    (hσJet : WeightedJetBound Q_quad b O σ_s B_σ)
    (p : Ang) (hp : p ∈ K_ang) (u : X) (hu : c₀ + (b : ℝ) • u ∈ tsupport guard) (y : X) (q : ℕ) (hq : q ≤ Q_quad) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let B_env : ℝ := (2 : ℝ) ^ (2 * Q_quad) * B_g ^ 2 * B_σ
    let C_ker : ℝ := (n : ℝ) ^ 2 * ((Q_quad.factorial : ℝ) * (C_slot + C_tail) * (L_loc + 1) ^ Q_quad)
    let M_room : ℝ := (2 : ℝ) ^ Q_quad * B_env * C_ker
    let F_unit : ((Ang × X) × X) → ChartForm X := fun trip =>
      guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) •
        cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2))) χ coord powers (h ^ ν) trip.2
    ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
  intro U B_env C_ker M_room F_unit
  let u₀ : (Ang × X) × X := ((p, u), y)
  have hEnvJet : WeightedJetBound Q_quad b univ (guardedSqExt O guard σ_s) B_env :=
    guardedSqExt_weightedJetBound opO hgSm hgSupp hBg hgJet hσSm hσJet
  have hEnvSm : ContDiff ℝ ∞ (guardedSqExt O guard σ_s) := (guardedSqExt_spec opO hgSm hgSupp hσSm).1
  let envUnit : (Ang × X) × X → ℝ := fun trip => guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2)
  have hEnvUnitJet : JetBudget Q_quad ⟨1, one_pos⟩ univ univ envUnit B_env := by
    let L_u : ((Ang × X) × X) →L[ℝ] X :=
      (b : ℝ) • ((ContinuousLinearMap.snd ℝ Ang X).comp (ContinuousLinearMap.fst ℝ (Ang × X) X))
    have hLuNorm : ‖L_u‖ ≤ (b : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ b.property.le fun trip => ?_
      change ‖(b : ℝ) • trip.1.2‖ ≤ (b : ℝ) * ‖trip‖
      rw [norm_smul, Real.norm_of_nonneg b.property.le]
      exact mul_le_mul_of_nonneg_left ((norm_snd_le trip.1).trans (norm_fst_le trip)) b.property.le
    refine ⟨(hEnvSm.comp (contDiff_const.add L_u.contDiff)).contDiffOn.of_le (by simp), hEnvJet.1,
      fun j hj trip _ => ?_⟩
    rw [one_pow, one_mul]
    have hSl := material_affine_slice_jet (guardedSqExt O guard σ_s) hEnvSm c₀ L_u trip j
    have hArg : (fun v : (Ang × X) × X => guardedSqExt O guard σ_s (c₀ + L_u v)) = envUnit := funext fun _ => rfl
    rw [hArg] at hSl
    rw [hSl]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j (guardedSqExt O guard σ_s) (c₀ + L_u trip)) (fun _ : Fin j => L_u)
    have hP : (∏ _i : Fin j, ‖L_u‖) ≤ (b : ℝ) ^ j := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg L_u) hLuNorm j
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (guardedSqExt O guard σ_s) (c₀ + L_u trip)‖ * (b : ℝ) ^ j :=
        h1.trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
      _ = (b : ℝ) ^ j * ‖iteratedFDeriv ℝ j (guardedSqExt O guard σ_s) (c₀ + L_u trip)‖ := mul_comm _ _
      _ ≤ B_env := hEnvJet.2 j hj _ (mem_univ _)
  let q_map1 : Ang × X → MarkParam J n := fun t => q_path 1 t.1 (c₀ + (b : ℝ) • t.2)
  have hq1Sm : ContDiff ℝ ∞ q_map1 :=
    hqPathSm.comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_const.add (contDiff_snd.const_smul (b : ℝ))))
  let kerUnit : (Ang × X) × X → ChartForm X := fun trip =>
    cutSlotChartForm (U.mark (q_map1 trip.1)) χ coord powers (h ^ ν) trip.2
  have hKerSm : ContDiff ℝ ∞ kerUnit :=
    cutSlotChartForm_smooth χ compactχ smoothχ coord powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      (h ^ ν) q_map1 hq1Sm
  have hUopen : IsOpen {v : X | c₀ + (b : ℝ) • v ∈ O} :=
    opO.preimage (continuous_const.add (continuous_id.const_smul (b : ℝ)))
  have hGermQ : q_map1 =ᶠ[𝓝 (p, u)] (fun t : Ang × X => q_local 1 t.1 (c₀ + (b : ℝ) • t.2)) := by
    filter_upwards [(hWopen.prod hUopen).mem_nhds ⟨hKW hp, hgSupp hu⟩] with t ht
    exact hqPathEqWO1 ht.1 ht.2
  have hKerJetAt (j : ℕ) (hj : j ≤ Q_quad) :
      ‖iteratedFDeriv ℝ j kerUnit u₀‖ ≤ C_ker * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    let entryKer (rc : Fin n × Fin n) (trip : (Ang × X) × X) : ℝ :=
      (U.mark (q_map1 trip.1)).cutSlot χ coord (fun _ => 0) powers
        (h ^ ν) trip.2 (eb rc.1) (eb rc.2)
    let basisRC := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
    have hKerEq : kerUnit = fun trip => matToBilin n (∑ rc : Fin n × Fin n, entryKer rc trip • basisRC rc) := by
      funext trip
      rw [← matToBilin_bilinToMat (kerUnit trip)]
      refine congrArg (matToBilin n) ?_
      have hRepr := (basisRC.sum_repr (bilinToMat (kerUnit trip))).symm
      refine hRepr.trans (Finset.sum_congr rfl fun rc _ => ?_)
      rw [EuclideanSpace.basisFun_repr]
      change cutSlotChartForm (U.mark (q_map1 trip.1)) χ coord powers (h ^ ν) trip.2 (eb rc.1) (eb rc.2) • basisRC rc =
        entryKer rc trip • basisRC rc
      rw [cutSlotChartForm_apply]
    have hMarkQ1 : PolynomialMarkSmooth (fun t : Ang × X => U.mark (q_map1 t)) :=
      { width := U.smoothMark.width.comp hq1Sm
        weight := U.smoothMark.weight.comp hq1Sm
        frequency := U.smoothMark.frequency.comp hq1Sm
        damping := U.smoothMark.damping.comp hq1Sm
        chirp := U.smoothMark.chirp.comp hq1Sm
        realCoeff := fun j => (U.smoothMark.realCoeff j).comp hq1Sm
        imagCoeff := fun j => (U.smoothMark.imagCoeff j).comp hq1Sm }
    have hEntrySm (rc : Fin n × Fin n) : ContDiff ℝ ∞ (entryKer rc) :=
      PolynomialMark.cutSlot_joint (fun t : Ang × X => U.mark (q_map1 t))
        hMarkQ1 χ smoothχ coord (fun _ => 0) powers (fun _ => h ^ ν) contDiff_const
        (eb rc.1) (eb rc.2)
    have hEntryBd (rc : Fin n × Fin n) :
        ‖iteratedFDeriv ℝ j (entryKer rc) u₀‖ ≤
          (Q_quad.factorial : ℝ) * (C_slot + C_tail) * (L_loc + 1) ^ Q_quad * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
      let φ_ker : (Ang × X) × X → MarkParam J n × X := fun trip => (q_map1 trip.1, trip.2)
      let W_big : (ℝ × MarkParam J n) × X → ℝ := fun t =>
        (U.mark t.1.2).windowDifference χ coord (fun _ => 0) powers (eb rc.1) (eb rc.2) t.1.1 t.2
      have hWbigEq : W_big = fun t : (ℝ × MarkParam J n) × X =>
          (U.mark t.1.2).cutSlot χ coord (fun _ => 0) powers t.1.1 t.2 (eb rc.1) (eb rc.2) -
            U.fullSlot (eb rc.1) (eb rc.2) (t.1.2, t.2) := by
        funext t
        dsimp only [W_big, GrowingPrimaryMenu.fullSlot, U, univGrowingMenu]
        unfold PolynomialMark.windowDifference PolynomialMark.cutSlot PolynomialMark.chartAmplitude
        simp only [if_true, zero_smul, plateauχ 0 (by simp), one_smul, mul_sub]
      have hWbigSm : ContDiff ℝ ∞ W_big := by
        rw [hWbigEq]
        have hMarkSnd : PolynomialMarkSmooth (fun q : ℝ × MarkParam J n => U.mark q.2) :=
          { width := U.smoothMark.width.comp contDiff_snd
            weight := U.smoothMark.weight.comp contDiff_snd
            frequency := U.smoothMark.frequency.comp contDiff_snd
            damping := U.smoothMark.damping.comp contDiff_snd
            chirp := U.smoothMark.chirp.comp contDiff_snd
            realCoeff := fun j => (U.smoothMark.realCoeff j).comp contDiff_snd
            imagCoeff := fun j => (U.smoothMark.imagCoeff j).comp contDiff_snd }
        have hCutBig : ContDiff ℝ ∞ (fun t : (ℝ × MarkParam J n) × X =>
            (U.mark t.1.2).cutSlot χ coord (fun _ => 0) powers t.1.1 t.2 (eb rc.1) (eb rc.2)) :=
          PolynomialMark.cutSlot_joint (fun q : ℝ × MarkParam J n => U.mark q.2) hMarkSnd
            χ smoothχ coord (fun _ => 0) powers Prod.fst contDiff_fst (eb rc.1) (eb rc.2)
        have hFullBig : ContDiff ℝ ∞ (fun t : (ℝ × MarkParam J n) × X =>
            U.fullSlot (eb rc.1) (eb rc.2) (t.1.2, t.2)) :=
          (U.fullSlot_smooth (eb rc.1) (eb rc.2)).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
        exact hCutBig.sub hFullBig
      let G_ker : MarkParam J n × X → ℝ := fun my =>
        U.fullSlot (eb rc.1) (eb rc.2) my +
          (U.mark my.1).windowDifference χ coord (fun _ => 0) powers (eb rc.1) (eb rc.2) (h ^ ν) my.2
      have hEqComp : entryKer rc = G_ker ∘ φ_ker := by
        funext trip
        have hW := congrFun hWbigEq ((h ^ ν, q_map1 trip.1), trip.2)
        dsimp only [W_big] at hW
        dsimp only [entryKer, G_ker, φ_ker, Function.comp_apply]
        linarith
      have hGsm : ContDiff ℝ ∞ G_ker := by
        have hWsm : ContDiff ℝ ∞ (fun my : MarkParam J n × X =>
            (U.mark my.1).windowDifference χ coord (fun _ => 0) powers (eb rc.1) (eb rc.2) (h ^ ν) my.2) :=
          hWbigSm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
        exact (U.fullSlot_smooth (eb rc.1) (eb rc.2)).add hWsm
      have hφSm : ContDiff ℝ ∞ φ_ker := (hq1Sm.comp contDiff_fst).prodMk contDiff_snd
      have hOut (l : ℕ) (hl : l ≤ j) :
          ‖iteratedFDeriv ℝ l G_ker (φ_ker u₀)‖ ≤ (C_slot + C_tail) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
        have hmU : (φ_ker u₀).1 ∈ U.parameters := hqPathBox1 p (c₀ + (b : ℝ) • u)
        have h1 := hSlotM rc.1 rc.2 (φ_ker u₀).1 hmU y l (hl.trans hj)
        have h2raw := hTailM rc.1 rc.2 hh hν (φ_ker u₀).1 hmU y l (hl.trans hj)
        simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul] at h2raw
        let L_in : MarkParam J n × X →L[ℝ] (ℝ × MarkParam J n) × X :=
          ((ContinuousLinearMap.inr ℝ ℝ (MarkParam J n)).comp (ContinuousLinearMap.fst ℝ (MarkParam J n) X)).prod
            (ContinuousLinearMap.snd ℝ (MarkParam J n) X)
        have hLinNorm : ‖L_in‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun my => ?_
          rw [one_mul]
          change max (max ‖(0 : ℝ)‖ ‖my.1‖) ‖my.2‖ ≤ max ‖my.1‖ ‖my.2‖
          simp [norm_nonneg]
        have hSlW := material_affine_slice_jet W_big hWbigSm (((h ^ ν), (0 : MarkParam J n)), (0 : X)) L_in (φ_ker u₀) l
        have h2 : ‖iteratedFDeriv ℝ l (fun my : MarkParam J n × X =>
            (U.mark my.1).windowDifference χ coord (fun _ => 0) powers (eb rc.1) (eb rc.2) (h ^ ν) my.2) (φ_ker u₀)‖ ≤
            C_tail * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
          have hArgW : (fun my : MarkParam J n × X => W_big ((((h ^ ν), 0), 0) + L_in my)) =
              fun my => (U.mark my.1).windowDifference χ coord (fun _ => 0) powers (eb rc.1) (eb rc.2) (h ^ ν) my.2 := by
            funext my; simp [W_big, L_in]
          have hPtW : (((h ^ ν), (0 : MarkParam J n)), (0 : X)) + L_in (φ_ker u₀) = ((h ^ ν, (φ_ker u₀).1), y) := by
            simp [L_in, φ_ker, u₀]
          rw [hArgW, hPtW] at hSlW
          rw [hSlW]
          have hOp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
            (iteratedFDeriv ℝ l W_big ((h ^ ν, (φ_ker u₀).1), y)) (fun _ : Fin l => L_in)
          have hP : (∏ _i : Fin l, ‖L_in‖) ≤ 1 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hLinNorm
          exact (hOp.trans ((mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_eq (mul_one _))).trans h2raw
        have hWsliceSm : ContDiff ℝ ∞ (fun my : MarkParam J n × X =>
            (U.mark my.1).windowDifference χ coord (fun _ => 0) powers (eb rc.1) (eb rc.2) (h ^ ν) my.2) :=
          hWbigSm.comp (((contDiff_const (c := h ^ ν)).prodMk contDiff_fst).prodMk contDiff_snd)
        have hAddD := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := l) (x := φ_ker u₀)
          ((U.fullSlot_smooth (eb rc.1) (eb rc.2)).contDiffAt.of_le (by simp))
          (hWsliceSm.contDiffAt.of_le (by simp))
        change ‖iteratedFDeriv ℝ l (U.fullSlot (eb rc.1) (eb rc.2) + fun my : MarkParam J n × X =>
            (U.mark my.1).windowDifference χ coord (fun _ => 0) powers (eb rc.1) (eb rc.2) (h ^ ν) my.2) (φ_ker u₀)‖ ≤ _
        rw [hAddD]
        calc
          _ ≤ ‖iteratedFDeriv ℝ l (U.fullSlot (eb rc.1) (eb rc.2)) (φ_ker u₀)‖ +
              ‖iteratedFDeriv ℝ l (fun my : MarkParam J n × X =>
                (U.mark my.1).windowDifference χ coord (fun _ => 0) powers (eb rc.1) (eb rc.2) (h ^ ν) my.2) (φ_ker u₀)‖ :=
            norm_add_le _ _
          _ ≤ C_slot * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) + C_tail * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) :=
            add_le_add h1 h2
          _ = (C_slot + C_tail) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by ring
      have hIn (l : ℕ) (hl1 : 1 ≤ l) (hlj : l ≤ j) : ‖iteratedFDeriv ℝ l φ_ker u₀‖ ≤ (L_loc + 1) ^ l := by
        let fstP : (Ang × X) × X → MarkParam J n := fun trip => q_map1 trip.1
        have hFstP : ‖iteratedFDeriv ℝ l fstP u₀‖ ≤ L_loc := by
          have hSl := material_affine_slice_jet q_map1 hq1Sm
            (0 : Ang × X) (ContinuousLinearMap.fst ℝ (Ang × X) X) u₀ l
          have hArg : (fun v : (Ang × X) × X => q_map1 ((0 : Ang × X) + (ContinuousLinearMap.fst ℝ (Ang × X) X) v)) = fstP := by
            funext v; simp [fstP]
          have hPt : (0 : Ang × X) + (ContinuousLinearMap.fst ℝ (Ang × X) X) u₀ = (p, u) := by simp [u₀]
          rw [hArg, hPt] at hSl
          rw [hSl]
          have hOp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
            (iteratedFDeriv ℝ l q_map1 (p, u))
            (fun _ : Fin l => ContinuousLinearMap.fst ℝ (Ang × X) X)
          have hP : (∏ _i : Fin l, ‖ContinuousLinearMap.fst ℝ (Ang × X) X‖) ≤ 1 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ (Ang × X) X)
          refine (hOp.trans ((mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_eq (mul_one _))).trans ?_
          rw [(hGermQ.iteratedFDeriv ℝ l).eq_of_nhds]
          exact hqJoint p hp u (hgSupp hu) l (hlj.trans hj)
        have hSndP : ‖iteratedFDeriv ℝ l (Prod.snd : (Ang × X) × X → X) u₀‖ ≤ 1 := by
          have hSndCLM : (Prod.snd : (Ang × X) × X → X) = ⇑(ContinuousLinearMap.snd ℝ (Ang × X) X) := rfl
          rcases eq_or_lt_of_le hl1 with rfl | hgt1
          · rw [hSndCLM, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
            exact ContinuousLinearMap.norm_snd_le ℝ (Ang × X) X
          · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ l by omega)
            rw [show 2 + m' = (m' + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv]
            have hFd : fderiv ℝ (Prod.snd : (Ang × X) × X → X) = fun _ => ContinuousLinearMap.snd ℝ (Ang × X) X := by
              funext _; rw [hSndCLM]; exact (ContinuousLinearMap.snd ℝ (Ang × X) X).fderiv
            rw [hFd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m'), Pi.zero_apply, norm_zero]
            exact zero_le_one
        have hProdLe : ‖iteratedFDeriv ℝ l φ_ker u₀‖ ≤ max ‖iteratedFDeriv ℝ l fstP u₀‖
            ‖iteratedFDeriv ℝ l (Prod.snd : (Ang × X) × X → X) u₀‖ := by
          refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
          have hEv1 : (iteratedFDeriv ℝ l φ_ker u₀ m).1 = iteratedFDeriv ℝ l fstP u₀ m := by
            have hC := (ContinuousLinearMap.fst ℝ (MarkParam J n) X).iteratedFDeriv_comp_left
              (hφSm.contDiffAt (x := u₀)) (i := l) (by simp)
            exact (congrArg (fun M : ((Ang × X) × X) [×l]→L[ℝ] MarkParam J n => M m) hC).symm
          have hEv2 : (iteratedFDeriv ℝ l φ_ker u₀ m).2 = iteratedFDeriv ℝ l (Prod.snd : (Ang × X) × X → X) u₀ m := by
            have hC := (ContinuousLinearMap.snd ℝ (MarkParam J n) X).iteratedFDeriv_comp_left
              (hφSm.contDiffAt (x := u₀)) (i := l) (by simp)
            exact (congrArg (fun M : ((Ang × X) × X) [×l]→L[ℝ] X => M m) hC).symm
          rw [Prod.norm_def, hEv1, hEv2]
          exact max_le
            ((ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
            ((ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
        have hMaxLe : max ‖iteratedFDeriv ℝ l fstP u₀‖ ‖iteratedFDeriv ℝ l (Prod.snd : (Ang × X) × X → X) u₀‖ ≤
            L_loc + 1 := max_le (hFstP.trans (by linarith only [hLloc])) (hSndP.trans (by linarith only [hLloc]))
        exact (hProdLe.trans hMaxLe).trans (by
          simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ L_loc + 1 by linarith only [hLloc]) hl1)
      rw [hEqComp]
      have hCh := norm_iteratedFDerivWithin_comp_le hGsm.contDiffOn hφSm.contDiffOn (n := j) (by simp)
        isOpen_univ.uniqueDiffOn isOpen_univ.uniqueDiffOn (mapsTo_univ _ _) (mem_univ u₀)
        (fun l hl => by rw [iteratedFDerivWithin_univ]; exact hOut l hl)
        (fun l hl1 hlj => by rw [iteratedFDerivWithin_univ]; exact hIn l hl1 hlj)
      rw [iteratedFDerivWithin_univ] at hCh
      refine hCh.trans ?_
      have hFac : (j.factorial : ℝ) ≤ (Q_quad.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
      have hPow : (L_loc + 1) ^ j ≤ (L_loc + 1) ^ Q_quad :=
        pow_le_pow_right₀ (show 1 ≤ L_loc + 1 by linarith only [hLloc]) hj
      have hA0 : 0 ≤ (C_slot + C_tail) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by positivity
      calc
        (j.factorial : ℝ) * ((C_slot + C_tail) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) * (L_loc + 1) ^ j
            ≤ (Q_quad.factorial : ℝ) * ((C_slot + C_tail) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) * (L_loc + 1) ^ Q_quad :=
              mul_le_mul (mul_le_mul_of_nonneg_right hFac hA0) hPow (by positivity) (by positivity)
        _ = (Q_quad.factorial : ℝ) * (C_slot + C_tail) * (L_loc + 1) ^ Q_quad * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by ring
    rw [hKerEq]
    have hSumSm : ContDiff ℝ ∞ (fun trip : (Ang × X) × X => ∑ rc : Fin n × Fin n, entryKer rc trip • basisRC rc) :=
      ContDiff.sum fun rc _ => (hEntrySm rc).smul contDiff_const
    change ‖iteratedFDeriv ℝ j ((matToBilin n) ∘ fun trip => ∑ rc : Fin n × Fin n, entryKer rc trip • basisRC rc) u₀‖ ≤ _
    rw [(matToBilin n).iteratedFDeriv_comp_left hSumSm.contDiffAt (i := j) (by simp)]
    let D_sum := iteratedFDeriv ℝ j
      (fun trip : (Ang × X) × X => ∑ rc : Fin n × Fin n, entryKer rc trip • basisRC rc) u₀
    have hMat1 : ‖(matToBilin n).compContinuousMultilinearMap D_sum‖ ≤ ‖D_sum‖ :=
      (ContinuousLinearMap.norm_compContinuousMultilinearMap_le (matToBilin n) D_sum).trans
        ((mul_le_mul_of_nonneg_right (matToBilin_opNorm_le_one n) (norm_nonneg D_sum)).trans_eq (one_mul ‖D_sum‖))
    refine hMat1.trans ?_
    dsimp only [D_sum]
    have hTermSm (rc : Fin n × Fin n) :
        ContDiffAt ℝ j (fun trip : (Ang × X) × X => entryKer rc trip • basisRC rc) u₀ :=
      ((hEntrySm rc).smul contDiff_const).contDiffAt.of_le (by simp)
    rw [iteratedFDeriv_fun_sum_apply (fun rc _ => hTermSm rc)]
    calc
      ‖∑ rc : Fin n × Fin n, iteratedFDeriv ℝ j (fun trip => entryKer rc trip • basisRC rc) u₀‖
          ≤ ∑ rc : Fin n × Fin n, ‖iteratedFDeriv ℝ j (fun trip => entryKer rc trip • basisRC rc) u₀‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _rc : Fin n × Fin n,
            ((Q_quad.factorial : ℝ) * (C_slot + C_tail) * (L_loc + 1) ^ Q_quad * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) := by
            refine Finset.sum_le_sum fun rc _ => ?_
            let L_rc : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
              (ContinuousLinearMap.id ℝ ℝ).smulRight (basisRC rc)
            have hLrc : ‖L_rc‖ ≤ 1 := by
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
              have hSingle : ‖EuclideanSpace.single rc (1 : ℝ)‖ = 1 := by
                simp [EuclideanSpace.single, PiLp.norm_single]
              dsimp only [L_rc, basisRC]
              rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_mul,
                norm_smul, hSingle, mul_one]
            have hC := L_rc.iteratedFDeriv_comp_left ((hEntrySm rc).contDiffAt (x := u₀)) (i := j) (by simp)
            let D_rc := iteratedFDeriv ℝ j (entryKer rc) u₀
            change ‖iteratedFDeriv ℝ j (L_rc ∘ entryKer rc) u₀‖ ≤ _
            rw [hC]
            exact ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le L_rc D_rc).trans
              ((mul_le_mul_of_nonneg_right hLrc (norm_nonneg D_rc)).trans_eq (one_mul ‖D_rc‖))).trans (hEntryBd rc)
      _ = C_ker * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, C_ker]
            ring
  have hKerPt : JetBudget Q_quad ⟨1, one_pos⟩ univ {u₀} kerUnit (C_ker * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) := by
    refine ⟨hKerSm.contDiffOn.of_le (by simp), by positivity, fun j hj x hx => ?_⟩
    rcases mem_singleton_iff.mp hx with rfl
    rw [one_pow, one_mul]
    exact hKerJetAt j hj
  have hEnvPt : JetBudget Q_quad ⟨1, one_pos⟩ univ {u₀} envUnit B_env :=
    ⟨hEnvUnitJet.1, hEnvUnitJet.2.1, fun j hj x _ => hEnvUnitJet.2.2 j hj x (mem_univ x)⟩
  have hProd := JetBudget.smul isOpen_univ (subset_univ {u₀}) hEnvPt hKerPt
  have hRes := hProd.2.2 q hq u₀ (mem_singleton u₀)
  rw [one_pow, one_mul] at hRes
  exact hRes.trans_eq (by dsimp only [M_room]; ring)

/-- **Globally Smooth Homotopy Mark Path Inside `compactMarkBox` with Pure Stage-A Space/Time/`F_unit` Jets**:
Given a room-local flattened mark path `q_local : ℝ → Ang → X → MarkParam J n` on `univ ×ˢ Ω_ang ×ˢ O_big`
taking values in `compactMarkBox` for `s ∈ [0, 1]` with `width = s * d` and `weight = 1`, extends it
first in `Ang` (`ψ_ang = 1` on an open neighborhood of compact `K_ang`, supported in `Ω_ang`) and then
in `X` (`η = 1` on open `O`, supported in `O_big`, with `WeightedJetBound (J_max + 1) b univ η B_η`),
producing ONE global `C^∞` path `q_path` satisfying ALL inputs of BOTH `room_continuum_transport_spec`
AND `room_hermitian_quadrature_error` (with ZERO bump derivatives in `F_unit`!)! -/
theorem exists_room_flattened_homotopy_path
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (J_max Q_quad : ℕ) (B_η L_loc B_g B_σ : ℝ)
    (hBη : 0 ≤ B_η) (hLloc : 1 ≤ L_loc) (hBg : 0 ≤ B_g) (hBσ : 0 ≤ B_σ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let L_q : ℝ := (2 : ℝ) ^ (J_max + 1) * (2 * B_η + 1) * L_loc
    ∃ M_room : ℝ, 0 ≤ M_room ∧
      ∀ {Ω_ang K_ang : Set Ang} {O O_big : Set X},
        IsOpen Ω_ang → IsCompact K_ang → K_ang ⊆ Ω_ang →
        IsOpen O → IsOpen O_big → O ⊆ O_big →
      ∀ {p₀ : Ang} {z₀ : X}, p₀ ∈ Ω_ang → z₀ ∈ O_big →
      ∀ (c₀ : X) (b d : Pos) (h ν θ_tr : ℝ),
        h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν → 0 ≤ θ_tr →
      ∀ (η : X → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) → (∀ x, η x ≤ 1) →
        (∀ x ∈ O, η x = 1) → tsupport η ⊆ O_big →
        WeightedJetBound (J_max + 1) b univ η B_η →
      ∀ (q_local : ℝ → Ang → X → MarkParam J n),
        ContDiffOn ℝ ∞ (fun p : (ℝ × Ang) × X => q_local p.1.1 p.1.2 p.2)
          ((univ ×ˢ Ω_ang) ×ˢ O_big) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ Ω_ang, ∀ z ∈ O_big,
          q_local s p z ∈ U.parameters ∧
          (markParamToPolynomialMark (q_local s p z)).width = s * (d : ℝ) ∧
          (markParamToPolynomialMark (q_local s p z)).weight = 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
          WeightedJetBound (J_max + 1) b O_big (fun z => q_local s p z) L_loc ∧
          WeightedJetBound J_max b O_big (fun z => deriv (fun r => q_local r p z) s) (L_loc * θ_tr)) →
        (∀ p ∈ K_ang, ∀ u : X, c₀ + (b : ℝ) • u ∈ O →
          ∀ q ≤ Q_quad,
            ‖iteratedFDeriv ℝ q (fun trip : Ang × X => q_local 1 trip.1 (c₀ + (b : ℝ) • trip.2)) (p, u)‖ ≤ L_loc) →
      ∃ q_path : ℝ → Ang → X → MarkParam J n,
        ContDiff ℝ ∞ (fun p : (ℝ × Ang) × X => q_path p.1.1 p.1.2 p.2) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : X,
          q_path s p z ∈ U.parameters ∧
          (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
          (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
        (∀ s : ℝ, ∀ p ∈ K_ang, ∀ z ∈ O, q_path s p z = q_local s p z) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
          WeightedJetBound (J_max + 1) b univ (fun z => q_path s p z) L_q ∧
          WeightedJetBound J_max b univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr)) ∧
        (∀ (guard σ_s : X → ℝ), ContDiff ℝ ∞ guard → tsupport guard ⊆ O → ContDiffOn ℝ ∞ σ_s O →
          WeightedJetBound Q_quad b O guard B_g → WeightedJetBound Q_quad b O σ_s B_σ →
          ∀ p ∈ K_ang, ∀ u : X, c₀ + (b : ℝ) • u ∈ tsupport guard → ∀ y : X, ∀ q ≤ Q_quad,
            let F_unit : ((Ang × X) × X) → ChartForm X := fun trip =>
              guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) •
                cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                  χ coord powers (h ^ ν) trip.2
            ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) := by
  classical
  intro U L_q
  obtain ⟨C_slot, C_tail, hCslotPos, hCtailPos, hSlotM, hTailM⟩ :=
    univGrowingMenu_cutSlot_and_tail_price χ compactχ smoothχ plateauχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd Q_quad 0
  let B_env : ℝ := (2 : ℝ) ^ (2 * Q_quad) * B_g ^ 2 * B_σ
  let C_ker : ℝ := (n : ℝ) ^ 2 * ((Q_quad.factorial : ℝ) * (C_slot + C_tail) * (L_loc + 1) ^ Q_quad)
  let M_room : ℝ := (2 : ℝ) ^ Q_quad * B_env * C_ker
  refine ⟨M_room, by dsimp only [M_room, B_env, C_ker]; positivity, ?_⟩
  intro Ω_ang K_ang O O_big opAng ckAng hKang opO opObig hOsub p₀ z₀ hp₀ hz₀
    c₀ b d h ν θ_tr hh hν hθtr η hηSm hη0 hη1 hηOne hηSupp hηJet
    q_local hqSm hqBox hqJet hqJoint
  -- Step 1: Smooth angular cutoff `ψ_ang : Ang → ℝ` with `ψ_ang = 1` on open `W_ang ⊇ K_ang` and `tsupport ψ_ang ⊆ Ω_ang`
  obtain ⟨W_ang, hWopen, hKW, hclWΩ⟩ := normal_exists_closure_subset ckAng.isClosed opAng hKang
  obtain ⟨V_ang, hVopen, hclWV, hclVΩ⟩ := normal_exists_closure_subset isClosed_closure opAng hclWΩ
  obtain ⟨ψ_ang, hψSm, hψRange, hψSupp, hψOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVopen isClosed_closure hclWV
  have hψ0 (p : Ang) : 0 ≤ ψ_ang p := (hψRange (mem_range_self p)).1
  have hψ1 (p : Ang) : ψ_ang p ≤ 1 := (hψRange (mem_range_self p)).2
  have hψTsupp : tsupport ψ_ang ⊆ Ω_ang := by rw [tsupport, hψSupp]; exact hclVΩ
  let q_angExt : ℝ → Ang → X → MarkParam J n := fun s p z =>
    if p ∈ Ω_ang then ψ_ang p • q_local s p z + (1 - ψ_ang p) • q_local s p₀ z else q_local s p₀ z
  have hqAngSm : ContDiffOn ℝ ∞ (fun p : (ℝ × Ang) × X => q_angExt p.1.1 p.1.2 p.2)
      ((univ ×ˢ univ) ×ˢ O_big) := by
    intro u hu
    have huO : u.2 ∈ O_big := hu.2
    by_cases hp : u.1.2 ∈ Ω_ang
    · have hOn : ContDiffOn ℝ ∞
          (fun v : (ℝ × Ang) × X => ψ_ang v.1.2 • q_local v.1.1 v.1.2 v.2 +
            (1 - ψ_ang v.1.2) • q_local v.1.1 p₀ v.2) ((univ ×ˢ Ω_ang) ×ˢ O_big) := by
        have hLoc0 : ContDiffOn ℝ ∞ (fun v : (ℝ × Ang) × X => q_local v.1.1 p₀ v.2)
            ((univ ×ˢ Ω_ang) ×ˢ O_big) :=
          hqSm.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
            fun v hv => ⟨⟨mem_univ _, hp₀⟩, hv.2⟩
        exact ((hψSm.comp (contDiff_snd.comp contDiff_fst)).contDiffOn.smul hqSm).add
          ((contDiffOn_const.sub (hψSm.comp (contDiff_snd.comp contDiff_fst)).contDiffOn).smul hLoc0)
      refine ((hOn.contDiffAt (((isOpen_univ.prod opAng).prod opObig).mem_nhds
        ⟨⟨mem_univ _, hp⟩, huO⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [((isOpen_univ.prod opAng).prod opObig).mem_nhds ⟨⟨mem_univ _, hp⟩, huO⟩] with v hv
      dsimp only [q_angExt]; rw [if_pos hv.1.2]
    · have hpOff : u.1.2 ∉ tsupport ψ_ang := fun h => hp (hψTsupp h)
      have hLoc0 : ContDiffOn ℝ ∞ (fun v : (ℝ × Ang) × X => q_local v.1.1 p₀ v.2)
          ((univ ×ˢ (tsupport ψ_ang)ᶜ) ×ˢ O_big) :=
        hqSm.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
          fun v hv => ⟨⟨mem_univ _, hp₀⟩, hv.2⟩
      have hOpenOff : IsOpen (((univ : Set ℝ) ×ˢ (tsupport ψ_ang)ᶜ) ×ˢ O_big) :=
        (isOpen_univ.prod (isClosed_tsupport ψ_ang).isOpen_compl).prod opObig
      refine ((hLoc0.contDiffAt (hOpenOff.mem_nhds ⟨⟨mem_univ _, hpOff⟩, huO⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hOpenOff.mem_nhds ⟨⟨mem_univ _, hpOff⟩, huO⟩] with v hv
      have hZ : ψ_ang v.1.2 = 0 := image_eq_zero_of_notMem_tsupport hv.1.2
      dsimp only [q_angExt]; split_ifs <;> simp [hZ]
  have hqAngBox (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : Ang) (z : X) (hz : z ∈ O_big) :
      q_angExt s p z ∈ U.parameters ∧
      (markParamToPolynomialMark (q_angExt s p z)).width = s * (d : ℝ) ∧
      (markParamToPolynomialMark (q_angExt s p z)).weight = 1 := by
    dsimp only [q_angExt]
    split_ifs with hp
    · have h1 := hqBox s hs p hp z hz
      have h0 := hqBox s hs p₀ hp₀ z hz
      refine ⟨convex_compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c h1.1 h0.1 (hψ0 p)
        (sub_nonneg.mpr (hψ1 p)) (by ring), ?_, ?_⟩
      · change ψ_ang p * (markParamToPolynomialMark (q_local s p z)).width +
            (1 - ψ_ang p) * (markParamToPolynomialMark (q_local s p₀ z)).width = s * (d : ℝ)
        rw [h1.2.1, h0.2.1]; ring
      · change ψ_ang p * (markParamToPolynomialMark (q_local s p z)).weight +
            (1 - ψ_ang p) * (markParamToPolynomialMark (q_local s p₀ z)).weight = 1
        rw [h1.2.2, h0.2.2]; ring
    · exact hqBox s hs p₀ hp₀ z hz
  have hqAngEqW (s : ℝ) {p : Ang} (hp : p ∈ W_ang) (z : X) : q_angExt s p z = q_local s p z := by
    have hpΩ : p ∈ Ω_ang := hclWΩ (subset_closure hp)
    have h1 : ψ_ang p = 1 := (hψOne p).mp (subset_closure hp)
    dsimp only [q_angExt]
    rw [if_pos hpΩ, h1, one_smul, sub_self, zero_smul, add_zero]
  -- Step 2: Spatial convex extension `q_path s p z` via `η`
  let q_path : ℝ → Ang → X → MarkParam J n := fun s p z =>
    if z ∈ O_big then η z • q_angExt s p z + (1 - η z) • q_angExt s p z₀ else q_angExt s p z₀
  have hqPathSm : ContDiff ℝ ∞ (fun p : (ℝ × Ang) × X => q_path p.1.1 p.1.2 p.2) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    have hAt0 : ContDiff ℝ ∞ (fun q : ℝ × Ang => q_angExt q.1 q.2 z₀) := by
      rw [← contDiffOn_univ]
      exact hqAngSm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun q _ => ⟨⟨mem_univ _, mem_univ _⟩, hz₀⟩
    by_cases hz : u.2 ∈ O_big
    · have hOn : ContDiffOn ℝ ∞ (fun v : (ℝ × Ang) × X =>
          η v.2 • q_angExt v.1.1 v.1.2 v.2 + (1 - η v.2) • q_angExt v.1.1 v.1.2 z₀)
          ((univ ×ˢ univ) ×ˢ O_big) :=
        ((hηSm.comp contDiff_snd).contDiffOn.smul hqAngSm).add
          ((contDiffOn_const.sub (hηSm.comp contDiff_snd).contDiffOn).smul
            (hAt0.comp contDiff_fst).contDiffOn)
      refine (hOn.contDiffAt (((isOpen_univ.prod isOpen_univ).prod opObig).mem_nhds
        ⟨⟨mem_univ _, mem_univ _⟩, hz⟩)).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_univ.prod isOpen_univ).prod opObig).mem_nhds ⟨⟨mem_univ _, mem_univ _⟩, hz⟩] with v hv
      dsimp only [q_path]; rw [if_pos hv.2]
    · have hzOff : u.2 ∉ tsupport η := fun h => hz (hηSupp h)
      refine (hAt0.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq ?_
      have hOpenOff : IsOpen (((univ : Set ℝ) ×ˢ (univ : Set Ang)) ×ˢ (tsupport η)ᶜ) :=
        (isOpen_univ.prod isOpen_univ).prod (isClosed_tsupport η).isOpen_compl
      filter_upwards [hOpenOff.mem_nhds ⟨⟨mem_univ _, mem_univ _⟩, hzOff⟩] with v hv
      have hZ : η v.2 = 0 := image_eq_zero_of_notMem_tsupport hv.2
      dsimp only [q_path]; split_ifs <;> simp [hZ]
  have hqPathBox (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : Ang) (z : X) :
      q_path s p z ∈ U.parameters ∧
      (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
      (markParamToPolynomialMark (q_path s p z)).weight = 1 := by
    dsimp only [q_path]
    split_ifs with hz
    · have h1 := hqAngBox s hs p z hz
      have h0 := hqAngBox s hs p z₀ hz₀
      refine ⟨convex_compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c h1.1 h0.1 (hη0 z)
        (sub_nonneg.mpr (hη1 z)) (by ring), ?_, ?_⟩
      · change η z * (markParamToPolynomialMark (q_angExt s p z)).width +
            (1 - η z) * (markParamToPolynomialMark (q_angExt s p z₀)).width = s * (d : ℝ)
        rw [h1.2.1, h0.2.1]; ring
      · change η z * (markParamToPolynomialMark (q_angExt s p z)).weight +
            (1 - η z) * (markParamToPolynomialMark (q_angExt s p z₀)).weight = 1
        rw [h1.2.2, h0.2.2]; ring
    · exact hqAngBox s hs p z₀ hz₀
  have hqPathEqWO (s : ℝ) {p : Ang} (hp : p ∈ W_ang) {z : X} (hz : z ∈ O) :
      q_path s p z = q_local s p z := by
    dsimp only [q_path]
    rw [if_pos (hOsub hz), hηOne z hz, one_smul, sub_self, zero_smul, add_zero, hqAngEqW s hp z]
  -- Step 3: Space and `s`-derivative global jets on `univ` for fixed `p ∈ K_ang` via `smooth_convex_extension_in_compactMarkBox`
  have hqPathSpaceDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : Ang) (hp : p ∈ K_ang) :
      WeightedJetBound (J_max + 1) b univ (fun z => q_path s p z) L_q ∧
      WeightedJetBound J_max b univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr) := by
    have hpW : p ∈ W_ang := hKW hp
    have hEqP : ∀ r z, q_path r p z =
        if z ∈ O_big then η z • q_local r p z + (1 - η z) • q_local r p z₀ else q_local r p z₀ := fun r z => by
      dsimp only [q_path]; rw [hqAngEqW r hpW z, hqAngEqW r hpW z₀]
    have hqLocP : ContDiffOn ℝ ∞ (fun t : ℝ × X => q_local t.1 p t.2) (univ ×ˢ O_big) :=
      hqSm.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
        fun t ht => ⟨⟨mem_univ _, hKang hp⟩, ht.2⟩
    have hExt := smooth_convex_extension_in_compactMarkBox (J := J) opObig hz₀ hqLocP hηSm hη0 hη1 hηSupp
      (fun r hr x hx => (hqBox r hr p (hKang hp) x hx).1) (J_ord := J_max) (w := b)
      hBη (zero_le_one.trans hLloc) hθtr hηJet (fun r hr => (hqJet r hr p hp).1) (fun r hr => (hqJet r hr p hp).2)
    have hSpEq : (fun z => q_path s p z) = fun z =>
        if z ∈ O_big then η z • q_local s p z + (1 - η z) • q_local s p z₀ else q_local s p z₀ :=
      funext (hEqP s)
    have hDrEq : (fun z => deriv (fun r => q_path r p z) s) = fun z =>
        deriv (fun r => if z ∈ O_big then η z • q_local r p z + (1 - η z) • q_local r p z₀ else q_local r p z₀) s :=
      funext fun z => congrArg (fun f : ℝ → MarkParam J n => deriv f s) (funext fun r => hEqP r z)
    rw [hSpEq, hDrEq]
    refine ⟨hExt.2.2.2.1 s hs, ?_⟩
    have h2Le : (2 : ℝ) ^ J_max ≤ (2 : ℝ) ^ (J_max + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ J_max)
    have hDrBnd := hExt.2.2.2.2 s hs
    refine ⟨by dsimp only [L_q]; positivity, fun j hj x hx => (hDrBnd.2 j hj x hx).trans ?_⟩
    dsimp only [L_q]
    have hnn : 0 ≤ (2 * B_η + 1) * (L_loc * θ_tr) := by positivity
    calc
      (2 : ℝ) ^ J_max * (2 * B_η + 1) * (L_loc * θ_tr)
          = (2 : ℝ) ^ J_max * ((2 * B_η + 1) * (L_loc * θ_tr)) := by ring
      _ ≤ (2 : ℝ) ^ (J_max + 1) * ((2 * B_η + 1) * (L_loc * θ_tr)) := mul_le_mul_of_nonneg_right h2Le hnn
      _ = (2 : ℝ) ^ (J_max + 1) * (2 * B_η + 1) * L_loc * θ_tr := by ring
  -- Step 4: Pure Stage-A `M_room` bound on `F_unit` via opaque-`q_path` helper (ZERO `q_path` unfolding!)
  have hFunitBd (guard σ_s : X → ℝ) (hgSm : ContDiff ℝ ∞ guard) (hgSupp : tsupport guard ⊆ O)
      (hσSm : ContDiffOn ℝ ∞ σ_s O) (hgJet : WeightedJetBound Q_quad b O guard B_g)
      (hσJet : WeightedJetBound Q_quad b O σ_s B_σ)
      (p : Ang) (hp : p ∈ K_ang) (u : X) (hu : c₀ + (b : ℝ) • u ∈ tsupport guard) (y : X) (q : ℕ) (hq : q ≤ Q_quad) :
      let F_unit : ((Ang × X) × X) → ChartForm X := fun trip =>
        guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) •
          cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2))) χ coord powers (h ^ ν) trip.2
      ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) :=
    room_flattened_homotopy_funit_bound χ compactχ smoothχ plateauχ coord powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd Q_quad L_loc B_g B_σ C_slot C_tail
      hLloc hBg hBσ hCslotPos hCtailPos hSlotM hTailM opO hWopen hKW c₀ b h ν hh hν
      q_local q_path hqPathSm (fun p' z' => (hqPathBox 1 ⟨zero_le_one, le_rfl⟩ p' z').1)
      (fun {_} hp' {_} hz' => hqPathEqWO 1 hp' hz') hqJoint guard σ_s hgSm hgSupp hσSm hgJet hσJet p hp u hu y q hq
  exact ⟨q_path, hqPathSm, hqPathBox, fun s p hp z hz => hqPathEqWO s (hKW hp) hz, hqPathSpaceDeriv, hFunitBd⟩

end HomotopyMarkPath

#print axioms canonical_whitened_material_smooth_any_open
#print axioms exists_room_transport_menu_open
#print axioms exists_compact_pullback_jetBudget
#print axioms spatial_iteratedFDeriv_eval_unit_jetBudget
#print axioms room_markedReceiverRow_separated
#print axioms exists_markedReceiverRow_taylorCoeff_jet_bound
#print axioms exists_room_flattened_homotopy_path

end CriticalEmbedding.Feedback.Neon2MainRoomMarkPath
