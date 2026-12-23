import CriticalEmbedding.Feedback.Neon2MainRoomMarkPath
import CriticalEmbedding.Feedback.Neon2MainForwardWave
import CriticalEmbedding.Endpoint.PhysicalPrimaryMetricSum

/-!
# Zero-`Coefficients/` Pure-Monomial Room Homotopy & Stage-A `sourceProjection` Price (`Neon2MainRoomHomotopy`)

Pure zero-`Coefficients/` module wiring `Neon2MainRoomMarkPath` directly into BOTH
`Neon2MainRoomTransportSolver` (continuum transport + discrete quadrature) AND
`Neon2MainTransportSingleBand.transport_primary_stage0_prices` (`hProj` with pure Stage-A `E_str`):

1. **Section 1 — Pure-Monomial Flattened Homotopy Path (`room_monomial_homotopy_from_taylorCoeff`)**:
   - `markParam_jetBudget_of_parts`: lifts componentwise `JetBudget`s on the 7 Euclidean components
     of `MarkParam J n` into `JetBudget` on `MarkParam J n`.
   - `room_monomial_homotopy_from_taylorCoeff`: takes `(T, A, fs)` from `exists_room_transport_menu_open`
     together with unit-space `JetBudget` of `(H, ξ)` and grade-matched `fs` (`≤ C_hist * (1 + gap⁻¹)^posGrade`),
     restricts to an open product `O_eta ×ˢ Ω_ang' ⊆ T.body` via `generalized_tube_lemma` (so `T.extend = id`
     identically!), applies the pure-monomial `s ^ (shift + k_v + g_v)` derivative bound (`θ_tr = (d/b)*(1+gap⁻¹)`),
     and invokes `exists_room_flattened_homotopy_path` to produce `q_path` simultaneously satisfying:
     * ALL continuum transport hypotheses of `room_continuum_transport_spec`,
     * ALL quadrature hypotheses of `room_hermitian_quadrature_error` (pure Stage-A `M_room`, ZERO bump derivatives!),
     * Exact `s = 0` agreement with `globalNativeTaylorMark ... (0, (z, p))` on `K_ang ×ˢ O`, AND
     * Exact `s = 1` agreement with `flattenPolynomialMark A.grade (A.mark (d / b, (z, p)))` on `K_ang ×ˢ O`
       (so `U.material = A.material` identically via `univGrowingMenu_flat_material_eq`!).
2. **Section 2 — Pure Stage-A `sourceProjection` Price (`exists_room_sourceProjection_price`)**:
   - `primaryColumnJets_of_polyCutNorm`: upgrades `polyCutNorm (3 * S_ord) ≤ M_fs` directly into
     `PrimaryColumnJets` via `polynomial_box_spatial_jet` (ZERO late-room `IsCompact K`!).
   - `compactHessXi_coframe_and_whitened_bounds`: closed-form Stage-A bounds on `‖W‖`, `‖W.symm‖`,
     `‖whitenedHessian H‖`, and `1 + ‖ξ'‖ + 2 * ‖primaryHessian H'‖` on `compactHessXi`.
   - `canonical_transport_outer_metric_jet_at_v`: refines `canonical_transport_outer_metric_jet` so
     `hDualJet` is required ONLY at the actual observation width `v` (`v ≤ d² ≤ b ≤ 2 * t_big`).
   - `exists_room_sourceProjection_price`: combines `exists_finitePrimary_reconstructed_material`,
     `exists_primary_array_price`, `exists_physical_stress_gaussian_price`, `exists_whitened_cut_stress`,
     `primaryColumnJets_of_polyCutNorm`, `canonical_transport_outer_metric_jet_at_v`,
     `universal_transport_sourceProjection_jet`, and `buffer_eff := b / (1 + gap⁻¹)` to deliver the
     EXACT `hProj` input of `transport_primary_stage0_prices` with **100% pure Stage-A `E_str`**!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 160000
set_option profiler true
set_option profiler.threshold 500
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open Set Function Filter Metric MeasureTheory Matrix MvPolynomial Manifold IsManifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace NNReal ENNReal ComplexOrder MatrixOrder

namespace CriticalEmbedding.Feedback.Neon2MainRoomHomotopy

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2TransportPacketAssembly
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver
open CriticalEmbedding.Feedback.Neon2TransportSubBallKernels
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainTransportBandSolver
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainRoomMarkPath
open CriticalEmbedding.Feedback.Neon2MainForwardWave

local notation "Pos" => {s : ℝ // 0 < s}

@[reducible] private local instance rmhChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance rmhChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private lemma iteratedFDeriv_comp_clm_right_at
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E₁ →L[ℝ] E₂) {f : E₂ → F} {x : E₁} {k : ℕ}
    (hf : ContDiffAt ℝ k f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ : Fin k => L) := by
  obtain ⟨nbhd, nearby, reg⟩ := hf.contDiffOn (m := (k : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨O, hO, openO, pointO⟩ := _root_.mem_nhds_iff.mp nearby
  have openU : IsOpen (L ⁻¹' O) := openO.preimage L.continuous
  have pointU : x ∈ L ⁻¹' O := pointO
  have chain := L.iteratedFDerivWithin_comp_right (reg.mono hO) openO.uniqueDiffOn
    openU.uniqueDiffOn pointU (i := k) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k openU pointU,
    iteratedFDerivWithin_of_isOpen k openO pointO] at chain

/-! ## Section 1: Pure-Monomial Flattened Homotopy Path from `exists_markedReceiverRow_taylorCoeff_jet_bound` -/

section MonomialHomotopy

private lemma jetBudget_prodMk {E_dom V₁ V₂ : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {N : ℕ} {w : Pos} {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {f₁ : E_dom → V₁} {f₂ : E_dom → V₂} {M : ℝ}
    (h₁ : JetBudget N w Ω Z f₁ M) (h₂ : JetBudget N w Ω Z f₂ M) :
    JetBudget N w Ω Z (fun x => (f₁ x, f₂ x)) M := by
  have hSm : ContDiffOn ℝ N (fun x => (f₁ x, f₂ x)) Ω := h₁.1.prodMk h₂.1
  refine ⟨hSm, h₁.2.1, fun k hk x hx => ?_⟩
  have hAt : ContDiffAt ℝ k (fun y => (f₁ y, f₂ y)) x := (hSm.contDiffAt (opΩ.mem_nhds (hZΩ hx))).of_le (by exact_mod_cast hk)
  have hNorm : ‖iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x‖ ≤
      max ‖iteratedFDeriv ℝ k f₁ x‖ ‖iteratedFDeriv ℝ k f₂ x‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    have hE1 : (iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x m).1 = iteratedFDeriv ℝ k f₁ x m := by
      have hC := (ContinuousLinearMap.fst ℝ V₁ V₂).iteratedFDeriv_comp_left hAt (i := k) le_rfl
      exact (congrArg (fun M : E_dom [×k]→L[ℝ] V₁ => M m) hC).symm
    have hE2 : (iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x m).2 = iteratedFDeriv ℝ k f₂ x m := by
      have hC := (ContinuousLinearMap.snd ℝ V₁ V₂).iteratedFDeriv_comp_left hAt (i := k) le_rfl
      exact (congrArg (fun M : E_dom [×k]→L[ℝ] V₂ => M m) hC).symm
    rw [Prod.norm_def, hE1, hE2]
    exact max_le
      ((ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      ((ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  calc
    (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x‖
        ≤ (w : ℝ) ^ k * max ‖iteratedFDeriv ℝ k f₁ x‖ ‖iteratedFDeriv ℝ k f₂ x‖ :=
          mul_le_mul_of_nonneg_left hNorm (pow_nonneg w.property.le k)
    _ = max ((w : ℝ) ^ k * ‖iteratedFDeriv ℝ k f₁ x‖) ((w : ℝ) ^ k * ‖iteratedFDeriv ℝ k f₂ x‖) :=
          mul_max_of_nonneg _ _ (pow_nonneg w.property.le k)
    _ ≤ M := max_le (h₁.2.2 k hk x hx) (h₂.2.2 k hk x hx)

private lemma jetBudget_pi {E_dom V : Type*} {I : Type*} [Fintype I]
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {w : Pos} {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {f : I → E_dom → V} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i : I, JetBudget N w Ω Z (f i) M) :
    JetBudget N w Ω Z (fun x i => f i x) M := by
  have hSm : ContDiffOn ℝ N (fun x i => f i x) Ω := contDiffOn_pi.mpr fun i => (hf i).1
  refine ⟨hSm, hM, fun k hk x hx => ?_⟩
  have hAt : ContDiffAt ℝ k (fun y i => f i y) x := (hSm.contDiffAt (opΩ.mem_nhds (hZΩ hx))).of_le (by exact_mod_cast hk)
  have hNorm : ‖iteratedFDeriv ℝ k (fun y i => f i y) x‖ ≤ M / (w : ℝ) ^ k := by
    refine ContinuousMultilinearMap.opNorm_le_bound (div_nonneg hM (pow_nonneg w.property.le k)) fun m => ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg hM (pow_nonneg w.property.le k))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
    intro i
    have hEi : (iteratedFDeriv ℝ k (fun y j => f j y) x m) i = iteratedFDeriv ℝ k (f i) x m := by
      have hC := (ContinuousLinearMap.proj (R := ℝ) i : (I → V) →L[ℝ] V).iteratedFDeriv_comp_left hAt (i := k) le_rfl
      exact (congrArg (fun M : E_dom [×k]→L[ℝ] V => M m) hC).symm
    rw [hEi]
    have hBi : ‖iteratedFDeriv ℝ k (f i) x‖ ≤ M / (w : ℝ) ^ k :=
      (le_div_iff₀' (pow_pos w.property k)).mpr ((hf i).2.2 k hk x hx)
    exact (ContinuousMultilinearMap.le_opNorm _ m).trans
      (mul_le_mul_of_nonneg_right hBi (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hNorm (pow_nonneg w.property.le k)).trans_eq
    (mul_div_cancel₀ M (pow_pos w.property k).ne')

private lemma jetBudget_const {E_dom V : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {w : Pos} {Ω Z : Set E_dom} (c : V) {M : ℝ} (hc : ‖c‖ ≤ M) :
    JetBudget N w Ω Z (fun _ : E_dom => c) M := by
  refine ⟨contDiffOn_const, (norm_nonneg c).trans hc, fun k _ x _ => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hc
  · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero, mul_zero]
    exact (norm_nonneg c).trans hc

private lemma markParam_jetBudget_of_parts {n : ℕ} {J E_dom : Type*} [Fintype J]
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {N : ℕ} {w : Pos} {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {wd wt : E_dom → ℝ} {fr : E_dom → E n}
    {dp ch : E_dom → EuclideanSpace ℝ (Fin n × Fin n)}
    {re im : J → E_dom → E (criticalDim n)} {M : ℝ} (hM : 0 ≤ M)
    (hwd : JetBudget N w Ω Z wd M) (hwt : JetBudget N w Ω Z wt M) (hfr : JetBudget N w Ω Z fr M)
    (hdp : JetBudget N w Ω Z dp M) (hch : JetBudget N w Ω Z ch M)
    (hre : ∀ u : J, JetBudget N w Ω Z (re u) M) (him : ∀ u : J, JetBudget N w Ω Z (im u) M) :
    JetBudget N w Ω Z
      (fun x => (((wd x, wt x, fr x), (dp x, ch x), (fun u => re u x, fun u => im u x)) : MarkParam J n)) M :=
  jetBudget_prodMk opΩ hZΩ
    (jetBudget_prodMk opΩ hZΩ hwd (jetBudget_prodMk opΩ hZΩ hwt hfr))
    (jetBudget_prodMk opΩ hZΩ (jetBudget_prodMk opΩ hZΩ hdp hch)
      (jetBudget_prodMk opΩ hZΩ (jetBudget_pi opΩ hZΩ hM hre) (jetBudget_pi opΩ hZΩ hM him)))

private def bilinToMatCLM (n : ℕ) : ChartForm (E n) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := bilinToMat
      map_add' := fun A B => by
        ext rc; simp [bilinToMat]
      map_smul' := fun c A => by
        ext rc; simp [bilinToMat] }

private lemma polynomialMarkToParam_flatten_smooth {n : ℕ} {J P : Type*} [Fintype J]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : P → PolynomialMark J n (criticalDim n)} (hm : PolynomialMarkSmooth m) (g : J → ℕ) :
    ContDiff ℝ ∞ (fun p : P => polynomialMarkToParam (flattenPolynomialMark g (m p))) := by
  have h1 : ContDiff ℝ ∞ (fun p : P => (m p).width) := hm.width
  have h2 : ContDiff ℝ ∞ (fun p : P => (m p).weight) := hm.weight
  have h3 : ContDiff ℝ ∞ (fun p : P => (InnerProductSpace.toDual ℝ (E n)).symm (m p).frequency) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.contDiff.comp hm.frequency
  have h4 : ContDiff ℝ ∞ (fun p : P => bilinToMat (m p).damping) := by
    change ContDiff ℝ ∞ ((bilinToMatCLM n) ∘ fun p : P => (m p).damping)
    exact (bilinToMatCLM n).contDiff.comp hm.damping
  have h5 : ContDiff ℝ ∞ (fun p : P => bilinToMat (m p).chirp) := by
    change ContDiff ℝ ∞ ((bilinToMatCLM n) ∘ fun p : P => (m p).chirp)
    exact (bilinToMatCLM n).contDiff.comp hm.chirp
  have h6 : ContDiff ℝ ∞ (fun p : P => fun u : J => (m p).width ^ g u • (m p).realCoeff u) :=
    contDiff_pi.mpr fun u => (h1.pow (g u)).smul (hm.realCoeff u)
  have h7 : ContDiff ℝ ∞ (fun p : P => fun u : J => (m p).width ^ g u • (m p).imagCoeff u) :=
    contDiff_pi.mpr fun u => (h1.pow (g u)).smul (hm.imagCoeff u)
  exact (h1.prodMk (h2.prodMk h3)).prodMk ((h4.prodMk h5).prodMk (h6.prodMk h7))

private lemma unit_jetBudget_to_spatial_weightedJetBound {n : ℕ} {Ang V : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q_quad J_ord : ℕ} (hJQ : J_ord ≤ Q_quad) {c₀ : E n} {b : Pos}
    {O_eta : Set (E n)} {Ω_ang' : Set Ang} (opOeta : IsOpen O_eta) (opAng' : IsOpen Ω_ang')
    {f : E n × Ang → V} {M : ℝ}
    (hf : JetBudget Q_quad ⟨1, one_pos⟩ {q : E n × Ang | c₀ + (b : ℝ) • q.1 ∈ O_eta ∧ q.2 ∈ Ω_ang'}
      {q : E n × Ang | c₀ + (b : ℝ) • q.1 ∈ O_eta ∧ q.2 ∈ Ω_ang'} f M)
    {p : Ang} (hp : p ∈ Ω_ang') :
    WeightedJetBound J_ord b O_eta (fun z : E n => f ((b : ℝ)⁻¹ • (z - c₀), p)) M := by
  refine ⟨hf.2.1, fun j hj z hz => ?_⟩
  let Ω_u' : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_eta ∧ q.2 ∈ Ω_ang'}
  have hMapCont : Continuous (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) :=
    continuous_const.add (continuous_fst.const_smul (b : ℝ))
  have opΩu' : IsOpen Ω_u' :=
    (opOeta.preimage hMapCont).inter (opAng'.preimage continuous_snd)
  let q₀ : E n × Ang := ((b : ℝ)⁻¹ • (z - c₀), p)
  have hq₀ : q₀ ∈ Ω_u' := by
    refine ⟨?_, hp⟩
    change c₀ + (b : ℝ) • ((b : ℝ)⁻¹ • (z - c₀)) ∈ O_eta
    rw [smul_smul, mul_inv_cancel₀ b.property.ne', one_smul, add_sub_cancel]
    exact hz
  let L_x : E n →L[ℝ] E n × Ang :=
    ((b : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (E n)).prod 0
  have hLxNorm : ‖L_x‖ ≤ (b : ℝ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr b.property.le) fun v => ?_
    change max ‖(b : ℝ)⁻¹ • v‖ ‖(0 : Ang)‖ ≤ (b : ℝ)⁻¹ * ‖v‖
    rw [norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr b.property.le)]
    exact max_le le_rfl (mul_nonneg (inv_nonneg.mpr b.property.le) (norm_nonneg v))
  have hAt : ContDiffAt ℝ j f q₀ :=
    (hf.1.contDiffAt (opΩu'.mem_nhds hq₀)).of_le (by exact_mod_cast (hj.trans hJQ))
  have hShift : (fun x : E n => f ((b : ℝ)⁻¹ • (x - c₀), p)) =
      fun x : E n => f (q₀ + L_x (x - z)) := by
    funext x
    congr 1
    refine Prod.ext ?_ (by simp [q₀, L_x])
    change (b : ℝ)⁻¹ • (x - c₀) = (b : ℝ)⁻¹ • (z - c₀) + (b : ℝ)⁻¹ • (x - z)
    rw [← smul_add, show (z - c₀) + (x - z) = x - c₀ by abel]
  have hAtComp : ContDiffAt ℝ j (fun y : E n => f (q₀ + L_x y)) 0 := by
    have hLin : ContDiffAt ℝ j (fun y : E n => q₀ + L_x y) 0 :=
      (contDiff_const.add L_x.contDiff).contDiffAt
    have hAt' : ContDiffAt ℝ j f (q₀ + L_x 0) := by
      simpa only [map_zero, add_zero] using hAt
    exact hAt'.comp 0 hLin
  have hD0 : iteratedFDeriv ℝ j (fun x : E n => f ((b : ℝ)⁻¹ • (x - c₀), p)) z =
      iteratedFDeriv ℝ j (fun y : E n => f (q₀ + L_x y)) 0 := by
    rw [hShift]
    have hEq : (fun x : E n => f (q₀ + L_x (x - z))) =
        fun x : E n => (fun y : E n => f (q₀ + L_x y)) ((-z) + x) := by
      funext x; simp only [sub_eq_add_neg, add_comm]
    rw [hEq]
    simpa only [neg_add_cancel] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun y : E n => f (q₀ + L_x y)) j (-z) z
  have hCLM : iteratedFDeriv ℝ j (fun y : E n => f (q₀ + L_x y)) 0 =
      (iteratedFDeriv ℝ j f q₀).compContinuousLinearMap (fun _ : Fin j => L_x) := by
    have h1 : (fun y : E n => f (q₀ + L_x y)) = (fun w : E n × Ang => f (q₀ + w)) ∘ L_x := rfl
    rw [h1]
    have hAtShift : ContDiffAt ℝ j (fun w : E n × Ang => f (q₀ + w)) (L_x 0) := by
      rw [map_zero]
      have hLin : ContDiffAt ℝ j (fun w : E n × Ang => q₀ + w) 0 :=
        (contDiff_const.add contDiff_id).contDiffAt
      have hAt' : ContDiffAt ℝ j f (q₀ + (0 : E n × Ang)) := by
        simpa only [add_zero] using hAt
      exact hAt'.comp 0 hLin
    rw [iteratedFDeriv_comp_clm_right_at L_x (k := j) hAtShift, map_zero,
      iteratedFDeriv_comp_add_left, add_zero]
  rw [hD0, hCLM]
  have hOp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j f q₀) (fun _ : Fin j => L_x)
  have hP : (∏ _i : Fin j, ‖L_x‖) ≤ ((b : ℝ)⁻¹) ^ j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg L_x) hLxNorm j
  have hF0 := hf.2.2 j (hj.trans hJQ) q₀ hq₀
  rw [one_pow, one_mul] at hF0
  calc
    (b : ℝ) ^ j * ‖(iteratedFDeriv ℝ j f q₀).compContinuousLinearMap (fun _ => L_x)‖
        ≤ (b : ℝ) ^ j * (‖iteratedFDeriv ℝ j f q₀‖ * ((b : ℝ)⁻¹) ^ j) :=
          mul_le_mul_of_nonneg_left (hOp.trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _)))
            (pow_nonneg b.property.le j)
    _ = ‖iteratedFDeriv ℝ j f q₀‖ := by
          rw [inv_pow]; field_simp [(pow_pos b.property j).ne']
    _ ≤ M := hF0

/-- **Pure-Monomial Flattened Homotopy Path from Room Transport Menu & Grade-Matched History Jets**:
Directly upgrades the open-domain room menu `(T, A, fs)` + unit-space `JetBudget` of `(H, ξ)` and
grade-matched `fs` into a globally smooth homotopy mark path `q_path : ℝ → Ang → E n → MarkParam J n`
simultaneously satisfying ALL inputs of `room_continuum_transport_spec`, `room_hermitian_quadrature_error`,
`globalNativeTaylorMark_zero_fullSlot_integral_eq` (at `s = 0`), AND `univGrowingMenu_flat_material_eq`
(at `s = 1`), with 100% pure Stage-A constants `(M_c_box, L_q, M_room)`! -/
theorem room_monomial_homotopy_from_taylorCoeff {n k : ℕ} {S τ Ang : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang] [FiniteDimensional ℝ Ang]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (S_ord Q_ord J_max Q_quad : ℕ)
    (M_H c_pd M_ξ L_hx C_hist B_η B_g B_σ : ℝ)
    (hMH : 0 ≤ M_H) (hc : 0 < c_pd) (hMξ : 0 ≤ M_ξ) (hLhx : 1 ≤ L_hx) (hChist : 1 ≤ C_hist)
    (hBη : 0 ≤ B_η) (hBg : 0 ≤ B_g) (hBσ : 0 ≤ B_σ)
    (cG G₀ H₀ E₀ : ℝ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) (hE₀ : 0 ≤ E₀)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1) :
    let D₀ := 3 * S_ord
    let cap := n * (D₀ + 1)
    let Uidx := Fin (S_ord + 1) × Fin 3
    let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
    let Q_data := max (J_max + 1) Q_quad
    ∃ M_c_box L_q M_room : ℝ, 0 ≤ M_c_box ∧ 1 ≤ L_q ∧ 0 ≤ M_room ∧
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc
      ∀ (b d : Pos) (μ gap : ℝ), 0 < μ → μ ≤ 1 → (b : ℝ) ≤ 1 → (d : ℝ) ≤ (b : ℝ) →
        0 < gap → ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ 1 →
      ∀ («G» : E n → E (criticalDim n)) (frame : E n → E k →L[ℝ] E (criticalDim n))
        (strength : E n → E k →L[ℝ] E k)
        (O O_eta O_big : Set (E n)) (opO : IsOpen O) (opOeta : IsOpen O_eta) (opObig : IsOpen O_big)
        (hOOeta : O ⊆ O_eta) (hClEtaBig : closure O_eta ⊆ O_big) (hCompClEta : IsCompact (closure O_eta))
        (z₀ : E n) (hz₀ : z₀ ∈ O_eta),
      ∀ R₀ R_B F₀ E₁ : ℝ,
        PhysicalSourceRowGeometry j μ «G» frame strength O_big O_big b b (Q_ord + Q_data) cG G₀ R₀ R_B F₀ E₁ →
      ForcingJet (Q_ord + Q_data) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
      ForcingJet (Q_ord + Q_data) b O_big O_big (normalSynthesisMap j μ «G» frame strength) E₀ →
      ∀ (Ω_ang K_ang : Set Ang), IsOpen Ω_ang → IsCompact K_ang → K_ang ⊆ Ω_ang →
      ∀ (p₀ : Ang), p₀ ∈ K_ang →
      ∀ (c₀ : E n) (h ν : ℝ), h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν →
      ∀ (η : E n → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) → (∀ x, η x ≤ 1) →
        (∀ x ∈ O, η x = 1) → tsupport η ⊆ O_eta → WeightedJetBound (J_max + 1) b univ η B_η →
      ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
        (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
        (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang)),
      let rows := fun (u : Uidx) a =>
        markedReceiverRow basis j μ «G» frame strength H ξ (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
      let grade := fun u : Uidx => S_ord - u.1.val
      let shift := fun u : Uidx => u.2.val
      PolynomialMarkSmooth
        (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
      let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
      (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
        (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
      (∀ q ∈ Ω_u,
        (WithLp.toLp 2 (fun idx : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) idx.1 idx.2),
         ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n M_H c_pd M_ξ) →
      ContDiffOn ℝ ∞ (fun q : E n × Ang =>
        (WithLp.toLp 2 (fun idx : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) idx.1 idx.2),
         ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
      JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang =>
        (WithLp.toLp 2 (fun idx : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) idx.1 idx.2),
         ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
      (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ i : Fin n,
        ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) i).totalDegree ≤ D₀) →
      (∀ t : Fin (S_ord + 1), ∀ i : Fin n,
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u
          (fun q : E n × Ang =>
            polyCutVec D₀ ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) i))
          (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) →
      let markOf (r : ℝ) (p : Ang) (z : E n) : MarkParam Slot n :=
        polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shift)
          (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r, (z, p))))
      let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
      ∃ q_path : ℝ → Ang → E n → MarkParam Slot n,
        ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path p.1.1 p.1.2 p.2) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
          q_path s p z ∈ U.parameters ∧
          (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
          (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
        (∀ s : ℝ, ∀ p ∈ K_ang, ∀ z ∈ O, q_path s p z = markOf (s * ((d : ℝ) / (b : ℝ))) p z) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
          WeightedJetBound (J_max + 1) b univ (fun z => q_path s p z) L_q ∧
          WeightedJetBound J_max b univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr)) ∧
        (∀ (guard σ_s : E n → ℝ), ContDiff ℝ ∞ guard → tsupport guard ⊆ O → ContDiffOn ℝ ∞ σ_s O →
          WeightedJetBound Q_quad b O guard B_g → WeightedJetBound Q_quad b O σ_s B_σ →
          ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard → ∀ y : E n, ∀ q ≤ Q_quad,
            let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
              guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) •
                cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                  χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
            ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) := by
  classical
  intro D₀ cap Uidx Slot Q_data
  obtain ⟨C_tc, hCtc0, hTcSpec⟩ := exists_markedReceiverRow_taylorCoeff_jet_bound (Ang := Ang)
    basis j D₀ Q_ord Q_data M_H c_pd M_ξ L_hx hc hLhx cG G₀ H₀ E₀ hcG hG₀ hH₀ hE₀
  let M_c_box : ℝ := C_tc * C_hist
  have hMc0 : 0 ≤ M_c_box := mul_nonneg hCtc0 (zero_le_one.trans hChist)
  let L_loc : ℝ := max 1 (max L_hx (((2 + Q_ord + S_ord : ℕ) : ℝ) * M_c_box))
  have hLloc1 : 1 ≤ L_loc := le_max_left _ _
  let L_q : ℝ := (2 : ℝ) ^ (J_max + 1) * (2 * B_η + 1) * L_loc
  have hLq1 : 1 ≤ L_q := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (J_max + 1) := one_le_pow₀ (by norm_num)
    have hB : (1 : ℝ) ≤ 2 * B_η + 1 := by linarith only [hBη]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hB) hLloc1
  obtain ⟨M_room, hMroom0, hPathSpec⟩ := exists_room_flattened_homotopy_path (J := Slot) (Ang := Ang)
    χ compactχ smoothχ plateauχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
    1 1 M_ξ M_H c_pd M_H M_c_box hc J_max Q_quad B_η L_loc B_g B_σ hBη hLloc1 hBg hBσ
  refine ⟨M_c_box, L_q, M_room, hMc0, hLq1, hMroom0, ?_⟩
  intro U b d μ gap hμ hμ1 hb1 hdb hgap hPair «G» frame strength O O_eta O_big
    opO opOeta opObig hOOeta hClEtaBig hCompClEta z₀ hz₀ R₀ R_B F₀ E₁ hGeo hHess hSyn
    Ω_ang K_ang opAng ckAng hKang p₀ hp₀ c₀ h ν hh hν η hηSm hη0 hη1 hηOne hηSupp hηJet
    H ξ fs hLen T rows grade shift hMarkSm Ω_u hHsym hHXMem hHXSm hHXJet hFsDeg hFsJet markOf θ_tr
  -- Shrink `Ω_ang` to an open neighborhood `Ω_ang' ⊆ Ω_ang` of `K_ang` with `O_eta ×ˢ Ω_ang' ⊆ T.body`
  have hBodySub : closure O_eta ×ˢ K_ang ⊆ T.body := fun p hp => T.includes hp
  obtain ⟨W_x, W_a, opWx, opWa, hClWx, hKWa, hProdBody⟩ :=
    generalized_tube_lemma hCompClEta ckAng T.openBody hBodySub
  let Ω_ang' : Set Ang := Ω_ang ∩ W_a
  have opAng' : IsOpen Ω_ang' := opAng.inter opWa
  have hKang' : K_ang ⊆ Ω_ang' := fun p hp => ⟨hKang hp, hKWa hp⟩
  have hSubBody (z : E n) (hz : z ∈ O_eta) (p : Ang) (hp : p ∈ Ω_ang') : (z, p) ∈ T.body :=
    hProdBody ⟨hClWx (subset_closure hz), hp.2⟩
  have hExtBody {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E n × Ang → V)
      {z : E n} (hz : z ∈ O_eta) {p : Ang} (hp : p ∈ Ω_ang') : T.extend f (z, p) = f (z, p) :=
    (T.extend_germ f (hSubBody z hz p hp)).self_of_nhds
  let q_local : ℝ → Ang → E n → MarkParam Slot n := fun s p z => markOf (s * ((d : ℝ) / (b : ℝ))) p z
  have hMapsΩu : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big := fun _ hq => hq.1
  let Ω_u' : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_eta ∧ q.2 ∈ Ω_ang'}
  have hMapCont : Continuous (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) :=
    continuous_const.add (continuous_fst.const_smul (b : ℝ))
  have opΩu' : IsOpen Ω_u' :=
    (opOeta.preimage hMapCont).inter (opAng'.preimage continuous_snd)
  have hΩu'Sub : Ω_u' ⊆ Ω_u := fun q hq => ⟨hClEtaBig (subset_closure hq.1), hq.2.1⟩
  have hdb0 : 0 ≤ (d : ℝ) / (b : ℝ) := div_nonneg d.property.le b.property.le
  have hdb1 : (d : ℝ) / (b : ℝ) ≤ 1 := (div_le_one b.property).mpr hdb
  have hd1 : (d : ℝ) ≤ 1 := hdb.trans hb1
  have hGap1 : 1 ≤ 1 + gap⁻¹ := by linarith only [inv_pos.mpr hgap]
  have hθ0 : 0 ≤ θ_tr := by dsimp only [θ_tr]; positivity
  let hessPartCLM (read : ℂ →L[ℝ] ℝ) (hR : ‖read‖ ≤ 1) :
      HessVec n × StrongDual ℝ (E n) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p => WithLp.toLp 2 (fun rc : Fin n × Fin n => read (p.1 rc))
        map_add' := fun p₁ p₂ => by ext rc; exact read.map_add (p₁.1 rc) (p₂.1 rc)
        map_smul' := fun c p => by ext rc; exact read.map_smul c (p.1 rc) }
  have hHessPartNorm (read : ℂ →L[ℝ] ℝ) (hR : ‖read‖ ≤ 1) : ‖hessPartCLM read hR‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul]
    have hSq : ‖hessPartCLM read hR p‖ ^ 2 ≤ ‖p.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun rc _ => ?_
      have h1 : ‖read (p.1 rc)‖ ≤ ‖p.1 rc‖ :=
        (read.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq (one_mul _))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h1 : ‖hessPartCLM read hR p‖ ≤ ‖p.1‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
    exact h1.trans (norm_fst_le p)
  have hReNorm : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm c
  have hImNorm : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by
    simpa only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm c
  have hBilinEq (read : ℂ →L[ℝ] ℝ) (hR : ‖read‖ ≤ 1) (p : E n × Ang) :
      bilinToMat (materialHessianPart H read p) =
        hessPartCLM read hR (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) := by
    ext rc
    change read (materialPhaseBilinear (H p)
        (EuclideanSpace.equiv (Fin n) ℝ (EuclideanSpace.basisFun (Fin n) ℝ rc.1))
        (EuclideanSpace.equiv (Fin n) ℝ (EuclideanSpace.basisFun (Fin n) ℝ rc.2))) =
      read (H p rc.1 rc.2)
    congr 1
    rw [materialPhaseBilinear_apply]
    simp only [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single rc.1]
    · rw [Finset.sum_eq_single rc.2]
      · simp [EuclideanSpace.equiv]
      · intro j _ hj; simp [EuclideanSpace.equiv, hj, Ne.symm hj]
      · intro hj; exact (hj (Finset.mem_univ rc.2)).elim
    · intro i _ hi; simp [EuclideanSpace.equiv, hi, Ne.symm hi]
    · intro hi; exact (hi (Finset.mem_univ rc.1)).elim
  have hSlotCoeffJet (u : Slot) (ri : Bool) :
      let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
      JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
        (fun q : E n × Ang => (b : ℝ) ^ v.1.2.val •
          (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst (c₀ + (b : ℝ) • q.1, q.2) v a)) :
            E (criticalDim n)))
        (M_c_box * (1 + gap⁻¹) ^ grade v.1.1) := by
    intro v
    have h1 := hTcSpec b μ hμ hμ1 «G» frame strength O_big opObig R₀ R_B F₀ E₁ hGeo hHess hSyn
      c₀ Ω_u' Ω_u' opΩu' Subset.rfl (fun q hq => hMapsΩu (hΩu'Sub hq))
      H ξ (fs.get ⟨v.1.1.1.val, by rw [hLen]; exact v.1.1.1.isLt⟩)
      (fun q hq => hHsym q (hΩu'Sub hq)) (fun q hq => hHXMem q (hΩu'Sub hq))
      (hHXSm.mono hΩu'Sub)
      ⟨hHXJet.1.mono hΩu'Sub, hHXJet.2.1, fun k hk q hq => hHXJet.2.2 k hk q (hΩu'Sub hq)⟩
      (fun q hq i => hFsDeg q (hΩu'Sub hq) v.1.1.1 i)
      (C_hist * (1 + gap⁻¹) ^ (S_ord - v.1.1.1.val)) (by positivity)
      (fun i => ⟨(hFsJet v.1.1.1 i).1.mono hΩu'Sub, (hFsJet v.1.1.1 i).2.1,
        fun k hk q hq => (hFsJet v.1.1.1 i).2.2 k hk q (hΩu'Sub hq)⟩)
      v.1.1.2 v.1.2 v.2 ri
    refine jetBudget_congr opΩu' Subset.rfl (jetBudget_increase h1 (le_of_eq (by dsimp only [M_c_box, grade]; ring)))
      fun q _ => rfl
  let slotM (u : Slot) : ℕ :=
    let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
    shift v.1.1 + v.1.2.val + grade v.1.1
  let slotAlpha (u : Slot) : ℝ :=
    let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
    (d : ℝ) ^ shift v.1.1 * ((d : ℝ) / (b : ℝ)) ^ (v.1.2.val + grade v.1.1)
  have hAlphaNN (u : Slot) : 0 ≤ slotAlpha u :=
    mul_nonneg (pow_nonneg d.property.le _) (pow_nonneg hdb0 _)
  have hAlphaLeOne (u : Slot) :
      let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
      slotAlpha u * (1 + gap⁻¹) ^ grade v.1.1 ≤ 1 := by
    intro v
    have h1 : (d : ℝ) ^ shift v.1.1 ≤ 1 := pow_le_one₀ d.property.le hd1
    have h2 : ((d : ℝ) / (b : ℝ)) ^ v.1.2.val ≤ 1 := pow_le_one₀ hdb0 hdb1
    have h3 : (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ grade v.1.1 ≤ 1 := pow_le_one₀ (by positivity) hPair
    dsimp only [slotAlpha]
    rw [pow_add, mul_assoc, mul_assoc, ← mul_pow]
    calc
      (d : ℝ) ^ shift v.1.1 * (((d : ℝ) / (b : ℝ)) ^ v.1.2.val * (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ grade v.1.1)
          ≤ 1 * (1 * 1) := mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) zero_le_one) (by positivity) zero_le_one
      _ = 1 := by ring
  have hAlphaLeTheta (u : Slot) (hm : 1 ≤ slotM u) :
      let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
      slotAlpha u * (1 + gap⁻¹) ^ grade v.1.1 ≤ θ_tr := by
    intro v
    have h1 : (d : ℝ) ^ shift v.1.1 ≤ 1 := pow_le_one₀ d.property.le hd1
    have h2 : ((d : ℝ) / (b : ℝ)) ^ v.1.2.val ≤ 1 := pow_le_one₀ hdb0 hdb1
    have h3 : θ_tr ^ grade v.1.1 ≤ 1 := pow_le_one₀ hθ0 hPair
    have hEq : slotAlpha u * (1 + gap⁻¹) ^ grade v.1.1 =
        (d : ℝ) ^ shift v.1.1 * ((d : ℝ) / (b : ℝ)) ^ v.1.2.val * θ_tr ^ grade v.1.1 := by
      dsimp only [slotAlpha, θ_tr]; rw [pow_add, mul_pow]; ring
    rw [hEq]
    have hCases : 1 ≤ shift v.1.1 ∨ 1 ≤ v.1.2.val ∨ 1 ≤ grade v.1.1 := by
      change 1 ≤ shift v.1.1 + v.1.2.val + grade v.1.1 at hm
      omega
    rcases hCases with hs1 | hk1 | hg1
    · have hdθ : (d : ℝ) ≤ θ_tr := by
        have hdbLe : (d : ℝ) ≤ (d : ℝ) / (b : ℝ) := by
          rw [le_div_iff₀ b.property]; exact mul_le_of_le_one_right d.property.le hb1
        exact hdbLe.trans (le_mul_of_one_le_right hdb0 hGap1)
      have hsLe : (d : ℝ) ^ shift v.1.1 ≤ θ_tr :=
        ((pow_le_pow_of_le_one d.property.le hd1 hs1).trans_eq (pow_one _)).trans hdθ
      calc
        _ ≤ θ_tr * 1 * 1 := mul_le_mul (mul_le_mul hsLe h2 (pow_nonneg hdb0 _) hθ0) h3 (pow_nonneg hθ0 _) (by linarith)
        _ = θ_tr := by ring
    · have hdbθ : (d : ℝ) / (b : ℝ) ≤ θ_tr := le_mul_of_one_le_right hdb0 hGap1
      have hkLe : ((d : ℝ) / (b : ℝ)) ^ v.1.2.val ≤ θ_tr :=
        ((pow_le_pow_of_le_one hdb0 hdb1 hk1).trans_eq (pow_one _)).trans hdbθ
      calc
        _ ≤ 1 * θ_tr * 1 := mul_le_mul (mul_le_mul h1 hkLe (pow_nonneg hdb0 _) zero_le_one) h3 (pow_nonneg hθ0 _) (by linarith)
        _ = θ_tr := by ring
    · have hgLe : θ_tr ^ grade v.1.1 ≤ θ_tr :=
        (pow_le_pow_of_le_one hθ0 hPair hg1).trans_eq (pow_one _)
      calc
        _ ≤ 1 * 1 * θ_tr := mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hdb0 _) zero_le_one) hgLe (pow_nonneg hθ0 _) (by norm_num)
        _ = θ_tr := by ring
  have hQlocFormula (s : ℝ) (z : E n) (hz : z ∈ O_eta) (p : Ang) (hp : p ∈ Ω_ang') :
      q_local s p z =
        (((s * (d : ℝ), (1 : ℝ), (InnerProductSpace.toDual ℝ (E n)).symm (ξ (z, p))),
          (hessPartCLM Complex.imCLM hImNorm (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (z, p) rc.1 rc.2), ξ (z, p)),
           hessPartCLM Complex.reCLM hReNorm (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (z, p) rc.1 rc.2), ξ (z, p))),
          (fun u : Slot =>
            let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
            (s ^ slotM u * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
              (WithLp.toLp 2 (fun a => channelRead false (nativeTaylorCoefficient Q_ord cap rows Prod.fst (z, p) v a)) :
                E (criticalDim n))),
           fun u : Slot =>
            let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
            (s ^ slotM u * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
              (WithLp.toLp 2 (fun a => channelRead true (nativeTaylorCoefficient Q_ord cap rows Prod.fst (z, p) v a)) :
                E (criticalDim n))))) : MarkParam Slot n) := by
    have hW : (s * ((d : ℝ) / (b : ℝ))) * T.extend (fun _ => (b : ℝ)) (z, p) = s * (d : ℝ) := by
      rw [hExtBody (fun _ => (b : ℝ)) hz hp]; field_simp [b.property.ne']
    have hPart (ri : Bool) (u : Slot) :
        let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
        (s * (d : ℝ)) ^ (shift v.1.1 + v.1.2.val) •
          ((s * ((d : ℝ) / (b : ℝ))) ^ grade v.1.1 •
            T.extend (fun m => (WithLp.toLp 2 (fun a => channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst m v a)) :
              E (criticalDim n))) (z, p)) =
        (s ^ slotM u * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
          (WithLp.toLp 2 (fun a => channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst (z, p) v a)) :
            E (criticalDim n))) := by
      intro v
      rw [hExtBody _ hz hp, smul_smul, smul_smul]
      congr 1
      dsimp only [slotM, slotAlpha]
      simp only [mul_pow, div_pow, pow_add]
      field_simp [b.property.ne']
      ring
    dsimp only [q_local, markOf, polynomialMarkToParam, flattenPolynomialMark, globalNativeTaylorMark]
    refine Prod.ext (Prod.ext hW (Prod.ext (hExtBody (fun _ => (1 : ℝ)) hz hp) ?_)) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · rw [hExtBody ξ hz hp]
    · rw [hExtBody (materialHessianPart H Complex.imCLM) hz hp, hBilinEq Complex.imCLM hImNorm (z, p)]
    · rw [hExtBody (materialHessianPart H Complex.reCLM) hz hp, hBilinEq Complex.reCLM hReNorm (z, p)]
    · funext u; rw [hW]; exact hPart false u
    · funext u; rw [hW]; exact hPart true u
  have hQlocUnitJet (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
        (fun q : E n × Ang => q_local s q.2 (c₀ + (b : ℝ) • q.1)) L_loc := by
    have hHX' : JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
        (fun q : E n × Ang => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
          ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx :=
      ⟨hHXJet.1.mono hΩu'Sub, hHXJet.2.1, fun k hk q hq => hHXJet.2.2 k hk q (hΩu'Sub hq)⟩
    have hLhxLe : L_hx ≤ L_loc := (le_max_left _ _).trans (le_max_right _ _)
    have hMcLe : M_c_box ≤ L_loc := by
      have h1 : M_c_box ≤ ((2 + Q_ord + S_ord : ℕ) : ℝ) * M_c_box :=
        le_mul_of_one_le_left hMc0 (by exact_mod_cast (show 1 ≤ 2 + Q_ord + S_ord by omega))
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hWd : JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u' (fun _ => s * (d : ℝ)) L_loc :=
      jetBudget_const _ (by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 d.property.le)]
        exact (mul_le_one₀ hs.2 d.property.le hd1).trans hLloc1)
    have hWt : JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u' (fun _ => (1 : ℝ)) L_loc :=
      jetBudget_const _ (by simpa only [norm_one] using hLloc1)
    have hFr : JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
        (fun q : E n × Ang => (InnerProductSpace.toDual ℝ (E n)).symm (ξ (c₀ + (b : ℝ) • q.1, q.2))) L_loc := by
      let L_fr : HessVec n × StrongDual ℝ (E n) →L[ℝ] E n :=
        (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)
      have hLfr : ‖L_fr‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
        rw [one_mul]; change ‖(InnerProductSpace.toDual ℝ (E n)).symm p.2‖ ≤ ‖p‖
        rw [LinearIsometryEquiv.norm_map]; exact norm_snd_le p
      exact jetBudget_increase (jetBudget_clm opΩu' Subset.rfl L_fr hHX')
        (((mul_le_mul_of_nonneg_right hLfr (zero_le_one.trans hLhx)).trans_eq (one_mul _)).trans hLhxLe)
    have hDp : JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
        (fun q : E n × Ang => hessPartCLM Complex.imCLM hImNorm
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2), ξ (c₀ + (b : ℝ) • q.1, q.2))) L_loc :=
      jetBudget_increase (jetBudget_clm opΩu' Subset.rfl (hessPartCLM Complex.imCLM hImNorm) hHX')
        (((mul_le_mul_of_nonneg_right (hHessPartNorm Complex.imCLM hImNorm) (zero_le_one.trans hLhx)).trans_eq (one_mul _)).trans hLhxLe)
    have hCh : JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
        (fun q : E n × Ang => hessPartCLM Complex.reCLM hReNorm
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2), ξ (c₀ + (b : ℝ) • q.1, q.2))) L_loc :=
      jetBudget_increase (jetBudget_clm opΩu' Subset.rfl (hessPartCLM Complex.reCLM hReNorm) hHX')
        (((mul_le_mul_of_nonneg_right (hHessPartNorm Complex.reCLM hReNorm) (zero_le_one.trans hLhx)).trans_eq (one_mul _)).trans hLhxLe)
    have hCoeff (ri : Bool) (u : Slot) :
        let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
          (fun q : E n × Ang => (s ^ slotM u * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
            (WithLp.toLp 2 (fun a => channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst (c₀ + (b : ℝ) • q.1, q.2) v a)) :
              E (criticalDim n)))) L_loc := by
      intro v
      have hSc := JetBudget.const_smul opΩu' Subset.rfl (s ^ slotM u * slotAlpha u) (hSlotCoeffJet u ri)
      refine jetBudget_increase hSc ?_
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hs.1 _) (hAlphaNN u))]
      have hsP : s ^ slotM u ≤ 1 := pow_le_one₀ hs.1 hs.2
      calc
        s ^ slotM u * slotAlpha u * (M_c_box * (1 + gap⁻¹) ^ grade v.1.1)
            = s ^ slotM u * (M_c_box * (slotAlpha u * (1 + gap⁻¹) ^ grade v.1.1)) := by ring
        _ ≤ 1 * (M_c_box * 1) :=
              mul_le_mul hsP (mul_le_mul_of_nonneg_left (hAlphaLeOne u) hMc0)
                (mul_nonneg hMc0 (mul_nonneg (hAlphaNN u) (pow_nonneg (by positivity) _))) zero_le_one
        _ = M_c_box := by ring
        _ ≤ L_loc := hMcLe
    have hTot := markParam_jetBudget_of_parts opΩu' Subset.rfl (zero_le_one.trans hLloc1)
      hWd hWt hFr hDp hCh (hCoeff false) (hCoeff true)
    exact jetBudget_congr opΩu' Subset.rfl hTot fun q hq => (hQlocFormula s _ hq.1 _ hq.2).symm
  have hQlocDerivJet (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
        (fun q : E n × Ang => deriv (fun r => q_local r q.2 (c₀ + (b : ℝ) • q.1)) s) (L_loc * θ_tr) := by
    have hLθ0 : 0 ≤ L_loc * θ_tr := mul_nonneg (zero_le_one.trans hLloc1) hθ0
    have hdθ : (d : ℝ) ≤ θ_tr :=
      ((le_div_iff₀ b.property).mpr (mul_le_of_le_one_right d.property.le hb1)).trans (le_mul_of_one_le_right hdb0 hGap1)
    have hWdD : JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u' (fun _ => (d : ℝ)) (L_loc * θ_tr) :=
      jetBudget_const _ (by
        rw [Real.norm_eq_abs, abs_of_pos d.property]
        exact hdθ.trans (le_mul_of_one_le_left hθ0 hLloc1))
    have hZero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u' (fun _ : E n × Ang => (0 : V)) (L_loc * θ_tr) :=
      jetBudget_const 0 (by simpa only [norm_zero] using hLθ0)
    have hCoeffD (ri : Bool) (u : Slot) :
        let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u' Ω_u'
          (fun q : E n × Ang => (((slotM u : ℝ) * s ^ (slotM u - 1)) * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
            (WithLp.toLp 2 (fun a => channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst (c₀ + (b : ℝ) • q.1, q.2) v a)) :
              E (criticalDim n)))) (L_loc * θ_tr) := by
      intro v
      rcases Nat.eq_zero_or_pos (slotM u) with hm0 | hm1
      · refine jetBudget_congr opΩu' Subset.rfl hZero fun q _ => ?_
        simp [hm0]
      · have hSc := JetBudget.const_smul opΩu' Subset.rfl (((slotM u : ℝ) * s ^ (slotM u - 1)) * slotAlpha u)
          (hSlotCoeffJet u ri)
        refine jetBudget_increase hSc ?_
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1 _)) (hAlphaNN u))]
        have hsP : s ^ (slotM u - 1) ≤ 1 := pow_le_one₀ hs.1 hs.2
        have hmLe : (slotM u : ℝ) ≤ ((2 + Q_ord + S_ord : ℕ) : ℝ) := by
          have h1 : shift v.1.1 ≤ 2 := by have := v.1.1.2.isLt; dsimp only [shift]; omega
          have h2 : v.1.2.val ≤ Q_ord := Nat.lt_succ_iff.mp v.1.2.isLt
          have h3 : grade v.1.1 ≤ S_ord := by dsimp only [grade]; omega
          exact_mod_cast (show shift v.1.1 + v.1.2.val + grade v.1.1 ≤ 2 + Q_ord + S_ord by omega)
        have hMcLe : ((2 + Q_ord + S_ord : ℕ) : ℝ) * M_c_box ≤ L_loc :=
          (le_max_right _ _).trans (le_max_right _ _)
        calc
          (slotM u : ℝ) * s ^ (slotM u - 1) * slotAlpha u * (M_c_box * (1 + gap⁻¹) ^ grade v.1.1)
              = s ^ (slotM u - 1) * (((slotM u : ℝ) * M_c_box) * (slotAlpha u * (1 + gap⁻¹) ^ grade v.1.1)) := by ring
          _ ≤ 1 * ((((2 + Q_ord + S_ord : ℕ) : ℝ) * M_c_box) * θ_tr) :=
                mul_le_mul hsP (mul_le_mul (mul_le_mul_of_nonneg_right hmLe hMc0) (hAlphaLeTheta u hm1)
                  (mul_nonneg (hAlphaNN u) (pow_nonneg (by positivity) _))
                  (mul_nonneg (Nat.cast_nonneg _) hMc0))
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMc0)
                    (mul_nonneg (hAlphaNN u) (pow_nonneg (by positivity) _))) zero_le_one
          _ = (((2 + Q_ord + S_ord : ℕ) : ℝ) * M_c_box) * θ_tr := one_mul _
          _ ≤ L_loc * θ_tr := mul_le_mul_of_nonneg_right hMcLe hθ0
    have hTotD := markParam_jetBudget_of_parts opΩu' Subset.rfl hLθ0
      hWdD hZero hZero hZero hZero (hCoeffD false) (hCoeffD true)
    refine jetBudget_congr opΩu' Subset.rfl hTotD fun q hq => ?_
    have hFunR : (fun r : ℝ => q_local r q.2 (c₀ + (b : ℝ) • q.1)) = fun r : ℝ =>
        (((r * (d : ℝ), (1 : ℝ), (InnerProductSpace.toDual ℝ (E n)).symm (ξ (c₀ + (b : ℝ) • q.1, q.2))),
          (hessPartCLM Complex.imCLM hImNorm (WithLp.toLp 2 (fun rc => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2)),
           hessPartCLM Complex.reCLM hReNorm (WithLp.toLp 2 (fun rc => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2))),
          (fun u : Slot =>
            let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
            (r ^ slotM u * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
              (WithLp.toLp 2 (fun a => channelRead false (nativeTaylorCoefficient Q_ord cap rows Prod.fst (c₀ + (b : ℝ) • q.1, q.2) v a)) :
                E (criticalDim n))),
           fun u : Slot =>
            let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
            (r ^ slotM u * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
              (WithLp.toLp 2 (fun a => channelRead true (nativeTaylorCoefficient Q_ord cap rows Prod.fst (c₀ + (b : ℝ) • q.1, q.2) v a)) :
                E (criticalDim n))))) : MarkParam Slot n) := funext fun r => hQlocFormula r _ hq.1 _ hq.2
    rw [hFunR]
    have hD1 : HasDerivAt (fun r : ℝ => r * (d : ℝ)) (d : ℝ) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (d : ℝ)
    have hDcoeff (ri : Bool) : HasDerivAt
        (fun r : ℝ => fun u : Slot =>
          let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
          (r ^ slotM u * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
            (WithLp.toLp 2 (fun a => channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst (c₀ + (b : ℝ) • q.1, q.2) v a)) :
              E (criticalDim n))))
        (fun u : Slot =>
          let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
          (((slotM u : ℝ) * s ^ (slotM u - 1)) * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
            (WithLp.toLp 2 (fun a => channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst (c₀ + (b : ℝ) • q.1, q.2) v a)) :
              E (criticalDim n)))) s := by
      rw [hasDerivAt_pi]
      intro u
      exact (((hasDerivAt_pow (slotM u) s).mul_const (slotAlpha u)).smul_const _)
    exact (((hD1.prodMk ((hasDerivAt_const s (1 : ℝ)).prodMk (hasDerivAt_const s _))).prodMk
      (((hasDerivAt_const s _).prodMk (hasDerivAt_const s _)).prodMk
        ((hDcoeff false).prodMk (hDcoeff true)))).deriv).symm
  -- Verify the 4 hypotheses of `exists_room_flattened_homotopy_path` on `(Ω_ang', K_ang, O, O_eta)`
  have hQlocSm : ContDiffOn ℝ ∞ (fun p : (ℝ × Ang) × E n => q_local p.1.1 p.1.2 p.2)
      ((univ ×ˢ Ω_ang') ×ˢ O_eta) := by
    have hFlatSm := polynomialMarkToParam_flatten_smooth hMarkSm (nativeSlotGrade (n := n) cap Q_ord shift)
    have hArgSm : ContDiff ℝ ∞ (fun t : (ℝ × Ang) × E n => (t.1.1 * ((d : ℝ) / (b : ℝ)), (t.2, t.1.2))) :=
      ((contDiff_fst.comp contDiff_fst).mul contDiff_const).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (hFlatSm.comp hArgSm).contDiffOn
  have hQlocBox (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : Ang) (hp : p ∈ Ω_ang') (z : E n) (hz : z ∈ O_eta) :
      q_local s p z ∈ U.parameters ∧
      (markParamToPolynomialMark (q_local s p z)).width = s * (d : ℝ) ∧
      (markParamToPolynomialMark (q_local s p z)).weight = 1 := by
    let u₀ : E n := (b : ℝ)⁻¹ • (z - c₀)
    have hu₀Eq : c₀ + (b : ℝ) • u₀ = z := by
      dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ b.property.ne', one_smul, add_sub_cancel]
    have hq₀' : (u₀, p) ∈ Ω_u' := ⟨by simpa only [hu₀Eq] using hz, hp⟩
    have hq₀ : (u₀, p) ∈ Ω_u := hΩu'Sub hq₀'
    have hHX0 := hHXMem (u₀, p) hq₀
    rw [hu₀Eq] at hHX0
    have hSym0 := (hHsym (u₀, p) hq₀).1
    rw [hu₀Eq] at hSym0
    rw [hQlocFormula s z hz p hp]
    refine ⟨?_, rfl, rfl⟩
    have hW1 : ‖s * (d : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 d.property.le)]
      exact mul_le_one₀ hs.2 d.property.le hd1
    have hFr1 : ‖(InnerProductSpace.toDual ℝ (E n)).symm (ξ (z, p))‖ ≤ M_ξ := by
      rw [LinearIsometryEquiv.norm_map]; exact hHX0.2.1
    have hHnorm : ‖WithLp.toLp 2 (fun rc : Fin n × Fin n => H (z, p) rc.1 rc.2)‖ ≤ M_H := hHX0.1
    have hPartBd (read : ℂ →L[ℝ] ℝ) (hR : ‖read‖ ≤ 1) :
        ‖hessPartCLM read hR (WithLp.toLp 2 (fun rc => H (z, p) rc.1 rc.2), ξ (z, p))‖ ≤ M_H := by
      have hSq : ‖hessPartCLM read hR (WithLp.toLp 2 (fun rc => H (z, p) rc.1 rc.2), ξ (z, p))‖ ^ 2 ≤ M_H ^ 2 := by
        have hHsq := pow_le_pow_left₀ (norm_nonneg _) hHnorm 2
        rw [EuclideanSpace.norm_sq_eq] at hHsq ⊢
        refine (Finset.sum_le_sum fun rc _ => ?_).trans hHsq
        have h1 : ‖read (H (z, p) rc.1 rc.2)‖ ≤ ‖H (z, p) rc.1 rc.2‖ :=
          (read.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq (one_mul _))
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [norm_nonneg (hessPartCLM read hR (WithLp.toLp 2 (fun rc => H (z, p) rc.1 rc.2), ξ (z, p))), hMH]
    have hCoerc (y : E n) :
        c_pd * ‖y‖ ^ 2 ≤
          matToBilin n (hessPartCLM Complex.imCLM hImNorm
            (WithLp.toLp 2 (fun rc => H (z, p) rc.1 rc.2), ξ (z, p))) y y := by
      let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i : Fin n => (y i : ℂ))
      have huNorm : ‖u‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by simp [u]
      have hLow := hHX0.2.2 u
      rw [huNorm, hessVecToSymMatrix_of_symm (H (z, p)) hSym0] at hLow
      have hEq : matToBilin n (hessPartCLM Complex.imCLM hImNorm
            (WithLp.toLp 2 (fun rc => H (z, p) rc.1 rc.2), ξ (z, p))) y y =
          (star (fun i => u i) ⬝ᵥ phaseImaginaryWeight (H (z, p)) *ᵥ (fun i => u i)).re := by
        rw [matToBilin_apply]
        simp only [hessPartCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, Complex.imCLM_apply, Matrix.mulVec, dotProduct, phaseImaginaryWeight, u,
          Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hEq]; exact hLow
    have hCoeffBox (ri : Bool) :
        ‖fun u : Slot =>
          let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
          (s ^ slotM u * slotAlpha u) • ((b : ℝ) ^ v.1.2.val •
            (WithLp.toLp 2 (fun a => channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst (z, p) v a)) :
              E (criticalDim n)))‖ ≤ M_c_box := by
      rw [pi_norm_le_iff_of_nonneg hMc0]
      intro u
      let v := (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u
      have h0 := (hSlotCoeffJet u ri).2.2 0 (Nat.zero_le _) (u₀, p) hq₀'
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, hu₀Eq] at h0
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.1 _) (hAlphaNN u))]
      have hsP : s ^ slotM u ≤ 1 := pow_le_one₀ hs.1 hs.2
      calc
        s ^ slotM u * slotAlpha u * ‖(b : ℝ) ^ v.1.2.val •
            (WithLp.toLp 2 (fun a => channelRead ri (nativeTaylorCoefficient Q_ord cap rows Prod.fst (z, p) v a)) :
              E (criticalDim n))‖
            ≤ s ^ slotM u * slotAlpha u * (M_c_box * (1 + gap⁻¹) ^ grade v.1.1) :=
              mul_le_mul_of_nonneg_left h0 (mul_nonneg (pow_nonneg hs.1 _) (hAlphaNN u))
        _ = s ^ slotM u * (M_c_box * (slotAlpha u * (1 + gap⁻¹) ^ grade v.1.1)) := by ring
        _ ≤ 1 * (M_c_box * 1) :=
              mul_le_mul hsP (mul_le_mul_of_nonneg_left (hAlphaLeOne u) hMc0)
                (mul_nonneg hMc0 (mul_nonneg (hAlphaNN u) (pow_nonneg (by positivity) _))) zero_le_one
        _ = M_c_box := by ring
    exact ⟨⟨by simpa only [mem_closedBall, dist_zero_right] using hW1,
      by simp only [mem_closedBall, dist_zero_right, norm_one, le_rfl],
      by simpa only [mem_closedBall, dist_zero_right] using hFr1⟩,
      ⟨⟨by simpa only [mem_closedBall, dist_zero_right] using hPartBd Complex.imCLM hImNorm, hCoerc⟩,
       by simpa only [mem_closedBall, dist_zero_right] using hPartBd Complex.reCLM hReNorm⟩,
      ⟨by simpa only [mem_closedBall, dist_zero_right] using hCoeffBox false,
       by simpa only [mem_closedBall, dist_zero_right] using hCoeffBox true⟩⟩
  have hQlocSpaceDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : Ang) (hp : p ∈ K_ang) :
      WeightedJetBound (J_max + 1) b O_eta (fun z => q_local s p z) L_loc ∧
      WeightedJetBound J_max b O_eta (fun z => deriv (fun r => q_local r p z) s) (L_loc * θ_tr) := by
    have hEq1 : (fun z : E n => q_local s p z) =
        fun z : E n => q_local s p (c₀ + (b : ℝ) • ((b : ℝ)⁻¹ • (z - c₀))) := by
      funext z; rw [smul_smul, mul_inv_cancel₀ b.property.ne', one_smul, add_sub_cancel]
    have hEq2 : (fun z : E n => deriv (fun r => q_local r p z) s) =
        fun z : E n => deriv (fun r => q_local r p (c₀ + (b : ℝ) • ((b : ℝ)⁻¹ • (z - c₀)))) s := by
      funext z; simp only [smul_smul, mul_inv_cancel₀ b.property.ne', one_smul, add_sub_cancel]
    rw [hEq1, hEq2]
    exact ⟨unit_jetBudget_to_spatial_weightedJetBound (le_max_left (J_max + 1) Q_quad) opOeta opAng' (hQlocUnitJet s hs) (hKang' hp),
      unit_jetBudget_to_spatial_weightedJetBound (Nat.le_of_succ_le (le_max_left (J_max + 1) Q_quad)) opOeta opAng' (hQlocDerivJet s hs) (hKang' hp)⟩
  have hQlocJoint (p : Ang) (hp : p ∈ K_ang) (u : E n) (hu : c₀ + (b : ℝ) • u ∈ O) (q : ℕ) (hq : q ≤ Q_quad) :
      ‖iteratedFDeriv ℝ q (fun trip : Ang × E n => q_local 1 trip.1 (c₀ + (b : ℝ) • trip.2)) (p, u)‖ ≤ L_loc := by
    let swapCLM : Ang × E n →L[ℝ] E n × Ang :=
      (ContinuousLinearMap.snd ℝ Ang (E n)).prod (ContinuousLinearMap.fst ℝ Ang (E n))
    have hSwapNorm : ‖swapCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
      rw [one_mul]; change max ‖t.2‖ ‖t.1‖ ≤ max ‖t.1‖ ‖t.2‖; exact (max_comm _ _).le
    have h1 := hQlocUnitJet 1 ⟨zero_le_one, le_rfl⟩
    have hMem : (u, p) ∈ Ω_u' := ⟨hOOeta hu, hKang' hp⟩
    have hqData : q ≤ Q_data := hq.trans (le_max_right (J_max + 1) Q_quad)
    have hAt : ContDiffAt ℝ q (fun q' : E n × Ang => q_local 1 q'.2 (c₀ + (b : ℝ) • q'.1)) (swapCLM (p, u)) :=
      (h1.1.contDiffAt (opΩu'.mem_nhds hMem)).of_le (by exact_mod_cast hqData)
    change ‖iteratedFDeriv ℝ q ((fun q' : E n × Ang => q_local 1 q'.2 (c₀ + (b : ℝ) • q'.1)) ∘ swapCLM) (p, u)‖ ≤ L_loc
    rw [iteratedFDeriv_comp_clm_right_at swapCLM (k := q) hAt]
    have hOp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ q (fun q' : E n × Ang => q_local 1 q'.2 (c₀ + (b : ℝ) • q'.1)) (u, p))
      (fun _ : Fin q => swapCLM)
    have hP : (∏ _i : Fin q, ‖swapCLM‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hSwapNorm)
    have hBd := h1.2.2 q hqData (u, p) hMem
    rw [one_pow, one_mul] at hBd
    exact (hOp.trans ((mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_eq (mul_one _))).trans hBd
  exact hPathSpec opAng' ckAng hKang' opO opOeta hOOeta (hKang' hp₀) hz₀ c₀ b d h ν θ_tr hh hν hθ0
    η hηSm hη0 hη1 hηOne hηSupp hηJet q_local hQlocSm hQlocBox hQlocSpaceDeriv hQlocJoint

end MonomialHomotopy

/-! ## Section 2: Pure Stage-A `sourceProjection` Price (`exists_room_sourceProjection_price`) -/

section SourceProjectionPrice

variable {n k : ℕ} {M S τ «ι» P₀ κ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [Fintype τ] [Fintype «ι»] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

/-- Upgrade `polyCutNorm D₀` directly into `PrimaryColumnJets J 1 H Y b vs (C_pcj * M_fs * (1 + ‖Y‖)^(D₀+1))`
with ZERO late-room `IsCompact` dependence! -/
theorem primaryColumnJets_of_polyCutNorm (n J D₀ : ℕ) (M_H : ℝ) (hMH : 0 ≤ M_H) :
    ∃ C_pcj : ℝ, 0 < C_pcj ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℂ), (∀ i l, ‖H i l‖ ≤ M_H) →
      ∀ (Y : E n) (b : ℝ) (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) (M_fs : ℝ), 0 ≤ M_fs →
        (∀ p ∈ normalizeHistory (b : ℂ) vs, ∀ j : Fin n,
          (p j).totalDegree ≤ D₀ ∧ polyCutNorm D₀ (p j) ≤ M_fs) →
        PrimaryColumnJets J 1 H Y b vs (C_pcj * M_fs * (1 + ‖Y‖) ^ (D₀ + 1)) := by
  let box1 : ℝ := (Fintype.card (Fin n → Fin (D₀ + 2)) : ℝ) * (2 : ℝ) ^ (J * (n + 1 + (D₀ + 1)))
  let envScale : ℝ := Real.sqrt 2 * ((D₀ : ℝ) + 1) + (Real.sqrt 2)⁻¹ * ((n : ℝ) * M_H)
  let C_pcj : ℝ := max 1 (box1 * max 1 envScale)
  have hCpcjPos : 0 < C_pcj := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C_pcj, hCpcjPos, ?_⟩
  intro H hH Y b vs M_fs hMfs hDegNorm
  have hCoeffLe (q : MvPolynomial (Fin n) ℂ) (hDeg : q.totalDegree ≤ D₀) (hCut : polyCutNorm D₀ q ≤ M_fs)
      (e : Fin n →₀ ℕ) : ‖q.coeff e‖ ≤ M_fs := by
    by_cases hSum : e.sum (fun _ m => m) ≤ D₀
    · have hSumF : ∑ i : Fin n, e i ≤ D₀ := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hSum
      let e₀ : CutExp n D₀ :=
        ⟨fun i => ⟨e i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (e l))
          (Finset.mem_univ i)).trans hSumF)⟩, hSumF⟩
      have he₀ : cutExpToFinsupp e₀ = e := by ext i; rfl
      have h1 : ‖q.coeff e‖ = ‖polyCutVec D₀ q e₀‖ := by rw [← he₀]; rfl
      rw [h1]
      exact (PiLp.norm_apply_le (polyCutVec D₀ q) e₀).trans hCut
    · have hZ : q.coeff e = 0 := by
        by_contra hne
        exact hSum ((le_totalDegree (Finsupp.mem_support_iff.mpr hne)).trans hDeg)
      rw [hZ, norm_zero]; exact hMfs
  have hBox0Le : (Fintype.card (Fin n → Fin (D₀ + 1)) : ℝ) * (2 : ℝ) ^ (J * (n + 1 + D₀)) ≤ box1 := by
    have hCard : Fintype.card (Fin n → Fin (D₀ + 1)) ≤ Fintype.card (Fin n → Fin (D₀ + 2)) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_left (by omega) n
    have hPow : (2 : ℝ) ^ (J * (n + 1 + D₀)) ≤ (2 : ℝ) ^ (J * (n + 1 + (D₀ + 1))) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left J (by omega))
    exact mul_le_mul (by exact_mod_cast hCard) hPow (by positivity) (by positivity)
  have hY1 : 1 ≤ 1 + ‖Y‖ := by linarith [norm_nonneg Y]
  intro p hp j
  obtain ⟨hDeg, hCut⟩ := hDegNorm p hp j
  refine ⟨?_, fun l => ?_⟩
  · have hBase := polynomial_box_spatial_jet J D₀ Y (p j) hDeg M_fs hMfs
      (fun v => hCoeffLe (p j) hDeg hCut (boundedMomentExponent D₀ v))
    refine hBase.increase ?_
    have hPowY : (1 + ‖Y‖) ^ D₀ ≤ (1 + ‖Y‖) ^ (D₀ + 1) := pow_le_pow_right₀ hY1 (Nat.le_succ D₀)
    have hB1 : box1 ≤ C_pcj :=
      (le_mul_of_one_le_right (by dsimp only [box1]; positivity) (le_max_left 1 envScale)).trans (le_max_right _ _)
    calc
      (Fintype.card (Fin n → Fin (D₀ + 1)) : ℝ) * (2 : ℝ) ^ (J * (n + 1 + D₀)) * M_fs * (1 + ‖Y‖) ^ D₀
          ≤ box1 * M_fs * (1 + ‖Y‖) ^ (D₀ + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hBox0Le hMfs) hPowY (by positivity) (by positivity)
      _ ≤ C_pcj * M_fs * (1 + ‖Y‖) ^ (D₀ + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB1 hMfs) (by positivity)
  · have hEnvDeg : (envelopeRow 1 H l (p j)).totalDegree ≤ D₀ + 1 := envelopeRow_degree 1 H l hDeg
    have hEnvCoeff (v : Fin n → Fin (D₀ + 2)) :
        ‖(envelopeRow 1 H l (p j)).coeff (boundedMomentExponent (D₀ + 1) v)‖ ≤ envScale * M_fs := by
      let e := boundedMomentExponent (D₀ + 1) v
      have hSq2 : (2 * (1 : ℝ)) = 2 := mul_one 2
      unfold PrimaryGaussianTransport.envelopeRow
      rw [hSq2, MvPolynomial.coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
      have hTerm1 : ‖(Real.sqrt 2 : ℂ) * (pderiv l (p j)).coeff e‖ ≤
          Real.sqrt 2 * ((D₀ : ℝ) + 1) * M_fs := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), coeff_pderiv, norm_mul,
          show ((e l : ℂ) + 1) = ((e l + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
        have hCnt : ((e l + 1 : ℕ) : ℝ) * ‖(p j).coeff (e + Finsupp.single l 1)‖ ≤ ((D₀ : ℝ) + 1) * M_fs := by
          let e' : Fin n →₀ ℕ := e + Finsupp.single l 1
          by_cases hNz : (p j).coeff e' = 0
          · change ((e l + 1 : ℕ) : ℝ) * ‖(p j).coeff e'‖ ≤ _
            rw [hNz, norm_zero, mul_zero]; positivity
          · have hDegE : e'.sum (fun _ m => m) ≤ D₀ :=
              (le_totalDegree (Finsupp.mem_support_iff.mpr hNz)).trans hDeg
            have hEl : e l + 1 ≤ D₀ := by
              have h1 : e' l ≤ e'.sum (fun _ m => m) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact Finset.single_le_sum (f := fun k => e' k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
              have h2 : e' l = e l + 1 := by simp only [e', Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            exact mul_le_mul (by exact_mod_cast (show e l + 1 ≤ D₀ + 1 by omega))
              (hCoeffLe (p j) hDeg hCut e') (norm_nonneg _) (by positivity)
        calc
          Real.sqrt 2 * (‖(p j).coeff (e + Finsupp.single l 1)‖ * ((e l + 1 : ℕ) : ℝ))
              = Real.sqrt 2 * (((e l + 1 : ℕ) : ℝ) * ‖(p j).coeff (e + Finsupp.single l 1)‖) := by ring
          _ ≤ Real.sqrt 2 * (((D₀ : ℝ) + 1) * M_fs) := mul_le_mul_of_nonneg_left hCnt (Real.sqrt_nonneg 2)
          _ = Real.sqrt 2 * ((D₀ : ℝ) + 1) * M_fs := by ring
      have hTerm2 : ‖Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * (linearPhaseRow (H l) * p j).coeff e‖ ≤
          (Real.sqrt 2)⁻¹ * ((n : ℝ) * M_H) * M_fs := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        have hLin : (linearPhaseRow (H l) * p j).coeff e =
            ∑ r : Fin n, H l r * ((X r * p j).coeff e) := by
          unfold linearPhaseRow
          rw [Finset.sum_mul, coeff_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_assoc, coeff_C_mul]
        have hNormSum : ‖(linearPhaseRow (H l) * p j).coeff e‖ ≤ (n : ℝ) * M_H * M_fs := by
          rw [hLin]
          have hStep : ∑ r : Fin n, ‖H l r * (X r * p j).coeff e‖ ≤ ∑ _r : Fin n, M_H * M_fs := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [norm_mul]
            have hXr : ‖(X r * p j).coeff e‖ ≤ M_fs := by
              rw [MvPolynomial.X, coeff_monomial_mul']
              split_ifs with hle
              · rw [one_mul]; exact hCoeffLe (p j) hDeg hCut _
              · rw [norm_zero]; exact hMfs
            exact mul_le_mul (hH l r) hXr (norm_nonneg _) hMH
          have hSumEq : (∑ _r : Fin n, M_H * M_fs) = (n : ℝ) * M_H * M_fs := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          exact (norm_sum_le _ _).trans (hStep.trans_eq hSumEq)
        calc
          (Real.sqrt 2)⁻¹ * ‖(linearPhaseRow (H l) * p j).coeff e‖
              ≤ (Real.sqrt 2)⁻¹ * ((n : ℝ) * M_H * M_fs) :=
                mul_le_mul_of_nonneg_left hNormSum (inv_nonneg.mpr (Real.sqrt_nonneg 2))
          _ = (Real.sqrt 2)⁻¹ * ((n : ℝ) * M_H) * M_fs := by ring
      calc
        ‖_ + _‖ ≤ ‖(Real.sqrt 2 : ℂ) * (pderiv l (p j)).coeff e‖ +
            ‖Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * (linearPhaseRow (H l) * p j).coeff e‖ := norm_add_le _ _
        _ ≤ Real.sqrt 2 * ((D₀ : ℝ) + 1) * M_fs + (Real.sqrt 2)⁻¹ * ((n : ℝ) * M_H) * M_fs :=
              add_le_add hTerm1 hTerm2
        _ = envScale * M_fs := by dsimp only [envScale]; ring
    have hBase := polynomial_box_spatial_jet J (D₀ + 1) Y (envelopeRow 1 H l (p j)) hEnvDeg
      (envScale * M_fs) (by dsimp only [envScale]; positivity) hEnvCoeff
    refine hBase.increase ?_
    have hC : box1 * envScale ≤ C_pcj :=
      (mul_le_mul_of_nonneg_left (le_max_right 1 envScale) (by dsimp only [box1]; positivity)).trans (le_max_right _ _)
    calc
      box1 * (envScale * M_fs) * (1 + ‖Y‖) ^ (D₀ + 1)
          = (box1 * envScale) * M_fs * (1 + ‖Y‖) ^ (D₀ + 1) := by ring
      _ ≤ C_pcj * M_fs * (1 + ‖Y‖) ^ (D₀ + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hMfs) (by positivity)

/-- Closed-form Stage-A bounds on `physicalCoframe`, `whitenedHessian`, `ξ'`, and `primaryDamping`
for EVERY `(H, ξ)` in `compactHessXi n M_H c_pd M_ξ`! -/
private lemma compactHessXi_coframe_and_whitened_bounds {n : ℕ}
    {M_H c_pd M_ξ : ℝ} (hMH : 0 ≤ M_H) (hc : 0 < c_pd) (hMξ : 0 ≤ M_ξ)
    {H : Matrix (Fin n) (Fin n) ℂ} {ξ : StrongDual ℝ (E n)}
    (hSymm : H.transpose = H) (hPos : (phaseImaginaryWeight H).PosDef)
    (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2), ξ) ∈ compactHessXi n M_H c_pd M_ξ) :
    let W := physicalCoframe H hSymm hPos
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    ‖W.toContinuousLinearMap‖ ≤ Real.sqrt M_H ∧
    ‖W.symm.toContinuousLinearMap‖ ≤ (Real.sqrt c_pd)⁻¹ ∧
    (∀ i l : Fin n, ‖H' i l‖ ≤ M_H / c_pd) ∧
    1 + ‖ξ'‖ + 2 * ‖primaryHessian H'‖ ≤ 1 + M_ξ * (Real.sqrt c_pd)⁻¹ + 2 * (M_H / c_pd) ∧
    (∀ y : E n, (c_pd / 2) * ‖y‖ ^ 2 ≤ primaryDamping H y) := by
  intro W H' ξ'
  have hHnorm : ‖WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2)‖ ≤ M_H := hHX.1
  -- `‖primaryHessian H u v‖ ≤ M_H * ‖u‖ * ‖v‖` via Cauchy-Schwarz on `Fin n × Fin n`
  have hPHBilin (u v : E n) : ‖primaryHessian H u v‖ ≤ M_H * ‖u‖ * ‖v‖ := by
    rw [primaryHessian_apply]
    let vecUV : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (fun rc : Fin n × Fin n => ‖u rc.1‖ * ‖v rc.2‖)
    let vecH : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (fun rc : Fin n × Fin n => ‖H rc.1 rc.2‖)
    have hUVnorm : ‖vecUV‖ = ‖u‖ * ‖v‖ := by
      have hSq : ‖vecUV‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change ‖‖u i‖ * ‖v j‖‖ ^ 2 = ‖u i‖ ^ 2 * ‖v j‖ ^ 2
        rw [norm_mul, norm_norm, norm_norm, mul_pow]
      exact (sq_eq_sq₀ (norm_nonneg vecUV) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp hSq
    have hHvec : ‖vecH‖ ≤ M_H := by
      have hEq : ‖vecH‖ ^ 2 = ‖WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun rc _ => by simp [vecH]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hEq).le.trans hHnorm
    have hCS := real_inner_le_norm vecH vecUV
    have hInn : inner ℝ vecH vecUV = ∑ i : Fin n, ∑ j : Fin n, ‖H i j‖ * ‖u i‖ * ‖v j‖ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [vecH, vecUV, Pi.star_apply, star_trivial]; ring
    calc
      ‖∑ i : Fin n, ∑ j : Fin n, H i j * (u i : ℂ) * (v j : ℂ)‖
          ≤ ∑ i : Fin n, ‖∑ j : Fin n, H i j * (u i : ℂ) * (v j : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖H i j * (u i : ℂ) * (v j : ℂ)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = inner ℝ vecH vecUV := by
            rw [hInn]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp [Complex.norm_real]
      _ ≤ ‖vecH‖ * ‖vecUV‖ := hCS
      _ ≤ M_H * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right hHvec (norm_nonneg vecUV) |>.trans_eq (by rw [hUVnorm])
      _ = M_H * ‖u‖ * ‖v‖ := by ring
  have hDampLow (y : E n) : (c_pd / 2) * ‖y‖ ^ 2 ≤ primaryDamping H y := by
    let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i : Fin n => (y i : ℂ))
    have huNorm : ‖u‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [u]
    have hLow := hHX.2.2 u
    rw [huNorm, hessVecToSymMatrix_of_symm H hSymm] at hLow
    have hEq : 2 * primaryDamping H y = (star (fun i => u i) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun i => u i)).re := by
      unfold primaryDamping
      rw [mul_div_cancel₀ _ two_ne_zero, primaryHessian_apply]
      simp only [Matrix.mulVec, dotProduct, phaseImaginaryWeight, u, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum, Complex.im_sum, Complex.re_sum, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith [hLow, hEq]
  have hWnorm : ‖W.toContinuousLinearMap‖ ≤ Real.sqrt M_H := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M_H) fun y => ?_
    have hSq : ‖W y‖ ^ 2 ≤ (Real.sqrt M_H * ‖y‖) ^ 2 := by
      rw [physicalCoframe_damping H hSymm hPos y, mul_pow, Real.sq_sqrt hMH]
      have h1 : 2 * primaryDamping H y ≤ ‖primaryHessian H y y‖ := by
        unfold primaryDamping
        rw [mul_div_cancel₀ _ two_ne_zero]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      exact h1.trans ((hPHBilin y y).trans_eq (by ring))
    exact (sq_le_sq₀ (norm_nonneg (W y)) (mul_nonneg (Real.sqrt_nonneg M_H) (norm_nonneg y))).mp hSq
  have hWinvNorm : ‖W.symm.toContinuousLinearMap‖ ≤ (Real.sqrt c_pd)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg c_pd)) fun y => ?_
    have hSq : c_pd * ‖W.symm y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 := hDampLow (W.symm y)
      have h2 := physicalCoframe_damping H hSymm hPos (W.symm y)
      change ‖W (W.symm y)‖ ^ 2 = 2 * primaryDamping H (W.symm y) at h2
      rw [W.apply_symm_apply] at h2
      linarith
    have hSq2 : ‖W.symm y‖ ^ 2 ≤ ((Real.sqrt c_pd)⁻¹ * ‖y‖) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hc.le, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact hSq
    exact (sq_le_sq₀ (norm_nonneg (W.symm y)) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c_pd)) (norm_nonneg y))).mp hSq2
  have hPH' (u v : E n) : primaryHessian H' u v = primaryHessian H (W.symm u) (W.symm v) := by
    rw [primaryHessian_apply, primaryHessian_apply]
    have hBack (x : E n) (a : Fin n) : (W.symm x) a = ∑ b : Fin n, nativeBack H a b * x b := by
      have h := congrFun (physicalCoframe_back H hSymm hPos x) a
      simpa only [Matrix.mulVec, dotProduct] using h
    have hWh (i j : Fin n) : H' i j = ∑ a : Fin n, ∑ b : Fin n, (nativeBack H a i : ℂ) * H a b * (nativeBack H b j : ℂ) := by
      change ((realMatrixC (nativeBack H)).transpose * H * realMatrixC (nativeBack H)) i j = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, realMatrixC, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hWh, hBack, Complex.ofReal_sum, Complex.ofReal_mul]
    calc
      ∑ i : Fin n, ∑ j : Fin n,
          (∑ a : Fin n, ∑ b : Fin n, (nativeBack H a i : ℂ) * H a b * (nativeBack H b j : ℂ)) * (u i : ℂ) * (v j : ℂ)
          = ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
              H a b * ((nativeBack H a i : ℂ) * (u i : ℂ)) * ((nativeBack H b j : ℂ) * (v j : ℂ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n,
            H a b * ((nativeBack H a i : ℂ) * (u i : ℂ)) * ((nativeBack H b j : ℂ) * (v j : ℂ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            H a b * ((nativeBack H a i : ℂ) * (u i : ℂ)) * ((nativeBack H b j : ℂ) * (v j : ℂ)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n,
            H a b * (∑ i : Fin n, (nativeBack H a i : ℂ) * (u i : ℂ)) *
              (∑ j : Fin n, (nativeBack H b j : ℂ) * (v j : ℂ)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
  have hPH'Norm : ‖primaryHessian H'‖ ≤ M_H / c_pd := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hMH hc.le) fun u => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hPH' u v]
    have h1 := hPHBilin (W.symm u) (W.symm v)
    have h2 : ‖W.symm u‖ ≤ (Real.sqrt c_pd)⁻¹ * ‖u‖ :=
      (W.symm.toContinuousLinearMap.le_opNorm u).trans (mul_le_mul_of_nonneg_right hWinvNorm (norm_nonneg u))
    have h3 : ‖W.symm v‖ ≤ (Real.sqrt c_pd)⁻¹ * ‖v‖ :=
      (W.symm.toContinuousLinearMap.le_opNorm v).trans (mul_le_mul_of_nonneg_right hWinvNorm (norm_nonneg v))
    calc
      ‖primaryHessian H (W.symm u) (W.symm v)‖
          ≤ M_H * ((Real.sqrt c_pd)⁻¹ * ‖u‖) * ((Real.sqrt c_pd)⁻¹ * ‖v‖) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hMH) h3 (norm_nonneg _) (by positivity))
      _ = M_H * ((Real.sqrt c_pd) ^ 2)⁻¹ * ‖u‖ * ‖v‖ := by rw [sq, mul_inv]; ring
      _ = M_H / c_pd * ‖u‖ * ‖v‖ := by rw [Real.sq_sqrt hc.le, div_eq_mul_inv]
  have hH'Entry (i l : Fin n) : ‖H' i l‖ ≤ M_H / c_pd := by
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
    have hEq : primaryHessian H' (e₀ i) (e₀ l) = H' i l := by
      rw [primaryHessian_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single l]
        · simp [e₀]
        · intro l' _ hl'; simp [e₀, hl']
        · intro hl; exact (hl (Finset.mem_univ l)).elim
      · intro i' _ hi'; simp [e₀, hi']
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [← hEq]
    calc
      ‖primaryHessian H' (e₀ i) (e₀ l)‖
          ≤ ‖primaryHessian H' (e₀ i)‖ * ‖e₀ l‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖primaryHessian H'‖ * ‖e₀ i‖) * ‖e₀ l‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖primaryHessian H'‖ := by simp [e₀]
      _ ≤ M_H / c_pd := hPH'Norm
  have hξ'Norm : ‖ξ'‖ ≤ M_ξ * (Real.sqrt c_pd)⁻¹ :=
    (ContinuousLinearMap.opNorm_comp_le ξ W.symm.toContinuousLinearMap).trans
      (mul_le_mul hHX.2.1 hWinvNorm (norm_nonneg _) hMξ)
  exact ⟨hWnorm, hWinvNorm, hH'Entry, by linarith only [hξ'Norm, hPH'Norm], hDampLow⟩

private def symmSquareBilin {n : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) : E n →L[ℝ] E n →L[ℝ] S :=
  (TensorProduct.curry (j.symm.toLinearMap.comp (symmetricSquareQuotient (E n)))).toContinuousBilinearMap

private lemma norm_symmSquare_le {n : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (u v : E n) :
    ‖j.symm (symmetricSquareProduct (E n) u v)‖ ≤ ‖symmSquareBilin j‖ * ‖u‖ * ‖v‖ := by
  change ‖symmSquareBilin j u v‖ ≤ ‖symmSquareBilin j‖ * ‖u‖ * ‖v‖
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg v))

omit [T2Space M] in
/-- Single-width refinement of `canonical_transport_outer_metric_jet`: requires `hDualJet` ONLY
at the actual observation width `v` (`v ≤ d² ≤ b ≤ 2 * t_big`), allowing pure Stage-A `P₁`! -/
theorem canonical_transport_outer_metric_jet_at_v
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    («D» : NormalMeanChart S k F e μ) (order J : ℕ) (α : ℝ) (hm : 0 < μ)
    (O : Set (E n)) (opO : IsOpen O) (hOsub : O ⊆ «D».domain)
    (hShape : PhysicalShapeRowSource μ α (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (hImm : ∀ x ∈ «D».domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) x))
    (z : E n) (hz : z ∈ «D».domain) (basis : Module.Basis κ ℝ («D».row z).ker)
    (dim : Module.finrank ℝ («D».row z).ker = n)
    (dual : κ → E n → StrongDual ℝ S)
    (hDualExpands : ∀ y ∈ O, ∀ t : S,
      t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
        ∑ a, dual a y t • materialKernelRows «D» z basis y a)
    (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose = H)
    (pd : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ (E n)) (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      («D».row z) (fderiv ℝ «D».row z) ξ b₀ l H)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker = 2)
    (hReserve :
      let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row z) (fderiv ℝ «D».row z) ξ b₀ l
      let Z := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
      ∀ u ≤ 3 * order + n, ∀ v ≤ 3 * order + n,
        ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
          ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0)
    (C_arr : ℝ) (hArr : PrimaryArrayPrice n J κ C_arr)
    (x : E n) (hx : x ∈ O) (v d b : Pos)
    (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ b) (hvd : (v : ℝ) ≤ (d : ℝ) ^ 2)
    (P₁ : ℝ) (hDualJetAtV : ∀ a : κ, ∀ t : S, ForcingJet J v O {x} (fun y => dual a y t) (‖t‖ * P₁))
    (hTrack : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (x - z) ∈ O)
    (C₀ F₀ : ℝ) (hC₀ : 0 ≤ C₀) (hF₀ : 0 ≤ F₀)
    (χ : E n → ℝ) (ρ : ℝ) (cutPrice tailPrice : ℝ)
    (hCutJet : ForcingJet J v O {x} (observationCut χ z d ρ) cutPrice) :
    let «G» := F ∘ (e.symm : E n → M)
    let str := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
    let rows := materialKernelRows «D» z basis
    let L : Matrix (Fin 2) κ ℂ := fun i a =>
      (actualLeftCoordinates («D».row z) basis l (fun i => (sample.2.1 i).1) i a : ℂ)
    let B := nativeRightColumn b₀
    let T := physicalStressArrays «D».stress «G» rows ξ
    let M₀ := Complex.I • T.carrier z
    let W := physicalCoframe H symm pd
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let Tw := T.inCoframe W (nativeRoot H)
    let P := Tw.operators 1 H' (W z)
    let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      («D».row z) (fderiv ℝ «D».row z) ξ b₀ l
    let vs := transportCoefficients P M₀ L B 1 (realMatrixC (nativeRoot H) * pair.1) order
      (canonicalCarrierRightInverse M₀ L)
    let cov := covectorChannel false (pulledPrimary H symm pd ξ z d vs)
    let θ := observationCut χ z d ρ
    let V := reconstructedPosition «D».stress μ «G» cov «D».frame str
    let y₀ := primaryNormalized 1 (W z) d (W x)
    let cost := (max 1 ‖W.toContinuousLinearMap‖) ^ J *
      physicalPrimaryStressPrice J order 1 H' ξ' (W z) (W x) d v b C_arr C₀ F₀
    Tw.Segment J order 1 (W z) y₀ d b C₀ →
    PrimaryColumnJets J 1 H' y₀ b vs F₀ →
    ForcingJet J v O {x} (cutoffStress «D».stress θ cov) tailPrice →
    ∀ u w : E n, let t := «D».stress.symm (symmetricSquareProduct (E n) u w)
      ForcingJet J v O {x}
        (fun y => θ y * (μ⁻¹ * incrementsCoordinateMetricVariation «G» V y u w) +
          2 * cutoffStress «D».stress θ cov y t)
        ((2 : ℝ) ^ J * cutPrice * (2 * ∑ _a : κ, (2 : ℝ) ^ J * (‖t‖ * P₁) * cost) +
          2 * (‖t‖ * tailPrice)) := by
  classical
  intro «G» str rows L B T M₀ W H' ξ' Tw P pair vs cov θ V y₀ cost hSeg hCol hTail u w t
  have hCanc := canonical_transport_cancellations «D» order z hz ξ b₀ l H sample basis dim ordinary hReserve
  have hGsm : ContDiffOn ℝ ∞ «G» O := fun y hy => (hShape.regular y (hOsub hy)).contDiffWithinAt
  have hRowsSm : ∀ a, ContDiffOn ℝ ∞ (fun y => rows y a) O := fun a =>
    ((materialKernelRows_spec «D» z hz basis).2.1 a).mono hOsub
  have hTreg : T.Regular O :=
    physicalStressArrays_regular «D».stress «G» rows ξ O opO hGsm (fun y hy => hImm y (hOsub hy)) hRowsSm
  have hWopen : IsOpen (W.symm ⁻¹' O) := opO.preimage W.symm.continuous
  have hTwReg : Tw.Regular (W.symm ⁻¹' O) :=
    PrimaryStressArrays.inCoframe_regular T W (nativeRoot H) O hTreg
  have hTrackW : ∀ s ∈ Icc (0 : ℝ) 1,
      W z + (s * (d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀ ∈ W.symm ⁻¹' O := by
    intro s hs
    have hIdent : ((d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀ = W x - W z := by
      have h := primaryObserver_normalized 1 (W z) d zero_lt_one d.property (W x)
      change W z + ((d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀ = W x at h
      exact eq_sub_of_add_eq' h
    change W.symm (W z + (s * (d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀) ∈ O
    have hEq : W z + (s * (d : ℝ) * (Real.sqrt (2 * (1 : ℝ)))⁻¹) • y₀ = W (z + s • (x - z)) := by
      rw [mul_assoc s, mul_smul, hIdent]; simp only [map_add, map_smul, map_sub]
    rw [hEq, W.symm_apply_apply]; exact hTrack s hs
  have hd1 : (d : ℝ) ≤ 1 := hdb.trans hb1
  have hStressW (a : κ) :=
    hArr order 1 H' ξ' (W z) (W x) v d b zero_lt_one (whitenedHessian_symm H symm) hd1 hdb hvd
      (W.symm ⁻¹' O) hWopen Tw hTwReg C₀ F₀ hC₀ hF₀ vs hCanc.1 hCanc.2.2 hTrackW hSeg hCol a
  have hStressRow (a : κ) :
      PhysicalStressRowJets «D».stress «G» (pulledPrimary H symm pd ξ z d vs) (fun y => rows y a)
        J v O x cost := by
    have hPull := coframe_forcing_jet W J v (W.symm ⁻¹' O) x _ _ (hStressW a)
    have hPre : W ⁻¹' (W.symm ⁻¹' O) = O := by ext y; simp
    rw [hPre] at hPull
    have hEqMod : EqOn (fun y => complexCovectorStress «D».stress «G» (pulledPrimary H symm pd ξ z d vs) y (rows y a))
        (fun y => Tw.modulated 1 H' ξ' (W z) d vs a (W y)) O := by
      intro y _
      have h1 := finite_whitened_original_trace «D».stress «G» rows H symm pd ξ z y d d.property vs a
      refine h1.trans ?_
      let wave := waveValue ((d : ℝ) : ℂ) (fun f => observedStress 1 d H' (W z)
        (primaryNormalized 1 (W z) d (W y)) Tw.carrier Tw.connection Tw.direction f a) vs
      change ((d : ℝ) : ℂ) ^ 2 * primaryCarrier H ξ z d y * wave =
        primaryCarrier H' ξ' (W z) d (W y) * ((((d : ℝ) ^ 2 : ℝ) : ℂ) * wave)
      rw [primaryCarrier_whitened H symm pd ξ z y d, Complex.ofReal_pow]; ring
    exact physicalStressRowJets_of_complex «D».stress «G» _ _ J v O x opO hx cost
      (ForcingJet.congr opO (singleton_subset_iff.mpr hx) hPull (fun y hy => hEqMod hy))
  have hRealPart := (original_primary_metric_projection «D».stress μ α hm.ne' «G»
    (primaryRealPart (pulledPrimary H symm pd ξ z d vs)) «D».frame str
    «D».openDomain hShape hImm (primaryRealPart_smooth _ (pulledPrimary_smooth H symm pd ξ z d vs)).contDiffOn
    «D».frameSmooth contDiffOn_const «D».normal).2
  have hImagPart := (original_primary_metric_projection «D».stress μ α hm.ne' «G»
    (primaryImagPart (pulledPrimary H symm pd ξ z d vs)) «D».frame str
    «D».openDomain hShape hImm (primaryImagPart_smooth _ (pulledPrimary_smooth H symm pd ξ z d vs)).contDiffOn
    «D».frameSmooth contDiffOn_const «D».normal).2
  have hLive := metricVariation_of_stress_coordinates «D».stress μ «G» «D».frame str
    (pulledPrimary H symm pd ξ z d vs) rows (fun a y => dual a y t) u w x J v O opO hx
    (fun _ => cost) (fun _ => ‖t‖ * P₁) (fun a => hDualJetAtV a t) hStressRow
    (fun y hy => by
      have hrow := normalChart_physical_shape «D» y (hOsub hy) (hShape.regular y (hOsub hy))
      simpa only [hrow] using hDualExpands y hy t)
    (fun y hy => by
      simpa only [primaryMetricVariation, complexCovectorStress_re, complexCovectorStress_im] using
        And.intro (hRealPart y (hOsub hy) u w).2.deriv (hImagPart y (hOsub hy) u w).2.deriv)
  have hUncut : ForcingJet J v O {x} (fun y => μ⁻¹ * incrementsCoordinateMetricVariation «G» V y u w)
      (2 * ∑ _a : κ, (2 : ℝ) ^ J * (‖t‖ * P₁) * cost) := by
    have hSc := ForcingJet.scale opO (singleton_subset_iff.mpr hx) μ⁻¹ hLive.1
    apply hSc.increase (le_of_eq ?_)
    change |μ⁻¹| * (|2 * μ| * (∑ _a : κ, ((2 : ℝ) ^ J * (‖t‖ * P₁) * cost))) = _
    rw [abs_of_pos (inv_pos.mpr hm), abs_of_pos (mul_pos (by norm_num) hm), ← mul_assoc,
      show μ⁻¹ * (2 * μ) = 2 by field_simp [hm.ne']]
  have hInside := singleton_subset_iff.mpr hx
  have hPrinc := ForcingJet.product opO hInside hCutJet hUncut
  let read : StrongDual ℝ S →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ t
  have hReadNorm : ‖read‖ ≤ ‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun f => (f.le_opNorm t).trans_eq (mul_comm _ _))
  have hAppl := (ForcingJet.linear opO hInside read hTail).increase
    (mul_le_mul_of_nonneg_right hReadNorm hTail.budget.2.1)
  have hTot := ForcingJet.add opO hInside hPrinc (ForcingJet.scale opO hInside 2 hAppl)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hTot
  exact ForcingJet.congr opO hInside hTot (fun _ _ => rfl)

private lemma primaryCutoffBody_subset_closedBall {n : ℕ} {η : E n → ℝ} {R : ℝ} (_hR : 0 ≤ R)
    (hTsupp : tsupport η ⊆ closedBall (0 : E n) R) (z : E n) (d cut : Pos) :
    primaryCutoffBody (fun y => η ((cut : ℝ) • y)) z d ⊆ closedBall z ((d : ℝ) / (cut : ℝ) * R) := by
  intro x hx
  rw [primaryCutoffBody_offset] at hx
  have hSub : tsupport (fun y : E n => η ((cut : ℝ) • y)) ⊆ closedBall (0 : E n) (R / (cut : ℝ)) := by
    refine closure_minimal ?_ (isClosed_closedBall)
    intro y hy
    have hne : η ((cut : ℝ) • y) ≠ 0 := Function.mem_support.mp hy
    have hIn : (cut : ℝ) • y ∈ closedBall (0 : E n) R := hTsupp (subset_tsupport η hne)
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

private lemma pulledPrimary_congr_H {n : ℕ} {H₁ H₂ : Matrix (Fin n) (Fin n) ℂ} (hEq : H₁ = H₂)
    (hs₁ : H₁.transpose = H₁) (hp₁ : (phaseImaginaryWeight H₁).PosDef)
    (hs₂ : H₂.transpose = H₂) (hp₂ : (phaseImaginaryWeight H₂).PosDef)
    (ξ : StrongDual ℝ (E n)) (z : E n) (d : ℝ) (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) :
    pulledPrimary H₁ hs₁ hp₁ ξ z d vs = pulledPrimary H₂ hs₂ hp₂ ξ z d vs := by
  subst hEq; rfl

private lemma physicalCoframe_congr_H {n : ℕ} {H₁ H₂ : Matrix (Fin n) (Fin n) ℂ} (hEq : H₁ = H₂)
    (hs₁ : H₁.transpose = H₁) (hp₁ : (phaseImaginaryWeight H₁).PosDef)
    (hs₂ : H₂.transpose = H₂) (hp₂ : (phaseImaginaryWeight H₂).PosDef) :
    physicalCoframe H₁ hs₁ hp₁ = physicalCoframe H₂ hs₂ hp₂ := by
  subst hEq; rfl

/-- Reindex-invariant exact material equality between any `GrowingPrimaryMenu J₁` (such as
`A` indexed by `Fin fs.length × Fin 3`) and the fixed Stage-A `univGrowingMenu J₂` (indexed by
`Fin (S_ord + 1) × Fin 3`) whenever `e : J₁ ≃ J₂` matches powers, flattened coefficients, and
scalar/quadratic mark fields! -/
theorem univGrowingMenu_flat_material_eq_of_equiv {J₁ J₂ P : Type*} [Fintype J₁] [Fintype J₂]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (A : GrowingPrimaryMenu J₁ P n) (e : J₁ ≃ J₂)
    (χ₂ : E n → ℝ) (hComp₂ : HasCompactSupport χ₂) (hSm₂ : ContDiff ℝ ∞ χ₂) (hCut : A.cutoff = χ₂)
    (coord₂ : Fin n → E n →L[ℝ] ℝ) (hCoord : A.coordinate = coord₂)
    (powers₂ : J₂ → Fin n → ℕ) (hPowE : ∀ u : J₁, powers₂ (e u) = A.powers u)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s : «ι») (p : P) (m₂ : MarkParam J₂ n)
    (hWidth : (markParamToPolynomialMark m₂).width = (A.mark p).width)
    (hWeight : (markParamToPolynomialMark m₂).weight = (A.mark p).weight)
    (hFreq : (markParamToPolynomialMark m₂).frequency = (A.mark p).frequency)
    (hDamp : (markParamToPolynomialMark m₂).damping = (A.mark p).damping)
    (hChirp : (markParamToPolynomialMark m₂).chirp = (A.mark p).chirp)
    (hRe : ∀ u : J₁, (markParamToPolynomialMark m₂).realCoeff (e u) = (A.mark p).width ^ A.grade u • (A.mark p).realCoeff u)
    (hIm : ∀ u : J₁, (markParamToPolynomialMark m₂).imagCoeff (e u) = (A.mark p).width ^ A.grade u • (A.mark p).imagCoeff u)
    (center : E n) (d ρ : Pos)
    (target₂ : primaryCutoffBody (fun y => χ₂ ((ρ : ℝ) • y)) center d ⊆ (site.chart s).target)
    (window₂ : (site.chart s).symm '' primaryCutoffBody (fun y => χ₂ ((ρ : ℝ) • y)) center d ⊆ site.window s)
    (target₁ : primaryCutoffBody (fun y => A.cutoff ((ρ : ℝ) • y)) center d ⊆ (site.chart s).target)
    (window₁ : (site.chart s).symm '' primaryCutoffBody (fun y => A.cutoff ((ρ : ℝ) • y)) center d ⊆ site.window s) :
    (univGrowingMenu J₂ n χ₂ hComp₂ hSm₂ coord₂ (fun _ => 0) powers₂
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).material site s m₂ center d ρ target₂ window₂ =
      A.material site s p center d ρ target₁ window₁ := by
  have hPoly (c₁ : J₁ → E (criticalDim n)) (c₂ : J₂ → E (criticalDim n))
      (hc : ∀ u : J₁, c₂ (e u) = (A.mark p).width ^ A.grade u • c₁ u) (y : E n) :
      (markParamToPolynomialMark m₂).polynomial coord₂ (fun _ => 0) powers₂ c₂ y =
        (A.mark p).polynomial A.coordinate A.grade A.powers c₁ y := by
    unfold PolynomialMark.polynomial
    rw [hCoord, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hPowE u, hc u, pow_zero, one_mul, smul_smul, mul_comm]
  have hAmp (im : Bool) :
      (fun y => (markParamToPolynomialMark m₂).chartAmplitude χ₂ coord₂ (fun _ => 0) powers₂ false im (ρ : ℝ) y) =
      (fun y => (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers false im (ρ : ℝ) y) := by
    funext y
    unfold PolynomialMark.chartAmplitude PolynomialMark.chirped
    rw [hCut, hDamp, hChirp,
      hPoly (A.mark p).realCoeff (markParamToPolynomialMark m₂).realCoeff hRe y,
      hPoly (A.mark p).imagCoeff (markParamToPolynomialMark m₂).imagCoeff hIm y]
  have hCutFn : (fun y : E n => χ₂ ((ρ : ℝ) • y)) = fun y => A.cutoff ((ρ : ℝ) • y) := by
    funext y; rw [hCut]
  have hCos := hAmp false
  have hSin := hAmp true
  dsimp only [GrowingPrimaryMenu.material, univGrowingMenu, growingPrimary_material]
  congr 1

lemma compactHessXi_posDef {n : ℕ} {M_H c_pd M_ξ : ℝ} (hc : 0 < c_pd)
    {H : Matrix (Fin n) (Fin n) ℂ} {ξ : StrongDual ℝ (E n)}
    (hSymm : H.transpose = H)
    (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2), ξ) ∈ compactHessXi n M_H c_pd M_ξ) :
    (phaseImaginaryWeight H).PosDef := by
  have hMem := compactHessXi_subset_omegaHess n hc hHX
  simpa only [omegaHess, mem_ofPred_eq, hessVecToSymMatrix_of_symm H hSymm] using hMem.1

abbrev compactHessCoframe {n : ℕ} {M_H c_pd M_ξ : ℝ} (hc : 0 < c_pd)
    (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (E n))
    (hSymm : H.transpose = H)
    (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2), ξ) ∈ compactHessXi n M_H c_pd M_ξ) :
    E n ≃L[ℝ] E n :=
  physicalCoframe H hSymm (compactHessXi_posDef hc hSymm hHX)

abbrev listGetByLen {α : Type*} (fs : List α) {m : ℕ} (hLen : fs.length = m) (u : Fin m) : α :=
  fs.get ⟨u.val, hLen.symm ▸ u.isLt⟩

end SourceProjectionPrice

abbrev roomSourceUidx (S_ord : ℕ) : Type := Fin (S_ord + 1) × Fin 3

abbrev roomSourceCap (n S_ord : ℕ) : ℕ := n * (3 * S_ord + 1)

abbrev roomSourceSlot (n S_ord Q_ord : ℕ) : Type :=
  Fin (Fintype.card (NativeFrozenSlot (roomSourceUidx S_ord) n (roomSourceCap n S_ord) Q_ord))

abbrev roomSourceFsSlot (n len S_ord Q_ord : ℕ) : Type :=
  Fin (Fintype.card (NativeFrozenSlot (Fin len × Fin 3) n (roomSourceCap n S_ord) Q_ord))

abbrev roomSourceMenu {n : ℕ} (S_ord Q_ord : ℕ) (M_H c_pd M_ξ M_c_box : ℝ) (hc : 0 < c_pd)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ) :=
  univGrowingMenu (roomSourceSlot n S_ord Q_ord) n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
    (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord)
    1 1 M_ξ M_H c_pd M_H M_c_box hc

abbrev roomSourceG {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») : E n → E (criticalDim n) :=
  (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart i).symm : E n → M))

abbrev roomSourcePair {n k : ℕ} {M S : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    («D» : NormalMeanChart S k F e μ) (z₀ : E n) (ξ₀ : StrongDual ℝ (E n))
    (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S) :=
  nativePhysicalPair «D».stress («D».metric z₀) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    («D».row z₀) (fderiv ℝ «D».row z₀) ξ₀ b₀ l

abbrev roomSourceTw {n k : ℕ} {M S «ι» κ : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {M_H c_pd M_ξ : ℝ} (hc : 0 < c_pd)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    («D» : NormalMeanChart S k site.G (site.chart i) site.slope)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (ξ₀ : StrongDual ℝ (E n)) (z₀ : E n)
    (hSymm : H₀.transpose = H₀)
    (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H₀ rc.1 rc.2), ξ₀) ∈ compactHessXi n M_H c_pd M_ξ)
    (basisZ : Module.Basis κ ℝ («D».row z₀).ker) :=
  (physicalStressArrays «D».stress (roomSourceG site i) (materialKernelRows «D» z₀ basisZ) ξ₀).inCoframe
    (compactHessCoframe hc H₀ ξ₀ hSymm hHX) (nativeRoot H₀)

abbrev roomSourceVs {n k : ℕ} {M S «ι» κ : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {M_H c_pd M_ξ : ℝ} (hc : 0 < c_pd)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    («D» : NormalMeanChart S k site.G (site.chart i) site.slope) (S_ord : ℕ)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (ξ₀ : StrongDual ℝ (E n)) (z₀ : E n)
    (hSymm : H₀.transpose = H₀)
    (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H₀ rc.1 rc.2), ξ₀) ∈ compactHessXi n M_H c_pd M_ξ)
    (basisZ : Module.Basis κ ℝ («D».row z₀).ker)
    (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z₀) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      («D».row z₀) (fderiv ℝ «D».row z₀) ξ₀ b₀ l H₀) :=
  transportCoefficients
    ((roomSourceTw hc site i «D» H₀ ξ₀ z₀ hSymm hHX basisZ).operators 1 (whitenedHessian H₀)
      (compactHessCoframe hc H₀ ξ₀ hSymm hHX z₀))
    (Complex.I • (physicalStressArrays «D».stress (roomSourceG site i)
      (materialKernelRows «D» z₀ basisZ) ξ₀).carrier z₀)
    (fun r a => (actualLeftCoordinates («D».row z₀) basisZ l (fun r => (sample.2.1 r).1) r a : ℂ))
    (nativeRightColumn b₀) 1
    (realMatrixC (nativeRoot H₀) * (roomSourcePair «D» z₀ ξ₀ b₀ l).1) S_ord
    (canonicalCarrierRightInverse
      (Complex.I • (physicalStressArrays «D».stress (roomSourceG site i)
        (materialKernelRows «D» z₀ basisZ) ξ₀).carrier z₀)
      (fun r a => (actualLeftCoordinates («D».row z₀) basisZ l (fun r => (sample.2.1 r).1) r a : ℂ)))

abbrev roomSourceFlatMark {n k : ℕ} {M S τ «ι» P₀ : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (S_ord Q_ord : ℕ) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    («D» : NormalMeanChart S k site.G (site.chart i) site.slope)
    {K Ω : Set P₀} (T : NativeMaterialBuffer K Ω)
    (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
    (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
    (z : P₀ → E n) (buf weight : P₀ → ℝ) (p : P₀) (b d : Pos) :
    MarkParam (roomSourceSlot n S_ord Q_ord) n :=
  polynomialMarkToParam (flattenPolynomialMark
    (nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord (fun u : roomSourceUidx S_ord => u.2.val))
    (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T
      (fun (u : roomSourceUidx S_ord) a =>
        markedReceiverRow basis j site.slope (roomSourceG site i) «D».frame
          (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (listGetByLen fs hLen u.1) (3 * S_ord) a u.2)
      z (fun u : roomSourceUidx S_ord => S_ord - u.1.val) buf weight ξ H ((d : ℝ) / (b : ℝ), p)))

set_option maxHeartbeats 600000 in
/-- **Pure Stage-A Zero-`H₂` Outer-Wave `sourceProjection` & Envelope-Difference Price**:
Delivers ONE pure Stage-A constant `E_str : ℝ≥0` (ZERO `H₀`, ZERO `H₂`!), ONE Stage-A cutoff
radius `R_pad > 0`, and ONE pure Stage-A envelope-difference price family `C_env : ℕ → ℕ → ℝ`
such that for EVERY room menu node with `(cut : ℝ)^N_cut ≤ (d / b)^S_ord`, there exists an actual
exact forward outer wave `B_outer : FixedGaussianMaterial site` with the **EXACT same**
`(source, center, width, frequency, cutoff, body)` as `B = U.material`, satisfying:
1. EXACT `ForcingJet m obs` `sourceProjection` estimate with effective buffer `b / (1 + gap⁻¹)`, AND
2. Phase-free slow-envelope difference `ForcingJet N oneWidth univ {y}` between `B_outer` and `B`
   for EVERY `N ≤ Q_ord`, `P_mom : ℕ`, and `y : E n`! -/
theorem exists_room_sourceProjection_price
    {n k : ℕ} {M S τ «ι» P₀ κ : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype τ] [Fintype «ι»] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (S_ord Q_ord m N_cut : ℕ)
    (M_H c_pd M_ξ C_hist : ℝ) (hMH : 0 ≤ M_H) (hc : 0 < c_pd) (hMξ : 0 ≤ M_ξ) (hChist : 1 ≤ C_hist)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1)
    (cG G₀ H₀ E_syn C₀_seg P₁_dual : ℝ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) (hEsyn : 0 ≤ E_syn)
    (hC₀ : 0 ≤ C₀_seg) (hP₁ : 0 ≤ P₁_dual)
    (M_c_box : ℝ) :
    ∃ (E_str : ℝ≥0) (R_pad : ℝ) (C_env : ℕ → ℕ → ℝ),
      0 < R_pad ∧ (∀ N ≤ Q_ord, ∀ P_mom : ℕ, 0 ≤ C_env N P_mom) ∧
      ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (hm : 0 < site.slope) (hμ1 : site.slope ≤ 1)
        (b d obs cut : Pos) (gap : ℝ) (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ (b : ℝ))
        (hobs : (obs : ℝ) ≤ (d : ℝ) ^ 2) (hcut1 : (cut : ℝ) ≤ 1) (hgap : 0 < gap)
        (hCutAnn : (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord)
        («D» : NormalMeanChart S k site.G (site.chart i) site.slope) (hDj : «D».stress = j)
        (O : Set (E n)) (opO : IsOpen O) (hOsub : O ⊆ «D».domain) (hOtarget : O ⊆ (site.chart i).target)
        (hOwin : (site.chart i).symm '' O ⊆ site.window i) (α : ℝ),
        PhysicalShapeRowSource site.slope α (roomSourceG site i) «D».frame
          (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain →
        (∀ y ∈ «D».domain, Function.Injective (fderiv ℝ (roomSourceG site i) y)) →
        ∀ R₀ R_B F₀ E₁ : ℝ,
          PhysicalSourceRowGeometry j site.slope (roomSourceG site i) «D».frame
            (fun _ => ContinuousLinearMap.id ℝ (E k)) O O b b (Q_ord + 1) cG G₀ R₀ R_B F₀ E₁ →
        ForcingJet (Q_ord + 1) b O O (ShapeResponse.rawHessian (roomSourceG site i)) H₀ →
        ForcingJet (Q_ord + 1) b O O (normalSynthesisMap j site.slope (roomSourceG site i) «D».frame
          (fun _ => ContinuousLinearMap.id ℝ (E k))) E_syn →
        ∀ (K Ω : Set P₀) (T : NativeMaterialBuffer K Ω)
          (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
          (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (z : P₀ → E n) (buf weight : P₀ → ℝ) (p : P₀) (hp : p ∈ K),
          closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O → buf p = (b : ℝ) →
          (hSymm : (H p).transpose = H p) →
          (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ) →
          (∀ u : Fin fs.length, ∀ l : Fin n,
            ((fs.get u p) l).totalDegree ≤ 3 * S_ord ∧
            polyCutNorm (3 * S_ord) ((fs.get u p) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord) →
          ∀ (basisZ : Module.Basis κ ℝ («D».row (z p)).ker)
            (hDim : Module.finrank ℝ («D».row (z p)).ker = n)
            (dual : κ → E n → StrongDual ℝ S)
            (hDualExp : ∀ y ∈ O, ∀ t : S,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
                ∑ a, dual a y t • materialKernelRows «D» (z p) basisZ y a)
            (hDualJet : ∀ x ∈ O, ∀ a : κ, ∀ t : S, ForcingJet m obs O {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
            (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
            (sample : NativePhysicalSampleAt «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l (H p))
            (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row (z p)) (ξ p)).ker = 2)
            (hRes : ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
              ((u : ℝ) + 1) * spectralPlus
                  (gramCross (sqrtWeightedColumns (phaseImaginaryWeight (H p)) (roomSourcePair «D» (z p) (ξ p) b₀ l).1))
                  (gramDet (sqrtWeightedColumns (phaseImaginaryWeight (H p)) (roomSourcePair «D» (z p) (ξ p) b₀ l).1)) +
                ((v : ℝ) + 1) * spectralMinus
                  (gramCross (sqrtWeightedColumns (phaseImaginaryWeight (H p)) (roomSourcePair «D» (z p) (ξ p) b₀ l).1))
                  (gramDet (sqrtWeightedColumns (phaseImaginaryWeight (H p)) (roomSourcePair «D» (z p) (ξ p) b₀ l).1)) ≠ 0),
          fs.map (fun f => f p) =
            normalizeHistory (buf p : ℂ) (roomSourceVs hc site i «D» S_ord (H p) (ξ p) (z p) hSymm hHX basisZ b₀ l sample) →
          (∀ x ∈ O, (roomSourceTw hc site i «D» (H p) (ξ p) (z p) hSymm hHX basisZ).Segment m S_ord 1
            (compactHessCoframe hc (H p) (ξ p) hSymm hHX (z p))
            (primaryNormalized 1 (compactHessCoframe hc (H p) (ξ p) hSymm hHX (z p)) d
              (compactHessCoframe hc (H p) (ξ p) hSymm hHX x)) d b C₀_seg) →
          ∀ A : GrowingPrimaryMenu (roomSourceFsSlot n fs.length S_ord Q_ord) (ℝ × P₀) n,
            A.mark = globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T
              (fun (u : Fin fs.length × Fin 3) a =>
                markedReceiverRow basis j site.slope (roomSourceG site i) «D».frame
                  (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get u.1) (3 * S_ord) a u.2)
              z (fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1) buf weight ξ H →
            A.cutoff = χ → A.coordinate = frozenCoordinate →
            A.grade = nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord (fun u : Fin fs.length × Fin 3 => u.2.val) →
            A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (roomSourceCap n S_ord) Q_ord →
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d ⊆ site.window i,
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = z p ∧ B_outer.width = d ∧
            B_outer.frequency =
              ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material
                site i (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
                (z p) d cut target window).frequency ∧
            B_outer.cutoff =
              ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material
                site i (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
                (z p) d cut target window).cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / ((b : ℝ) / (1 + gap⁻¹))) ^ S_ord) *
                    ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w -
                  GaussianPrimary.envelope w •
                    ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material
                      site i (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
                      (z p) d cut target window).realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w -
                  GaussianPrimary.envelope w •
                    ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material
                      site i (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
                      (z p) d cut target window).imagShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom)) := by
  classical
  let D₀ := 3 * S_ord
  let capD := n * (D₀ + 1)
  let Uidx := Fin (S_ord + 1) × Fin 3
  let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n capD Q_ord))
  let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
    (nativeSlotPowers (J := Uidx) capD Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc
  obtain ⟨R_pad, hRpadPos, η₁, η₂, hη₁Sm, _, hη₂Sm, hη₂Comp, hChiBall, hη₁Ball, hη₁Tsupp, hη₂One, hη₂Tsupp⟩ :=
    exists_stageA_double_pad_cutoff χ compactχ
  choose C_env_fin hCenvFin0 hEnvSpec using fun (N : Fin (Q_ord + 1)) (P_mom : ℕ) =>
    exists_outer_minus_taylor_envelope_jet (k := k) (M := M) («ι» := «ι»)
      basis j S_ord D₀ Q_ord N.val P_mom (Nat.lt_succ_iff.mp N.isLt)
      M_H c_pd M_ξ hc χ compactχ smoothχ cG G₀ H₀ E_syn hcG hG₀ hH₀ hEsyn
  let C_env (N P_mom : ℕ) : ℝ := if hN : N ≤ Q_ord then C_env_fin ⟨N, Nat.lt_succ_of_le hN⟩ P_mom else 0
  have hCenv0 (N : ℕ) (hN : N ≤ Q_ord) (P_mom : ℕ) : 0 ≤ C_env N P_mom := by
    simp only [C_env, dif_pos hN]; exact hCenvFin0 ⟨N, Nat.lt_succ_of_le hN⟩ P_mom
  obtain ⟨C_arr, hCarrPos, hArr⟩ := exists_primary_array_price n m κ
  obtain ⟨C_pcj, hCpcjPos, hPcj⟩ := primaryColumnJets_of_polyCutNorm n m D₀ (M_H / c_pd) (div_nonneg hMH hc.le)
  let V_wh : ℝ := 1 + M_ξ * (Real.sqrt c_pd)⁻¹ + 2 * (M_H / c_pd)
  have hVwh1 : 1 ≤ V_wh := by dsimp only [V_wh]; linarith [mul_nonneg hMξ (inv_nonneg.mpr (Real.sqrt_nonneg c_pd)), div_nonneg hMH hc.le]
  let wCap : ℝ := Real.sqrt M_H
  have hWcap0 : 0 ≤ wCap := Real.sqrt_nonneg M_H
  obtain ⟨Z_st, hZstPos, hStressGauss⟩ := exists_physical_stress_gaussian_price (n := n) m S_ord 1 V_wh (1 / 2)
    C_arr C₀_seg (C_pcj * C_hist) hVwh1 (by norm_num) hCarrPos.le hC₀ (by positivity)
  let K_hx : Set (HessVec n × StrongDual ℝ (E n)) := compactHessXi n M_H c_pd M_ξ
  let H_k : HessVec n × StrongDual ℝ (E n) → Matrix (Fin n) (Fin n) ℂ := fun q => hessVecToSymMatrix q.1
  have hHkCont (r c : Fin n) : ContinuousOn (fun q : HessVec n × StrongDual ℝ (E n) => H_k q r c) K_hx := by
    have h1 : Continuous (fun q : HessVec n × StrongDual ℝ (E n) => q.1 (r, c)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (r, c) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).continuous.comp continuous_fst
    have h2 : Continuous (fun q : HessVec n × StrongDual ℝ (E n) => q.1 (c, r)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (c, r) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).continuous.comp continuous_fst
    exact ((h1.add h2).div_const 2).continuousOn
  obtain ⟨c_ann, hcAnnPos, B_ann, hBannPos, cut_p, hCutP0, hWhitCut⟩ :=
    exists_whitened_cut_stress K_hx (isCompact_compactHessXi n M_H c_pd M_ξ) H_k Prod.snd
      hHkCont continuous_snd.continuousOn (fun q _ => hessVecToSymMatrix_transpose q.1)
      (fun q hq => (compactHessXi_subset_omegaHess n hc hq).1) j χ compactχ smoothχ plateauχ m N_cut (D₀ + 1)
  let C_sym : ℝ := ‖symmSquareBilin j‖
  let C_main : ℝ := (2 : ℝ) ^ m * cut_p * (2 * (Fintype.card κ : ℝ) * ((2 : ℝ) ^ m * P₁_dual * ((max 1 wCap) ^ m * Z_st)))
  let C_tail : ℝ := 2 * (‖integerFeedbackStressRead j‖ * (2 : ℝ) ^ m * cut_p * channelBasisPrice n false *
    (2 : ℝ) ^ m * B_ann * (max 1 wCap) ^ m * ((S_ord + 1 : ℕ) : ℝ) * (max 1 (Real.sqrt (2 * (1 : ℝ)))) ^ m *
    (C_pcj * C_hist) * (max 1 (Real.sqrt 2 * wCap)) ^ (D₀ + 1))
  have hChBas0 : 0 ≤ channelBasisPrice n false := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCmain0 : 0 ≤ C_main := by dsimp only [C_main]; positivity
  have hCtail0 : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  let prev₀ : ℝ := C_sym * (C_main + C_tail)
  have hPrev0 : 0 ≤ prev₀ := by dsimp only [prev₀, C_sym]; positivity
  refine ⟨⟨prev₀, hPrev0⟩, R_pad, C_env, hRpadPos, hCenv0, ?_⟩
  intro site i hm hμ1 b d obs cut gap hb1 hdb hobs hcut1 hgap hCutAnn «D» hDj
    O opO hOsub hOtarget hOwin α hShape hImm R₀ R_B F₀ E₁ hGeo hHess hSyn
    K Ω T H ξ fs hLen z buf weight p hp hBallO hBuf hSymm hHX hDegNorm
    basisZ hDim dual hDualExp hDualJet b₀ l sample ordinary hRes hSame hSeg
    A hMark hCut hCoord hGrade hPow target window
  have hdPos : 0 < (d : ℝ) := d.property
  have hbPos : 0 < (b : ℝ) := b.property
  have hobsPos : 0 < (obs : ℝ) := obs.property
  have hcutPos : 0 < (cut : ℝ) := cut.property
  let «G» := roomSourceG site i
  let rowsZ := materialKernelRows «D» (z p) basisZ
  let L_z : Matrix (Fin 2) κ ℂ := fun r a =>
    (actualLeftCoordinates («D».row (z p)) basisZ l (fun r => (sample.2.1 r).1) r a : ℂ)
  let T_z := physicalStressArrays «D».stress «G» rowsZ (ξ p)
  let W_z := compactHessCoframe hc (H p) (ξ p) hSymm hHX
  let Tw_z := T_z.inCoframe W_z (nativeRoot (H p))
  let pair_z := roomSourcePair «D» (z p) (ξ p) b₀ l
  let vs := roomSourceVs hc site i «D» S_ord (H p) (ξ p) (z p) hSymm hHX basisZ b₀ l sample
  let Ufs := Fin fs.length × Fin 3
  let SlotFs := Fin (Fintype.card (NativeFrozenSlot Ufs n capD Q_ord))
  let rowsFs := fun (u : Ufs) a =>
    markedReceiverRow basis j site.slope «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
      H ξ (fs.get u.1) D₀ a u.2
  let gradeFs := fun u : Ufs => positiveGrade fs u.1
  let shiftFs := fun u : Ufs => u.2.val
  let rowsU := fun (u : Uidx) a =>
    markedReceiverRow basis j site.slope «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
      H ξ (listGetByLen fs hLen u.1) D₀ a u.2
  let gradeU := fun u : Uidx => S_ord - u.1.val
  let shiftU := fun u : Uidx => u.2.val
  let mFlat : MarkParam Slot n := roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d
  let B := U.material site i mFlat (z p) d cut target window
  let buffer_eff : ℝ := (b : ℝ) / (1 + gap⁻¹)
  have hPos : (phaseImaginaryWeight (H p)).PosDef := compactHessXi_posDef hc hSymm hHX
  have hShapeO : PhysicalShapeRowSource site.slope α «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k)) O :=
    ⟨hShape.positive, fun y hy => hShape.regular y (hOsub hy), fun y hy => hShape.floor y (hOsub hy)⟩
  -- 1. Construct the exact forward outer wave `B_outer : FixedGaussianMaterial site`
  obtain ⟨B_outer, hBoSrc, hBoCtr, hBoW, hBoFreq, hBoCut, hBoRe, hBoIm, hBoProj⟩ :=
    exists_exact_outer_fixedGaussianMaterial site i hm j α «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
      O opO hOtarget hOwin hShapeO (fun y hy => hImm y (hOsub hy)) («D».frameSmooth.mono hOsub)
      contDiffOn_const (fun y hy q => «D».normal y (hOsub hy) q) (H p) hSymm hPos (ξ p) vs
      χ η₁ η₂ R_pad hRpadPos smoothχ compactχ hη₁Sm hη₂Sm hη₂Comp hChiBall hη₁Ball hη₁Tsupp hη₂One hη₂Tsupp
      (z p) d cut hBallO
  -- Identify `B = A.material` via `univGrowingMenu_flat_material_eq_of_equiv`
  have hTargetA : primaryCutoffBody (fun y => A.cutoff ((cut : ℝ) • y)) (z p) d ⊆ (site.chart i).target := by
    rwa [hCut]
  have hWindowA : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((cut : ℝ) • y)) (z p) d ⊆ site.window i := by
    rwa [hCut]
  let eU : Ufs ≃ Uidx := (finCongr hLen).prodCongr (Equiv.refl (Fin 3))
  let eSlot : SlotFs ≃ Slot :=
    (Fintype.equivFin (NativeFrozenSlot Ufs n capD Q_ord)).symm.trans
      (((eU.prodCongr (Equiv.refl (Fin (Q_ord + 1)))).prodCongr
          (Equiv.refl (Fin n → Fin (n * capD + Q_ord + 1)))).trans
        (Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)))
  have hSlotSymm (u : SlotFs) :
      (Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)).symm (eSlot u) =
        let v := (Fintype.equivFin (NativeFrozenSlot Ufs n capD Q_ord)).symm u
        ((eU v.1.1, v.1.2), v.2) := by
    dsimp only [eSlot]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hRowEq (u : Ufs) (a : Fin (criticalDim n)) : rowsU (eU u) a = rowsFs u a := by
    funext q; dsimp only [rowsU, rowsFs, eU]; rfl
  have hGradeEq (u : Ufs) : gradeU (eU u) = gradeFs u := by
    have hVal : (eU u).1.val = u.1.val := rfl
    change S_ord - (eU u).1.val = fs.length - 1 - u.1.val
    rw [hVal]
    omega
  have hShiftEq (u : Ufs) : shiftU (eU u) = shiftFs u := rfl
  have hMatEq : B = A.material site i ((d : ℝ) / buf p, p) (z p) d cut hTargetA hWindowA := by
    have hCoeffEq (ri : Bool) (u : SlotFs) :
        let v := (Fintype.equivFin (NativeFrozenSlot Ufs n capD Q_ord)).symm u
        (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
          channelRead ri (nativeTaylorCoefficient Q_ord capD rowsU z m' ((eU v.1.1, v.1.2), v.2) a)) : E (criticalDim n))) =
        (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
          channelRead ri (nativeTaylorCoefficient Q_ord capD rowsFs z m' v a)) : E (criticalDim n))) := by
      intro v; rfl
    exact univGrowingMenu_flat_material_eq_of_equiv A eSlot χ compactχ smoothχ hCut frozenCoordinate hCoord
      (nativeSlotPowers (J := Uidx) capD Q_ord)
      (fun u => by
        rw [hPow]
        funext l
        change frozenPower ((Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)).symm (eSlot u)) l =
          frozenPower ((Fintype.equivFin (NativeFrozenSlot Ufs n capD Q_ord)).symm u) l
        rw [hSlotSymm u]
        rfl)
      1 1 M_ξ M_H c_pd M_H M_c_box hc site i ((d : ℝ) / buf p, p) mFlat
      (by rw [markParamToPolynomialMark_polynomialMarkToParam, hMark, hBuf]; rfl)
      (by rw [markParamToPolynomialMark_polynomialMarkToParam, hMark, hBuf]; rfl)
      (by rw [markParamToPolynomialMark_polynomialMarkToParam, hMark, hBuf]; rfl)
      (by rw [markParamToPolynomialMark_polynomialMarkToParam, hMark, hBuf]; rfl)
      (by rw [markParamToPolynomialMark_polynomialMarkToParam, hMark, hBuf]; rfl)
      (fun u => by
        rw [markParamToPolynomialMark_polynomialMarkToParam, hMark, hGrade, hBuf]
        let v := (Fintype.equivFin (NativeFrozenSlot Ufs n capD Q_ord)).symm u
        change ((d : ℝ) / (b : ℝ) * T.extend buf p) ^ (frozenGrade shiftU
            ((Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)).symm (eSlot u))) •
          ((d : ℝ) / (b : ℝ)) ^ (gradeU ((Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)).symm (eSlot u)).1.1) •
          T.extend (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead false (nativeTaylorCoefficient Q_ord capD rowsU z m'
              ((Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)).symm (eSlot u)) a)) : E (criticalDim n))) p =
          ((d : ℝ) / (b : ℝ) * T.extend buf p) ^ (frozenGrade shiftFs v) •
          ((d : ℝ) / (b : ℝ)) ^ (gradeFs v.1.1) •
          T.extend (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead false (nativeTaylorCoefficient Q_ord capD rowsFs z m' v a)) : E (criticalDim n))) p
        rw [hSlotSymm u]
        have hGr : gradeU (eU v.1.1) = gradeFs v.1.1 := hGradeEq v.1.1
        have hFGr : frozenGrade shiftU ((eU v.1.1, v.1.2), v.2) = frozenGrade shiftFs v := rfl
        rw [hGr, hFGr, hCoeffEq false u])
      (fun u => by
        rw [markParamToPolynomialMark_polynomialMarkToParam, hMark, hGrade, hBuf]
        let v := (Fintype.equivFin (NativeFrozenSlot Ufs n capD Q_ord)).symm u
        change ((d : ℝ) / (b : ℝ) * T.extend buf p) ^ (frozenGrade shiftU
            ((Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)).symm (eSlot u))) •
          ((d : ℝ) / (b : ℝ)) ^ (gradeU ((Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)).symm (eSlot u)).1.1) •
          T.extend (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead true (nativeTaylorCoefficient Q_ord capD rowsU z m'
              ((Fintype.equivFin (NativeFrozenSlot Uidx n capD Q_ord)).symm (eSlot u)) a)) : E (criticalDim n))) p =
          ((d : ℝ) / (b : ℝ) * T.extend buf p) ^ (frozenGrade shiftFs v) •
          ((d : ℝ) / (b : ℝ)) ^ (gradeFs v.1.1) •
          T.extend (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead true (nativeTaylorCoefficient Q_ord capD rowsFs z m' v a)) : E (criticalDim n))) p
        rw [hSlotSymm u]
        have hGr : gradeU (eU v.1.1) = gradeFs v.1.1 := hGradeEq v.1.1
        have hFGr : frozenGrade shiftU ((eU v.1.1, v.1.2), v.2) = frozenGrade shiftFs v := rfl
        rw [hGr, hFGr, hCoeffEq true u])
      (z p) d cut target window hTargetA hWindowA
  have hBfreqEq : B.frequency = ξ p := by
    rw [hMatEq]
    change (A.mark ((d : ℝ) / buf p, p)).frequency = ξ p
    rw [hMark]
    exact (T.extend_germ ξ (T.includes hp)).eq_of_nhds
  have hBcutEq : B.cutoff = fun y => χ ((cut : ℝ) • y) := rfl
  have hChiTsupp : tsupport χ ⊆ closedBall (0 : E n) R_pad := fun y hy =>
    hη₂Tsupp (subset_tsupport η₂ (Function.mem_support.mpr (by
      have h1 : y ∈ tsupport η₁ := subset_tsupport η₁ (Function.mem_support.mpr (by
        rw [hη₁Ball y (hChiBall hy)]; exact one_ne_zero))
      rw [hη₂One y h1]; exact one_ne_zero)))
  have hChiBodySub : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d ⊆ closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad) :=
    primaryCutoffBody_subset_closedBall hRpadPos.le hChiTsupp (z p) d cut
  have hBoBodyEq : B_outer.body = primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d := by
    dsimp only [FixedGaussianMaterial.body]; rw [hBoCut, hBoCtr, hBoW]
  -- 2. Common `M_fs` and `vs` degree bounds
  let gapFac : ℝ := (1 + gap⁻¹) ^ S_ord
  have hGapFac1 : 1 ≤ gapFac := one_le_pow₀ (by linarith only [inv_pos.mpr hgap])
  have hGapFac0 : 0 ≤ gapFac := zero_le_one.trans hGapFac1
  let M_fs : ℝ := C_hist * gapFac
  have hMfs1 : 1 ≤ M_fs := one_le_mul_of_one_le_of_one_le hChist hGapFac1
  have hMfs0 : 0 ≤ M_fs := zero_le_one.trans hMfs1
  have hNormDeg : ∀ q ∈ normalizeHistory ((b : ℝ) : ℂ) vs, ∀ l : Fin n,
      (q l).totalDegree ≤ D₀ ∧ polyCutNorm D₀ (q l) ≤ M_fs := by
    intro q hq l
    rw [← hBuf, ← hSame, List.mem_map] at hq
    obtain ⟨f, hfMem, rfl⟩ := hq
    obtain ⟨uIdx, rfl⟩ := List.mem_iff_get.mp hfMem
    exact hDegNorm uIdx l
  have hVsDeg : ∀ uIdx : Fin vs.length, ∀ a : Fin n, (vs.get uIdx a).totalDegree ≤ D₀ := by
    intro uIdx a
    have hMem : (normalizeHistory ((b : ℝ) : ℂ) vs).get
        ⟨uIdx.val, by rw [normalizeHistory_length]; exact uIdx.isLt⟩ ∈ normalizeHistory ((b : ℝ) : ℂ) vs :=
      List.get_mem _ _
    have hD1 := (hNormDeg _ hMem a).1
    have hGet := normalizeHistory_get ((b : ℝ) : ℂ) vs uIdx
    have hEq : ((normalizeHistory ((b : ℝ) : ℂ) vs).get
        ⟨uIdx.val, by rw [normalizeHistory_length]; exact uIdx.isLt⟩) a =
        C (((b : ℝ) : ℂ) ^ positiveGrade vs uIdx) * (vs.get uIdx a) := by
      have h1 := congrFun hGet a
      simpa only [Pi.smul_apply, smul_eq_C_mul] using h1
    rw [hEq] at hD1
    have hNe : (((b : ℝ) : ℂ) ^ positiveGrade vs uIdx) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr b.property.ne')
    have hInv : vs.get uIdx a =
        C ((((b : ℝ) : ℂ) ^ positiveGrade vs uIdx)⁻¹) *
          (C (((b : ℝ) : ℂ) ^ positiveGrade vs uIdx) * vs.get uIdx a) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hNe, map_one, one_mul]
    rw [hInv]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hD1)
  refine ⟨B_outer, hBoSrc, hBoCtr, hBoW, hBoFreq.trans hBfreqEq.symm, hBoCut.trans hBcutEq.symm, ?_, ?_⟩
  · -- 3. Exact `sourceProjection` `ForcingJet` on `B_outer` (literally `hOuterRaw`, ZERO `H₀`!)
    intro x hxB u v
    have hxBall : x ∈ closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad) := hChiBodySub (hBoBodyEq ▸ hxB)
    have hxO : x ∈ O := hBallO hxBall
    have hTrack : ∀ t ∈ Icc (0 : ℝ) 1, z p + t • (x - z p) ∈ O := fun t ht => by
      refine hBallO ?_
      have hzIn : z p ∈ closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad) := mem_closedBall_self (by positivity)
      have hConv := (convex_closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad)) hzIn hxBall
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hPt : (1 - t) • z p + t • x = z p + t • (x - z p) := by rw [sub_smul, one_smul, smul_sub]; abel
      rwa [hPt] at hConv
    obtain ⟨hWbd, _, hH'Entry, hVwh, _⟩ := compactHessXi_coframe_and_whitened_bounds hMH hc hMξ hSymm hPos hHX
    have hColJet := hPcj (whitenedHessian (H p)) hH'Entry
      (primaryNormalized 1 (W_z (z p)) d (W_z x)) (b : ℝ) vs M_fs (zero_le_one.trans hMfs1) hNormDeg
    let pk : HessVec n × StrongDual ℝ (E n) := (WithLp.toLp 2 (fun rc => H p rc.1 rc.2), ξ p)
    have hHkEq : H_k pk = H p := hessVecToSymMatrix_of_symm (H p) hSymm
    have hd1 : (d : ℝ) ≤ 1 := hdb.trans hb1
    obtain ⟨hCutUniv, hTailUniv⟩ := hWhitCut pk hHX (z p) x obs d b hd1 hdb hobs (cut : ℝ)
      ⟨cut.property.le, hcut1⟩ vs (C_pcj * M_fs) (by positivity)
      (fun q hq a => by
        have h1 := (hColJet q hq a).1
        rwa [physicalCoframe_congr_H hHkEq (hessVecToSymMatrix_transpose pk.1)
          (compactHessXi_subset_omegaHess n hc hHX).1 hSymm hPos])
    have hCutO : ForcingJet m obs O {x} (observationCut χ (z p) d (cut : ℝ)) cut_p :=
      ⟨hCutUniv.smooth.mono (subset_univ O), hCutUniv.budget.1.mono (subset_univ O), hCutUniv.budget.2⟩
    have hTailO : ForcingJet m obs O {x}
        (cutoffStress «D».stress (observationCut χ (z p) d (cut : ℝ))
          (covectorChannel false (pulledPrimary (H p) hSymm hPos (ξ p) (z p) d vs)))
        (whitenedCutStressPrice «D».stress W_z m N_cut (D₀ + 1) vs.length false d (cut : ℝ) B_ann c_ann
          (C_pcj * M_fs) cut_p (primaryOffset (z p) d x)) := by
      have hT := hTailUniv false
      rw [pulledPrimary_congr_H hHkEq _ _ hSymm hPos,
        physicalCoframe_congr_H hHkEq _ _ hSymm hPos, ← hDj] at hT
      exact ⟨hT.smooth.mono (subset_univ O), hT.budget.1.mono (subset_univ O), hT.budget.2⟩
    have hOuterRaw := canonical_transport_outer_metric_jet_at_v «D» S_ord m α hm O opO hOsub
      hShape hImm (z p) (hOsub (hBallO (mem_closedBall_self (by positivity)))) basisZ hDim dual hDualExp
      (H p) hSymm hPos (ξ p) b₀ l sample ordinary hRes C_arr hArr x hxO obs d b hb1 hdb hobs
      P₁_dual (hDualJet x hxO) hTrack C₀_seg (C_pcj * M_fs * (1 + ‖primaryNormalized 1 (W_z (z p)) d (W_z x)‖) ^ (D₀ + 1))
      hC₀ (by positivity) χ (cut : ℝ) cut_p _ hCutO (hSeg x hxO) hColJet hTailO u v
    have hVsLen : vs.length = S_ord + 1 := by
      have h1 : (fs.map (fun f => f p)).length = (normalizeHistory (buf p : ℂ) vs).length := congrArg List.length hSame
      rw [List.length_map, normalizeHistory_length, hLen] at h1
      exact h1.symm
    have hCostLe :
        (max 1 ‖W_z.toContinuousLinearMap‖) ^ m *
          physicalPrimaryStressPrice m S_ord 1 (whitenedHessian (H p))
            ((ξ p).comp W_z.symm.toContinuousLinearMap) (W_z (z p)) (W_z x) d obs b C_arr C₀_seg
            (C_pcj * M_fs * (1 + ‖primaryNormalized 1 (W_z (z p)) d (W_z x)‖) ^ (D₀ + 1)) ≤
        ((max 1 wCap) ^ m * Z_st) * ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by
      have hLinP : physicalPrimaryStressPrice m S_ord 1 (whitenedHessian (H p))
            ((ξ p).comp W_z.symm.toContinuousLinearMap) (W_z (z p)) (W_z x) d obs b C_arr C₀_seg
            (C_pcj * M_fs * (1 + ‖primaryNormalized 1 (W_z (z p)) d (W_z x)‖) ^ (D₀ + 1)) =
          gapFac * physicalPrimaryStressPrice m S_ord 1 (whitenedHessian (H p))
            ((ξ p).comp W_z.symm.toContinuousLinearMap) (W_z (z p)) (W_z x) d obs b C_arr C₀_seg
            ((C_pcj * C_hist) * (1 + ‖primaryNormalized 1 (W_z (z p)) d (W_z x)‖) ^ (3 * S_ord + 1)) := by
        unfold physicalPrimaryStressPrice; dsimp only [M_fs, D₀]; ring
      have hSt := hStressGauss (whitenedHessian (H p)) ((ξ p).comp W_z.symm.toContinuousLinearMap)
        hVwh (fun y => by rw [whitened_primary_damping (H p) hSymm hPos y]; linarith)
        (W_z (z p)) (W_z x) d obs b hd1 hobs
      have hExp1 : Real.exp (-(1 / 2 / 2 : ℝ) * ‖siteOffset d (W_z x) (W_z (z p))‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      have hSt1 : physicalPrimaryStressPrice m S_ord 1 (whitenedHessian (H p))
            ((ξ p).comp W_z.symm.toContinuousLinearMap) (W_z (z p)) (W_z x) d obs b C_arr C₀_seg
            ((C_pcj * C_hist) * (1 + ‖primaryNormalized 1 (W_z (z p)) d (W_z x)‖) ^ (3 * S_ord + 1)) ≤
          ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * Z_st := by
        calc
          _ ≤ ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord * (d : ℝ)) * Z_st * 1 :=
                hSt.trans (mul_le_mul_of_nonneg_left hExp1 (by positivity))
          _ ≤ ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord * 1) * Z_st * 1 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd1 (by positivity)) hZstPos.le) zero_le_one
          _ = ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * Z_st := by ring
      have hWpow : (max 1 ‖W_z.toContinuousLinearMap‖) ^ m ≤ (max 1 wCap) ^ m :=
        pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le_max_left 1 hWbd) m
      rw [hLinP]
      calc
        (max 1 ‖W_z.toContinuousLinearMap‖) ^ m * (gapFac * _)
            ≤ (max 1 wCap) ^ m * (gapFac * (((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * Z_st)) :=
              mul_le_mul hWpow (mul_le_mul_of_nonneg_left hSt1 hGapFac0)
                (mul_nonneg hGapFac0 (by unfold physicalPrimaryStressPrice observerGrowth carrierJetRadius; positivity))
                (by positivity)
        _ = ((max 1 wCap) ^ m * Z_st) * ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by ring
    have hTailLe :
        2 * whitenedCutStressPrice «D».stress W_z m N_cut (D₀ + 1) vs.length false d (cut : ℝ) B_ann c_ann
            (C_pcj * M_fs) cut_p (primaryOffset (z p) d x) ≤
        C_tail * ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by
      rw [whitenedCutStressPrice_factor, hVsLen, hDj]
      have hExp1 : Real.exp (-c_ann * ‖primaryOffset (z p) d x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcAnnPos.le) (sq_nonneg _))
      have hPowD : (d : ℝ) ^ 3 * (cut : ℝ) ^ (N_cut + 1) ≤ (d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord := by
        have h1 : (cut : ℝ) ^ (N_cut + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord := by
          rw [pow_succ]
          exact (mul_le_of_le_one_right (pow_nonneg cut.property.le _) hcut1).trans hCutAnn
        have h2 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 2 := by
          rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hd1
        exact mul_le_mul h2 h1 (pow_nonneg cut.property.le _) (sq_nonneg _)
      have hWpow : (max 1 ‖W_z.toContinuousLinearMap‖) ^ m ≤ (max 1 wCap) ^ m :=
        pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le_max_left 1 hWbd) m
      have hCgPow : (coframeGrowth W_z) ^ (D₀ + 1) ≤ (max 1 (Real.sqrt 2 * wCap)) ^ (D₀ + 1) :=
        pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
          (max_le_max_left 1 (mul_le_mul_of_nonneg_left hWbd (Real.sqrt_nonneg 2))) (D₀ + 1)
      have hCg0 : 0 ≤ coframeGrowth W_z := le_max_of_le_left zero_le_one
      have hFac :
          2 * (‖integerFeedbackStressRead j‖ * (2 : ℝ) ^ m * cut_p * channelBasisPrice n false *
            (2 : ℝ) ^ m * B_ann * (max 1 ‖W_z.toContinuousLinearMap‖) ^ m * ((S_ord + 1 : ℕ) : ℝ) *
            (max 1 (Real.sqrt (2 * (1 : ℝ)))) ^ m * (C_pcj * M_fs) * (coframeGrowth W_z) ^ (D₀ + 1)) ≤
          C_tail * gapFac := by
        have hEqL : 2 * (‖integerFeedbackStressRead j‖ * (2 : ℝ) ^ m * cut_p * channelBasisPrice n false *
              (2 : ℝ) ^ m * B_ann * (max 1 ‖W_z.toContinuousLinearMap‖) ^ m * ((S_ord + 1 : ℕ) : ℝ) *
              (max 1 (Real.sqrt (2 * (1 : ℝ)))) ^ m * (C_pcj * M_fs) * (coframeGrowth W_z) ^ (D₀ + 1)) =
            (2 * (‖integerFeedbackStressRead j‖ * (2 : ℝ) ^ m * cut_p * channelBasisPrice n false *
              (2 : ℝ) ^ m * B_ann * ((S_ord + 1 : ℕ) : ℝ) * (max 1 (Real.sqrt (2 * (1 : ℝ)))) ^ m * (C_pcj * C_hist))) *
            ((max 1 ‖W_z.toContinuousLinearMap‖) ^ m * (coframeGrowth W_z) ^ (D₀ + 1)) * gapFac := by
          dsimp only [M_fs]; ring
        have hEqR : C_tail * gapFac =
            (2 * (‖integerFeedbackStressRead j‖ * (2 : ℝ) ^ m * cut_p * channelBasisPrice n false *
              (2 : ℝ) ^ m * B_ann * ((S_ord + 1 : ℕ) : ℝ) * (max 1 (Real.sqrt (2 * (1 : ℝ)))) ^ m * (C_pcj * C_hist))) *
            ((max 1 wCap) ^ m * (max 1 (Real.sqrt 2 * wCap)) ^ (D₀ + 1)) * gapFac := by
          dsimp only [C_tail]; ring
        rw [hEqL, hEqR]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hWpow hCgPow (pow_nonneg hCg0 _) (by positivity)) (by positivity)) (zero_le_one.trans hGapFac1)
      calc
        2 * (_ * ((d : ℝ) ^ 3 * (cut : ℝ) ^ (N_cut + 1)) * Real.exp (-c_ann * ‖primaryOffset (z p) d x‖ ^ 2))
            ≤ (2 * _) * ((d : ℝ) ^ 3 * (cut : ℝ) ^ (N_cut + 1)) * 1 := by
              rw [← mul_assoc, ← mul_assoc]
              exact mul_le_mul_of_nonneg_left hExp1 (by positivity)
        _ ≤ (C_tail * gapFac) * ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul hFac hPowD (by positivity) (mul_nonneg hCtail0 (zero_le_one.trans hGapFac1))) zero_le_one
        _ = C_tail * ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by ring
    have hOuterPrice :
        (2 : ℝ) ^ m * cut_p * (2 * ∑ _a : κ, (2 : ℝ) ^ m * (‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * P₁_dual) *
          ((max 1 ‖W_z.toContinuousLinearMap‖) ^ m *
            physicalPrimaryStressPrice m S_ord 1 (whitenedHessian (H p))
              ((ξ p).comp W_z.symm.toContinuousLinearMap) (W_z (z p)) (W_z x) d obs b C_arr C₀_seg
              (C_pcj * M_fs * (1 + ‖primaryNormalized 1 (W_z (z p)) d (W_z x)‖) ^ (D₀ + 1)))) +
        2 * (‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ *
          whitenedCutStressPrice «D».stress W_z m N_cut (D₀ + 1) vs.length false d (cut : ℝ) B_ann c_ann
            (C_pcj * M_fs) cut_p (primaryOffset (z p) d x)) ≤
        ((d : ℝ) ^ 2 * ((d : ℝ) / buffer_eff) ^ S_ord) * (prev₀ * ‖u‖ * ‖v‖) := by
      have hTnorm : ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ ≤ C_sym * ‖u‖ * ‖v‖ := by
        rw [hDj]; exact norm_symmSquare_le j u v
      let innerCost : ℝ :=
        (max 1 ‖W_z.toContinuousLinearMap‖) ^ m *
          physicalPrimaryStressPrice m S_ord 1 (whitenedHessian (H p))
            ((ξ p).comp W_z.symm.toContinuousLinearMap) (W_z (z p)) (W_z x) d obs b C_arr C₀_seg
            (C_pcj * M_fs * (1 + ‖primaryNormalized 1 (W_z (z p)) d (W_z x)‖) ^ (D₀ + 1))
      let tailCost : ℝ :=
        whitenedCutStressPrice «D».stress W_z m N_cut (D₀ + 1) vs.length false d (cut : ℝ) B_ann c_ann
          (C_pcj * M_fs) cut_p (primaryOffset (z p) d x)
      have hSumEq : ∑ _a : κ, (2 : ℝ) ^ m * (‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * P₁_dual) *
          innerCost =
          (Fintype.card κ : ℝ) * ((2 : ℝ) ^ m * (‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * P₁_dual) *
            innerCost) := by
        simp [nsmul_eq_mul]
      change (2 : ℝ) ^ m * cut_p * (2 * ∑ _a : κ, (2 : ℝ) ^ m *
          (‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * P₁_dual) * innerCost) +
          2 * (‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * tailCost) ≤ _
      rw [hSumEq]
      have hPart1 : (2 : ℝ) ^ m * cut_p * (2 * ((Fintype.card κ : ℝ) * ((2 : ℝ) ^ m *
          (‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * P₁_dual) * innerCost))) ≤
          ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * C_main *
            ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by
        calc
          _ = ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ *
                ((2 : ℝ) ^ m * cut_p * (2 * (Fintype.card κ : ℝ) * ((2 : ℝ) ^ m * P₁_dual))) * innerCost := by ring
          _ ≤ ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ *
                ((2 : ℝ) ^ m * cut_p * (2 * (Fintype.card κ : ℝ) * ((2 : ℝ) ^ m * P₁_dual))) *
                (((max 1 wCap) ^ m * Z_st) * ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac) :=
                mul_le_mul_of_nonneg_left hCostLe (by positivity)
          _ = ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * C_main *
                ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by dsimp only [C_main]; ring
      have hPart2 : 2 * (‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * tailCost) ≤
          ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * C_tail *
            ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by
        calc
          _ = ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * (2 * tailCost) := by ring
          _ ≤ ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ *
                (C_tail * ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac) :=
                mul_le_mul_of_nonneg_left hTailLe (norm_nonneg _)
          _ = ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * C_tail *
                ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by ring
      have hBufEq : ((d : ℝ) / (b : ℝ)) ^ S_ord * gapFac = ((d : ℝ) / buffer_eff) ^ S_ord := by
        dsimp only [gapFac, buffer_eff]
        rw [← mul_pow]
        congr 1
        rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      calc
        _ ≤ ‖«D».stress.symm (symmetricSquareProduct (E n) u v)‖ * (C_main + C_tail) *
              ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac := by linarith only [hPart1, hPart2]
        _ ≤ (C_sym * ‖u‖ * ‖v‖) * (C_main + C_tail) *
              ((d : ℝ) ^ 2 * ((d : ℝ) / (b : ℝ)) ^ S_ord) * gapFac :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hTnorm (add_nonneg hCmain0 hCtail0)) (by positivity)) (by positivity)
        _ = (d : ℝ) ^ 2 * (((d : ℝ) / (b : ℝ)) ^ S_ord * gapFac) * (prev₀ * ‖u‖ * ‖v‖) := by
              dsimp only [prev₀]; ring
        _ = ((d : ℝ) ^ 2 * ((d : ℝ) / buffer_eff) ^ S_ord) * (prev₀ * ‖u‖ * ‖v‖) := by rw [hBufEq]
    refine ⟨O, opO, hxO, ?_⟩
    have hOuterJ := hOuterRaw.increase hOuterPrice
    rw [← hDj] at hBoProj
    rw [hBoW]
    exact ForcingJet.congr opO (singleton_subset_iff.mpr hxO) hOuterJ (fun y hy => hBoProj y hy u v)
  · -- 4. Slow-envelope difference `ForcingJet N oneWidth univ {y}` for ALL `N ≤ Q_ord`, `P_mom`, `y`
    intro N hN P_mom y
    have hSegIn : ∀ w ∈ tsupport (fun u => χ ((cut : ℝ) • u)), segment ℝ (z p) (z p + (d : ℝ) • w) ⊆ O := by
      intro w hw
      have hInBody : z p + (d : ℝ) • w ∈ primaryCutoffBody (fun u => χ ((cut : ℝ) • u)) (z p) d := by
        rw [primaryCutoffBody_offset]
        simpa only [GaussianPrimary.offset_centered d.property.ne'] using hw
      have hxBall : z p + (d : ℝ) • w ∈ closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad) := hChiBodySub hInBody
      intro q hq
      obtain ⟨a, t, ha0, ht0, hat, rfl⟩ := hq
      exact hBallO ((convex_closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad))
        (mem_closedBall_self (by positivity)) hxBall ha0 ht0 hat)
    have hEnv := hEnvSpec ⟨N, Nat.lt_succ_of_le hN⟩ P_mom site i hm hμ1 b d cut hb1 hdb hcut1
      «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k)) O opO R₀ R_B F₀ E₁ hGeo hHess hSyn
      K Ω T H ξ fs hLen z buf weight p hp hBuf hSymm hHX M_fs (zero_le_one.trans hMfs1) hDegNorm
      vs hSame hVsDeg A hMark hCut hCoord hGrade hPow hTargetA hWindowA B_outer
      hBoSrc hBoCtr hBoW hBoFreq hBoCut hBoRe hBoIm hSegIn y
    have hB_eq : (roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material
        site i (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
        (z p) d cut target window =
        A.material site i ((d : ℝ) / buf p, p) (z p) d cut hTargetA hWindowA := hMatEq
    rw [hB_eq]
    simp only [C_env, dif_pos hN]
    exact hEnv

#print axioms room_monomial_homotopy_from_taylorCoeff
#print axioms primaryColumnJets_of_polyCutNorm
#print axioms canonical_transport_outer_metric_jet_at_v
#print axioms univGrowingMenu_flat_material_eq_of_equiv
#print axioms exists_room_sourceProjection_price

end CriticalEmbedding.Feedback.Neon2MainRoomHomotopy
