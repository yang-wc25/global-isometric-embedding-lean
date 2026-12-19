import CriticalEmbedding.Installation.TerminalAngularSeedColumns

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms MeasureTheory
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace TensorProduct Bundle MeasureTheory NNReal ENNReal Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation _root_.CriticalEmbedding.Endpoint
  CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
  CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
  CriticalEmbedding.SignedPencils SignedPencilScratch Module GlobalEmbedding.Upgrade

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

section AngularPointReading

open CriticalEmbedding.NewBatch06
open scoped ComplexOrder MatrixOrder

variable {k : ℕ} {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {Fbar : M→CriticalEmbedding.E (criticalDim n)}
  {scale : ℝ} (N : NormalMeanChart Fibre k Fbar ep scale)

/-- A fixed positive baseline for every original label on one open neighborhood.
The same neighborhood works for larger baselines and keeps the original reading. -/
theorem native_positive_spatial_intensity_near {T : Type*} [Fintype T]
    {U : Set Model} (opened : IsOpen U) {y : Model} (here : y ∈ U)
    {weight offset : T → Model → ℝ}
    (smooth : ∀ t : T, ∀ C : ℝ, ContDiffOn ℝ ∞ (fun x => C * weight t x + offset t x) U)
    (weightPos : ∀ (t : T) (x : Model), 0 < weight t x)
    {Reading : ∀ x : Model, x ∈ U → ℝ → Prop}
    (reading : ∀ x (hx : x ∈ U) C, Reading x hx C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ W : Set Model, IsOpen W ∧ y ∈ W ∧ ∃ sub : W ⊆ U,
      ∀ C : ℝ, C₀ ≤ C →
        (∀ x ∈ W, ∀ t : T, 1 < C * weight t x + offset t x) ∧
        (∀ x (hx : x ∈ W), Reading x (sub hx) C) ∧
        ∀ K : Set Model, IsCompact K → K ⊆ W → ∀ J : ℕ, ∃ P : ℝ, 0 ≤ P ∧
          ∀ (t : T) (k : ℕ), k ≤ J → ∀ x ∈ K,
            ‖iteratedFDeriv ℝ k (fun z => C * weight t z + offset t z) x‖ ≤ P := by
  classical
  let threshold := fun t : T => (2 + |offset t y|) / weight t y
  have nonneg (t : T) : 0 ≤ threshold t :=
    div_nonneg (by positivity) (weightPos t y).le
  let C₀ : ℝ := 1 + ∑ t : T, threshold t
  have sumNonneg : 0 ≤ ∑ t : T, threshold t := Finset.sum_nonneg (fun t _ => nonneg t)
  have pos : 0 < C₀ := add_pos_of_pos_of_nonneg zero_lt_one sumNonneg
  have atCenter (t : T) : 1 < C₀ * weight t y + offset t y := by
    have below : threshold t ≤ C₀ :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=threshold) (fun i _ => nonneg i)
        (Finset.mem_univ t)).trans (by dsimp only [C₀]; linarith)
    have bound : 2 + |offset t y| ≤ C₀ * weight t y := (div_le_iff₀ (weightPos t y)).mp below
    linarith [neg_abs_le (offset t y)]
  let room := fun t : T => U ∩ (fun x => C₀ * weight t x + offset t x) ⁻¹' Ioi (1 : ℝ)
  have openRoom (t : T) : IsOpen (room t) :=
    (smooth t C₀).continuousOn.isOpen_inter_preimage opened isOpen_Ioi
  let W := U ∩ ⋂ t : T, room t
  have atW : y ∈ W := ⟨here, mem_iInter.mpr (fun t => ⟨here,atCenter t⟩)⟩
  have sub : W ⊆ U := inter_subset_left
  refine ⟨C₀,pos,W,opened.inter (isOpen_iInter_of_finite openRoom),atW,sub,?_⟩
  intro C hC
  refine ⟨?_,fun x hx => reading x (sub hx) C,?_⟩
  · intro x hx t
    have hit : x ∈ room t := mem_iInter.mp hx.2 t
    have first : 1 < C₀ * weight t x + offset t x := hit.2
    exact first.trans_le (add_le_add (mul_le_mul_of_nonneg_right hC (weightPos t x).le) le_rfl)
  · intro K compact inside J
    simpa only [Nat.add_zero] using CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
      (fun _ : T => K) (fun _ => compact) (fun (t : T) (z : Model) => C * weight t z + offset t z)
      (fun t x hx => (smooth t C).contDiffAt (opened.mem_nhds (sub (inside hx)))) 0 J

/-- A site's named smooth columns and the performed intensity on its original kernel. -/
structure NativeSiteForcing (T:Type*) [Fintype T] (y:Model) (mask:Model→ℝ) where
  window : Set Model
  opened : IsOpen window
  center : y∈window
  column : Model→T→StrongDual ℝ Fibre
  intensity : ℝ→Model→T→ℝ
  column_smooth : ∀ t,ContDiffOn ℝ ∞ (fun x=>column x t) window
  intensity_smooth : ∀ C t,ContDiffOn ℝ ∞ (fun x=>intensity C x t) window
  reading : ∀ x∈window,∀ C,∀ v∈(N.row x).ker,
    (∑ t,intensity C x t • column x t) v=(mask x)^2*N.forcing x v
  positive : ∃ C₀>0,∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆window ∧ ∀ C≥C₀,
    (∀ x∈W,∀ t,1 < intensity C x t) ∧ ∀ K:Set Model,IsCompact K → K⊆W → ∀ J:ℕ,∃ P≥0,
      ∀ t k,k≤J → ∀ x∈K,‖iteratedFDeriv ℝ k (fun z=>intensity C z t) x‖≤P

private theorem sum_reindex_smul {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {T : Type*} [Fintype T] {k : ℕ} (e : Fin k ≃ T)
    (g : Fin k → ℝ) (f : T → ℝ) (u : Fin k → V) (v : T → V)
    (hg : ∀ j, g j = f (e j)) (hu : ∀ j, u j = v (e j)) :
    (∑ j : Fin k, g j • u j) = ∑ t : T, f t • v t :=
  (Finset.sum_congr rfl fun j _ => by rw [hg j, hu j]).trans (e.sum_comp fun t => f t • v t)

private theorem native_mean_intensity_formula_congr {T : Type*} [Fintype T] {dim : ℕ}
    {v₁ v₂ : T → CriticalEmbedding.E dim} {u₁ u₂ : CriticalEmbedding.E dim}
    (hv : v₁ = v₂) (hu : u₁ = u₂) (C m : ℝ) (t : T) :
    C * Real.exp (inner ℝ (v₁ t) (matrixExponentialMomentInverse v₁ 0)) +
      m ^ 2 * inner ℝ (v₁ t) ((matrixExponentialHessian v₁ 0).inverse u₁) =
    C * Real.exp (inner ℝ (v₂ t) (matrixExponentialMomentInverse v₂ 0)) +
      m ^ 2 * inner ℝ (v₂ t) ((matrixExponentialHessian v₂ 0).inverse u₂) := by
  subst hv; subst hu; rfl

/-- Zero-`Classical.choose` algebraic reindexing of a tagged physical mean menu's reading. -/
theorem native_angular_menu_point_reading_algebraic
    {T : Type*} [Fintype T] {m_cnt : ℕ} (index : Fin m_cnt ≃ T)
    {dim : ℕ} (H : T → StrongDual ℝ Fibre) (Qcol : Fin m_cnt → StrongDual ℝ Fibre)
    (Qint : Fin m_cnt → ℝ) (v₀ v_read : T → CriticalEmbedding.E dim)
    (u₀ u_read : CriticalEmbedding.E dim) (C mask : ℝ) (rhs : Fibre → ℝ)
    (P : Fibre → Prop)
    (hv : v₀ = v_read) (hu : u₀ = u_read)
    (hQcol : ∀ j, Qcol j = H (index j))
    (h1 : ∀ j, Qint j =
      C * Real.exp (inner ℝ (v₀ (index j)) (matrixExponentialMomentInverse v₀ 0)) +
      mask ^ 2 * inner ℝ (v₀ (index j)) ((matrixExponentialHessian v₀ 0).inverse u₀))
    (h2 : ∀ v, P v → (∑ j : Fin m_cnt, Qint j • Qcol j) v = rhs v) :
    let intensity := fun t : T =>
      C * ((1 : ℝ) ^ 2 * Real.exp (inner ℝ (v_read t) (matrixExponentialMomentInverse v_read 0))) +
      mask ^ 2 * inner ℝ (v_read t) ((matrixExponentialHessian v_read 0).inverse u_read)
    (∀ j, Qint j = intensity (index j)) ∧
    ∀ v, P v → (∑ t : T, intensity t • H t) v = rhs v := by
  intro intensity
  have eq (j : Fin m_cnt) : Qint j = intensity (index j) := by
    refine (h1 j).trans ?_
    refine (native_mean_intensity_formula_congr hv hu C mask (index j)).trans ?_
    dsimp only [intensity]
    rw [one_pow, one_mul]
  refine ⟨eq, ?_⟩
  have sumRead : (∑ j : Fin m_cnt, Qint j • Qcol j) = ∑ t : T, intensity t • H t :=
    sum_reindex_smul index Qint intensity Qcol H eq hQcol
  intro v hvP
  rw [← sumRead]
  exact h2 v hvP

theorem native_angular_menu_point_reading {T : Type*} [Fintype T] [Nonempty T]
    {O : Set Model} (onD : O ⊆ N.domain) {y : Model} {dim : ℕ}
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (H : Model → T → StrongDual ℝ Fibre) (mask : Model → ℝ)
    {B : T → Type*} [∀ t, MeasurableSpace (B t)]
    (localMenu : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), PhysicalMeanMenu N x (onD hx.1) (B t))
    (slot : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), Fin (localMenu x hx t).count)
    (x : Model) (C : ℝ)
    (ticket : ∃ hx : x ∈ O ∩ c.domain,
      (∀ t, H x t = (localMenu x hx t).column (slot x hx t)) ∧
      (∀ t, nativeMeanGraphRead N c model x (H x t) =
        ((c.fiberEquiv x hx.2).symm.trans model) (N.projectMean x (onD hx.1) (H x t))) ∧
      NativeTaggedMeanMenu N (onD hx.1) ((c.fiberEquiv x hx.2).symm.trans model) (localMenu x hx) (slot x hx)) :
    let vector := fun (z : Model) (t : T) => nativeMeanGraphRead N c model z (H z t)
    let read := nativeMeanGraphRead N c model
    let weight := nativeMeanOffset vector (fun _ => 1)
    let response := nativeMeanResponse vector mask read
    let intensity := fun (C' : ℝ) (z : Model) (t : T) => C' * weight t z + response t z (N.forcing z)
    let tagged := ticket.choose_spec.2.2
    let Q := tagged.choose
    let index := tagged.choose_spec.2.2.2.choose
    (∀ j, Q.intensity C (mask x) (N.forcing x) j = intensity C x (index j)) ∧
    ∀ v ∈ (N.row x).ker, (∑ t, intensity C x t • H x t) v = (mask x) ^ 2 * N.forcing x v := by
  intro vector read weight response intensity tagged Q index
  have applied := NativeTaggedMeanMenu.intensity_and_reading N tagged C (mask x) (N.forcing x)
  have hv : (fun t => ((c.fiberEquiv x ticket.choose.2).symm.trans model)
      (N.projectMean x (onD ticket.choose.1) ((localMenu x ticket.choose t).column (slot x ticket.choose t)))) =
      vector x := by
    funext t
    rw [← ticket.choose_spec.1 t, ← ticket.choose_spec.2.1 t]
  have hu : ((c.fiberEquiv x ticket.choose.2).symm.trans model)
      (N.projectMean x (onD ticket.choose.1) (N.forcing x)) = read x (N.forcing x) :=
    (nativeMeanGraphRead_same N c model x (onD ticket.choose.1) ticket.choose.2 (N.forcing x)).symm
  have hQcol (j : Fin Q.count) : Q.column j = H x (index j) :=
    (tagged.choose_spec.2.2.2.choose_spec.2.2.2.1 j).trans (ticket.choose_spec.1 (index j)).symm
  have hcore := native_angular_menu_point_reading_algebraic index (H x) Q.column
    (Q.intensity C (mask x) (N.forcing x))
    (fun t => ((c.fiberEquiv x ticket.choose.2).symm.trans model)
      (N.projectMean x (onD ticket.choose.1) ((localMenu x ticket.choose t).column (slot x ticket.choose t))))
    (vector x)
    (((c.fiberEquiv x ticket.choose.2).symm.trans model)
      (N.projectMean x (onD ticket.choose.1) (N.forcing x)))
    (read x (N.forcing x))
    C (mask x) (fun v => (mask x) ^ 2 * N.forcing x v) (fun v => v ∈ (N.row x).ker)
    hv hu hQcol applied.1 (fun v hvker => by
      change Q.fullMean (Q.intensity C (mask x) (N.forcing x)) v = _
      exact applied.2 v hvker)
  have hint (t : T) :
      C * ((1 : ℝ) ^ 2 * Real.exp (inner ℝ (vector x t) (matrixExponentialMomentInverse (vector x) 0))) +
        (mask x) ^ 2 * inner ℝ (vector x t) ((matrixExponentialHessian (vector x) 0).inverse (read x (N.forcing x))) =
      intensity C x t := by
    simp only [intensity, weight, response, nativeMeanOffset, nativeMeanResponse_apply]
  refine ⟨fun j => (hcore.1 j).trans (hint (index j)), ?_⟩
  have hsum : (∑ t : T,
      (C * ((1 : ℝ) ^ 2 * Real.exp (inner ℝ (vector x t) (matrixExponentialMomentInverse (vector x) 0))) +
        (mask x) ^ 2 * inner ℝ (vector x t) ((matrixExponentialHessian (vector x) 0).inverse (read x (N.forcing x)))) •
        H x t) = ∑ t : T, intensity C x t • H x t :=
    Finset.sum_congr rfl fun t _ => congrArg (· • H x t) (hint t)
  intro v hvker
  rw [← hsum]
  exact hcore.2 v hvker

/-- The smooth position in the original normal frame realizes the part of the
forcing left by the funded angular columns. All derivatives are taken on the
same open window as those columns. -/
theorem native_spatial_remainder_normal_position
    (W : Set Model) (opened : IsOpen W) (inside : W ⊆ N.domain)
    (H : Model → StrongDual ℝ Fibre) (smoothH : ContDiffOn ℝ ∞ H W)
    (recovered : ∀ x ∈ W, ∀ q : Fibre,
      metricRowCoefficient (N.metric x) (N.row x) (N.forcing x - H x) (N.row x q) +
        H x q = N.forcing x q) :
    let rem := fun x => N.forcing x - H x
    let coeff := fun x => (-1/2 : ℝ) • metricRowCoefficient (N.metric x) (N.row x) (rem x)
    let position := fun x => N.frame x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm (coeff x))
    let Fc := Fbar ∘ (ep.symm : Model → M)
    ContDiffOn ℝ ∞ coeff W ∧ ContDiffOn ℝ ∞ position W ∧
    (∀ x ∈ W, position x ∈ (LinearMap.range (fderiv ℝ Fc x).toLinearMap)ᗮ) ∧
    (∀ K : Set Model, IsCompact K → K ⊆ W → ∀ J : ℕ, ∃ P ≥ (0 : ℝ),
      ∀ j ≤ J, ∀ x ∈ K, ‖iteratedFDeriv ℝ j position x‖ ≤ P ∧
        ‖iteratedFDeriv ℝ j (fderiv ℝ position) x‖ ≤ P) ∧
    ∀ x ∈ W, ContDiffAt ℝ 2 Fc x → ∀ u v : Model,
      let q := N.stress.symm (symmetricSquareProduct Model u v)
      scale⁻¹ * (inner ℝ (fderiv ℝ Fc x u) (fderiv ℝ position x v) +
        inner ℝ (fderiv ℝ position x u) (fderiv ℝ Fc x v)) + H x q = N.forcing x q := by
  intro rem coeff position Fc
  have smoothRem : ContDiffOn ℝ ∞ rem W := (N.forcingSmooth.mono inside).sub smoothH
  have right : ContDiffOn ℝ ∞ (fun x => metricRowRightInverse (N.metric x) (N.row x)) N.domain :=
    (contMDiffOn_metricRowRightInverse N.metric N.row N.metricSmooth.contMDiffOn N.rowSmooth.contMDiffOn
      N.positive N.onto).contDiffOn
  have sc : ContDiffOn ℝ ∞ coeff W := (smoothRem.clm_comp (right.mono inside)).const_smul (-1/2 : ℝ)
  let sharp := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have sp : ContDiffOn ℝ ∞ position W :=
    (N.frameSmooth.mono inside).clm_apply (sharp.contDiff.comp_contDiffOn sc)
  have normal (x : Model) (hx : x ∈ W) :
      position x ∈ (LinearMap.range (fderiv ℝ Fc x).toLinearMap)ᗮ := N.normal x (inside hx) _
  refine ⟨sc,sp,normal,?_,?_⟩
  · intro K compact sub J
    obtain ⟨P,hP,paid⟩ := CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
      (fun _ : Unit => K) (fun _ => compact) (fun _ => position)
      (fun _ x hx => sp.contDiffAt (opened.mem_nhds (sub hx))) 0 (J+1)
    refine ⟨P,hP,?_⟩
    intro j hj x hx
    constructor
    · simpa only [Nat.add_zero] using paid () j (by omega) x hx
    · rw [norm_iteratedFDeriv_fderiv]
      simpa only [Nat.add_zero] using paid () (j+1) (by omega) x hx
  · intro x hx regular u v q
    let B2 := fderiv ℝ (fderiv ℝ Fc) x u v
    let II := (LinearMap.range (fderiv ℝ Fc x).toLinearMap)ᗮ.starProjection B2
    have nearNormal : ∀ᶠ z in 𝓝 x, position z ∈ (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ := by
      filter_upwards [opened.mem_nhds hx] with z hz
      exact normal z hz
    have mixed := CriticalEmbedding.Installation.NormalStrain.mixed_terms_hessian Fc position x u v
      regular ((sp.contDiffAt (opened.mem_nhds hx)).differentiableAt (by simp)) nearNormal
    have swap : inner ℝ B2 (position x) = inner ℝ II (position x) := by
      have eq := Submodule.starProjection_inner_eq_zero B2 (position x) (normal x hx)
      rwa [inner_sub_left,sub_eq_zero] at eq
    have pair : inner ℝ II (position x) = coeff x ((N.frame x).adjoint II) := by
      calc
        _ = inner ℝ ((N.frame x).adjoint II) ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm (coeff x)) :=
          ((N.frame x).adjoint_inner_left _ II).symm
        _ = _ := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
    have shape : N.row x q = scale⁻¹ • (N.frame x).adjoint II := N.shape x (inside hx) u v
    have scaled : scale⁻¹ * inner ℝ II (position x) = coeff x (N.row x q) := by
      rw [shape,map_smul,smul_eq_mul,pair]
    calc
      _ = (-2 : ℝ) * (scale⁻¹ * inner ℝ II (position x)) + H x q := by
        rw [mixed, show inner ℝ (fderiv ℝ (fderiv ℝ Fc) x u v) (position x) = _ from swap]
        ring
      _ = (-2 : ℝ) * coeff x (N.row x q) + H x q := by rw [scaled]
      _ = metricRowCoefficient (N.metric x) (N.row x) (rem x) (N.row x q) + H x q := by
        simp only [coeff,_root_.smul_apply,smul_eq_mul]
        ring
      _ = _ := recovered x hx q

#print axioms native_angular_menu_point_reading
#print axioms native_spatial_remainder_normal_position

end AngularPointReading

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
