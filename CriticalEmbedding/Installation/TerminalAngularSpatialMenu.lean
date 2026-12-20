import CriticalEmbedding.Installation.TerminalAngularPointReading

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

section AngularSpatialMenu

open CriticalEmbedding.NewBatch06
open scoped ComplexOrder MatrixOrder

variable {k : ℕ} {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {Fbar : M→CriticalEmbedding.E (criticalDim n)}
  {scale : ℝ} (N : NormalMeanChart Fibre k Fbar ep scale)

/-- Named (non-`let`) angular column integral for O(1) kernel pointer equality. -/
def nativeAngularColumn {T : Type*} {basis : Module.Basis (Fin n) ℝ Model}
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t)))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (x : Model) (t : T) : StrongDual ℝ Fibre :=
  ∫ θ : body t, (G t).unitColumn (x, offset t x + a • θ.val) ∂compactMaterialHaar (body t) (law t)

/-- Named (non-`let`) local fiber menu for O(1) kernel pointer equality. -/
def nativeAngularLocalMenu {T : Type*} {basis : Module.Basis (Fin n) ℝ Model}
    (O : Set Model) (onD : O ⊆ N.domain) (y : Model) {dim : ℕ}
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (x : Model) (hx : x ∈ O ∩ c.domain) (t : T) : PhysicalMeanMenu N x (onD hx.1) (body t) :=
  (G t).fiberMenu (μ := law t) (body t) (compact t) x (onD hx.1) (offset t x) a (maps t x hx.1)
    (fun _ => (1 : ℝ≥0)) continuous_const (fun _ => (1 : ℝ)) continuous_const
    (EuclideanSpace.equiv (Fin n) ℝ) ((c.fiberEquiv x hx.2).symm.trans model) 1

/-- Named (non-`let`) canonical slot index `0` on `nativeAngularLocalMenu`. -/
def nativeAngularSlot {T : Type*} {basis : Module.Basis (Fin n) ℝ Model}
    (O : Set Model) (onD : O ⊆ N.domain) (y : Model) {dim : ℕ}
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (x : Model) (hx : x ∈ O ∩ c.domain) (t : T) :
    Fin (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c model x hx t).count :=
  ⟨0, one_pos⟩

/-- Named (non-`let`) total Haar mass of each compact angular body. -/
def nativeAngularMass {T : Type*}
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) (t : T) : ℝ :=
  (compactMaterialHaar (body t) (law t)).real univ

private theorem spatial_step1_atCenter {T : Type*} {dim : ℕ}
    (vecY colY : T → CriticalEmbedding.E dim)
    (hEq : ∀ t, vecY t = colY t)
    (hStab : ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ V : T → CriticalEmbedding.E dim,
      (∀ t, ‖V t - colY t‖ ≤ ε) →
      (∀ x : CriticalEmbedding.E dim, ‖x‖ = 1 → ∃ t, r ≤ inner ℝ x (V t)) ∧
      closedBall 0 r ⊆ convexHull ℝ (range V)) :
    ∀ v : CriticalEmbedding.E dim, v ≠ 0 → ∃ t, 0 < inner ℝ (vecY t) v := by
  obtain ⟨ε, r₀, hε, hr₀, stable⟩ := hStab
  have unitMargin := (stable vecY (fun t => by rw [hEq t, sub_self, norm_zero]; exact hε.le)).1
  intro v nv
  have normPos := norm_pos_iff.mpr nv
  let u := ‖v‖⁻¹ • v
  have unit : ‖u‖ = 1 := by simp [u, norm_smul, normPos.ne']
  obtain ⟨t, hit⟩ := unitMargin u unit
  refine ⟨t, ?_⟩
  have pos : 0 < ‖v‖⁻¹ * inner ℝ v (vecY t) := by
    simpa only [u, real_inner_smul_left] using hr₀.trans_le hit
  rw [real_inner_comm]
  by_contra! no
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) no)) pos

private theorem spatial_step2_price {T : Type*} [Fintype T]
    {O W : Set Model} (subO : W ⊆ O)
    (H : Model → T → StrongDual ℝ Fibre) (mass : T → ℝ) (hmass : ∀ t, 0 ≤ mass t)
    (hjet : ∀ t (K : Set Model), IsCompact K → K ⊆ O → ∀ J : ℕ, ∃ C ≥ 0,
      ∀ k ≤ J, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun p => H p t) x‖ ≤ C * mass t) :
    ∀ K : Set Model, IsCompact K → K ⊆ W → ∀ J : ℕ, ∃ C ≥ 0, ∀ t, ∀ k ≤ J, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (fun p => H p t) x‖ ≤ C * mass t := by
  intro K compactK inK J
  choose C nonneg bound using fun t : T => hjet t K compactK (inK.trans subO) J
  refine ⟨∑ t, C t, Finset.sum_nonneg (fun t _ => nonneg t), ?_⟩
  intro t k hk x hx
  exact (bound t k hk x hx).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ t)) (hmass t))

private theorem spatial_step3_tagged {T : Type*} [Fintype T] [Nonempty T]
    {O : Set Model} (onD : O ⊆ N.domain) {y : Model} {dim : ℕ}
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (H : Model → T → StrongDual ℝ Fibre)
    {B : T → Type*} [∀ t, MeasurableSpace (B t)]
    (localMenu : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), PhysicalMeanMenu N x (onD hx.1) (B t))
    (slot : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), Fin (localMenu x hx t).count)
    {x : Model} (innerU : x ∈ O ∩ c.domain)
    (same : ∀ t, H x t = (localMenu x innerU t).column (slot x innerU t))
    (hsign : ∀ v : CriticalEmbedding.E dim, v ≠ 0 → ∃ t, 0 < inner ℝ (nativeMeanGraphRead N c model x (H x t)) v) :
    ∃ hx : x ∈ O ∩ c.domain,
      (∀ t, H x t = (localMenu x hx t).column (slot x hx t)) ∧
      (∀ t, nativeMeanGraphRead N c model x (H x t) =
        ((c.fiberEquiv x hx.2).symm.trans model) (N.projectMean x (onD hx.1) (H x t))) ∧
      NativeTaggedMeanMenu N (onD hx.1) ((c.fiberEquiv x hx.2).symm.trans model)
        (localMenu x hx) (slot x hx) := by
  have read (t : T) : nativeMeanGraphRead N c model x (H x t) =
      ((c.fiberEquiv x innerU.2).symm.trans model) (N.projectMean x (onD innerU.1) (H x t)) :=
    nativeMeanGraphRead_same N c model x (onD innerU.1) innerU.2 (H x t)
  refine ⟨innerU, same, read, native_tagged_menu_of_signed_columns N (onD innerU.1)
    ((c.fiberEquiv x innerU.2).symm.trans model) (localMenu x innerU) (slot x innerU) ?_⟩
  intro v nv
  obtain ⟨t, hit⟩ := hsign v nv
  refine ⟨t, ?_⟩
  rw [real_inner_comm, ← same t, ← read t]
  exact hit

private theorem spatial_step4_assemble {T : Type*} [Fintype T] [Nonempty T]
    (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ}
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (H : Model → T → StrongDual ℝ Fibre) (mass : T → ℝ) (hmass : ∀ t, 0 ≤ mass t)
    {B : T → Type*} [∀ t, MeasurableSpace (B t)]
    (localMenu : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), PhysicalMeanMenu N x (onD hx.1) (B t))
    (slot : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), Fin (localMenu x hx t).count)
    (hSmoothH : ∀ t, ContDiffOn ℝ ∞ (fun x => H x t) O)
    (hColEq : ∀ x (hx : x ∈ O ∩ c.domain) t, H x t = (localMenu x hx t).column (slot x hx t))
    (hJet : ∀ t (K : Set Model), IsCompact K → K ⊆ O → ∀ J : ℕ, ∃ C ≥ 0,
      ∀ k ≤ J, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun p => H p t) x‖ ≤ C * mass t)
    (atCenter : ∀ v : CriticalEmbedding.E dim, v ≠ 0 → ∃ t, 0 < inner ℝ (nativeMeanGraphRead N c model y (H y t)) v) :
    ∃ W : Set Model, IsOpen W ∧ y ∈ W ∧ W ⊆ O ∩ c.domain ∧ ∃ r > 0,
      (∀ t, ContDiffOn ℝ ∞ (fun x => H x t) W ∧ ContDiffOn ℝ ∞ (fun x => nativeMeanGraphRead N c model x (H x t)) W) ∧
      (∀ x ∈ W, ∀ v : CriticalEmbedding.E dim, ‖v‖ = 1 → ∃ t, r ≤ inner ℝ (nativeMeanGraphRead N c model x (H x t)) v) ∧
      (∀ x ∈ W, closedBall 0 r ⊆ convexHull ℝ (range (fun t => nativeMeanGraphRead N c model x (H x t)))) ∧
      (∀ K : Set Model, IsCompact K → K ⊆ W → ∀ J : ℕ, ∃ C ≥ 0, ∀ t, ∀ k ≤ J, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun p => H p t) x‖ ≤ C * mass t) ∧
      ∀ x ∈ W, ∃ hx : x ∈ O ∩ c.domain,
        (∀ t, H x t = (localMenu x hx t).column (slot x hx t)) ∧
        (∀ t, nativeMeanGraphRead N c model x (H x t) =
          ((c.fiberEquiv x hx.2).symm.trans model) (N.projectMean x (onD hx.1) (H x t))) ∧
        NativeTaggedMeanMenu N (onD hx.1) ((c.fiberEquiv x hx.2).symm.trans model)
          (localMenu x hx) (slot x hx) := by
  have smoothV := nativeMeanGraphColumns_smooth N c model O id contDiffOn_id onD H hSmoothH
  obtain ⟨W, wOpen, here, sub, r, rpos, margin, hHull, sign⟩ := exists_nativeMean_signed_window
    (O ∩ c.domain) (op.inter c.isOpen_domain) (fun x t => nativeMeanGraphRead N c model x (H x t))
    (fun t => (smoothV t).mono inter_subset_left) y ⟨hy, c.center_mem⟩ atCenter
  refine ⟨W, wOpen, here, sub, r, rpos,
    fun t => ⟨(hSmoothH t).mono (sub.trans inter_subset_left), (smoothV t).mono (sub.trans inter_subset_left)⟩,
    margin, hHull,
    spatial_step2_price (sub.trans inter_subset_left) H mass hmass hJet,
    fun x hx => spatial_step3_tagged N onD c model H localMenu slot (sub hx) (hColEq x (sub hx)) (sign x hx)⟩

theorem native_angular_menu_spatial {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O:Set Model) (op:IsOpen O) (onD:O⊆N.domain)
    (y:Model) (hy:y∈O) {dim:ℕ} (frame:(N.row y).ker≃L[ℝ]CriticalEmbedding.E dim)
    (d : T→ℕ) (body : ∀ t,Set (NativeMarkSource 96 (d t)))
    (law : ∀ t,Measure (NativeMarkSource 96 (d t))) [∀ t,(law t).IsAddHaarMeasure]
    (compact : ∀ t,IsCompact (body t)) (positive : ∀ t,0<law t (body t))
    {ξ : ∀ t,Model×NativeMarkSource 96 (d t)→StrongDual ℝ Model}
    {anchor : ∀ t,Model×NativeMarkSource 96 (d t)}
    (G : ∀ t,NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t,Model→NativeMarkSource 96 (d t)) (a:ℝ)
    (reg : ∀ t,ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x∈O → MapsTo (fun θ=>(x,offset t x+a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker,(v:Fibre)≠0 → ∃ t,∀ θ∈body t,
      let p := (y,offset t y+a • θ)
      0<mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆O∩c.domain ∧ ∃ r>0,
      (∀ t,ContDiffOn ℝ ∞ (fun x=>nativeAngularColumn N d body law G offset a x t) W ∧
        ContDiffOn ℝ ∞ (fun x=>nativeMeanGraphRead N c ((c.fiberEquiv y c.center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)) W) ∧
      (∀ x∈W,∀ v:CriticalEmbedding.E dim,‖v‖=1 → ∃ t,r ≤ inner ℝ
        (nativeMeanGraphRead N c ((c.fiberEquiv y c.center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)) v) ∧
      (∀ x∈W,closedBall 0 r⊆convexHull ℝ (range (fun t =>
        nativeMeanGraphRead N c ((c.fiberEquiv y c.center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)))) ∧
      (∀ K:Set Model,IsCompact K → K⊆W → ∀ J:ℕ,∃ C≥0,∀ t,∀ k≤J,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun p=>nativeAngularColumn N d body law G offset a p t) x‖≤
          C*nativeAngularMass d body law t) ∧
      ∀ x∈W,∃ hx:x∈O∩c.domain,
        (∀ t,nativeAngularColumn N d body law G offset a x t=
          (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c
            ((c.fiberEquiv y c.center_mem).trans frame) x hx t).column
            (nativeAngularSlot N O onD y d body law compact G offset a maps c
              ((c.fiberEquiv y c.center_mem).trans frame) x hx t)) ∧
        (∀ t,nativeMeanGraphRead N c ((c.fiberEquiv y c.center_mem).trans frame) x
            (nativeAngularColumn N d body law G offset a x t)=
          ((c.fiberEquiv x hx.2).symm.trans ((c.fiberEquiv y c.center_mem).trans frame))
            (N.projectMean x (onD hx.1) (nativeAngularColumn N d body law G offset a x t))) ∧
        NativeTaggedMeanMenu N (onD hx.1)
          ((c.fiberEquiv x hx.2).symm.trans ((c.fiberEquiv y c.center_mem).trans frame))
          (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c
            ((c.fiberEquiv y c.center_mem).trans frame) x hx)
          (nativeAngularSlot N O onD y d body law compact G offset a maps c
            ((c.fiberEquiv y c.center_mem).trans frame) x hx) := by
  let model := (c.fiberEquiv y c.center_mem).trans frame
  have seed := native_angular_columns_positive_span N (onD hy) frame d body law compact positive G
    (fun t => offset t y) a (fun t => maps t y hy) signed
  have source (t : T) := native_fixed_body_spatial_column N (G t) (body t) (compact t) (law t)
    O op onD (offset t) a (reg t) (maps t)
  have hCenterEq (t : T) :
      nativeMeanGraphRead N c model y (nativeAngularColumn N d body law G offset a y t) =
        frame (N.projectMean y (onD hy)
          (((G t).fiberMenu (μ := law t) (body t) (compact t) y (onD hy) (offset t y) a
            (maps t y hy) (fun _ => (1 : ℝ≥0)) continuous_const (fun _ => (1 : ℝ)) continuous_const
            (EuclideanSpace.equiv (Fin n) ℝ) frame 1).column ⟨0, one_pos⟩)) := by
    rw [nativeMeanGraphRead_same N c model y (onD hy) c.center_mem]
    have hyt : nativeAngularColumn N d body law G offset a y t =
        ((G t).fiberMenu (μ := law t) (body t) (compact t) y (onD hy) (offset t y) a
          (maps t y hy) (fun _ => (1 : ℝ≥0)) continuous_const (fun _ => (1 : ℝ)) continuous_const
          (EuclideanSpace.equiv (Fin n) ℝ) frame 1).column ⟨0, one_pos⟩ := (source t).2.1 y hy frame
    rw [hyt]
    exact congrArg frame ((c.fiberEquiv y c.center_mem).apply_symm_apply _)
  have atCenter := spatial_step1_atCenter _ _ hCenterEq seed.2.2.1
  exact spatial_step4_assemble N O op onD y hy c model
    (nativeAngularColumn N d body law G offset a) (nativeAngularMass d body law) (fun _ => measureReal_nonneg)
    (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c model)
    (nativeAngularSlot N O onD y d body law compact G offset a maps c model)
    (fun t => (source t).1)
    (fun x hx t => (source t).2.1 x hx.1 ((c.fiberEquiv x hx.2).symm.trans model))
    (fun t => (source t).2.2) atCenter

#print axioms native_angular_menu_spatial

end AngularSpatialMenu

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
