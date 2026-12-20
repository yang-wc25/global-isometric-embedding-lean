import CriticalEmbedding.Installation.TerminalAngularSpatialMenu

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

section AngularEnergy

open CriticalEmbedding.NewBatch06
open scoped ComplexOrder MatrixOrder

variable {k : ℕ} {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {Fbar : M→CriticalEmbedding.E (criticalDim n)}
  {scale : ℝ} (N : NormalMeanChart Fibre k Fbar ep scale)

/-- Named kernel atlas chart at `(y, hy)` avoiding `let-to-have` blowup. -/
def nativeAngularRoomChart (y : Model) (hy : y ∈ N.domain) :
    KernelAtlasChart N.row (N.row y).ker y :=
  (PrimaryGaussianTransport.exists_native_kernel_graph N y hy).choose

/-- Named spatial intensity formula avoiding repeated `nativeMeanOffset`/`nativeMeanResponse` DAG copies. -/
def nativeAngularIntensity {T : Type*} {y : Model} {dim : ℕ}
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (H : Model → T → StrongDual ℝ Fibre) (mask : Model → ℝ)
    (C : ℝ) (x : Model) (t : T) : ℝ :=
  C * nativeMeanOffset (fun z s => nativeMeanGraphRead N c model z (H z s)) (fun _ => 1) t x +
    nativeMeanResponse (fun z s => nativeMeanGraphRead N c model z (H z s)) mask
      (nativeMeanGraphRead N c model) t x (N.forcing x)

attribute [local irreducible] nativeAngularColumn nativeAngularLocalMenu nativeAngularSlot nativeAngularMass
  compactMaterialHaar NativeAngularField.unitColumn nativeMeanGraphRead nativeMeanResponse
  PhysicalMeanMenu.fullMean PhysicalMeanMenu.intensity

theorem native_angular_menu_forcing_of_spatial {T : Type*} [Fintype T] [Nonempty T]
    {O : Set Model} (onD : O ⊆ N.domain) (y : Model) {dim : ℕ}
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (H : Model → T → StrongDual ℝ Fibre) (mass : T → ℝ)
    (mask : Model → ℝ) (maskReg : ContDiffOn ℝ ∞ mask O)
    {B : T → Type*} [∀ t, MeasurableSpace (B t)]
    (localMenu : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), PhysicalMeanMenu N x (onD hx.1) (B t))
    (slot : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), Fin (localMenu x hx t).count)
    (spatial :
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
          NativeTaggedMeanMenu N (onD hx.1) ((c.fiberEquiv x hx.2).symm.trans model) (localMenu x hx) (slot x hx)) :
    ((∀ t,
        ContDiffOn ℝ ∞ (nativeMeanOffset (fun z s => nativeMeanGraphRead N c model z (H z s)) (fun _ => 1) t)
          spatial.choose ∧
        ContDiffOn ℝ ∞ (nativeMeanResponse (fun z s => nativeMeanGraphRead N c model z (H z s)) mask
          (nativeMeanGraphRead N c model) t) spatial.choose ∧
        ∀ C, ContDiffOn ℝ ∞ (fun x => nativeAngularIntensity N c model H mask C x t) spatial.choose) ∧
      ∀ x (hx : x ∈ spatial.choose) (C : ℝ),
        (∀ j,
          (spatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2 x hx).choose_spec.2.2.choose.intensity
            C (mask x) (N.forcing x) j =
          nativeAngularIntensity N c model H mask C x
            ((spatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2 x hx).choose_spec.2.2.choose_spec.2.2.2.choose j)) ∧
        ∀ v ∈ (N.row x).ker,
          (∑ t, nativeAngularIntensity N c model H mask C x t • H x t) v =
          (mask x) ^ 2 * N.forcing x v) ∧
    (∃ R : NativeSiteForcing N T y mask,
      R.window = spatial.choose ∧ R.column = H ∧
      R.intensity = nativeAngularIntensity N c model H mask) := by
  let patch := spatial.choose
  let menus := spatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2
  let vector := fun (x : Model) (t : T) => nativeMeanGraphRead N c model x (H x t)
  let read := nativeMeanGraphRead N c model
  let weight := nativeMeanOffset vector (fun _ => 1)
  let response := nativeMeanResponse vector mask read
  let intensity := nativeAngularIntensity N c model H mask
  let subPatch := spatial.choose_spec.2.2.1
  let radius := spatial.choose_spec.2.2.2
  let covered := radius.choose_spec.2
  have forcing :
      (∀ t, ContDiffOn ℝ ∞ (weight t) patch ∧ ContDiffOn ℝ ∞ (response t) patch ∧
        ∀ C, ContDiffOn ℝ ∞ (fun x => intensity C x t) patch) ∧
      ∀ x (hx : x ∈ patch) (C : ℝ),
        (∀ j, (menus x hx).choose_spec.2.2.choose.intensity C (mask x) (N.forcing x) j =
          intensity C x ((menus x hx).choose_spec.2.2.choose_spec.2.2.2.choose j)) ∧
        ∀ v ∈ (N.row x).ker, (∑ t, intensity C x t • H x t) v = (mask x) ^ 2 * N.forcing x v := by
    have subO : patch ⊆ O := subPatch.trans inter_subset_left
    have sign (x : Model) (hx : x ∈ patch) (u : CriticalEmbedding.E dim) (nu : u ≠ 0) :
        ∃ t, 0 < inner ℝ (vector x t) u := by
      have hn := norm_pos_iff.mpr nu
      let v := ‖u‖⁻¹ • u
      have unit : ‖v‖ = 1 := by simp [v, norm_smul, hn.ne']
      obtain ⟨t, hit⟩ := covered.2.1 x hx v unit
      refine ⟨t, ?_⟩
      have pos : 0 < ‖u‖⁻¹ * inner ℝ (vector x t) u := by
        simpa only [v, real_inner_smul_right] using radius.choose_spec.1.trans_le hit
      by_contra! no
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg u)) no)) pos
    refine ⟨?_, fun x hx C => native_angular_menu_point_reading N onD c model H mask localMenu slot x C (menus x hx)⟩
    intro t
    have sw := nativeMeanOffset_smoothOn patch spatial.choose_spec.1 vector (fun _ => 1)
      (fun j => (covered.1 j).2) contDiffOn_const sign t
    have sr := nativeMeanResponse_smoothOn patch spatial.choose_spec.1 vector mask read
      (fun j => (covered.1 j).2) (maskReg.mono subO)
      ((nativeMeanGraphRead_smooth N c model).mono (subO.trans onD)) sign t
    exact ⟨sw, sr, fun C => (contDiffOn_const.mul sw).add
      (sr.clm_apply (N.forcingSmooth.mono (subO.trans onD)))⟩
  have positiveAt := native_positive_spatial_intensity_near spatial.choose_spec.1 spatial.choose_spec.2.1
    (weight := weight) (offset := fun t x => response t x (N.forcing x))
    (fun t C => (forcing.1 t).2.2 C)
    (fun t z => by simp only [weight, nativeMeanOffset, one_pow, one_mul, Real.exp_pos])
    (Reading := fun _ _ _ => True) (fun _ _ _ => trivial)
  let rows : NativeSiteForcing N T y mask :=
    { window := patch
      opened := spatial.choose_spec.1
      center := spatial.choose_spec.2.1
      column := H
      intensity := intensity
      column_smooth := fun t => (covered.1 t).1
      intensity_smooth := fun C t => (forcing.1 t).2.2 C
      reading := fun x hx C => (forcing.2 x hx C).2
      positive := by
        obtain ⟨C₀, pc, W, wOpen, here, sub, paid⟩ := positiveAt
        exact ⟨C₀, pc, W, wOpen, here, sub, fun C hc => ⟨(paid C hc).1, (paid C hc).2.2⟩⟩ }
  exact ⟨forcing, ⟨rows, rfl, rfl, rfl⟩⟩

/-- Explicit `theorem` (not `abbrev`, eliminating `Prop`-`abbrev` `let-to-have`/type-inference blowup)
combining seed span, spatial patch, and forcing/intensity receipts on a room. -/
theorem native_angular_menu_on_room {T : Type*} [Fintype T] [Nonempty T]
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
    (mask:Model→ℝ) (maskReg:ContDiffOn ℝ ∞ mask O)
    (signed : ∀ v : (N.row y).ker,(v:Fibre)≠0 → ∃ t,∀ θ∈body t,
      let p := (y,offset t y+a • θ)
      0<mixedStressCovector N.stress (ξ t p) (ξ t p) v) :
    (let menu := fun t => (G t).fiberMenu (μ := law t) (body t) (compact t) y (onD hy) (offset t y) a
        (maps t y hy) (fun _ => (1 : ℝ≥0)) continuous_const (fun _ => (1 : ℝ)) continuous_const
        (EuclideanSpace.equiv (Fin n) ℝ) frame 1
      let z := fun t => (⟨0, one_pos⟩ : Fin (menu t).count)
      let column := fun t => frame (N.projectMean y (onD hy) ((menu t).column (z t)))
      (∀ t, (menu t).law (z t) = compactMaterialHaar (body t) (law t)) ∧
      (∀ t (θ : body t), let p := (y, offset t y + a • θ.val)
        (menu t).mark (z t) θ = N.complexColumnMark y (ξ t p) ((G t).right p 0) ((G t).right p 1)
          (nativeGaussianMass (markHessianForm ((G t).hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
      (∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ V : T → CriticalEmbedding.E dim, (∀ t, ‖V t - column t‖ ≤ ε) →
        (∀ x : CriticalEmbedding.E dim, ‖x‖ = 1 → ∃ t, r ≤ inner ℝ x (V t)) ∧
        closedBall 0 r ⊆ convexHull ℝ (range V)) ∧ NativeTaggedMeanMenu N (onD hy) frame menu z) ∧
    (∃ W : Set Model, IsOpen W ∧ y ∈ W ∧ W ⊆ O ∩ (nativeAngularRoomChart N y (onD hy)).domain ∧ ∃ r > 0,
      (∀ t, ContDiffOn ℝ ∞ (fun x => nativeAngularColumn N d body law G offset a x t) W ∧
        ContDiffOn ℝ ∞ (fun x => nativeMeanGraphRead N (nativeAngularRoomChart N y (onD hy))
          (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)) W) ∧
      (∀ x ∈ W, ∀ v : CriticalEmbedding.E dim, ‖v‖ = 1 → ∃ t, r ≤ inner ℝ
        (nativeMeanGraphRead N (nativeAngularRoomChart N y (onD hy))
          (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)) v) ∧
      (∀ x ∈ W, closedBall 0 r ⊆ convexHull ℝ (range (fun t =>
        nativeMeanGraphRead N (nativeAngularRoomChart N y (onD hy))
          (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)))) ∧
      (∀ K : Set Model, IsCompact K → K ⊆ W → ∀ J : ℕ, ∃ C ≥ 0, ∀ t, ∀ k ≤ J, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun p => nativeAngularColumn N d body law G offset a p t) x‖ ≤
          C * nativeAngularMass d body law t) ∧
      ∀ x ∈ W, ∃ hx : x ∈ O ∩ (nativeAngularRoomChart N y (onD hy)).domain,
        (∀ t, nativeAngularColumn N d body law G offset a x t =
          (nativeAngularLocalMenu N O onD y d body law compact G offset a maps (nativeAngularRoomChart N y (onD hy))
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) x hx t).column
            (nativeAngularSlot N O onD y d body law compact G offset a maps (nativeAngularRoomChart N y (onD hy))
              (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) x hx t)) ∧
        (∀ t, nativeMeanGraphRead N (nativeAngularRoomChart N y (onD hy))
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) x
            (nativeAngularColumn N d body law G offset a x t) =
          (((nativeAngularRoomChart N y (onD hy)).fiberEquiv x hx.2).symm.trans
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame))
            (N.projectMean x (onD hx.1) (nativeAngularColumn N d body law G offset a x t))) ∧
        NativeTaggedMeanMenu N (onD hx.1)
          (((nativeAngularRoomChart N y (onD hy)).fiberEquiv x hx.2).symm.trans
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame))
          (nativeAngularLocalMenu N O onD y d body law compact G offset a maps (nativeAngularRoomChart N y (onD hy))
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) x hx)
          (nativeAngularSlot N O onD y d body law compact G offset a maps (nativeAngularRoomChart N y (onD hy))
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) x hx)) ∧
    (((∀ t,
        ContDiffOn ℝ ∞ (nativeMeanOffset (fun z s => nativeMeanGraphRead N (nativeAngularRoomChart N y (onD hy))
          (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) z
          (nativeAngularColumn N d body law G offset a z s)) (fun _ => 1) t)
          (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed
            (nativeAngularRoomChart N y (onD hy))).choose ∧
        ContDiffOn ℝ ∞ (nativeMeanResponse (fun z s => nativeMeanGraphRead N (nativeAngularRoomChart N y (onD hy))
          (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame) z
          (nativeAngularColumn N d body law G offset a z s)) mask
          (nativeMeanGraphRead N (nativeAngularRoomChart N y (onD hy))
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame)) t)
          (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed
            (nativeAngularRoomChart N y (onD hy))).choose ∧
        ∀ C, ContDiffOn ℝ ∞ (fun x => nativeAngularIntensity N (nativeAngularRoomChart N y (onD hy))
          (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame)
          (nativeAngularColumn N d body law G offset a) mask C x t)
          (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed
            (nativeAngularRoomChart N y (onD hy))).choose) ∧
      ∀ x (hx : x ∈ (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed
          (nativeAngularRoomChart N y (onD hy))).choose) (C : ℝ),
        (∀ j,
          ((native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed
            (nativeAngularRoomChart N y (onD hy))).choose_spec.2.2.2.choose_spec.2.2.2.2.2 x hx).choose_spec.2.2.choose.intensity
            C (mask x) (N.forcing x) j =
          nativeAngularIntensity N (nativeAngularRoomChart N y (onD hy))
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame)
            (nativeAngularColumn N d body law G offset a) mask C x
            (((native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed
              (nativeAngularRoomChart N y (onD hy))).choose_spec.2.2.2.choose_spec.2.2.2.2.2 x hx).choose_spec.2.2.choose_spec.2.2.2.choose j)) ∧
        ∀ v ∈ (N.row x).ker,
          (∑ t, nativeAngularIntensity N (nativeAngularRoomChart N y (onD hy))
            (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame)
            (nativeAngularColumn N d body law G offset a) mask C x t •
            nativeAngularColumn N d body law G offset a x t) v =
          (mask x) ^ 2 * N.forcing x v) ∧
    (∃ R : NativeSiteForcing N T y mask,
      R.window = (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed
        (nativeAngularRoomChart N y (onD hy))).choose ∧
      R.column = nativeAngularColumn N d body law G offset a ∧
      R.intensity = nativeAngularIntensity N (nativeAngularRoomChart N y (onD hy))
        (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame)
        (nativeAngularColumn N d body law G offset a) mask)) :=
  ⟨native_angular_columns_positive_span N (onD hy) frame d body law compact positive G
      (fun t => offset t y) a (fun t => maps t y hy) signed,
    native_angular_menu_spatial N O op onD y hy frame d body law compact positive G
      offset a reg maps signed (nativeAngularRoomChart N y (onD hy)),
    native_angular_menu_forcing_of_spatial N onD y (nativeAngularRoomChart N y (onD hy))
      (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame)
      (nativeAngularColumn N d body law G offset a) (nativeAngularMass d body law) mask maskReg
      (nativeAngularLocalMenu N O onD y d body law compact G offset a maps (nativeAngularRoomChart N y (onD hy))
        (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame))
      (nativeAngularSlot N O onD y d body law compact G offset a maps (nativeAngularRoomChart N y (onD hy))
        (((nativeAngularRoomChart N y (onD hy)).fiberEquiv y (nativeAngularRoomChart N y (onD hy)).center_mem).trans frame))
      (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G
        offset a reg maps signed (nativeAngularRoomChart N y (onD hy)))⟩

#print axioms native_angular_menu_forcing_of_spatial
#print axioms native_angular_menu_on_room

end AngularEnergy

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
