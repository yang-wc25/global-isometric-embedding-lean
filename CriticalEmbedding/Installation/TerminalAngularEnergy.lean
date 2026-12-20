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
def nativeAngularIntensity {T : Type*} [Fintype T] {y : Model} {dim : ℕ}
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

/-- Flat zero-`spatial.choose` forcing/intensity builder on an explicit open patch `W`:
eliminates 6-deep nested `Classical.choose` kernel `isDefEq` blowup. -/
theorem native_angular_menu_forcing_of_patch {T : Type*} [Fintype T] [Nonempty T]
    {O : Set Model} (onD : O ⊆ N.domain) (y : Model) {dim : ℕ}
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (H : Model → T → StrongDual ℝ Fibre)
    (mask : Model → ℝ) (maskReg : ContDiffOn ℝ ∞ mask O)
    {B : T → Type*} [∀ t, MeasurableSpace (B t)]
    (localMenu : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), PhysicalMeanMenu N x (onD hx.1) (B t))
    (slot : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), Fin (localMenu x hx t).count)
    (W : Set Model) (wOpen : IsOpen W) (hyW : y ∈ W) (subW : W ⊆ O ∩ c.domain)
    (r : ℝ) (rpos : 0 < r)
    (hSmooth : ∀ t, ContDiffOn ℝ ∞ (fun x => H x t) W ∧
      ContDiffOn ℝ ∞ (fun x => nativeMeanGraphRead N c model x (H x t)) W)
    (hMargin : ∀ x ∈ W, ∀ v : CriticalEmbedding.E dim, ‖v‖ = 1 →
      ∃ t, r ≤ inner ℝ (nativeMeanGraphRead N c model x (H x t)) v)
    (hMenus : ∀ x ∈ W, ∃ hx : x ∈ O ∩ c.domain,
      (∀ t, H x t = (localMenu x hx t).column (slot x hx t)) ∧
      (∀ t, nativeMeanGraphRead N c model x (H x t) =
        ((c.fiberEquiv x hx.2).symm.trans model) (N.projectMean x (onD hx.1) (H x t))) ∧
      NativeTaggedMeanMenu N (onD hx.1) ((c.fiberEquiv x hx.2).symm.trans model) (localMenu x hx) (slot x hx)) :
    ((∀ t,
        ContDiffOn ℝ ∞ (nativeMeanOffset (fun z s => nativeMeanGraphRead N c model z (H z s)) (fun _ => 1) t) W ∧
        ContDiffOn ℝ ∞ (nativeMeanResponse (fun z s => nativeMeanGraphRead N c model z (H z s)) mask
          (nativeMeanGraphRead N c model) t) W ∧
        ∀ C, ContDiffOn ℝ ∞ (fun x => nativeAngularIntensity N c model H mask C x t) W) ∧
      ∀ x (hx : x ∈ W) (C : ℝ),
        (∀ j,
          (hMenus x hx).choose_spec.2.2.choose.intensity C (mask x) (N.forcing x) j =
          nativeAngularIntensity N c model H mask C x
            ((hMenus x hx).choose_spec.2.2.choose_spec.2.2.2.choose j)) ∧
        ∀ v ∈ (N.row x).ker,
          (∑ t, nativeAngularIntensity N c model H mask C x t • H x t) v =
          (mask x) ^ 2 * N.forcing x v) ∧
    (∃ R : NativeSiteForcing N T y mask,
      R.window = W ∧ R.column = H ∧
      R.intensity = nativeAngularIntensity N c model H mask) := by
  let vector := fun (x : Model) (t : T) => nativeMeanGraphRead N c model x (H x t)
  let read := nativeMeanGraphRead N c model
  let weight := nativeMeanOffset vector (fun _ => 1)
  let response := nativeMeanResponse vector mask read
  let intensity := nativeAngularIntensity N c model H mask
  have forcing :
      (∀ t, ContDiffOn ℝ ∞ (weight t) W ∧ ContDiffOn ℝ ∞ (response t) W ∧
        ∀ C, ContDiffOn ℝ ∞ (fun x => intensity C x t) W) ∧
      ∀ x (hx : x ∈ W) (C : ℝ),
        (∀ j, (hMenus x hx).choose_spec.2.2.choose.intensity C (mask x) (N.forcing x) j =
          intensity C x ((hMenus x hx).choose_spec.2.2.choose_spec.2.2.2.choose j)) ∧
        ∀ v ∈ (N.row x).ker, (∑ t, intensity C x t • H x t) v = (mask x) ^ 2 * N.forcing x v := by
    have subO : W ⊆ O := subW.trans inter_subset_left
    have sign (x : Model) (hx : x ∈ W) (u : CriticalEmbedding.E dim) (nu : u ≠ 0) :
        ∃ t, 0 < inner ℝ (vector x t) u := by
      have hn := norm_pos_iff.mpr nu
      let v := ‖u‖⁻¹ • u
      have unit : ‖v‖ = 1 := by simp [v, norm_smul, hn.ne']
      obtain ⟨t, hit⟩ := hMargin x hx v unit
      refine ⟨t, ?_⟩
      have pos : 0 < ‖u‖⁻¹ * inner ℝ (vector x t) u := by
        simpa only [v, real_inner_smul_right] using rpos.trans_le hit
      by_contra! no
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg u)) no)) pos
    refine ⟨?_, fun x hx C => native_angular_menu_point_reading N onD c model H mask localMenu slot x C (hMenus x hx)⟩
    intro t
    have sw := nativeMeanOffset_smoothOn W wOpen vector (fun _ => 1)
      (fun j => (hSmooth j).2) contDiffOn_const sign t
    have sr := nativeMeanResponse_smoothOn W wOpen vector mask read
      (fun j => (hSmooth j).2) (maskReg.mono subO)
      ((nativeMeanGraphRead_smooth N c model).mono (subO.trans onD)) sign t
    exact ⟨sw, sr, fun C => (contDiffOn_const.mul sw).add
      (sr.clm_apply (N.forcingSmooth.mono (subO.trans onD)))⟩
  have positiveAt := native_positive_spatial_intensity_near wOpen hyW
    (weight := weight) (offset := fun t x => response t x (N.forcing x))
    (fun t C => (forcing.1 t).2.2 C)
    (fun t z => by simp only [weight, nativeMeanOffset, one_pow, one_mul, Real.exp_pos])
    (Reading := fun _ _ _ => True) (fun _ _ _ => trivial)
  let rows : NativeSiteForcing N T y mask :=
    { window := W
      opened := wOpen
      center := hyW
      column := H
      intensity := intensity
      column_smooth := fun t => (hSmooth t).1
      intensity_smooth := fun C t => (forcing.1 t).2.2 C
      reading := fun x hx C => (forcing.2 x hx C).2
      positive := by
        obtain ⟨C₀, pc, U, uOpen, here, sub, paid⟩ := positiveAt
        exact ⟨C₀, pc, U, uOpen, here, sub, fun C hc => ⟨(paid C hc).1, (paid C hc).2.2⟩⟩ }
  exact ⟨forcing, ⟨rows, rfl, rfl, rfl⟩⟩

#print axioms native_angular_menu_forcing_of_patch

/-- Opaque 1-node projections of `native_angular_menu_spatial` so downstream callers NEVER build
5-deep nested `Classical.choose` / `Classical.choose_spec` kernel terms. -/
def nativeAngularSpatialW {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) : Set Model :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose

theorem nativeAngularSpatial_open {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    IsOpen (nativeAngularSpatialW N O op onD y hy frame d body law compact positive G offset a reg maps signed c) :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose_spec.1

theorem nativeAngularSpatial_mem {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    y ∈ nativeAngularSpatialW N O op onD y hy frame d body law compact positive G offset a reg maps signed c :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose_spec.2.1

theorem nativeAngularSpatial_sub {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    nativeAngularSpatialW N O op onD y hy frame d body law compact positive G offset a reg maps signed c ⊆ O ∩ c.domain :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose_spec.2.2.1

def nativeAngularSpatialR {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) : ℝ :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose_spec.2.2.2.choose

theorem nativeAngularSpatial_rpos {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    0 < nativeAngularSpatialR N O op onD y hy frame d body law compact positive G offset a reg maps signed c :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose_spec.2.2.2.choose_spec.1

theorem nativeAngularSpatial_smooth {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    let W := nativeAngularSpatialW N O op onD y hy frame d body law compact positive G offset a reg maps signed c
    let model := (c.fiberEquiv y c.center_mem).trans frame
    ∀ t, ContDiffOn ℝ ∞ (fun x => nativeAngularColumn N d body law G offset a x t) W ∧
      ContDiffOn ℝ ∞ (fun x => nativeMeanGraphRead N c model x (nativeAngularColumn N d body law G offset a x t)) W :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose_spec.2.2.2.choose_spec.2.1

theorem nativeAngularSpatial_margin {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    let W := nativeAngularSpatialW N O op onD y hy frame d body law compact positive G offset a reg maps signed c
    let r := nativeAngularSpatialR N O op onD y hy frame d body law compact positive G offset a reg maps signed c
    let model := (c.fiberEquiv y c.center_mem).trans frame
    ∀ x ∈ W, ∀ v : CriticalEmbedding.E dim, ‖v‖ = 1 →
      ∃ t, r ≤ inner ℝ (nativeMeanGraphRead N c model x (nativeAngularColumn N d body law G offset a x t)) v :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose_spec.2.2.2.choose_spec.2.2.1

theorem nativeAngularSpatial_menus {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    let W := nativeAngularSpatialW N O op onD y hy frame d body law compact positive G offset a reg maps signed c
    let model := (c.fiberEquiv y c.center_mem).trans frame
    ∀ x ∈ W, ∃ hx : x ∈ O ∩ c.domain,
      (∀ t, nativeAngularColumn N d body law G offset a x t =
        (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c model x hx t).column
          (nativeAngularSlot N O onD y d body law compact G offset a maps c model x hx t)) ∧
      (∀ t, nativeMeanGraphRead N c model x (nativeAngularColumn N d body law G offset a x t) =
        ((c.fiberEquiv x hx.2).symm.trans model)
          (N.projectMean x (onD hx.1) (nativeAngularColumn N d body law G offset a x t))) ∧
      NativeTaggedMeanMenu N (onD hx.1) ((c.fiberEquiv x hx.2).symm.trans model)
        (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c model x hx)
        (nativeAngularSlot N O onD y d body law compact G offset a maps c model x hx) :=
  (native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed c).choose_spec.2.2.2.choose_spec.2.2.2.2.2

/-- Opaque zero-context wrapper combining the 1-node `nativeAngularSpatial_*` theorems with
`native_angular_menu_forcing_of_patch`: zero chained `Classical.choose` in type or proof! -/
theorem native_angular_menu_forcing {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O : Set Model) (op : IsOpen O) (onD : O ⊆ N.domain)
    (y : Model) (hy : y ∈ O) {dim : ℕ} (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T → ℕ) (body : ∀ t, Set (NativeMarkSource 96 (d t)))
    (law : ∀ t, Measure (NativeMarkSource 96 (d t))) [∀ t, (law t).IsAddHaarMeasure]
    (compact : ∀ t, IsCompact (body t)) (positive : ∀ t, 0 < law t (body t))
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t, Model → NativeMarkSource 96 (d t)) (a : ℝ)
    (reg : ∀ t, ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x ∈ O → MapsTo (fun θ => (x, offset t x + a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker, (v : Fibre) ≠ 0 → ∃ t, ∀ θ ∈ body t,
      let p := (y, offset t y + a • θ)
      0 < mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (mask : Model → ℝ) (maskReg : ContDiffOn ℝ ∞ mask O) :
    let model := (c.fiberEquiv y c.center_mem).trans frame
    let H := nativeAngularColumn N d body law G offset a
    let W := nativeAngularSpatialW N O op onD y hy frame d body law compact positive G offset a reg maps signed c
    let hMenus := nativeAngularSpatial_menus N O op onD y hy frame d body law compact positive G offset a reg maps signed c
    ((∀ t,
        ContDiffOn ℝ ∞ (nativeMeanOffset (fun z s => nativeMeanGraphRead N c model z (H z s)) (fun _ => 1) t) W ∧
        ContDiffOn ℝ ∞ (nativeMeanResponse (fun z s => nativeMeanGraphRead N c model z (H z s)) mask
          (nativeMeanGraphRead N c model) t) W ∧
        ∀ C, ContDiffOn ℝ ∞ (fun x => nativeAngularIntensity N c model H mask C x t) W) ∧
      ∀ x (hx : x ∈ W) (C : ℝ),
        (∀ j,
          (hMenus x hx).choose_spec.2.2.choose.intensity C (mask x) (N.forcing x) j =
          nativeAngularIntensity N c model H mask C x
            ((hMenus x hx).choose_spec.2.2.choose_spec.2.2.2.choose j)) ∧
        ∀ v ∈ (N.row x).ker,
          (∑ t, nativeAngularIntensity N c model H mask C x t • H x t) v =
          (mask x) ^ 2 * N.forcing x v) ∧
    (∃ R : NativeSiteForcing N T y mask,
      R.window = W ∧ R.column = H ∧
      R.intensity = nativeAngularIntensity N c model H mask) :=
  native_angular_menu_forcing_of_patch N (O := O) onD y c ((c.fiberEquiv y c.center_mem).trans frame)
    (nativeAngularColumn N d body law G offset a) mask maskReg
    (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c ((c.fiberEquiv y c.center_mem).trans frame))
    (nativeAngularSlot N O onD y d body law compact G offset a maps c ((c.fiberEquiv y c.center_mem).trans frame))
    (nativeAngularSpatialW N O op onD y hy frame d body law compact positive G offset a reg maps signed c)
    (nativeAngularSpatial_open N O op onD y hy frame d body law compact positive G offset a reg maps signed c)
    (nativeAngularSpatial_mem N O op onD y hy frame d body law compact positive G offset a reg maps signed c)
    (nativeAngularSpatial_sub N O op onD y hy frame d body law compact positive G offset a reg maps signed c)
    (nativeAngularSpatialR N O op onD y hy frame d body law compact positive G offset a reg maps signed c)
    (nativeAngularSpatial_rpos N O op onD y hy frame d body law compact positive G offset a reg maps signed c)
    (nativeAngularSpatial_smooth N O op onD y hy frame d body law compact positive G offset a reg maps signed c)
    (nativeAngularSpatial_margin N O op onD y hy frame d body law compact positive G offset a reg maps signed c)
    (nativeAngularSpatial_menus N O op onD y hy frame d body law compact positive G offset a reg maps signed c)

#print axioms native_angular_menu_forcing

end AngularEnergy

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
