import CriticalEmbedding.Installation.TerminalAngularSeedColumns

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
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

private local instance angularEnergyFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

section AngularEnergy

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

private theorem native_angular_menu_point_reading_core
    {T : Type*} [Fintype T] [Nonempty T] {B : T → Type*} [∀ t, MeasurableSpace (B t)]
    {x : Model} (hx : x ∈ N.domain) {dim : ℕ}
    (frame : (N.row x).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (H : T → StrongDual ℝ Fibre) (v_read : T → CriticalEmbedding.E dim)
    (u_read : CriticalEmbedding.E dim) (mask : ℝ)
    (localMenu : ∀ t : T, PhysicalMeanMenu N x hx (B t))
    (slot : ∀ t : T, Fin (localMenu t).count)
    (hcol : ∀ t, H t = (localMenu t).column (slot t))
    (hread : ∀ t, v_read t = frame (N.projectMean x hx (H t)))
    (hu : u_read = frame (N.projectMean x hx (N.forcing x)))
    (tagged : NativeTaggedMeanMenu N hx frame localMenu slot) (C : ℝ) :
    let Q := tagged.choose
    let index := tagged.choose_spec.2.2.2.choose
    let intensity := fun t : T =>
      C * ((1 : ℝ) ^ 2 * Real.exp (inner ℝ (v_read t) (matrixExponentialMomentInverse v_read 0))) +
      mask ^ 2 * inner ℝ (v_read t) ((matrixExponentialHessian v_read 0).inverse u_read)
    (∀ j, Q.intensity C mask (N.forcing x) j = intensity (index j)) ∧
    ∀ v ∈ (N.row x).ker, (∑ t, intensity t • H t) v = mask ^ 2 * N.forcing x v := by
  intro Q index intensity
  have applied := NativeTaggedMeanMenu.intensity_and_reading N tagged C mask (N.forcing x)
  have hv : (fun t => frame (N.projectMean x hx ((localMenu t).column (slot t)))) = v_read := by
    funext t; rw [← hcol t, ← hread t]
  have eq (j : Fin Q.count) : Q.intensity C mask (N.forcing x) j = intensity (index j) := by
    refine (applied.1 j).trans ?_
    refine (native_mean_intensity_formula_congr hv hu.symm C mask (index j)).trans ?_
    dsimp only [intensity]
    rw [one_pow, one_mul]
  refine ⟨eq, ?_⟩
  have hQcol (j : Fin Q.count) : Q.column j = H (index j) :=
    (tagged.choose_spec.2.2.2.choose_spec.2.2.2.1 j).trans (hcol (index j)).symm
  have sumRead : Q.fullMean (Q.intensity C mask (N.forcing x)) = ∑ t : T, intensity t • H t := by
    rw [PhysicalMeanMenu.fullMean]
    exact sum_reindex_smul index (Q.intensity C mask (N.forcing x)) intensity Q.column H eq hQcol
  intro v hvker
  rw [← sumRead]
  exact applied.2 v hvker

private theorem native_angular_menu_point_reading {T : Type*} [Fintype T] [Nonempty T]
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
  have hcore := native_angular_menu_point_reading_core N (onD ticket.choose.1)
    ((c.fiberEquiv x ticket.choose.2).symm.trans model)
    (H x) (vector x) (read x (N.forcing x)) (mask x)
    (localMenu x ticket.choose) (slot x ticket.choose)
    ticket.choose_spec.1 ticket.choose_spec.2.1
    (nativeMeanGraphRead_same N c model x (onD ticket.choose.1) ticket.choose.2 (N.forcing x))
    tagged C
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
  intro v hv
  rw [← hsum]
  exact hcore.2 v hv

private theorem native_angular_menu_spatial {T : Type*} [Fintype T] [Nonempty T]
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
    (c : KernelAtlasChart N.row (N.row y).ker y)
    (model : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (hmodel : model = (c.fiberEquiv y c.center_mem).trans frame)
    (H : Model → T → StrongDual ℝ Fibre)
    (hH : H = fun (x:Model) (t:T) =>
      ∫ θ:body t,(G t).unitColumn (x,offset t x+a • θ.val) ∂compactMaterialHaar (body t) (law t))
    (localMenu : ∀ x (hx : x ∈ O ∩ c.domain) (t : T), PhysicalMeanMenu N x (onD hx.1) (body t))
    (hMenu : localMenu = fun x (hx:x∈O∩c.domain) (t:T) => (G t).fiberMenu (μ:=law t) (body t) (compact t)
      x (onD hx.1) (offset t x) a (maps t x hx.1) (fun _=>(1:ℝ≥0)) continuous_const
      (fun _=>(1:ℝ)) continuous_const (EuclideanSpace.equiv (Fin n) ℝ) ((c.fiberEquiv x hx.2).symm.trans model) 1)
    (slot : ∀ x (hx:x∈O∩c.domain) (t:T), Fin (localMenu x hx t).count)
    (hSlot : HEq slot (fun x (hx:x∈O∩c.domain) (t:T) => (⟨0,one_pos⟩ : Fin (((G t).fiberMenu (μ:=law t) (body t) (compact t)
      x (onD hx.1) (offset t x) a (maps t x hx.1) (fun _=>(1:ℝ≥0)) continuous_const
      (fun _=>(1:ℝ)) continuous_const (EuclideanSpace.equiv (Fin n) ℝ) ((c.fiberEquiv x hx.2).symm.trans model) 1).count)))) :
    ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆O∩c.domain ∧ ∃ r>0,
      (∀ t,ContDiffOn ℝ ∞ (fun x=>H x t) W ∧ ContDiffOn ℝ ∞ (fun x=>nativeMeanGraphRead N c model x (H x t)) W) ∧
      (∀ x∈W,∀ v:CriticalEmbedding.E dim,‖v‖=1 → ∃ t,r ≤ inner ℝ (nativeMeanGraphRead N c model x (H x t)) v) ∧
      (∀ x∈W,closedBall 0 r⊆convexHull ℝ (range (fun t => nativeMeanGraphRead N c model x (H x t)))) ∧
      (∀ K:Set Model,IsCompact K → K⊆W → ∀ J:ℕ,∃ C≥0,∀ t,∀ k≤J,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun p=>H p t) x‖≤C*(compactMaterialHaar (body t) (law t)).real univ) ∧
      ∀ x∈W,∃ hx:x∈O∩c.domain,
        (∀ t,H x t=(localMenu x hx t).column (slot x hx t)) ∧
        (∀ t,nativeMeanGraphRead N c model x (H x t)=((c.fiberEquiv x hx.2).symm.trans model) (N.projectMean x (onD hx.1) (H x t))) ∧
        NativeTaggedMeanMenu N (onD hx.1) ((c.fiberEquiv x hx.2).symm.trans model) (localMenu x hx) (slot x hx) := by
  subst hmodel hH hMenu
  have hSlotEq : slot = fun x (hx:x∈O∩c.domain) (t:T) => (⟨0,one_pos⟩ : Fin _) := eq_of_heq hSlot
  subst hSlotEq
  let H := fun (x:Model) (t:T) =>
    ∫ θ:body t,(G t).unitColumn (x,offset t x+a • θ.val) ∂compactMaterialHaar (body t) (law t)
  let model := (c.fiberEquiv y c.center_mem).trans frame
  let moving := fun x (hx:x∈c.domain) => (c.fiberEquiv x hx).symm.trans model
  let vector := fun (x:Model) (t:T) => nativeMeanGraphRead N c model x (H x t)
  let U := O∩c.domain
  let localMenu := fun x (hx:x∈U) (t:T) => (G t).fiberMenu (μ:=law t) (body t) (compact t)
    x (onD hx.1) (offset t x) a (maps t x hx.1) (fun _=>(1:ℝ≥0)) continuous_const
    (fun _=>(1:ℝ)) continuous_const (EuclideanSpace.equiv (Fin n) ℝ) (moving x hx.2) 1
  let slot := fun x (hx:x∈U) (t:T) => (⟨0,one_pos⟩ : Fin (localMenu x hx t).count)
  have seed := native_angular_columns_positive_span N (onD hy) frame d body law compact positive G
    (fun t=>offset t y) a (fun t=>maps t y hy) signed
  have source (t:T) := native_fixed_body_spatial_column N (G t) (body t) (compact t) (law t)
    O op onD (offset t) a (reg t) (maps t)
  have smoothV := nativeMeanGraphColumns_smooth N c model O id contDiffOn_id onD H (fun t=>(source t).1)
  have cy := c.center_mem
  have center (t:T) : vector y t=frame (N.projectMean y (onD hy) (H y t)) := by
    rw [show vector y t=nativeMeanGraphRead N c model y (H y t) from rfl,
      nativeMeanGraphRead_same N c model y (onD hy) cy]
    exact congrArg frame ((c.fiberEquiv y cy).apply_symm_apply _)
  obtain ⟨ε,r₀,hε,hr₀,stable⟩ := seed.2.2.1
  have unitMargin := (stable (vector y) (fun t=>by
    dsimp only
    have hyt : H y t = _ := (source t).2.1 y hy frame
    rw [center t,hyt,sub_self,norm_zero]
    exact hε.le)).1
  have atCenter (v:CriticalEmbedding.E dim) (nv:v≠0) : ∃ t,0 < inner ℝ (vector y t) v := by
    have normPos := norm_pos_iff.mpr nv
    let u := ‖v‖⁻¹ • v
    have unit : ‖u‖=1 := by
      simp [u,norm_smul,normPos.ne']
    obtain ⟨t,hit⟩ := unitMargin u unit
    refine ⟨t,?_⟩
    have pos : 0<‖v‖⁻¹*inner ℝ v (vector y t) := by
      simpa only [u,real_inner_smul_left] using hr₀.trans_le hit
    rw [real_inner_comm]
    by_contra! no
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) no)) pos
  obtain ⟨W,wOpen,here,sub,r,rpos,margin,hHull,sign⟩ := exists_nativeMean_signed_window
    U (op.inter c.isOpen_domain) vector (fun t=>(smoothV t).mono inter_subset_left)
    y ⟨hy,cy⟩ atCenter
  have price (K:Set Model) (compactK:IsCompact K) (inK:K⊆W) (J:ℕ) :
      ∃ C≥0,∀ t,∀ k≤J,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun p=>H p t) x‖≤C*(compactMaterialHaar (body t) (law t)).real univ := by
    choose C nonneg bound using fun t:T=>(source t).2.2 K compactK (inK.trans (sub.trans inter_subset_left)) J
    refine ⟨∑ t,C t,Finset.sum_nonneg (fun t _=>nonneg t),?_⟩
    intro t k hk x hx
    exact (bound t k hk x hx).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _=>nonneg i) (Finset.mem_univ t)) measureReal_nonneg)
  refine ⟨W,wOpen,here,sub,r,rpos,fun t=>⟨(source t).1.mono (sub.trans inter_subset_left),
    (smoothV t).mono (sub.trans inter_subset_left)⟩,margin,hHull,price,?_⟩
  intro x hx
  have innerU := sub hx
  have same (t:T) : H x t = (localMenu x innerU t).column (slot x innerU t) := (source t).2.1 x innerU.1 (moving x innerU.2)
  have read (t:T) : vector x t = moving x innerU.2 (N.projectMean x (onD innerU.1) (H x t)) :=
    nativeMeanGraphRead_same N c model x (onD innerU.1) innerU.2 (H x t)
  refine ⟨innerU,same,read,native_tagged_menu_of_signed_columns N (onD innerU.1)
    (moving x innerU.2) (localMenu x innerU) (slot x innerU) ?_⟩
  intro v nv
  obtain ⟨t,hit⟩ := sign x hx v nv
  refine ⟨t,?_⟩
  rw [real_inner_comm,←same t,←read t]
  exact hit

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
    let menu := fun t => (G t).fiberMenu (μ:=law t) (body t) (compact t) y (onD hy) (offset t y) a
      (maps t y hy) (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const
      (EuclideanSpace.equiv (Fin n) ℝ) frame 1
    let z := fun t => (⟨0,one_pos⟩ : Fin (menu t).count)
    let column := fun t => frame (N.projectMean y (onD hy) ((menu t).column (z t)))
    let H := fun (x:Model) (t:T) =>
      ∫ θ:body t,(G t).unitColumn (x,offset t x+a • θ.val) ∂compactMaterialHaar (body t) (law t)
    let book := PrimaryGaussianTransport.exists_native_kernel_graph N y (onD hy)
    let c := book.choose
    let model := (c.fiberEquiv y c.center_mem).trans frame
    let moving := fun x (hx:x∈c.domain) => (c.fiberEquiv x hx).symm.trans model
    let vector := fun (x:Model) (t:T) => nativeMeanGraphRead N c model x (H x t)
    let U := O∩c.domain
    let localMenu := fun x (hx:x∈U) (t:T) => (G t).fiberMenu (μ:=law t) (body t) (compact t)
      x (onD hx.1) (offset t x) a (maps t x hx.1) (fun _=>(1:ℝ≥0)) continuous_const
      (fun _=>(1:ℝ)) continuous_const (EuclideanSpace.equiv (Fin n) ℝ) (moving x hx.2) 1
    let slot := fun x (hx:x∈U) (t:T) => (⟨0,one_pos⟩ : Fin (localMenu x hx t).count)
    let spatial := native_angular_menu_spatial N O op onD y hy frame d body law compact positive G offset a reg maps signed
      c model rfl H rfl localMenu rfl slot HEq.rfl
    let patch := spatial.choose
    let menus := spatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2
    let read := nativeMeanGraphRead N c model
    let weight := nativeMeanOffset vector (fun _=>1)
    let response := nativeMeanResponse vector mask read
    let intensity := fun (C:ℝ) (x:Model) (t:T) => C*weight t x+response t x (N.forcing x)
    ((∀ t,(menu t).law (z t)=compactMaterialHaar (body t) (law t)) ∧
      (∀ t (θ : body t),let p := (y,offset t y+a • θ.val)
        (menu t).mark (z t) θ=N.complexColumnMark y (ξ t p) ((G t).right p 0) ((G t).right p 1)
          (nativeGaussianMass (markHessianForm ((G t).hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
      (∃ ε r : ℝ,0<ε ∧ 0<r ∧ ∀ V : T→CriticalEmbedding.E dim,(∀ t,‖V t-column t‖≤ε) →
        (∀ x : CriticalEmbedding.E dim,‖x‖=1 → ∃ t,r ≤ inner ℝ x (V t)) ∧
        closedBall 0 r⊆convexHull ℝ (range V)) ∧ NativeTaggedMeanMenu N (onD hy) frame menu z) ∧
    (∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆U ∧ ∃ r>0,
      (∀ t,ContDiffOn ℝ ∞ (fun x=>H x t) W ∧ ContDiffOn ℝ ∞ (fun x=>vector x t) W) ∧
      (∀ x∈W,∀ v:CriticalEmbedding.E dim,‖v‖=1 → ∃ t,r ≤ inner ℝ (vector x t) v) ∧
      (∀ x∈W,closedBall 0 r⊆convexHull ℝ (range (vector x))) ∧
      (∀ K:Set Model,IsCompact K → K⊆W → ∀ J:ℕ,∃ C≥0,∀ t,∀ k≤J,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun p=>H p t) x‖≤C*(compactMaterialHaar (body t) (law t)).real univ) ∧
      ∀ x∈W,∃ hx:x∈U,
        (∀ t,H x t=(localMenu x hx t).column (slot x hx t)) ∧
        (∀ t,vector x t=moving x hx.2 (N.projectMean x (onD hx.1) (H x t))) ∧
        NativeTaggedMeanMenu N (onD hx.1) (moving x hx.2) (localMenu x hx) (slot x hx)) ∧
    ((∀ t,ContDiffOn ℝ ∞ (weight t) patch ∧ ContDiffOn ℝ ∞ (response t) patch ∧
        ∀ C,ContDiffOn ℝ ∞ (fun x=>intensity C x t) patch) ∧
      ∀ x (hx:x∈patch) (C:ℝ),
        let ticket := menus x hx
        let tagged := ticket.choose_spec.2.2
        let Q := tagged.choose
        let index := tagged.choose_spec.2.2.2.choose
        (∀ j,Q.intensity C (mask x) (N.forcing x) j=intensity C x (index j)) ∧
        ∀ v∈(N.row x).ker,(∑ t,intensity C x t • H x t) v=(mask x)^2*N.forcing x v) ∧
    (∃ R:NativeSiteForcing N T y mask,R.window=patch ∧ R.column=H ∧ R.intensity=intensity) := by
  intro menu z column H book c model moving vector U localMenu slot spatial patch menus read weight response intensity
  have seed := native_angular_columns_positive_span N (onD hy) frame d body law compact positive G
    (fun t=>offset t y) a (fun t=>maps t y hy) signed
  let subPatch := spatial.choose_spec.2.2.1
  let radius := spatial.choose_spec.2.2.2
  let covered := radius.choose_spec.2
  have forcing :
      (∀ t,ContDiffOn ℝ ∞ (weight t) patch ∧ ContDiffOn ℝ ∞ (response t) patch ∧
        ∀ C,ContDiffOn ℝ ∞ (fun x=>intensity C x t) patch) ∧
      ∀ x (hx:x∈patch) (C:ℝ),
        let ticket := menus x hx
        let tagged := ticket.choose_spec.2.2
        let Q := tagged.choose
        let index := tagged.choose_spec.2.2.2.choose
        (∀ j,Q.intensity C (mask x) (N.forcing x) j=intensity C x (index j)) ∧
        ∀ v∈(N.row x).ker,(∑ t,intensity C x t • H x t) v=(mask x)^2*N.forcing x v := by
    have subO : patch⊆O := subPatch.trans inter_subset_left
    have sign (x:Model) (hx:x∈patch) (u:CriticalEmbedding.E dim) (nu:u≠0) : ∃ t,0 < inner ℝ (vector x t) u := by
      have hn := norm_pos_iff.mpr nu
      let v := ‖u‖⁻¹ • u
      have unit : ‖v‖=1 := by simp [v,norm_smul,hn.ne']
      obtain ⟨t,hit⟩ := covered.2.1 x hx v unit
      refine ⟨t,?_⟩
      have pos : 0<‖u‖⁻¹*inner ℝ (vector x t) u := by
        simpa only [v,real_inner_smul_right] using radius.choose_spec.1.trans_le hit
      by_contra! no
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg u)) no)) pos
    refine ⟨?_,fun x hx C => native_angular_menu_point_reading N onD c model H mask localMenu slot x C (menus x hx)⟩
    intro t
    have sw := nativeMeanOffset_smoothOn patch spatial.choose_spec.1 vector (fun _=>1)
      (fun j=>(covered.1 j).2) contDiffOn_const sign t
    have sr := nativeMeanResponse_smoothOn patch spatial.choose_spec.1 vector mask read
      (fun j=>(covered.1 j).2) (maskReg.mono subO)
      ((nativeMeanGraphRead_smooth N c model).mono (subO.trans onD)) sign t
    exact ⟨sw,sr,fun C=>(contDiffOn_const.mul sw).add
      (sr.clm_apply (N.forcingSmooth.mono (subO.trans onD)))⟩
  have positiveAt := native_positive_spatial_intensity_near spatial.choose_spec.1 spatial.choose_spec.2.1
    (fun t C => (forcing.1 t).2.2 C) (fun t z => by
      change 0 < (1:ℝ)^2*Real.exp _
      simp only [one_pow,one_mul,Real.exp_pos]) forcing.2
  let rows : NativeSiteForcing N T y mask :=
    { window := patch
      opened := spatial.choose_spec.1
      center := spatial.choose_spec.2.1
      column := H
      intensity := intensity
      column_smooth := fun t=>(covered.1 t).1
      intensity_smooth := fun C t=>(forcing.1 t).2.2 C
      reading := fun x hx C=>(forcing.2 x hx C).2
      positive := by
        obtain ⟨C₀,pc,W,wOpen,here,sub,paid⟩ := positiveAt
        exact ⟨C₀,pc,W,wOpen,here,sub,fun C hc=>⟨(paid C hc).1,(paid C hc).2.2⟩⟩ }
  exact ⟨seed,spatial,forcing,⟨rows,rfl,rfl,rfl⟩⟩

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

#print axioms native_angular_menu_on_room
#print axioms native_spatial_remainder_normal_position

end AngularEnergy

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
