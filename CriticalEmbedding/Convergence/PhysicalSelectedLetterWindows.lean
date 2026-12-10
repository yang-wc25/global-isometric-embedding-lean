import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars

/-!
# Actual primary letters of a selected grid word

The search alphabet is the image of the primary bodies meeting the open
unit cube. Every selected signed word therefore supplies a source-window
point for each of its letters. The open unit cube and the smaller closed
mask use the same lattice center. The two admitted physical wavelengths
determine the fastest active scale directly on the finite support.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold MeasureTheory Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing NewBatch09 CriticalEmbedding.Phase1
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
@[reducible] private local instance pslChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance pslChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance pslFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])
variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M] [Fintype «ι»]
local notation "X" => E n
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {r : ℝ // 0 < r}

/-- Even the open alphabet-search cube fits in the registered receiver
ball. The estimate does not require that its points be in the cutoff body. -/
theorem nativeGridPaletteWindow_subset_receiver (L : Site) (o : «ι» → X) (b : Pos)
    (i : «ι») (m : Fin n → ℤ) :
    nativeGridPaletteWindow L o b i m ⊆ ball (nativeGridCenter (o i) b m) (materialGridRadius n b) := by
  intro z hz
  let center := nativeGridCenter (o i) b m
  let v := z-center
  let e := L.chart i
  have hit : z ∈ e.target := hz.1
  have coords (k : Fin n) : |((b:ℝ)⁻¹ • v) k| < 1 := by
    have before := hz.2.2 k
    change |((b:ℝ)⁻¹ • (e (e.symm z)-center)) k| < 1 at before
    rwa [e.right_inv hit] at before
  have each (k : Fin n) : (v k)^2 ≤ (b:ℝ)^2 := by
    have small := coords k
    rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr b.2)] at small
    have short : |v k| ≤ (b:ℝ) := by
      apply (div_le_one b.2).mp
      simpa only [div_eq_mul_inv,mul_comm] using small.le
    exact sq_le_sq.mpr (by simpa only [abs_of_pos b.2] using short)
  have norm2 : ‖v‖^2 ≤ (n:ℝ)*(b:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ each k)
  have norm : ‖v‖ ≤ Real.sqrt (n:ℝ)*(b:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) b.2.le)).mp
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using norm2
  apply Metric.mem_ball.mpr
  rw [dist_eq_norm]
  change ‖v‖ < (Real.sqrt (n:ℝ)+1)*(b:ℝ)
  exact norm.trans_lt (by linarith only [b.2])

/-- The index in the conclusion is one of the original primary slots
whose body produced the finite search palette. -/
theorem selected_grid_primary_witness (L : Site) (U V W : Weight) (stage : Fin 3)
    (cover : MixedPrimaryCover L U) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ) :
    let K := physicalGridSourceBody L.atlas L.center L.scale o b i m
    let O := nativeGridPaletteWindow L o b i m
    let Z := closedBall (nativeGridCenter (o i) b m) (materialGridRadius n b)
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette L U cover i O) (stage.val+2) K (L.forcing U V W stage i),
      ∀ k ∈ l.support, ∃ a : Fin U.weight.count, cover.primary a = k ∧
        ∃ y ∈ Z, y ∈ O ∧ (L.chart i).symm y ∈ (L.chart (cover.source a)).symm '' cover.body a := by
  classical
  intro K O Z l selected k hk
  have member := (selectedReturnWordSet_spec selected).2.1 hk
  obtain ⟨a,slot,eq⟩ := Finset.mem_image.mp member
  obtain ⟨y,inO,old⟩ := (Finset.mem_filter.mp slot).2
  exact ⟨a,eq,y,ball_subset_closedBall (nativeGridPaletteWindow_subset_receiver L o b i m inO),inO,old⟩

/-- Use each selected letter's own support witness, with no common
center-point assumption. The actual compact mask is nonempty because the
selected Fourier row is nonzero there. -/
theorem selected_grid_phase_witnesses (L : Site) (U V W : Weight) (stage : Fin 3)
    (cover : MixedPrimaryCover L U) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ L.atlas.radius) :
    let K := physicalGridSourceBody L.atlas L.center L.scale o b i m
    let O := nativeGridPaletteWindow L o b i m
    let Z := closedBall (nativeGridCenter (o i) b m) (materialGridRadius n b)
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette L U cover i O) (stage.val+2) K (L.forcing U V W stage i),
      Z ⊆ L.obs i ∧
      ∀ k ∈ l.support, ∃ a : Fin U.weight.count, cover.primary a = k ∧
        ∃ y ∈ Z, y ∈ L.obs i ∧ (L.chart i).symm y ∈ (L.chart (cover.source a)).symm '' cover.body a := by
  classical
  intro K O Z l selected
  obtain ⟨w,hw,_,_,_⟩ := (selectedReturnWordSet_spec selected).2.2.2
  have obs := physicalGrid_closedBall_observed L o b i m ⟨w,hw⟩ atlas
  refine ⟨obs,?_⟩
  intro k hk
  obtain ⟨a,id,y,hz,_,pt⟩ := selected_grid_primary_witness L U V W stage cover o b i m l selected k hk
  exact ⟨a,id,y,hz,obs hz,pt⟩

/-- The finer value is used precisely when it occurs among the original
letters. Equal numerical wavelengths can be assigned the fine exponent. -/
def materialFastestExponent (l : Row) (wave : κ → ℝ) (h a β : ℝ) : ℝ := by
  classical
  exact if ∃ k ∈ l.support, wave k = h^(a+2*β) then a+2*β else a

theorem materialFastestExponent_spec (l : Row) (wave : κ → ℝ) {h a β : ℝ} (hh : 0 < h) (small : h ≤ 1)
    (beta : 0 ≤ β) (nonzero : l ≠ 0) (bands : ∀ k ∈ l.support, wave k = h^a ∨ wave k = h^(a+2*β)) :
    let x := materialFastestExponent l wave h a β
    (x = a ∨ x = a+2*β) ∧ (∀ k ∈ l.support, h^x ≤ wave k) ∧ ∃ k ∈ l.support, wave k = h^x := by
  classical
  intro x
  have order : h^(a+2*β) ≤ h^a := Real.rpow_le_rpow_of_exponent_ge hh small (by linarith)
  by_cases present : ∃ k ∈ l.support, wave k = h^(a+2*β)
  · have val : x = a+2*β := by simp only [x,materialFastestExponent,if_pos present]
    rw [val]
    refine ⟨Or.inr rfl,?_,present⟩
    intro k hk
    rcases bands k hk with eq | eq
    · exact order.trans_eq eq.symm
    · exact eq.ge
  · have val : x = a := by simp only [x,materialFastestExponent,if_neg present]
    have all (k : κ) (hk : k ∈ l.support) : wave k = h^a :=
      (bands k hk).resolve_right (fun eq ↦ present ⟨k,hk,eq⟩)
    have live : l.support.Nonempty := by
      by_contra empty
      apply nonzero
      ext k
      exact Finsupp.notMem_support_iff.mp (fun hk ↦ empty ⟨k,hk⟩)
    obtain ⟨k,hk⟩ := live
    rw [val]
    exact ⟨Or.inl rfl,fun t ht ↦ (all t ht).ge,k,hk,all k hk⟩

section Marked
variable {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure Θ} {φ : Θ → V} {N m depth : ℕ} {K fee : ℝ}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Base" => MixedPhysicalSite Key «ι» n M
local notation "Fields" => MixedPhysicalWeight Key n M
variable (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) («D» : Θ → FixedGaussianMaterial base) (rule : PositiveMomentRule μ φ N)
  (P : MaterialPhaseCollar base.atlas base.window) (other : (ℕ ⊕ ℕ) → M → ℝ) (wOther : (ℕ ⊕ ℕ) → ℝ)
local notation "node" => (fun a : Fin N ↦ «D» (rule.node a))
local notation "waves" => fixedGaussianMaterial_waves base «D» rule wOther
local notation "oldSite" => base.withMaterialPhases (fixedGaussianMaterial_phases base «D» rule other) waves
local notation "G" => ((FixedGaussianMaterial.family «D»).select rule.node)
local notation "wave" => (fun a : Fin N ↦ ((node a).width:ℝ)^2)
local notation "cells" => fixedLabelCells N

/-- One global phase per registered Gaussian letter, using the fixed
physical coordinates chosen by the collar. The two underlying positions
and both physical wavelengths are kept. -/
def collaredGaussianRegister : Key → M → ℝ
  | .inl k => if h : k < N then (node ⟨k,h⟩).collaredPhase P else other (.inl k)
  | .inr k => other (.inr k)

local notation "site" => base.withMaterialPhases (collaredGaussianRegister base «D» rule P other) waves

theorem collaredGaussianRegister_node (a : Fin N) :
    collaredGaussianRegister base «D» rule P other (.inl a.val) = (node a).collaredPhase P := by
  simp only [collaredGaussianRegister,dif_pos a.isLt]

/-- The original fields, per-slot values, homogeneous errors and aggregate
costs all carry across directly. The phase change on the complement of
the old physical supports does not enter any of these six bounds. -/
def collaredGaussianCosts (cost : SampledPrimaryCosts cells rule.indexMass id G wave oldSite m depth K fee) :
    SampledPrimaryCosts cells rule.indexMass id G wave site m depth K fee :=
  ⟨cost.value,cost.error,cost.wave_ne,cost.native,cost.homogeneous,cost.movement,cost.comparison⟩

variable (cost : SampledPrimaryCosts (fixedLabelCells N) rule.indexMass id
  ((FixedGaussianMaterial.family «D»).select rule.node) (fun a : Fin N ↦ ((«D» (rule.node a)).width:ℝ)^2)
  (base.withMaterialPhases (fixedGaussianMaterial_phases base «D» rule other)
    (fixedGaussianMaterial_waves base «D» rule wOther)) m depth K fee)
local notation "paid" => collaredGaussianCosts base «D» rule P other wOther cost
local notation "U" => ((paid).components cells rule.indexMass id G wave).selected

/-- The existing primary cover is instantiated with the original Gaussian
support bodies and the original positive moment nodes. There is no
re-election of the law, signed row, site, wavelength or field. -/
def collaredGaussianPrimaryCover : MixedPrimaryCover site U :=
  rule.primaryCover (FixedGaussianMaterial.family «D») wave site m depth paid
    (fun a ↦ (node a).source) (fun a ↦ (node a).body) (fun a ↦ (node a).closedBody)
    (fun a p outside ↦ ⟨image_eq_zero_of_notMem_tsupport (fun hit ↦ outside ((node a).real_spec.2.1 hit)),
      image_eq_zero_of_notMem_tsupport (fun hit ↦ outside ((node a).imag_spec.2.1 hit))⟩)

local notation "cover" => collaredGaussianPrimaryCover base «D» rule P other wOther cost

/-- Identify every contributing label with its actual angular sample.
The spatial frequency, square wavelength and body in this statement all
belong to that one sample. This event can be empty at every cell. -/
theorem selectedGaussian_grid_nodes (U₂ U₃ : Fields) (stage : Fin 3) (o : «ι» → X) (b : Pos) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ base.atlas.radius) :
    let mask := physicalGridSourceBody base.atlas base.center base.scale o b i m₀
    let O := nativeGridPaletteWindow site o b i m₀
    let Z := closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover i O) (stage.val+2) mask ((site).forcing U U₂ U₃ stage i),
      Z ⊆ base.obs i ∧ ∀ k ∈ l.support, ∃ a : Fin N, k = Sum.inl a.val ∧
        waves k = ((node a).width:ℝ)^2 ∧ collaredGaussianRegister base «D» rule P other k = (node a).collaredPhase P ∧
        ∃ y ∈ Z, y ∈ base.obs i ∧ (base.chart i).symm y ∈ base.window (node a).source := by
  intro mask O Z l selected
  obtain ⟨obs,witness⟩ := selected_grid_phase_witnesses site U U₂ U₃ stage cover o b i m₀ atlas l selected
  refine ⟨obs,?_⟩
  intro k hk
  obtain ⟨a,eq,y,hZ,hy,mem⟩ := witness k hk
  have id : Sum.inl a.val = k := eq
  refine ⟨a,id.symm,?_,?_,y,hZ,hy,(node a).window mem⟩
  · rw [← id]
    exact fixedGaussianMaterial_wave_node base «D» rule wOther a
  · rw [← id]
    exact collaredGaussianRegister_node base «D» rule P other a

/-- The Gaussian support point gives the affine germ and its first
covector on the whole purchased ball in the receiver, including points
where all original primary amplitudes vanish. -/
theorem selectedGaussian_grid_germs_and_wavelength (U₂ U₃ : Fields) (stage : Fin 3)
    (o : «ι» → X) (b : Pos) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ base.atlas.radius) (diam : 2*materialGridRadius n b ≤ P.radius)
    {r : ℕ} (params : PhysicalFeedbackParameters n r)
    (radii : ∀ a : Fin N, ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r) ∨
      ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r+2*params.β)) :
    let mask := physicalGridSourceBody base.atlas base.center base.scale o b i m₀
    let O := nativeGridPaletteWindow site o b i m₀
    let Z := closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover i O) (stage.val+2) mask ((site).forcing U U₂ U₃ stage i),
      let x := materialFastestExponent l waves base.amplitude (blockExponent r) params.β
      (x = blockExponent r ∨ x = blockExponent r+2*params.β) ∧
      (∀ k ∈ l.support, base.amplitude^x ≤ waves k) ∧ (∃ k ∈ l.support, waves k = base.amplitude^x) ∧
      ∀ k ∈ l.support, ∃ a : Fin N, k = Sum.inl a.val ∧
        ∀ z ∈ Z, (base.chart i).symm z ∈ P.body (node a).source ∧
          (site).phase i k =ᶠ[𝓝 z] materialAffinePhase base.atlas base.center base.scale (node a).source
            (node a).frequency (-(node a).frequency (node a).center) ∘ ((base.chart i).symm : X → M) ∧
          fderiv ℝ ((site).phase i k) z = (node a).frequency.comp (fderiv ℝ
            ((base.chart (node a).source : M → X) ∘ ((base.chart i).symm : X → M)) z) := by
  intro mask O Z l selected x
  obtain ⟨seen,nodes⟩ := selectedGaussian_grid_nodes base «D» rule P other wOther cost U₂ U₃ stage o b i m₀ atlas l selected
  have live := (selectedReturnWordSet_spec selected).1
  have both (k : Key) (hk : k ∈ l.support) :
      waves k = base.amplitude^(blockExponent r) ∨ waves k = base.amplitude^(blockExponent r+2*params.β) := by
    obtain ⟨a,_,w,_,_⟩ := nodes k hk
    rw [w]
    exact radii a
  have fastest := materialFastestExponent_spec l waves base.positive base.small params.beta_pos.le live both
  refine ⟨fastest.1,fastest.2.1,fastest.2.2,?_⟩
  intro k hk
  obtain ⟨a,id,_,ph,y,hy,obs,old⟩ := nodes k hk
  refine ⟨a,id,?_⟩
  intro z hz
  have distZY : dist z y ≤ P.radius := calc
    _ ≤ dist z (nativeGridCenter (o i) b m₀)+dist (nativeGridCenter (o i) b m₀) y := dist_triangle ..
    _ = dist z (nativeGridCenter (o i) b m₀)+dist y (nativeGridCenter (o i) b m₀) := by rw [dist_comm _ y]
    _ ≤ materialGridRadius n b+materialGridRadius n b := add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_closedBall.mp hy)
    _ ≤ _ := by linarith only [diam]
  have geo := P.reach base.center base.scale base.smallScale (node a).source i y obs old z distZY
  have body := interior_subset geo.2
  have germ : (site).phase i k =ᶠ[𝓝 z] materialAffinePhase base.atlas base.center base.scale (node a).source
      (node a).frequency (-(node a).frequency (node a).center) ∘ ((base.chart i).symm : X → M) := by
    change collaredGaussianRegister base «D» rule P other k ∘ ((base.chart i).symm : X → M) =ᶠ[𝓝 z] _
    rw [ph]
    exact P.affine_germ base.center base.scale (node a).source i (node a).frequency
      (-(node a).frequency (node a).center) z geo.1 body
  exact ⟨body,germ,germ.fderiv_eq.trans (materialAffinePhase_center_reading base.atlas base.center base.scale
    i (node a).source (node a).frequency _ z geo.1 (P.inChart _ body))⟩


/-- The deterministic slot lookup used in the signed determinant. An
unregistered index need not be supplied a dummy angle or source chart. -/
def gaussianReceiverReading (i : «ι») (z : X) : Key → StrongDual ℝ X
  | .inl k => if h : k < N then
      let B := node ⟨k,h⟩
      B.frequency.comp (fderiv ℝ ((base.chart B.source : M → X) ∘ ((base.chart i).symm : X → M)) z)
    else 0
  | .inr _ => 0

theorem gaussianReceiverReading_node (i : «ι») (z : X) (a : Fin N) :
    gaussianReceiverReading base «D» rule i z (.inl a.val) = (node a).frequency.comp
      (fderiv ℝ ((base.chart (node a).source : M → X) ∘ ((base.chart i).symm : X → M)) z) := by
  simp only [gaussianReceiverReading,dif_pos a.isLt]

def MaterialPhaseCollar.phaseOrderPrice {A : BufferedScalarAtlas «ι» n M} {W : «ι» → Set M}
    (collar : MaterialPhaseCollar A W) (k : ℕ) : ℝ :=
  (collar.affine_phase_tables k).choose

/-- Read the actual selected-node phases, including all finite derivative
orders. This same register produces both the scalar determinant at the
lattice center and the price on the whole closed receiving ball. -/
theorem selectedGaussian_grid_phase_tables (U₂ U₃ : Fields) (stage : Fin 3)
    (o : «ι» → X) (b : Pos) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ base.atlas.radius) (diam : 2*materialGridRadius n b ≤ P.radius)
    {r : ℕ} (params : PhysicalFeedbackParameters n r) (grade : ℕ) (price : ℝ≥0)
    (freq : ∀ a : Fin N, ‖(node a).frequency‖ ≤ price)
    (radii : ∀ a : Fin N, ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r) ∨
      ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r+2*params.β)) :
    let mask := physicalGridSourceBody base.atlas base.center base.scale o b i m₀
    let O := nativeGridPaletteWindow site o b i m₀
    let center := nativeGridCenter (o i) b m₀
    let Z := closedBall center (materialGridRadius n b)
    let T := P.phaseOrderPrice grade
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover i O) (stage.val+2) mask ((site).forcing U U₂ U₃ stage i),
      let x := materialFastestExponent l waves base.amplitude (blockExponent r) params.β
      (x = blockExponent r ∨ x = blockExponent r+2*params.β) ∧
      (∀ k ∈ l.support, base.amplitude^x ≤ waves k) ∧ (∃ k ∈ l.support, waves k = base.amplitude^x) ∧
      (∀ k ∈ l.support, ∀ O' ⊆ (base.chart i).target, ContDiffOn ℝ ∞ ((site).phase i k) O') ∧
      ∀ k ∈ l.support, ∀ z ∈ Z,
        fderiv ℝ ((site).phase i k) z = gaussianReceiverReading base «D» rule i z k ∧
        ∀ v, 1 ≤ v → v ≤ grade+1 → ‖iteratedFDeriv ℝ v ((site).phase i k) z‖ ≤ (price:ℝ)*T^v := by
  intro mask O center Z T l selected x
  obtain ⟨kind,fast,attained,source⟩ := selectedGaussian_grid_germs_and_wavelength base «D» rule P other wOther cost
    U₂ U₃ stage o b i m₀ atlas diam params radii l selected
  have spec := (P.affine_phase_tables grade).choose_spec
  have seen := (selectedGaussian_grid_nodes base «D» rule P other wOther cost U₂ U₃ stage o b i m₀ atlas l selected).1
  refine ⟨kind,fast,attained,?_,?_⟩
  · intro k hk O' inChart
    obtain ⟨a,rfl,_⟩ := source k hk
    change ContDiffOn ℝ ∞ ((collaredGaussianRegister base «D» rule P other (.inl a.val)) ∘ ((base.chart i).symm : X → M)) O'
    rw [collaredGaussianRegister_node]
    exact (((P.affine base.center base.scale (node a).source (node a).frequency (-(node a).frequency (node a).center)).smooth
      ).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (base.atlas.smoothChart i) _ _))).contDiffOn.mono inChart
  · intro k hk z hz
    obtain ⟨a,rfl,data⟩ := source k hk
    obtain ⟨inBody,_,deriv⟩ := data z hz
    refine ⟨deriv.trans (gaussianReceiverReading_node base «D» rule i z a).symm,?_⟩
    intro v hv vN
    have book := spec.2 base.center base.scale base.smallScale (node a).source i z (seen hz) inBody
      (node a).frequency (-(node a).frequency (node a).center)
    change ‖iteratedFDeriv ℝ v ((collaredGaussianRegister base «D» rule P other (.inl a.val)) ∘ ((base.chart i).symm : X → M)) z‖ ≤ _
    rw [collaredGaussianRegister_node]
    exact ((book.2 v hv vN).2).trans
      (mul_le_mul_of_nonneg_right (freq a) (pow_nonneg (zero_le_one.trans spec.1) _))

section Geometry
open Coefficients Coefficients.Continuation Incidence CriticalEmbedding.Phase1
/-- At an actual selected Gaussian slot, build the geometry for the original
word directly from the coarse-frequency event at its true center. Its matrix
contains the selected-node directions in the fixed register; its rows use
the actual shape reading. No phase, fastest-band, norm or support table is
supplied by the caller. -/
theorem selectedGaussian_grid_center_source
    [DecidableEq «ι»] {S F T : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T] [Module ℝ T]
    {H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)} {P₀ : PencilStressCoordinates n →ₗ[ℝ] T}
    (U₂ U₃ : Fields) (stage : Fin 3)
    (o : «ι» → X) (b : Pos) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ base.atlas.radius) (diam : 2*materialGridRadius n b ≤ P.radius)
    {r : ℕ} (params : PhysicalFeedbackParameters n r) (grade : ℕ) (grade₁ : 1 ≤ grade) (price : ℝ≥0)
    (freq : ∀ a : Fin N, ‖(node a).frequency‖ ≤ price)
    (radii : ∀ a : Fin N, ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r) ∨
      ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r+2*params.β))
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (u : Module.Basis (Fin n) ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts) (cDet : ℝ) (detPos : 1 ≤ cDet) :
    (price:ℝ)*(P.phaseOrderPrice grade) ≤ R.phase → (price:ℝ)*(P.phaseOrderPrice grade)^2 ≤ C.hessian → (price:ℝ)*(P.phaseOrderPrice grade)^(grade+1) ≤ R.phaseJet →
    4*(R.phase:ℝ)+1 ≤ C.angles →
    (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*params.β → Real.sqrt (base.amplitude^x) ≤ (materialCenterReserve base.amplitude params.detLoss cDet)) →
    ∀ (O : Set X), IsOpen O → (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)) ⊆ O → O ⊆ (base.chart i).target →
    ∀ (frame : X → E q →L[ℝ] E (criticalDim n)) (strength : X → E q →L[ℝ] E q),
    ∀ (e : (physicalMaterialShapeRow j base.slope (base.G ∘ ((base.chart i).symm : X → M)) frame strength (nativeGridCenter (o i) b m₀)).ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j (physicalMaterialShapeRow j base.slope (base.G ∘ ((base.chart i).symm : X → M)) frame strength (nativeGridCenter (o i) b m₀)) basis H P₀),
    (∀ y ∈ (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)), (∑ k : Fin q, ‖iteratedFDeriv ℝ 1 (normalizedNormalShapeRow base.slope (base.G ∘ ((base.chart i).symm : X → M))
      (physicalShapeColumns frame strength k)) y‖) ≤ C.rowSlope) →
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover i (nativeGridPaletteWindow site o b i m₀)) (stage.val+2) (physicalGridSourceBody base.atlas base.center base.scale o b i m₀) ((site).forcing U U₂ U₃ stage i),
      base.amplitude^params.η ≤ cDet*|(materialCenterCoefficientMatrix j basis u (physicalMaterialShapeRow j base.slope (base.G ∘ ((base.chart i).symm : X → M)) frame strength (nativeGridCenter (o i) b m₀)) e rows
        (materialSignedReading l (base.amplitude^(blockExponent r)) waves (gaussianReceiverReading base «D» rule i (nativeGridCenter (o i) b m₀)))).det| →
      PhysicalSourceRowGeometry j base.slope (base.G ∘ ((base.chart i).symm : X → M)) frame strength O (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)) (Real.sqrt (base.amplitude^(materialFastestExponent l waves base.amplitude (blockExponent r) params.β))) ((materialCenterReserve base.amplitude params.detLoss cDet)/2) grade R.immersion R.position
        (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
      Nonempty (MaterialGridCarrierSource (q := q) site j basis u R C grade i l (nativeGridCenter (o i) b m₀) (materialGridRadius n b) (materialFastestExponent l waves base.amplitude (blockExponent r) params.β) (materialCenterReserve base.amplitude params.detLoss cDet)) := by
  intro first second high angles bandFit O op inner inChart frame strength e rows slope l selected sample geo
  let T₀ := P.phaseOrderPrice grade
  let center := nativeGridCenter (o i) b m₀
  let Z := closedBall center (materialGridRadius n b)
  let Δ := materialCenterReserve base.amplitude params.detLoss cDet
  let g := base.G ∘ ((base.chart i).symm : X → M)
  let B := physicalMaterialShapeRow j base.slope g frame strength center
  let d := gaussianReceiverReading base «D» rule i center
  let x := materialFastestExponent l waves base.amplitude (blockExponent r) params.β
  let ell := Real.sqrt (base.amplitude^x)
  have tables := selectedGaussian_grid_phase_tables base «D» rule P other wOther cost
    U₂ U₃ stage o b i m₀ atlas diam params grade price freq radii l selected
  have kind := tables.1
  have fast := tables.2.1
  have smooth := tables.2.2.2.1
  have prices := tables.2.2.2.2
  have step : stage.val+2 ≤ 4 := Nat.add_le_add_right (Nat.le_of_lt_succ stage.isLt) 2
  have mass : (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4 :=
    (selectedReturnWordSet_spec selected).2.2.1.trans (by exact_mod_cast step)
  have centerIn : center ∈ Z := mem_closedBall_self (materialGridRadius_pos n b).le
  have f₁ (k : Key) (hk : k ∈ l.support) (z : X) (hz : z ∈ Z) :
      ‖fderiv ℝ ((site).phase i k) z‖ ≤ R.phase := by
    have up := (prices k hk z hz).2 1 le_rfl (Nat.le_add_left 1 grade)
    exact (by simpa only [pow_one,norm_iteratedFDeriv_one] using up : ‖fderiv ℝ ((site).phase i k) z‖ ≤ (price:ℝ)*T₀).trans first
  have atCenter (k : Key) (hk : k ∈ l.support) : fderiv ℝ ((site).phase i k) center = d k :=
    (prices k hk center centerIn).1
  have actual := material_selected_center_from_measured_rows site i l center params x kind mass fast j basis u B e rows d
    R.phase 0 cDet R.phase.2 le_rfl detPos
    (fun k hk ↦ by rw [← atCenter k hk]; exact f₁ k hk center centerIn)
    (fun k hk ↦ by rw [atCenter k hk,dist_self]) sample
  have bounds := materialCenterReserve_spec base.positive base.small
    (add_nonneg params.eta_pos.le (mul_nonneg (by positivity) params.beta_pos.le) : 0 ≤ params.detLoss) detPos
  have fit := bandFit x kind
  have small : ell ≤ 1 := fit.trans bounds.2.1
  let ξ := materialSignedReading l (base.amplitude^x) waves d
  have eq := materialGridCenterCarrier_eq site i l x center fast
    (fun k hk ↦ ((smooth k hk O inChart).contDiffAt (op.mem_nhds (inner centerIn))).of_le (by simp))
  have cov : materialSignedReading l ((site).amplitude^x) waves (fun k ↦ fderiv ℝ ((site).phase i k) center) = ξ :=
    materialSignedReading_congr l _ waves _ _ fun k hk ↦ (prices k hk center centerIn).1
  have two : 2 ≤ grade + 1 := Nat.add_le_add_right grade₁ 1
  have hessian (z : X) (hz : z ∈ Z) (k : Key) (hk : k ∈ l.support) :
      ‖iteratedFDeriv ℝ 2 ((site).phase i k) z‖ ≤ (C.hessian:ℝ) :=
    ((prices k hk z hz).2 2 (by decide) two).trans second
  refine ⟨⟨O,op,inner,frame,strength,e,ξ,(add_le_add actual.2.2.2.1 (le_refl 1)).trans angles,?_,?_,fast,
    fun k hk ↦ smooth k hk O inChart,fun z hz k hk ↦ f₁ k hk z hz,hessian,?_,slope,geo⟩⟩
  · rw [eq]
    change dist (Complex.ofRealCLM.comp (materialSignedReading l _ waves _)) (Complex.ofRealCLM.comp ξ) ≤ _
    rw [cov,dist_self]
    exact mul_nonneg (C.spectralFraction j basis u R).2.le actual.1.le
  · rw [materialGridCenterMatrix_eq_intrinsic]
    exact actual.2.2.2.2.2
  · intro v hv vN z hz k hk
    have wt : ell^v ≤ Δ :=
      (by simpa only [pow_one] using pow_le_pow_of_le_one (Real.sqrt_nonneg _) small hv : ell^v ≤ ell).trans fit
    have hT : 1 ≤ T₀ := (P.affine_phase_tables grade).choose_spec.1
    have derivatives := ((prices k hk z hz).2 (v+1) (Nat.le_add_left 1 v) (Nat.add_le_add_right vN 1)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (Nat.add_le_add_right vN 1)) price.2).trans high)
    exact (mul_le_mul wt derivatives (norm_nonneg _) actual.1.le).trans_eq (mul_comm _ _)

end Geometry
end Marked
end CriticalEmbedding.Convergence
end
