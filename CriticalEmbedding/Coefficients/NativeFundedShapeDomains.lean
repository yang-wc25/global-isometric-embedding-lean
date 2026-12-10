import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets

/-! The positive chart cutoff gives a whole open domain on which the
already purchased divided position has bounded derivatives. Both
restrictions of the native terminal window retain its physical fields. -/

noncomputable section

open Set Filter Function Manifold GlobalEmbedding.Paper
open scoped Topology ContDiff

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Convergence Convergence.Smoothing

variable {n d N J : ℕ} {Reg Label Donor Copy : Type*}
  [Fintype Label] [Fintype Donor] [Fintype Copy]
local notation "X" => CriticalEmbedding.E n

/-- Restrict the domain of the reached packet and its observation set. -/
def workingShapeWindow (w : Window Reg Label Donor Copy n d N) (V S : Set X) :
    Window Reg Label Donor Copy n d N :=
  {w with domain := V, observations := S}

/-- All metric, decay, support, and funding equations restrict on the
same physical packet. The differentiated fields retain an open domain. -/
theorem workingShapeWindow_valid {w : Window Reg Label Donor Copy n d N}
    {K Ω V S : Set X} {initial : MainPacket.Event Label d → ℝ}
    (v : w.Valid J K Ω initial) (op : IsOpen V) (vo : V ⊆ w.domain)
    (sv : S ⊆ V) (seen : S ⊆ w.observations) :
    (workingShapeWindow w V S).Valid J K Ω initial := by
  have small := v.restrict (J := J) le_rfl seen
  exact {
    openDomain := op
    observed := sv
    material := fun _ hx => v.material (vo hx)
    compactMaterial := small.compactMaterial
    scale_le := v.scale_le
    μ_pos := v.μ_pos
    μ_le := v.μ_le
    C_ge := v.C_ge
    t_nonneg := v.t_nonneg
    t_le := v.t_le
    oldError_nonneg := v.oldError_nonneg
    regularOld := v.regularOld.mono vo
    oldJets := ⟨v.oldJets.1.mono vo, small.oldJets.2⟩
    regularMain := small.regularMain
    regularTangent := small.regularTangent
    regularDonor := fun j => (v.regularDonor j).mono vo
    donorUnit := small.donorUnit
    nonnegColumn := v.nonnegColumn
    slowColumn := small.slowColumn
    perpendicular := fun y hy => v.perpendicular y (vo hy)
    split := fun o y hy => v.split o y (vo hy)
    measured := fun o g y hy => v.measured o g y (vo hy)
    actualLift := fun y hy => v.actualLift y (vo hy)
    injectiveOld := fun y hy => v.injectiveOld y (vo hy)
    differentiableNormal := v.differentiableNormal.mono vo
    normality := fun y hy => v.normality y (vo hy)
    supportPlateau := fun j y hy => v.supportPlateau j y (vo hy)
    regularAmplitude := v.regularAmplitude
    boundedAmplitude := small.boundedAmplitude
    positiveAmplitudePrice := v.positiveAmplitudePrice
    slowAmplitude := small.slowAmplitude
    amplitudeRatio := v.amplitudeRatio
    coefficients := fun i => ⟨(v.coefficients i).1.mono vo, (small.coefficients i).2⟩
    mainRows := fun i => ⟨(v.mainRows i).1.mono vo, (small.mainRows i).2⟩
    donorRows := fun j => ⟨(v.donorRows j).1.mono vo, (small.donorRows j).2⟩ }

/-- Inside the original observations the old and divided position first
derivatives cost their original prices, including all spatial derivatives
through grade J+1. -/
theorem workingShapeWindow_firsts {w : Window Reg Label Donor Copy n d N}
    {K Ω V : Set X} {initial : MainPacket.Event Label d → ℝ} {B : ℝ}
    (v : w.Valid (J+1) K Ω initial)
    (p : JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B)
    (op : IsOpen V) (inside : V ⊆ w.observations) :
    (workingShapeWindow w V V).Valid (J+1) K Ω initial ∧
    WeightedJetBound (J+1) nativeScale V (fderiv ℝ w.old) w.oldPrice ∧
    WeightedJetBound (J+1) nativeScale V (fderiv ℝ (w.μ⁻¹ • w.Z)) B := by
  refine ⟨workingShapeWindow_valid v op (inside.trans v.observed) Subset.rfl inside,
    ⟨v.oldJets.2.1,fun i hi y hy => v.oldJets.2.2 i hi y (inside hy)⟩, p.2.1, ?_⟩
  intro i hi y hy
  simpa only [nativeScale, one_pow, one_mul, norm_iteratedFDeriv_fderiv] using
    p.2.2 (i+1) (by omega) y (inside hy)

/-- The history-wide price is chosen before the window, center, and
positive cutoff domain. It applies to the same original three-part
displacement on every such domain. -/
theorem exists_working_shape_first_price (J : ℕ) (φ : Label → X → ℝ)
    (ψ : MainPacket.Event Label d → X → ℝ) (initial : MainPacket.Event Label d → ℝ)
    (K Ω : Set X) (hc : IsCompact K) (op : IsOpen Ω) (inside : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (hψ : ∀ i, ContDiffOn ℝ ∞ (ψ i) Ω)
    (hp : ∀ i, 0 ≤ initial i) (hist : HistoryPrices) :
    ∃ B > (0:ℝ), ∀ w : Window Reg Label Donor Copy n d (criticalDim n),
      w.main.phase = φ → w.main.eventPhase = ψ → w.Valid (J+1) K Ω initial →
      hist.Covers w → ∀ V : Set X, IsOpen V → V ⊆ w.observations →
      (workingShapeWindow w V V).Valid (J+1) K Ω initial ∧
      WeightedJetBound (J+1) nativeScale V (fderiv ℝ w.old) w.oldPrice ∧
      WeightedJetBound (J+1) nativeScale V (fderiv ℝ (w.μ⁻¹ • w.Z)) B := by
  obtain ⟨B,hB,buy⟩ := exists_terminal_divided_position_price
    (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (J+1) φ ψ initial K Ω hc op inside hφ hψ hp hist
  refine ⟨B,hB,?_⟩
  intro w phase eventPhase valid paid V opened sub
  exact workingShapeWindow_firsts valid (buy w phase eventPhase (.of_valid valid) paid) opened sub

/-- Smoothness of the divided displacement follows from the reached
position and the old map in the same native chart. The centering
constant is the displacement at the actual chart center. -/
theorem workingShapeWindow_displacement_smooth (w : Window Reg Label Donor Copy n d N)
    (V : Set X) (reached : X → CriticalEmbedding.E N) (offset : CriticalEmbedding.E N)
    (same : EqOn reached (fun y => (w.old+w.Z) y-offset) w.domain)
    (sub : V ⊆ w.domain) (old : ContDiffOn ℝ ∞ w.old V)
    (out : ContDiffOn ℝ ∞ reached V) :
    ContDiffOn ℝ ∞ (w.μ⁻¹ • w.Z) V := by
  have smooth : ContDiffOn ℝ ∞ (fun y => reached y+offset-w.old y) V :=
    (out.add contDiffOn_const).sub old
  have hz : ContDiffOn ℝ ∞ w.Z V := smooth.congr (by
    intro y hy
    have e := same (sub hy)
    change reached y = w.old y + w.Z y - offset at e
    rw [e]
    abel)
  exact hz.const_smul (w.μ⁻¹ : ℝ)

section Atlas

variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M]
  [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [Fintype «ι»]

set_option maxHeartbeats 200000 in
/-- A positive original partition term supplies an entire native open
ball in the funded observations. Its closed half-radius core is a
neighborhood of the same material point for any given centers and
positive terminal scale. -/
theorem funded_shape_domains_cover (atlas : BufferedScalarAtlas «ι» n M)
    (center : «ι» → X) (s : Scale) (x : M) :
    ∃ i : «ι», ∃ y : X, ∃ V S : Set X,
      let pt := fun z : X => center i+(s:ℝ) • z
      (BufferedScalarAtlas.chart atlas i).symm (pt y) = x ∧ IsOpen V ∧ IsClosed S ∧ S ∈ 𝓝 y ∧
      S ⊆ V ∧ V ⊆ pt ⁻¹' tsupport (BufferedScalarAtlas.cutoff atlas i : X → ℝ) ∧
      ∀ z ∈ V, BufferedScalarAtlas.cutoff atlas i (pt z)=1 := by
  trace_state
  obtain ⟨i,positive⟩ := SmoothPartitionOfUnity.exists_pos_of_mem (BufferedScalarAtlas.part atlas) (mem_univ x)
  have active : x∈tsupport ((BufferedScalarAtlas.part atlas) i) := subset_tsupport _ positive.ne'
  trace_state
  let c := BufferedScalarAtlas.chart atlas i x
  let pt := fun z : X => center i+(s:ℝ) • z
  let y := (s:ℝ)⁻¹ • (c-center i)
  have pt_y : pt y = c := by
    dsimp [pt,y]
    rw [smul_smul, mul_inv_cancel₀ s.property.ne', one_smul]
    abel
  trace_state
  have cont : Continuous pt := continuous_const.add (continuous_const_smul (T := X) (s : ℝ))
  trace_state
  let V := pt ⁻¹' Metric.ball c (BufferedScalarAtlas.radius atlas)
  let S := pt ⁻¹' Metric.closedBall c ((BufferedScalarAtlas.radius atlas)/2)
  have mem : pt y ∈ Metric.ball c ((BufferedScalarAtlas.radius atlas)/2) := by
    rw [pt_y]
    exact Metric.mem_ball_self (half_pos (BufferedScalarAtlas.radius_pos atlas))
  trace_state
  have half_mem : pt ⁻¹' Metric.ball c ((BufferedScalarAtlas.radius atlas)/2) ∈ 𝓝 y :=
    (Metric.isOpen_ball.preimage cont).mem_nhds mem
  trace_state
  have core : S ∈ 𝓝 y := Filter.mem_of_superset half_mem
    (fun _ hz => Metric.ball_subset_closedBall hz)
  trace_state
  have small : S ⊆ V := fun _ hz =>
    Metric.closedBall_subset_ball (half_lt_self (BufferedScalarAtlas.radius_pos atlas)) hz
  trace_state
  have plateau (z : X) (hz : z ∈ V) : BufferedScalarAtlas.cutoff atlas i (pt z)=1 :=
    BufferedScalarAtlas.plateau atlas i x active hz
  trace_state
  refine ⟨i,y,V,S,?_,Metric.isOpen_ball.preimage cont,Metric.isClosed_closedBall.preimage cont,
    core,small,?_,plateau⟩
  · change (BufferedScalarAtlas.chart atlas i).symm (pt y)=x
    rw [pt_y]
    exact (BufferedScalarAtlas.chart atlas i).left_inv (BufferedScalarAtlas.subordinate atlas i active)
  · intro z hz
    exact subset_tsupport _ (ne_of_eq_of_ne (plateau z hz) one_ne_zero)

end Atlas

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
