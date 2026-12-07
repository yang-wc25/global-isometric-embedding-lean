import CriticalEmbedding.Convergence.PhysicalComparisonUnits
import CriticalEmbedding.Convergence.PhysicalFiniteContinuation
import CriticalEmbedding.Endpoint.LocalConstruction

/-!
# One realized finite operation supplies the physical endpoint edge

The raw operation has one global native displacement, the difference of
its two realized states. Its chart representative supplies the velocity
germ. Its physical multiple `s • V` supplies the installment in the
endpoint parameter `μ`, so the movement of the actual map is `(s*μ) • V`.
The comparison and the intrinsic budget consequently use one operation.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

variable {A : BufferedScalarAtlas ι n M} {c : ι → E n} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
  {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {Fstar : M → E (criticalDim n)} {μ : ℝ} {r : ℕ}
  {β threshold : ℕ → ℝ} {ρ : ℝ} {p q : PhysicalIterationState (n := n) (M := M)}

/-- Take a partition chart covering the given point. In that chart the
germ is the actual velocity composed with the inverse native chart. Its
zeroth and all requested higher jet prices are fields of the same step. -/
noncomputable def PhysicalFiniteStep.movingVelocityGerm
    (op : PhysicalFiniteStep (n := n) (M := M) A c s hs B g Fstar ((s : ℝ)*μ) β threshold ρ r p q)
    (grade : (B (r+1)).grade = Checks.outputGrade (blockExponent (r+1))) (x : M) :
    Endpoint.MovingVelocityGerm (n := n) (N := criticalDim n) (M := M)
      A.chart A.observationBody (μ • ((s : ℝ) • PhysicalIterationState.move p q))
      s μ r p.amplitude (B r).velocityPrice (β r) x := by
  classical
  let i := Classical.choose (A.native_windows_cover c s x)
  have cover := Classical.choose_spec (A.native_windows_cover c s x)
  let ob := A.nativeCharts c s i
  let y := ob x
  have hx : x ∈ ob.source := cover.1
  have hy : y ∈ A.observationSet c s i := A.native_window_subset_cutoff c s hs i (subset_closure cover.2)
  let V : M → Y := PhysicalIterationState.move p q
  let u := V ∘ (ob.symm : X → M)
  have region : c i + (s : ℝ) • y ∈ tsupport (A.cutoff i) := by
    change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hy
    rwa [nativeOuterCutoff_tsupport] at hy
  have member : x ∈ A.observationBody i :=
    ⟨c i + (s : ℝ) • y,region,ob.left_inv hx⟩
  refine ⟨i,member,c i,u,ob.target,ob.open_target,ob.map_source hx,?_,?_,?_,?_⟩
  · exact ((p.move_smooth q).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s))).contDiffOn
  · filter_upwards [ob.open_source.mem_nhds hx] with z hz
    change μ • ((s : ℝ) • V z) = ((s : ℝ)*μ) • V (ob.symm (ob z))
    rw [ob.left_inv hz,smul_smul,mul_comm μ]
  · change ‖V (ob.symm (ob x))‖ ≤ _
    rw [ob.left_inv hx]
    exact op.value x
  · intro j hj
    rw [norm_iteratedFDeriv_fderiv]
    have bound := (op.correction i y hy).2 j (by simpa only [grade] using hj)
    rwa [op.outgoing] at bound

/-- The full endpoint packet of this edge. The comparison uses both
components of the physical coupled smoothing at the very input width,
and the update, chart germs and comparison all use `q.position-p.position`. -/
noncomputable def PhysicalFiniteStep.localPhysicalPairEdge
    (op : PhysicalFiniteStep (n := n) (M := M) A c s hs B g Fstar ((s : ℝ)*μ) β threshold ρ r p q)
    (hμ : μ ≠ 0) (grades : ∀ j, (B j).grade = Checks.outputGrade (blockExponent j))
    (heps : (B r).ε = blockExponent r/2048) (hβ0 : 0 ≤ β r) (hβ : 2*β r ≤ blockExponent r/4096) :
    Endpoint.LocalPhysicalPairEdge (n := n) (M := M)
      A (B r) g Fstar ((s : ℝ) • p.position) ((s : ℝ) • q.position)
      ((s : ℝ) • PhysicalIterationState.move p q) r c s hs μ p.amplitude (B r).velocityPrice (β r) := by
  let V : M → Y := PhysicalIterationState.move p q
  have hV : ContMDiff IM IY ∞ V := p.move_smooth q
  have hm : (B r).grade ≤ (B (r+1)).grade := by rw [grades,grades]; exact physicalOutputGrade_mono r
  have decay := operation_decay_powers (r := r) (h := p.amplitude)
    (B := p.incomingExponent) (β := β r) p.positive p.small.le hβ0 hβ op.input.2
  have ratio : q.width/p.width ≤ p.amplitude^(B r).ε := by
    apply (show q.width/p.width ≤ p.amplitude^(blockExponent r/2) by
      rw [op.outgoing]
      simpa only [PhysicalIterationState.width,pow_one] using decay.1 1 (by omega)).trans
    apply Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    rw [heps]
    linarith only [blockExponent_pos r]
  refine {
    update := ?_
    regular := (show ContDiff ℝ ∞ (fun v : Y => (s : ℝ) • v) from contDiff_id.const_smul _).contMDiff.comp hV
    u := p.width
    v := q.width
    u_pos := p.width_pos
    u_le_one := p.width_le_one
    v_pos := q.width_pos
    ratio := ratio
    source := TransferSourceTables.change_units (TransferAtlas.ofBufferedScalarAtlas A c s hs)
      (B r) g Fstar p.position s hs hμ p.width_pos.le
      (op.input.1.sourceTables (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r))
    germs := op.movingVelocityGerm (grades (r+1))
    comparison := ?_ }
  · exact (congrArg (fun W : M → Y => (s : ℝ) • W) (p.install q)).trans (smul_add _ _ _)
  · intro x
    obtain ⟨i,hx,hw⟩ := A.native_windows_cover c s x
    have hy := A.native_window_subset_cutoff c s hs i (subset_closure hw)
    let ob := A.nativeCharts c s i
    have native := (op.correction i (ob x) hy).current
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) hm
    have physical := TransferCorrectionAt.change_units
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) g Fstar p.position V hV s hs hμ
      p.amplitude p.width q.width q.width_pos.le ob (ob x) native
    have hb : 0 < p.width*p.amplitude^(B r).ε := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
    exact ⟨i,hx,hy,(transferCorrectionAt_iff_physicalPair A c s hs (B r) g Fstar ((s : ℝ) • p.position)
      ((s : ℝ) • V) μ p.amplitude p.width q.width hb ob (ob x)).mp physical⟩

end CriticalEmbedding.Convergence
end
