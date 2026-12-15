import CriticalEmbedding.Endpoint.SpatialPrimaryPolarization

/-! The two right vectors, original physical frequency and true Gaussian
mass vary uniformly on the same compact family of live jets. Prices are
chosen before any center, observer, sampling scale, or selected label. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing Endpoint.GaussianPrimary
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise
open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000


variable {n h : ℕ} {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))

local notation "Θ" => NativeMarkSource r cell.d
local notation "Angular" => StrongDual ℝ Model × (Fin 2 → StrongDual ℝ Model) × ℝ
local notation "Index" => JRaw × ℝ × Θ

def registeredCellAngle (w : JRaw) (a : ℝ) (θ : Θ) : Angular :=
  let point := (w,cell.sectionPoint w + a • θ)
  (src.chart (1,cell.angle point),cell.right point,
    nativeGaussianMass (markHessianForm (cell.hessian point)
      (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))

/-- All three entries come from the same point of the same marked cell.
The Gaussian mass is evaluated on the actual imaginary Hessian. -/
theorem registered_cell_angle_compact
    (L₀ : Set Θ) (μ : Measure Θ)
    (og : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
    {cap : ℝ} (cp : 0 < cap) (scale : cap ≤ cell.scale)
    (I : Set JRaw) (compact : IsCompact I) (cl : IsCompact L₀)
    (paid : ∀ w ∈ I, cell.works tensor metric basis src μ L₀ w) :
    let U := I ×ˢ (Icc (0:ℝ) cap ×ˢ L₀)
    ContinuousOn (fun p : Index => registeredCellAngle tensor metric basis src cell
      p.1 p.2.1 p.2.2) U := by
  intro U
  let point := fun p : Index => (p.1,cell.sectionPoint p.1 + p.2.1 • p.2.2)
  have address (p : Index) (hp : p ∈ U) : point p ∈ cell.guard := by
    have bought := paid p.1 hp.1
    by_cases h₀ : p.2.1 = 0
    · simpa only [point,h₀,zero_smul,add_zero] using bought.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := bought
    exact (fiber p.2.1 (lt_of_le_of_ne hp.2.1.1 (Ne.symm h₀)) (hp.2.1.2.trans scale)).1 hp.2.2
  have ptReg (p : Index) (hp : p ∈ U) : ContDiffAt ℝ ∞ point p :=
    contDiffAt_fst.prodMk (((paid p.1 hp.1).2.1.comp p contDiffAt_fst).add
      ((contDiffAt_fst.comp p contDiffAt_snd).smul (contDiffAt_snd.comp p contDiffAt_snd)))
  have face : ContinuousOn (fun p : Index => src.chart (1,cell.angle (point p))) U := by
    intro p hp
    have regular : ContDiffAt ℝ ∞ (fun q : Index => src.chart (1,cell.angle (point q))) p :=
      src.chart.contDiff.contDiffAt.comp p
        (contDiffAt_const.prodMk ((smooth.2.2.2.contDiffAt (og.mem_nhds (address p hp))).comp p
          (ptReg p hp)))
    exact regular.continuousAt.continuousWithinAt
  have both : ContinuousOn (fun p : Index => cell.right (point p)) U := by
    intro p hp
    have regular : ContDiffAt ℝ ∞ (fun q : Index => cell.right (point q)) p :=
      contDiffAt_pi.mpr fun i => ((smooth.1 i).contDiffAt (og.mem_nhds (address p hp))).comp p
        (ptReg p hp)
    exact regular.continuousAt.continuousWithinAt
  let form := fun p : Index => markHessianForm (cell.hessian (point p))
    (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have cont : ContinuousOn form U := by
    intro p hp
    have hess : ContDiffAt ℝ ∞ (fun q : Index => cell.hessian (point q)) p :=
      (smooth.2.2.1.contDiffAt (og.mem_nhds (address p hp))).comp p (ptReg p hp)
    have entries (i j : Fin n) : ContDiffAt ℝ ∞ (fun q : Index => cell.hessian (point q) i j) p :=
      contDiffAt_pi.mp (contDiffAt_pi.mp hess i) j
    have regular : ContDiffAt ℝ ∞ form p := by
      unfold form markHessianForm materialPhaseBilinear
      fun_prop
    exact regular.continuousAt.continuousWithinAt
  have positive (p : U) : ∀ x : Model, x ≠ 0 → 0 < form p.val x x := by
    have sample := ((paid p.val.1 p.property.1).2.2.2.2.2.2.2.2.2.2.2.1
      (point p.val) (address p.val p.property)).1
    exact markHessianForm_definite (cell.hessian (point p.val))
      (EuclideanSpace.equiv (Fin n) ℝ) sample.2.2.1 sample.2.2.2.2.1
  have compactU : IsCompact U := compact.prod (isCompact_Icc.prod cl)
  letI : CompactSpace U := isCompact_iff_compactSpace.mp compactU
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  have mass : ContinuousOn (fun p => nativeGaussianMass (form p)) U :=
    continuousOn_iff_continuous_restrict.mpr (nativeGaussianMass_continuous
      (fun p : U => form p.val) (continuousOn_iff_continuous_restrict.mp cont) positive)
  exact face.prodMk (both.prodMk mass)

private theorem registered_cell_half_tube (B V : Set A) (cb : IsCompact B)
    (inside : V ⊆ B) {cap : ℝ} (cp : 0 < cap) :
    ∃ I : Set A, IsCompact I ∧ (∀ w ∈ I, ∃ v ∈ V, dist w v ≤ cap) ∧
      ∀ v ∈ V, ∀ w : A, dist w v ≤ cap/2 → w ∈ I := by
  letI : ProperSpace A := FiniteDimensional.proper ℝ A
  let I := (fun p : A × A => p.1 + p.2) ''
    ((closure V) ×ˢ Metric.closedBall (0 : A) (cap/2))
  have cv : IsCompact (closure V) :=
    cb.of_isClosed_subset isClosed_closure (closure_minimal inside cb.isClosed)
  refine ⟨I,(cv.prod (isCompact_closedBall _ _)).image
    (show Continuous (fun p : A × A => p.1 + p.2) from continuous_fst.add continuous_snd),?_,?_⟩
  · rintro _ ⟨⟨x,u⟩,⟨inV,smallU⟩,rfl⟩
    have hu : ‖u‖ ≤ cap/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using smallU
    have dx : dist (x+u) x ≤ cap/2 := by simpa only [dist_eq_norm,add_sub_cancel_left] using hu
    obtain ⟨v,hv,almost⟩ := Metric.mem_closure_iff.mp inV (cap/2) (half_pos cp)
    change dist x v < cap/2 at almost
    exact ⟨v,hv,(dist_triangle (x+u) x v).trans (by linarith)⟩
  · intro v hv w hw
    refine ⟨(v,w-v),⟨subset_closure hv,?_⟩,?_⟩
    · change dist (w-v) 0 ≤ cap/2
      rw [dist_zero_right,← dist_eq_norm]
      exact hw
    · change v + (w-v) = w
      abel

private theorem registered_cell_read_price
    {S T Y : Type*} [PseudoMetricSpace S] [PseudoMetricSpace T] [NormedAddCommGroup Y]
    (I V : Set S) (L₀ : Set T) (ci : IsCompact I) (cl : IsCompact L₀)
    (cap : ℝ) (sub : ∀ v ∈ V, ∀ w : S, dist w v ≤ cap/2 → w ∈ I)
    (f : S → ℝ → T → Y)
    (cont : ContinuousOn (fun p : S × ℝ × T => f p.1 p.2.1 p.2.2)
      (I ×ˢ (Icc (0:ℝ) cap ×ˢ L₀))) :
    ∃ K > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ v ∈ V, ∀ w : S, dist w v ≤ cap/2 →
      ∀ a ∈ Icc (0:ℝ) cap, ∀ θ ∈ L₀,
        ‖f w a θ‖ ≤ K ∧ ∀ z : S, dist z v ≤ cap/2 → dist z w ≤ δ →
          ‖f z a θ - f w a θ‖ ≤ ε := by
  let U := I ×ˢ (Icc (0:ℝ) cap ×ˢ L₀)
  have cu : IsCompact U := ci.prod (isCompact_Icc.prod cl)
  obtain ⟨K,bound⟩ := cu.exists_bound_of_continuousOn cont
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro ε hε
  obtain ⟨δ,hδ,move⟩ := Metric.uniformContinuousOn_iff.mp
    (cu.uniformContinuousOn_of_continuous cont) ε hε
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro v hv w hw a ha θ hθ
  have ok : (w,a,θ) ∈ U := ⟨sub v hv w hw,ha,hθ⟩
  refine ⟨(bound _ ok).trans (le_max_right _ _),?_⟩
  intro z hz tiny
  have good : (z,a,θ) ∈ U := ⟨sub v hv z hz,ha,hθ⟩
  have nearby : dist (z,a,θ) (w,a,θ) < δ := by
    rw [Prod.dist_eq]
    change max (dist z w) (dist (a,θ) (a,θ)) < δ
    rw [dist_self, max_eq_left dist_nonneg]
    exact tiny.trans_lt (half_lt_self hδ)
  simpa only [dist_eq_norm] using (move _ good _ ok nearby).le

/-- No closedness of the active label set is required. We pay on the
closure of its half tube; every such point is still covered by a genuine
open-label witness in the original full tube. -/
theorem registered_cell_angle_price
    (L₀ : Set Θ) (μ : Measure Θ)
    (og : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
    {cap : ℝ} (cp : 0 < cap) (scale : cap ≤ cell.scale)
    (B V : Set JRaw) (cb : IsCompact B) (inside : V ⊆ B) (cl : IsCompact L₀)
    (paid : ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap →
      cell.works tensor metric basis src μ L₀ w) :
    let f := registeredCellAngle tensor metric basis src cell
    ∃ K > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap/2 →
      ∀ a ∈ Icc (0:ℝ) cap, ∀ θ ∈ L₀,
        ‖f w a θ‖ ≤ K ∧ ∀ z : JRaw, dist z v ≤ cap/2 → dist z w ≤ δ →
          ‖f z a θ - f w a θ‖ ≤ ε := by
  intro f
  set_option synthInstance.maxHeartbeats 160000 in
  obtain ⟨I,ci,left,right⟩ := registered_cell_half_tube B V cb inside cp
  have works : ∀ w ∈ I, cell.works tensor metric basis src μ L₀ w := by
    intro w hw
    obtain ⟨v,hv,hwv⟩ := left w hw
    exact paid v hv w hwv
  exact registered_cell_read_price I V L₀ ci cl cap right f
    (registered_cell_angle_compact tensor metric basis src cell L₀ μ og smooth cp scale
      I ci cl works)

#print axioms registered_cell_angle_compact
#print axioms registered_cell_angle_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
