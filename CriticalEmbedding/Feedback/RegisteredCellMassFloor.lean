import CriticalEmbedding.Feedback.RegisteredCellAnglePrice

/-! A single positive lower mass on every actual half-tube, including
zero angular scale. All extrema are taken before choosing a physical
row, and no positivity of a body integral is substituted for this
pointwise statement. -/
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

private theorem registered_thick_store {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (B V : Set Y) (cb : IsCompact B) (sub : V ⊆ B) {d : ℝ} (pos : 0 < d) :
    ∃ I : Set Y, IsCompact I ∧ (∀ y ∈ I, ∃ x ∈ V, dist y x ≤ d) ∧
      ∀ x ∈ V, ∀ y, dist y x ≤ d/2 → y ∈ I := by
  letI : ProperSpace Y := FiniteDimensional.proper ℝ Y
  by_cases hv : V.Nonempty
  · obtain ⟨origin,_⟩ := hv
    obtain ⟨R,bound⟩ := cb.exists_bound_of_continuousOn
      (f:=fun z => dist z origin) (continuous_id.dist continuous_const).continuousOn
    let tube := {y : Y | ∃ x ∈ V, dist y x ≤ d/2}
    have paid : tube ⊆ closedBall origin (d/2+R) := by
      rintro y ⟨x,hx,nearby⟩
      have r : dist x origin ≤ R := by
        simpa only [Real.norm_of_nonneg dist_nonneg] using bound x (sub hx)
      exact mem_closedBall.mpr ((dist_triangle y x origin).trans (add_le_add nearby r))
    refine ⟨closure tube,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal paid isClosed_closedBall),?_,fun x hx y h => subset_closure ⟨x,hx,h⟩⟩
    intro y hy
    obtain ⟨z,⟨x,hx,xz⟩,close⟩ := Metric.mem_closure_iff.mp hy (d/2) (half_pos pos)
    exact ⟨x,hx,(dist_triangle y z x).trans ((add_le_add close.le xz).trans_eq (add_halves d))⟩
  · exact ⟨∅,isCompact_empty,fun _ h => False.elim h,fun x hx => False.elim (hv ⟨x,hx⟩)⟩

private theorem registered_compact_tube_floor {Y Z : Type*} [MetricSpace Y] [TopologicalSpace Z]
    {I V : Set Y} {L : Set Z} {cap : ℝ} (f : Y × ℝ × Z → ℝ)
    (U : Set (Y × ℝ × Z)) (cu : IsCompact U)
    (con : ContinuousOn f U) (pos : ∀ p∈U, 0 < f p)
    (thick : ∀ v ∈ V, ∀ w, dist w v ≤ cap/2 → w ∈ I)
    (member : ∀ w ∈ I, ∀ a ∈ Icc (0:ℝ) cap, ∀ θ ∈ L, (w,a,θ) ∈ U) :
    ∃ lower > (0:ℝ), ∀ v ∈ V, ∀ w, dist w v ≤ cap/2 →
      ∀ a ∈ Icc (0:ℝ) cap, ∀ θ ∈ L, lower ≤ f (w,a,θ) := by
  by_cases somePt : U.Nonempty
  · obtain ⟨p,hp,minimum⟩ := cu.exists_isMinOn somePt con
    exact ⟨f p,pos p hp,fun v hv w hw a ha θ hθ =>
      minimum (member w (thick v hv w hw) a ha θ hθ)⟩
  · exact ⟨1,one_pos,fun v hv w hw a ha θ hθ =>
      False.elim (somePt ⟨(w,a,θ),member w (thick v hv w hw) a ha θ hθ⟩)⟩

/-- Every authorized point in a half-tube is controlled using the same
guard and imaginary Hessian as its original candidate. -/
theorem registered_cell_floor
    (L₀ : Set Θ) (μ : Measure Θ)
    (og : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
    {cap : ℝ} (cp : 0 < cap) (scale : cap ≤ cell.scale)
    (B V : Set JRaw) (cb : IsCompact B) (inside : V ⊆ B) (cl : IsCompact L₀)
    (paid : ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap →
      cell.works tensor metric basis src μ L₀ w) :
    ∃ lower > (0:ℝ), ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap/2 →
      ∀ a ∈ Icc (0:ℝ) cap, ∀ θ ∈ L₀,
        lower ≤ (registeredCellAngle tensor metric basis src cell w a θ).2.2 := by
  set_option synthInstance.maxHeartbeats 160000 in
  obtain ⟨I,ci,left,right⟩ := registered_thick_store B V cb inside cp
  have works : ∀ w ∈ I, cell.works tensor metric basis src μ L₀ w := by
    intro w hw
    obtain ⟨v,hv,hwv⟩ := left w hw
    exact paid v hv w hwv
  let U := I ×ˢ (Icc (0:ℝ) cap ×ˢ L₀)
  let f := fun p : Index => (registeredCellAngle tensor metric basis src cell p.1 p.2.1 p.2.2).2.2
  have con : ContinuousOn f U := (registered_cell_angle_compact tensor metric basis src cell
    L₀ μ og smooth cp scale I ci cl works).snd.snd
  have pos (p : Index) (hp : p ∈ U) : 0 < f p := by
    let point := (p.1,cell.sectionPoint p.1 + p.2.1 • p.2.2)
    have bought := works p.1 hp.1
    have inGuard : point ∈ cell.guard := by
      by_cases h₀ : p.2.1 = 0
      · simpa only [point,h₀,zero_smul,add_zero] using bought.1
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := bought
      exact (fiber p.2.1 (lt_of_le_of_ne hp.2.1.1 (Ne.symm h₀)) (hp.2.1.2.trans scale)).1 hp.2.2
    have sample := (bought.2.2.2.2.2.2.2.2.2.2.2.1 point inGuard).1
    exact nativeGaussianMass_pos _ (markHessianForm_definite (cell.hessian point)
      (EuclideanSpace.equiv (Fin n) ℝ) sample.2.2.1 sample.2.2.2.2.1)
  have cu : IsCompact U := ci.prod (isCompact_Icc.prod cl)
  exact registered_compact_tube_floor (L:=L₀) f U cu con pos right
    (fun _ hw _ ha _ hθ => ⟨hw,ha,hθ⟩)

#print axioms registered_cell_floor
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
