import CriticalEmbedding.Feedback.RegisteredCellAnglePrice
import CriticalEmbedding.Feedback.RegisteredAngularIntegralTolerance

/-! Keep the unprojected Haar address, the whole jet, its original stem
and the live normal field together. The bound and modulus are both fixed
before this particular pulse, point and angular law are selected. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing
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
local notation "Slot" => RegisteredGroundSlot Fibre n h

/-- A single larger angular window and one gate serve every original sheet
on the already installed physical room. The middle closed ball can be
used for all compact center sets, independently of the angle variable. -/
theorem registered_angular_window (y : Model) {u : ℝ} (hu : 0 < u)
    (room : Set Model) (contained : room ⊆ ball y (32*u)) :
    let window := ball y (64*u)
    let centers := closedBall y (40*u)
    IsOpen window ∧ IsCompact centers ∧ closure room ⊆ interior centers ∧
    centers ⊆ window ∧ room ⊆ window ∧
    ∃ gate : Model → ℝ, ContDiff ℝ ∞ gate ∧ tsupport gate ⊆ window ∧
      ∀ z ∈ room, gate z = 1 := by
  intro window centers
  let gate : ContDiffBump y := ⟨42*u,48*u,by positivity,by linarith⟩
  have fit : closure room ⊆ interior centers := by
    have cover : closure room ⊆ closedBall y (32*u) :=
      closure_minimal (contained.trans ball_subset_closedBall) isClosed_closedBall
    exact cover.trans ((closedBall_subset_ball (show 32*u < 40*u by linarith)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball))
  have small : centers ⊆ window := closedBall_subset_ball (show 40*u < 64*u by linarith)
  refine ⟨isOpen_ball,isCompact_closedBall _ _,fit,small,contained.trans
    (ball_subset_ball (show 32*u ≤ 64*u by linarith)),gate,gate.contDiff,?_,?_⟩
  · rw [gate.tsupport_eq]
    exact closedBall_subset_ball (show gate.rOut < 64*u by dsimp [gate]; linarith)
  · intro z hz
    have innerBall : z ∈ ball y gate.rIn := ball_subset_ball
      (show 32*u ≤ gate.rIn by dsimp [gate]; linarith) (contained hz)
    exact (gate.eventuallyEq_one_of_mem_ball innerBall).eq_of_nhds

/-- The geometric inputs on the output chart are exactly the two prices
on the large physical ball and the prescribed slot projection. The angle
scale may be zero, with the very same original field and labels. -/
theorem registered_frozen_slot_price
    (L₀ : Set Θ) (μ : Measure Θ)
    (og : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
    {cap : ℝ} (cp : 0 < cap) (scale : cap ≤ cell.scale)
    (B V : Set JRaw) (cb : IsCompact B) (inside : V ⊆ B) (cl : IsCompact L₀)
    (paid : ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap →
      cell.works tensor metric basis src μ L₀ w)
    (fee : ℝ) :
    ∃ price > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ ε ∧
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace Model M] [IsManifold 𝓘(ℝ,Model) ∞ M]
      {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (R N : NormalMeanChart Fibre h F e σ)
      (v : JRaw), v ∈ V → ∀ (stem : A) (y : R.domain),
    let raw := fun z : Model => (stem,(N.row z,fderiv ℝ N.row z))
    let addr := fun p : Model × Θ => (raw p.1,p.2)
    let face := fun p => src.chart (1,cell.angle (addr p))
    let shift := fun z => cell.sectionPoint (raw z)
    ∀ (G : NativeAngularField (Z:=Θ) N basis (fderiv ℝ N.row) face (y.val,shift y.val)),
      (∀ p, G.right p = cell.right (addr p)) → (∀ p, G.hessian p = cell.hessian (addr p)) →
      (∀ p, p.1 ∈ N.domain → addr p ∈ cell.guard → p ∈ G.guard) →
      ∀ window : Set Model, R.domain ⊆ window → window ⊆ N.domain → R.row = N.row →
      (∀ z ∈ window, dist (raw z) v ≤ cap/2) →
      (∀ z ∈ R.domain, ‖N.row z‖ ≤ fee ∧ ‖R.frame z‖ ≤ fee) →
      (∀ z ∈ R.domain, dist (N.row z,fderiv ℝ N.row z)
          (N.row y.val,fderiv ℝ N.row y.val) ≤ δ ∧ dist (R.frame z) (R.frame y.val) ≤ δ) →
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      [MeasurableSpace Z] [BorelSpace Z] (body : Set Z)
      (read : Z →L[ℝ] Θ), MapsTo read body L₀ →
      ∀ a ∈ Icc (0:ℝ) cap,
      let slot : Model → body → Slot := registeredAngularSlot R N G shift read a
      ContDiffOn ℝ ∞ shift window ∧
      (∀ z ∈ window, ∀ θ : body, (z,shift z + a • read θ.val) ∈ G.guard) ∧
      ∀ z ∈ R.domain, ∀ θ : body,
        ‖slot z θ‖ ≤ price ∧ ‖slot z θ-slot y.val θ‖ ≤ ε := by
  obtain ⟨K,hK,uniform⟩ := registered_cell_angle_price tensor metric basis src cell L₀ μ
    og smooth cp scale B V cb inside cl paid
  refine ⟨max fee K,hK.trans_le (le_max_right _ _),?_⟩
  intro ε hε
  obtain ⟨δ,hδ,travel⟩ := uniform ε hε
  refine ⟨min ε δ,lt_min hε hδ,min_le_left _ _,?_⟩
  intro M _ _ _ F e σ R N v hv stem y raw addr face shift G right hessian guard window cover sub eqn close
    cash move Z _ _ _ _ _ body read labels a ha slot
  have works (z : Model) (hz : z ∈ window) : cell.works tensor metric basis src μ L₀ (raw z) :=
    paid v hv _ ((close z hz).trans (half_le_self cp.le))
  have jet : ContDiffOn ℝ ∞ raw N.domain :=
    contDiffOn_const.prodMk (N.rowSmooth.prodMk
      (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)))
  constructor
  · intro z hz
    exact ((works z hz).2.1.comp z
      (jet.contDiffAt (N.openDomain.mem_nhds (sub hz)))).contDiffWithinAt
  constructor
  · intro z hz θ
    refine guard _ (sub hz) ?_
    change (raw z,cell.sectionPoint (raw z) + a • read θ.val) ∈ cell.guard
    by_cases zero : a = 0
    · simpa only [zero,zero_smul,add_zero] using (works z hz).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := works z hz
    exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm zero)) (ha.2.trans scale)).1 (labels θ.property)
  intro z hz θ
  have low := (move z hz).1
  have distRaw : dist (raw z) (raw y.val) ≤ δ := by
    rw [show raw z = (stem,(N.row z,fderiv ℝ N.row z)) from rfl,
      show raw y.val = (stem,(N.row y.val,fderiv ℝ N.row y.val)) from rfl, Prod.dist_eq]
    exact max_le (by rw [dist_self];exact hδ.le) (low.trans (min_le_right _ _))
  have read₀ (x : Model) : slot x θ =
      ((N.row x,R.frame x),registeredCellAngle tensor metric basis src cell (raw x) a (read θ.val)) := by
    dsimp only [slot,registeredAngularSlot,NativeAngularField.gaussianMass]
    rw [eqn,right,hessian] <;> rfl
  have size := (travel v hv (raw z) (close z (cover hz)) a ha (read θ.val) (labels θ.property)).1
  have drift := (travel v hv (raw y.val) (close _ (cover y.property)) a ha (read θ.val)
    (labels θ.property)).2 (raw z) (close z (cover hz)) distRaw
  constructor
  · rw [read₀,Prod.norm_def,Prod.norm_def]
    exact max_le_max (max_le (cash z hz).1 (cash z hz).2) size
  · rw [read₀,read₀,← dist_eq_norm,Prod.dist_eq,Prod.dist_eq]
    refine max_le (max_le ?_ ((move z hz).2.trans (min_le_left _ _))) ?_
    · exact ((le_max_left _ _).trans low).trans (min_le_left _ _)
    · exact (dist_eq_norm _ _).trans_le drift

#print axioms registered_angular_window
#print axioms registered_frozen_slot_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
