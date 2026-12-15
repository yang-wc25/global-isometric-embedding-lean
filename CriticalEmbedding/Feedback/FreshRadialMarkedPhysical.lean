import CriticalEmbedding.Feedback.FreshRadialAnchorMarked

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
variable {σ : ℝ} (N : NormalMeanChart S k F e σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
variable (basis : Module.Basis κ ℝ (N.row o).ker)
open OrdinaryRecursionMaterial
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Carrier" => (κ → Fin n → ℂ)
local notation "Args" => ((κ → S) × StrongDual ℝ X)
open scoped Matrix.Norms.Elementwise MatrixOrder
local notation "Idx" => Fin n
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Wide" => (Fin n → Matrix κ (Fin n) ℂ)
local notation "Cases" => ((κ → S) × StrongDual ℝ X × (X →L[ℝ] S →L[ℝ] S) ×
  (X →L[ℝ] X) × (Fin n → Fin n → ℝ))
local notation "e₀" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "dual₀" => InnerProductSpace.toDual ℝ X


local notation "Block" => ((Fin n → Fin n → ℂ) × (Fin n → Fin 2 → ℂ))
local notation "Fees" => (Fin n → κ → ℂ)
local notation "Lens" => (Fin 2 → κ → ℂ)
local notation "Space₀" => (Block × Cases × Fees × Lens × (Fin n → ℂ))

namespace FreshRoom
open FreshTable
local notation "Axis" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "Mark" => (Matrix (Fin n) (Fin n) ℂ × StrongDual ℝ X)
local notation "Pair" => Matrix (Fin n) (Fin 2) ℂ

private theorem measured_zero_ball {V : Type*} [NormedAddCommGroup V]
    (x : V) {r : ℝ} (value : ‖x‖ ≤ r) : x ∈ closedBall (0:V) r := by
  rw [mem_closedBall,dist_zero_right]
  exact value

/-- A single parameter room chosen before the installation. The only
variable data are the measured raw mark, the bounded projection derivative
and the fixed-pivot section; no hypotheses on a later history are used. -/
theorem native_room (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (marks : Set Mark) (closed : IsCompact marks)
    (symmetric : ∀ y ∈ marks, y.1.transpose = y.1)
    (positive : ∀ y ∈ marks, (phaseImaginaryWeight y.1).PosDef)
    (s : ℕ) (mat : Set Block) (cm : IsCompact mat)
    (safe : ∀ x∈mat, PoleSafe s (Matrix.of x.2))
    (sec : Set Fees) (cs : IsCompact sec) (P fee : ℝ) (np : 0 ≤ fee) :
    ∃ K : Set Space₀, IsCompact K ∧
    (∀ i t, ContDiffOn ℝ ∞ (fun x => hessian x i t) K) ∧
    (∀ i a t, ContDiffOn ℝ ∞ (fun x => carrier j x i a t) K) ∧
    (∀ i a t, ContDiffOn ℝ ∞ (fun x => direction j x i a t) K) ∧
    (∀ i a, ContDiffOn ℝ ∞ (fun x => selector x i a) K) ∧
    (∀ i a, ContDiffOn ℝ ∞ (fun x => left x i a) K) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun x => right x i) K) ∧
    (∀ i a, ContDiffOn ℝ ∞ (fun x => projection x i a) K) ∧
    (∀ x ∈ K, PoleSafe s (projection x)) ∧
    ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F e σ) {o : X}
      (c : KernelAtlasChart N.row (N.row o).ker o) (b : OrthonormalBasis κ ℝ (N.row o).ker),
      N.stress=j → c.domain ⊆ N.domain →
      c.coordinates=(N.row o).ker.orthogonalProjectionOnto →
      (∀ y ∈ c.domain, ‖c.inclusion y‖ ≤ 2) →
      ∀ (T : OrdinaryRecursionMaterial N c Z)
        {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
        (cols : Matrix Idx τ ℂ) (p : Z) (hp : p ∈ T.domain),
      let basis₀ := freshRadial_basis N c b
      let z := T.center p
      let W := T.coframe p hp
      let st := (T.arrays basis₀ p).inCoframe W (nativeRoot (T.hessian p))
      (T.hessian p,T.frequency p) ∈ marks →
      (fun i l => whitenedHessian (T.hessian p) i l,fun i l => T.projected basis₀ p i l) ∈ mat →
      (fun i a => sectionAt T basis₀ probe cols p i a) ∈ sec →
      ‖fderiv ℝ (graphMaterialProjection N) z‖ ≤ P →
      (∀ l, ‖T.leftMark p l‖ ≤ fee) → ‖nativeRightColumn (T.rightMark p)‖ ≤ fee →
      ∃ x ∈ K,
        whitenedHessian (T.hessian p) = hessian x ∧
        spatialEntries st.carrier (W z) = carrier j x ∧
        (fun i => st.direction i (W z)) = direction j x ∧
        sectionAt T basis₀ probe cols p = selector x ∧
        T.left basis₀ p = left x ∧ nativeRightColumn (T.rightMark p) = right x ∧
        T.projected basis₀ p = projection x := by
  have sh (i l : Idx) : ContDiffOn ℝ ∞ (fun y : Mark => y.1 i l) marks :=
    (show ContDiff ℝ ∞ (fun y : Mark => y.1 i l) by fun_prop).contDiffOn
  obtain ⟨cf,cr,_,_,back,_,_,_,frame⟩ :=
    native_compact_coframe_prices marks marks (Subset.refl _) closed Prod.fst Prod.snd sh
      continuousOn_snd symmetric positive
  let phys : Set Cases := closedBall (0:κ → S) 2 ×ˢ (Prod.snd '' marks) ×ˢ
    closedBall (0:X →L[ℝ] S →L[ℝ] S) P ×ˢ closedBall (0:X →L[ℝ] X) back ×ˢ
    ((fun (p : Mark) (i l : Idx) => nativeRoot p.1 i l) '' marks)
  let lhs := closedBall (0:Lens) (2*fee)
  let rhs := closedBall (0:Fin n → ℂ) fee
  have cp : IsCompact phys := by
    letI := FiniteDimensional.proper ℝ (κ → S)
    letI := FiniteDimensional.proper ℝ (X →L[ℝ] S →L[ℝ] S)
    letI := FiniteDimensional.proper ℝ (X →L[ℝ] X)
    exact (isCompact_closedBall _ _).prod (cf.prod
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod cr)))
  letI := FiniteDimensional.proper ℝ Lens
  letI := FiniteDimensional.proper ℝ (Fin n → ℂ)
  obtain ⟨ck,shh,ca,cd,sx,sl,sr,su⟩ := control j mat phys sec lhs rhs cm cp cs
    (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨freshRadial_room mat phys sec lhs rhs,ck,shh,ca,cd,sx,sl,sr,su,
    fun x hx => safe x.1 hx.1,?_⟩
  intro F e σ N o c b eq₀ sub coord incl T τ _ _ probe cols p hp basis₀ z W st
    mark current pick diff bounds right₀
  subst j
  obtain ⟨co,lb,ib⟩ := freshRadial_widened_covectors N c coord incl b
  have lay : (fun a => c.inclusion z (basis₀ a)) ∈ closedBall (0:κ → S) 2 := by
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 (ib z (T.center_inside hp))
  have inputs : (fun a => c.inclusion z (basis₀ a), T.frequency p,
      fderiv ℝ (graphMaterialProjection N) z, W.symm.toContinuousLinearMap,
      fun i l => nativeRoot (T.hessian p) i l) ∈ phys :=
    ⟨lay, ⟨_,mark,rfl⟩,
      measured_zero_ball (fderiv ℝ (graphMaterialProjection N) z) diff,
      measured_zero_ball W.symm.toContinuousLinearMap (frame _ mark).1, ⟨_,mark,rfl⟩⟩
  have left₀ : (fun i a => T.left basis₀ p i a) ∈ lhs := by
    rw [show lhs = closedBall (0:Lens) (2*fee) from rfl,mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun l =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
    exact freshRadial_left_price N c basis₀ T p fee co lb bounds l
  have r₀ : nativeRightColumn (T.rightMark p) ∈ rhs :=
    mem_closedBall.mpr (by rw [dist_zero_right]; exact right₀)
  exact (live N c basis₀ T sub probe cols p hp mat phys sec lhs rhs current inputs pick left₀ r₀).2

end FreshRoom
#print axioms FreshRoom.native_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
