import CriticalEmbedding.Feedback.HistoryFrameTube

/-! # The determinant price of the installed ordinary template

The raw quadratic window bounds the entire nominal orbit on this
cell. Pay the tube price with that bound and the fixed covector list.
Surjectivity is read from the measured normal row, so we need no
surjectivity premise on the nominal template.
-/

noncomputable section
open Set Function Module Metric MeasureTheory Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence NativeStress CriticalEmbedding.NewBatch01 CriticalEmbedding.Coefficients.Continuation
  SignedPencils.P04 CriticalEmbedding.Phase1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n k p h : ℕ} {M A S F : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
  {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
  {i : ReferenceOutputRoom f body mat names}
  {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
  {metric : S ≃L[ℝ] StrongDual ℝ S}
  {e : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
  {angular : A → CriticalEmbedding.E n →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
  {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
  {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
local notation "X" => CriticalEmbedding.E n
local notation "Q" => CriticalEmbedding.E h

private theorem history_self_distance {V : Type*} [NormedAddCommGroup V]
    (x : V) {u : ℝ} (hu : 0 ≤ u) : ‖x - x‖ ≤ u := by
  rw [sub_self,norm_zero]
  exact hu

theorem ReferenceOutputRoom.SamplingTemplate.history_template_frames
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (pivots : T.ShapePivotRadius (2*r)) (cell : T.centers)
    (dual registered : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (row : Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ B : S →L[ℝ] Q,
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r → Surjective B →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registered
          (fun l => rankQKernelGraph (T.nominatedShape cell) B (row l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  let C := outputOrbitShape (i.shape packet)
  let J := outputOrbitJet (i.jet angular)
  let Z := i.core ×ˢ orthogonalOutputActions Q
  let orbit := (fun z : Z => C z.val) '' T.window cell
  obtain ⟨_,_,_,_,_,raw,rad,contains,_⟩ := (windows cell).1
  have bounded : ∀ b ∈ orbit, ‖b‖ ≤ rad + ‖raw.2.1‖ := by
    rintro _ ⟨z,hz,rfl⟩
    have hit : (z.val,(C z.val,J z.val)) ∈ closedBall raw rad :=
      contains ⟨z,hz,by simp [T.positive.le],by simp [C,T.positive.le],history_self_distance (J z.val) T.positive.le⟩
    have close := mem_closedBall.mp hit
    change max (dist z.val raw.1)
      (max (dist (C z.val) raw.2.1) (dist (J z.val) raw.2.2)) ≤ rad at close
    have step := (max_le_iff.mp (max_le_iff.mp close).2).1
    rw [← dist_zero_right (C z.val),← dist_zero_right raw.2.1]
    exact (dist_triangle _ _ _).trans (add_le_add step le_rfl)
  have pivot : ∀ z ∈ orbit, ∀ B : S →L[ℝ] Q, ‖B-z‖ ≤ 2*r →
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    rintro _ ⟨z,hz,rfl⟩
    exact pivots cell z hz
  let list := fun l => registered l
  obtain ⟨fee,one,paid⟩ := history_registered_frame_price j dual basis (T.nominatedShape cell)
    row orbit T.positive bounded pivot ‖list‖
  refine ⟨fee,one,?_⟩
  intro z hz B close onto frame ξ
  exact paid (C z.val) ⟨z,hz,rfl⟩ B close onto frame list (norm_le_pi_norm list) ξ

#print axioms ReferenceOutputRoom.SamplingTemplate.history_template_frames

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
