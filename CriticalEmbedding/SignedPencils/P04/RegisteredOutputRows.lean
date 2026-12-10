import CriticalEmbedding.Endpoint.OrdinaryPhaseAnchor
import CriticalEmbedding.SignedPencils.P04.RegisteredStressCoordinates

/-! # Every registered material output on the physical unordered stress

The gain of an ordinary output is one. The other old outputs use the
actual gain and model weight, and every row retains the same reader of
the installed packet acceleration.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000

namespace CriticalEmbedding.SignedPencils.P04

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open scoped BigOperators Classical InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q p m v s d : ℕ} {S Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

private theorem registered_rank_basis_pair (i k : Fin q) (u : StrongDual ℝ (Eu n)) (a : ℝ) :
    let e := EuclideanSpace.basisFun (Fin q) ℝ
    normalHessianPair (e i) (u.smulRight (u.smulRight (a • e k))) =
      if i = k then a • u.smulRight u else 0 := by
  intro e
  by_cases h : i = k
  · subst k
    rw [if_pos rfl]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change inner ℝ (e i) (u v • u w • a • e i) = a * (u v * u w)
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow]
    ring
  · rw [if_neg h]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change inner ℝ (e i) (u v • u w • a • e k) = 0
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,e.orthonormal.inner_eq_zero h]
    ring

/-- The full registered shape in one actual output coordinate. Both the
ordinary and the nonordinary row use the original material stress read.
The last summand is the actual packet on this same output. -/
theorem registeredReferenceShape_output (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n)
    (t : PencilStressCoordinates n) (i : Fin q) :
    let d₀ := terminalCovectorBasis b
    let ξ := fun k : Fin q => if hk : f.kind k = .ordinary then
      d₀.equivFun.symm ((P (w.point y)).mulVec (first (slots (rows ⟨k,hk⟩)))) else fderiv ℝ (f.phase k) (w.point y)
    let gain := fun k => if f.kind k = .ordinary then (1:ℝ) else f.gain w.C k y * f.modelWeight w.C k y
    let x := (registeredStressCoordinates b j).symm t
    let packet := readTensor (f.reader w.C y) (packetAcceleration w.main w.center w.scale y)
    registeredReferenceShape j w f rows slots b P first y x i =
      gain i * dotProduct (materialSquareRow (d₀.equivFun (ξ i))) t + terminalTensorStressRead j packet x i := by
  intro d₀ ξ gain x packet
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  let H := ∑ k : Fin q, (ξ k).smulRight ((ξ k).smulRight (gain k • e k))
  have combined : registeredOrdinaryTensor f rows slots b (P (w.point y)) first +
      (∑ k : Fin q, if f.kind k = .ordinary then 0 else f.rowModel w.C k w.point y) = H := by
    unfold registeredOrdinaryTensor H
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : f.kind k = .ordinary
    · ext v z : 2; simp [ξ,gain,hk,OldFrame.rowModel,d₀,e]
    · ext v z : 2; simp [ξ,gain,hk,OldFrame.rowModel,d₀,e]
  have read : normalHessianPair (e i) H = gain i • (ξ i).smulRight (ξ i) := by
    unfold H
    rw [map_sum,Finset.sum_eq_single i]
    · simpa [e] using registered_rank_basis_pair i i (ξ i) (gain i)
    · intro k _ hki
      simpa only [if_neg hki.symm] using registered_rank_basis_pair i k (ξ k) (gain k)
    · simp
  have model : registeredReferenceShape j w f rows slots b P first y = terminalTensorStressRead j (H+packet) := by
    unfold registeredReferenceShape nonordinaryTerminalTensor
    apply congrArg (terminalTensorStressRead j)
    ext v z : 2
    have hc := congrArg (fun T : HeldShapeTensor n q => T v z) combined
    simp only [ContinuousLinearMap.add_apply] at hc ⊢
    rw [← add_assoc, hc]
  rw [model,map_add,ContinuousLinearMap.add_apply]
  change terminalTensorStressRead j H x i + terminalTensorStressRead j packet x i = _
  congr 1
  rw [terminalTensorStressRead_coordinate,show EuclideanSpace.basisFun (Fin q) ℝ i = e i from rfl,read,
    map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,terminalSquare_originalStress,
    supported_square_eq_mixed_diagonal,materialSquareRow_apply]
  exact congrArg (fun z : ℝ => gain i * z) (registeredStressCoordinates_mixed b j t (ξ i) (ξ i))

/-- Every ordinary position, including the nonpayer positions, reads
the original funded first column of the actual sample matrix. -/
theorem registeredReferenceShape_ordinary_output (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n)
    (t : PencilStressCoordinates n) (i : OrdinaryFramePosition f) :
    let x := (registeredStressCoordinates b j).symm t
    registeredReferenceShape j w f rows slots b P first y x i =
      dotProduct (materialSquareRow ((P (w.point y)).mulVec (first (slots (rows i))))) t +
        terminalTensorStressRead j (readTensor (f.reader w.C y) (packetAcceleration w.main w.center w.scale y)) x i := by
  simpa only [i.property,dif_pos,if_pos,one_mul,LinearEquiv.apply_symm_apply] using
    registeredReferenceShape_output j w f rows slots b P first y t i.val

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredReferenceShape_output
#print axioms CriticalEmbedding.SignedPencils.P04.registeredReferenceShape_ordinary_output
