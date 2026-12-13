import CriticalEmbedding.Feedback.FundedTailSystem

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Metric CriticalEmbedding.Phase1
open scoped ContDiff Topology InnerProductSpace

section FundedTailResponse
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Y X S V F : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Inputs" => FundedTailInputs Y X S
local notation "Primal" => (Y × X × S)
local notation "Duals" => (StrongDual ℝ Y × StrongDual ℝ X × StrongDual ℝ S)

/-- The input and output maps of the solve are constant over each chart. -/
def fundedTailResponseMap (I : F →L[ℝ] StrongDual ℝ S) :
    (Duals →L[ℝ] Primal) →L[ℝ] F →L[ℝ] Y :=
  let right : F →L[ℝ] Duals := (0 : F →L[ℝ] StrongDual ℝ Y).prod
    ((0 : F →L[ℝ] StrongDual ℝ X).prod ((-1/2:ℝ) • I))
  let out := ContinuousLinearMap.fst ℝ Y (X × S)
  ((ContinuousLinearMap.compL ℝ F Primal Y) out).comp
    ((ContinuousLinearMap.compL ℝ F Duals Primal).flip right)

def fundedTailResponse (I : F →L[ℝ] StrongDual ℝ S) (P : Inputs) : F →L[ℝ] Y :=
  fundedTailResponseMap (Y:=Y) (X:=X) I (fundedTailSystem P).inverse

/-- The transpose in the third block is essential.  In these coordinates
the annihilation of the stress slack uses only the defining metric
orthogonality of the right inverse, even for a nonsymmetric coercive form. -/
theorem fundedTailResponse_apply (I : F →L[ℝ] StrongDual ℝ S) (P : Inputs)
    (inv : (fundedTailSystem P).IsInvertible)
    (M : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ t : S, t ≠ 0 → 0 < M t t)
    (transpose : P.2.2 = M.toContinuousLinearMap.flip)
    (row : S →L[ℝ] V) (onto : Surjective row)
    (frame : V →L[ℝ] Y)
    (range : ∀ v : Y, P.1 v = 0 ↔ v ∈ frame.range)
    (read : ∀ d : V, ∀ t : S, P.2.1 (frame d) t = inner ℝ d (row t))
    (f : F) :
    fundedTailResponse I P f = frame ((InnerProductSpace.toDual ℝ V).symm
      ((-1/2:ℝ) • (I f).comp (metricRowRightInverse M row))) := by
  let rhs : Duals := (0,0,(-1/2:ℝ) • I f)
  let sol := (fundedTailSystem P).inverse rhs
  let v := sol.1
  let u := sol.2.1
  let t := sol.2.2
  let R := metricRowRightInverse M row
  have eq : fundedTailSystem P (v,u,t) = rhs := inv.self_apply_inverse rhs
  have balance : P.1.flip u + P.2.1.flip t = 0 := congrArg Prod.fst eq
  have normal : P.1 v = 0 := congrArg (fun w : Duals ↦ w.2.1) eq
  have force : P.2.1 v + P.2.2 t = (-1/2:ℝ) • I f := congrArg (fun w : Duals ↦ w.2.2) eq
  have kernel : t ∈ row.ker := by
    have perp : P.1 (frame (row t)) = 0 :=
      (range _).mpr ⟨row t,rfl⟩
    have diag : P.1 (frame (row t)) u + P.2.1 (frame (row t)) t = 0 :=
      congrArg (fun φ : StrongDual ℝ Y ↦ φ (frame (row t))) balance
    rw [perp,ContinuousLinearMap.zero_apply,zero_add,read] at diag
    change row t = 0
    by_contra ne
    exact (ne_of_gt (real_inner_self_pos.mpr ne)) diag
  obtain ⟨d,hd⟩ := (range v).mp normal
  change frame d = v at hd
  have right : ∀ w, row (R w) = w := metricRowRightInverse_rightInverse M pos row onto
  have recover : InnerProductSpace.toDual ℝ V d = (-1/2:ℝ) • (I f).comp R := by
    apply ContinuousLinearMap.ext
    intro w
    have orth : M (R w) t = 0 := by
      have h := metricKernelProjection_orthogonal M row (R w) t kernel
      change M (R w - (R w - R (row (R w)))) t = 0 at h
      rw [sub_sub_cancel,right] at h
      exact h
    have test : P.2.1 v (R w) + P.2.2 t (R w) = (-1/2:ℝ)*I f (R w) :=
      congrArg (fun φ : StrongDual ℝ S ↦ φ (R w)) force
    rw [← hd,read,right,transpose] at test
    change inner ℝ d w + M (R w) t = _ at test
    rw [orth,add_zero] at test
    exact test
  change v = frame ((InnerProductSpace.toDual ℝ V).symm ((-1/2:ℝ) • (I f).comp R))
  rw [← recover,LinearIsometryEquiv.symm_apply_apply]
  exact hd.symm

#print axioms fundedTailResponse_apply
end FundedTailResponse
end CriticalEmbedding.Convergence
end
