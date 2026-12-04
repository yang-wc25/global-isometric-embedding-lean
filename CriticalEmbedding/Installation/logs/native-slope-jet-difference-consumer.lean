import CriticalEmbedding.Installation.NativeSlopeJetDifference
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation.NativeSlopeJetDifference
local notation "E" => EuclideanSpace ℝ (Fin 2)

-- Directly restrict the derivative of an actual slope times a nonconstant
-- spatial covector. The same mixed derivative remains in the total map.
example (k : E →L[ℝ] ℝ) (t : ℝ) (x v : E) :
    (iteratedFDeriv ℝ 1 (fun q : ℝ × E => q.1*k q.2) (t,x))
      (fun _ => (0,v)) = t*k v := by
  let F := fun q : ℝ × E => q.1*k q.2
  have hs : ContDiffOn ℝ 1 F Set.univ := (contDiff_fst.mul (k.contDiff.comp contDiff_snd)).contDiffOn
  have hz := spatial_slice 1 F Set.univ isOpen_univ hs t x (Set.mem_univ _)
  have h := congrArg (fun B => B (fun _ : Fin 1 => v)) hz
  have fd : fderiv ℝ (fun y : E => t*k y) x = t • k := by
    change fderiv ℝ (t • (k:E→ℝ)) x = t • k
    exact (k.hasFDerivAt.const_smul t (x:=x)).fderiv
  change (iteratedFDeriv ℝ 1 (fun y => t*k y) x) (fun _ : Fin 1 => v) =
      (iteratedFDeriv ℝ 1 F (t,x)) (fun _ => (0,v)) at h
  rw [←h,iteratedFDeriv_one_apply,fd]
  rfl

#print axioms CriticalEmbedding.Installation.NativeSlopeJetDifference.spatial_slice
#print axioms CriticalEmbedding.Installation.NativeSlopeJetDifference.norm_spatial_slice_sub
