import CriticalEmbedding.Coefficients.NativeDiscriminantSlice

/-! Transfer of the original cubic submersion from fixed zeroth values
to a smooth continuation of the physical frame on that same fiber. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module Filter
open scoped ContDiff Topology Classical

section Submersion

variable {P V T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- A smooth section of the joint observation, transverse to its
kernel, can vary the target while keeping the first component exactly
fixed. Its center is the original parameter. -/
theorem fixed_value_cubic_section (obs : P → V×T) (p : P)
    (smooth : ContDiff ℝ ∞ obs) (onto : Surjective (fderiv ℝ obs p)) :
    ∃ s : T → P, s 0=p ∧ ContDiffAt ℝ ∞ s 0 ∧
      ∀ᶠ t in 𝓝 0, obs (s t)=((obs p).1,(obs p).2+t) := by
  let R (w : P) := obs w-obs p
  have sm : ContDiff ℝ ∞ R := smooth.sub contDiff_const
  have hR : HasFDerivAt R (fderiv ℝ obs p) p :=
    ((smooth.differentiable (by simp) p).hasFDerivAt).sub_const _
  have ontoR : Surjective (fderiv ℝ R p) := by rw [hR.fderiv]; exact onto
  obtain ⟨H⟩ := ClosedIncidence.residualCoordinates R p univ isOpen_univ (mem_univ p)
    sm.contDiffOn (sub_self (obs p)) ontoR
  let j (t : T) : (fderiv ℝ R p).toLinearMap.ker × (V×T) := (0,0,t)
  have sj : ContDiff ℝ ∞ j := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have center : j 0∈H.chart.target := by
    change (0,0) ∈ H.chart.target
    rw [← H.at_center]
    exact H.chart.map_source H.center
  have eq : H.chart.symm (j 0)=p := by
    change H.chart.symm (0,0)=p
    rw [←H.at_center]
    exact H.chart.left_inv H.center
  have inside : ∀ᶠ t in 𝓝 (0:T),j t∈H.chart.target :=
    (sj.continuous.tendsto 0).eventually (H.chart.open_target.mem_nhds center)
  refine ⟨H.chart.symm ∘ j,eq,(H.from_smooth.contDiffAt (H.chart.open_target.mem_nhds center)).comp 0 sj.contDiffAt,?_⟩
  filter_upwards [inside] with t ht
  have read : R (H.chart.symm (j t))=(0,t) :=
    (H.normal_coordinate _).symm.trans (congrArg Prod.snd (H.chart.right_inv ht))
  change obs (H.chart.symm (j t))-obs p=(0,t) at read
  have add := sub_eq_iff_eq_add.mp read
  change obs (H.chart.symm (j t))=_
  rw [add]
  exact Prod.ext (zero_add _) (add_comm _ _)

/-- Equality of the moving and frozen observations on their common
zeroth-value fiber suffices. The moving family need only be differentiable
at the center; its off-fiber continuation does not enter the computation. -/
theorem fixed_value_gaussian_surjective (obs : P → V×T) (p : P)
    (smooth : ContDiff ℝ ∞ obs) (onto : Surjective (fderiv ℝ obs p))
    (moving : P → T) (hm : DifferentiableAt ℝ moving p)
    (fixed : ∀ᶠ w in 𝓝 p, (obs w).1=(obs p).1 → moving w=(obs w).2) :
    Surjective (fderiv ℝ moving p) := by
  obtain ⟨s,center,ss,sectionEq⟩ := fixed_value_cubic_section obs p smooth onto
  have tend : Tendsto s (𝓝 0) (𝓝 p) := by simpa only [center] using ss.continuousAt.tendsto
  have actual : moving ∘ s =ᶠ[𝓝 0] fun t => (obs p).2+t := by
    filter_upwards [tend.eventually fixed,sectionEq] with t ht he
    have fixedValue := congrArg Prod.fst he
    have shifted := congrArg Prod.snd he
    exact (ht fixedValue).trans shifted
  have dm : HasFDerivAt moving (fderiv ℝ moving p) (s 0) := by rw [center]; exact hm.hasFDerivAt
  have chain := (dm.comp 0 (ss.differentiableAt (by simp)).hasFDerivAt).fderiv
  have identity : HasFDerivAt (fun t : T => (obs p).2+t) (ContinuousLinearMap.id ℝ T) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) 0).const_add _
  have solved : (fderiv ℝ moving p).comp (fderiv ℝ s 0)=ContinuousLinearMap.id ℝ T :=
    chain.symm.trans (actual.fderiv_eq.trans identity.fderiv)
  exact fun t => ⟨fderiv ℝ s 0 t,DFunLike.congr_fun solved t⟩

/-- The same directional lift has zero material component in the
product of the raw and marking coordinates. -/
theorem fixed_mark_gaussian_surjective {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (obs : P → V×T) (p : P) (x : M)
    (smooth : ContDiff ℝ ∞ obs) (onto : Surjective (fderiv ℝ obs p))
    (moving : P×M → T) (hm : DifferentiableAt ℝ moving (p,x))
    (fixed : ∀ᶠ w in 𝓝 p,(obs w).1=(obs p).1 → moving (w,x)=(obs w).2) :
    Surjective (fderiv ℝ moving (p,x)) := by
  let ins : P → P×M := fun w => (w,x)
  have di : HasFDerivAt ins (ContinuousLinearMap.inl ℝ P M) p := hasFDerivAt_prodMk_left (𝕜 := ℝ) p x
  have chain := hm.hasFDerivAt.comp p di
  have sur := fixed_value_gaussian_surjective obs p smooth onto (moving ∘ ins) chain.differentiableAt fixed
  intro t
  obtain ⟨w,hw⟩ := sur t
  rw [chain.fderiv] at hw
  exact ⟨(w,0),hw⟩

end Submersion

/-- The stress can occupy a full local vector-space chart. Even with
its positive radial coordinate retained, the combined charge exceeds
the dimension of this mark and stress chart. -/
theorem charged_full_mark_dimension (n : ℕ) (hn : 16320≤n) :
    2*n+1+n/20 < (n/(17*96))*3916 := by
  change 2*n+1+n/20 < n/1632*3916
  omega

#print axioms fixed_value_cubic_section
#print axioms fixed_value_gaussian_surjective
#print axioms fixed_mark_gaussian_surjective
#print axioms charged_full_mark_dimension

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
