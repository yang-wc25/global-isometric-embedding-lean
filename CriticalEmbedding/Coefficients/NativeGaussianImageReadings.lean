import CriticalEmbedding.Coefficients.NativeSmoothNormalCoefficients

/-! Smooth readings on moving full-rank normal images. The functional
is specified by its pullback to the original stress space. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module Filter ProbeRetraction NativeNormalCoefficients
open scoped ContDiff Topology Classical

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Lift smooth vectors in the image of a constant-rank operator.
At the center a linear section of the image chooses input directions.
Nearby those same directions span the entire moving image. -/
theorem local_image_smooth_lift (F : X → V →L[ℝ] W) (x : X) (y : X → W)
    (sm : ContDiffAt ℝ ∞ F x) (sy : ContDiffAt ℝ ∞ y x)
    (rank : ∀ᶠ w in 𝓝 x,finrank ℝ (F w).range≤finrank ℝ (F x).range)
    (hit : ∀ᶠ w in 𝓝 x,y w∈(F w).range) :
    ∃ t : X → V,ContDiffAt ℝ ∞ t x ∧ ∀ᶠ w in 𝓝 x,F w (t w)=y w := by
  let S := (F x).range
  let B : V →ₗ[ℝ] S := (F x).toLinearMap.rangeRestrict
  have onto : Surjective B := by
    rintro ⟨v,k,hk⟩
    exact ⟨k,Subtype.ext hk⟩
  obtain ⟨j,hj⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let J : S →L[ℝ] V := j.toContinuousLinearMap
  let A := fun w => (F w).comp J
  have base (u : S) : A x u=u.val := congrArg Subtype.val (DFunLike.congr_fun hj u)
  have inj : Injective (A x) := by
    intro u v eq
    exact Subtype.ext ((base u).symm.trans (eq.trans (base v)))
  have sA : ContDiffAt ℝ ∞ A x := sm.clm_comp contDiffAt_const
  have injectiveNear : ∀ᶠ w in 𝓝 x,Injective (A w) :=
    sA.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds inj)
  let T (w : X) := retract (coordinatePairing W) (A w)
  have sT : ContDiffAt ℝ ∞ T x := retract_smoothAt (coordinatePairing W) (fun v => coordinatePairing_pos v) A x sA inj
  refine ⟨fun w => J (T w (y w)),J.contDiff.contDiffAt.comp x (sT.clm_apply sy),?_⟩
  filter_upwards [injectiveNear,rank,hit] with w mono small inside
  have inclusion : (A w).range≤(F w).range := by
    rintro v ⟨s,rfl⟩
    exact ⟨J s,rfl⟩
  have dim : finrank ℝ S=finrank ℝ (A w).range :=
    (LinearEquiv.ofInjective (A w).toLinearMap mono).finrank_eq
  have im : (A w).range=(F w).range := Submodule.eq_of_le_of_finrank_le inclusion (small.trans dim.le)
  have inImage : y w ∈ (A w).range := by rw [im]; exact inside
  obtain ⟨v,hv⟩ := inImage
  change A w (T w (y w))=y w
  rw [←hv]
  exact congrArg (A w) (retract_left (coordinatePairing W) coordinatePairing_pos (A w) mono v)

/-- A family of observed scalar values is smooth if its lift to the
original stress domain is the given smooth polar row. A choice of
normal coordinates may be made independently at every point. -/
theorem smooth_image_polar_reading (F : X → V →L[ℝ] W) (L : X → V →L[ℝ] ℝ)
    (y : X → W) (read : X → ℝ) (x : X) (sF : ContDiffAt ℝ ∞ F x)
    (sL : ContDiffAt ℝ ∞ L x) (sy : ContDiffAt ℝ ∞ y x)
    (rank : ∀ᶠ w in 𝓝 x,finrank ℝ (F w).range≤finrank ℝ (F x).range)
    (hit : ∀ᶠ w in 𝓝 x,y w∈(F w).range)
    (value : ∀ᶠ w in 𝓝 x,∀ v,F w v=y w → read w=L w v) :
    ContDiffAt ℝ ∞ read x := by
  obtain ⟨v,sv,agree⟩ := local_image_smooth_lift F x y sF sy rank hit
  apply (sL.clm_apply sv).congr_of_eventuallyEq
  filter_upwards [value,agree] with w hv same
  exact hv (v w) same

#print axioms local_image_smooth_lift
#print axioms smooth_image_polar_reading

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
