import CriticalEmbedding.SignedPencils.P04.StructuredCubicSubmersion
import CriticalEmbedding.SignedPencils.P04.CubicMarkedProjection
import CriticalEmbedding.Stress.KernelSurjectivityPersistence

/-! # A common cubic election over continuous compact markings

At a patch center, freeze the value variables in the moving observation.
The joint value and four-table submersion supplies a tangent with zero
value differential, so the variation of the frame and the shape through
those values drops out on that tangent. A smooth insertion of this same
sphere subfamily into the original parameter space gives the full rank
of the actual marking map. The deficient product charts then exclude all
failed continuous markings simultaneously in that parameter space.
-/
noncomputable section
open Set Filter Topology Module MeasureTheory CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

variable {A V Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- If all ancillary choices are made from the zeroth order values, a
tangent preserving these values reads the same derivative of the moving
family as of the frozen family. -/
theorem moving_cubic_fderiv_surjective_of_fixed_values
    (value : A → V) (read : V × A → Z) (a : A) (hv : DifferentiableAt ℝ value a)
    (hr : DifferentiableAt ℝ read (value a,a))
    (hon : Function.Surjective (fderiv ℝ (fun b => (value b,read (value a,b))) a)) :
    Function.Surjective (fderiv ℝ (fun b => read (value b,b)) a) := by
  let D := fderiv ℝ value a
  let H := fderiv ℝ read (value a,a)
  have hfix : HasFDerivAt (fun b : A => read (value a,b))
      (H.comp ((0 : A →L[ℝ] V).prod (ContinuousLinearMap.id ℝ A))) a :=
    HasFDerivAt.comp (f := fun b : A => (value a,b)) (g := read) a hr.hasFDerivAt
      ((hasFDerivAt_const (𝕜 := ℝ) (value a) a).prodMk (hasFDerivAt_id a))
  have hmove : HasFDerivAt (fun b : A => read (value b,b))
      (H.comp (D.prod (ContinuousLinearMap.id ℝ A))) a :=
    HasFDerivAt.comp (f := fun b : A => (value b,b)) (g := read) a hr.hasFDerivAt
      (hv.hasFDerivAt.prodMk (hasFDerivAt_id a))
  intro z
  obtain ⟨v,hv'⟩ := hon (0,z)
  rw [(hv.hasFDerivAt.prodMk hfix).fderiv] at hv'
  have hD : D v = 0 := congrArg Prod.fst hv'
  have hH : H (0,v) = z := by simpa only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.id_apply] using congrArg Prod.snd hv'
  refine ⟨v,?_⟩
  rw [hmove.fderiv]
  change H (D v,v) = z
  rw [hD,hH]

variable {p : ℕ} {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype G]
local notation "Param" => Fin p → ℝ

/-- Data of a smooth subfamily at a marked patch center. The two
identities are on the original bumped parameter space and on its
fixed-value four-table observations, respectively. No rank of the
physical moving readout is postulated. -/
def CubeCenterRealization (F : Param × X → G → CubicStructuredTarget) (x : X)
    {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (insert : A → Param) (raw : A → CubicGroupObservation V G)
    (read : V × A → G → CubicStructuredTarget) : Prop :=
  insert 0 = 0 ∧ DifferentiableAt ℝ insert 0 ∧ DifferentiableAt ℝ raw 0 ∧
    Function.Surjective (fderiv ℝ raw 0) ∧ DifferentiableAt ℝ read ((raw 0).1,0) ∧
    (∀ᶠ b in 𝓝 0, (cubicValueAndStructured V G (raw b)).2 = read ((raw 0).1,b)) ∧
    (∀ᶠ b in 𝓝 0, F (insert b,x) = read ((raw b).1,b))

theorem CubeCenterRealization.submersive {F : Param × X → G → CubicStructuredTarget} {x : X}
    {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {insert : A → Param} {raw : A → CubicGroupObservation V G}
    {read : V × A → G → CubicStructuredTarget} (h : CubeCenterRealization F x insert raw read)
    (hF : DifferentiableAt ℝ F (0,x)) : Function.Surjective (fderiv ℝ F (0,x)) := by
  obtain ⟨hi,hin,hs,hd,hr,hfix,hmove⟩ := h
  let value := fun b => (raw b).1
  have hobs := cubicValueAndStructured_fderiv raw 0 hs hd
  have hsame : (cubicValueAndStructured V G) ∘ raw =ᶠ[𝓝 0] (fun b => (value b,read (value 0,b))) :=
    hfix.mono fun b hb => Prod.ext rfl hb
  rw [hsame.fderiv_eq] at hobs
  have hm := moving_cubic_fderiv_surjective_of_fixed_values value read 0 hs.fst hr hobs
  have hIns := hin.hasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) x (0 : A))
  have hF' : DifferentiableAt ℝ F (insert 0,x) := by simpa only [hi] using hF
  have sameRead : (fun b : A => F (insert b,x)) =ᶠ[𝓝 0] (fun b => read (value b,b)) := hmove
  have hcomp : fderiv ℝ (fun b : A => F (insert b,x)) 0 =
      (fderiv ℝ F (insert 0,x)).comp ((fderiv ℝ insert 0).prod 0) :=
    (HasFDerivAt.comp (f := fun b : A => (insert b,x)) (g := F) 0 hF'.hasFDerivAt hIns).fderiv
  rw [sameRead.fderiv_eq] at hcomp
  intro z
  obtain ⟨v,hv⟩ := hm z
  refine ⟨(fderiv ℝ insert 0 v,0),?_⟩
  rw [hcomp] at hv
  change fderiv ℝ F (insert 0,x) (fderiv ℝ insert 0 v,0) = z at hv
  simpa only [hi] using hv

/-- The exceptional parameters for earlier choices can be removed again
in the same arbitrarily small open ball. A single selected parameter has
a successful group at every point of the compact continuous marking set. -/
theorem elect_common_compact_material_cubic {ι J : Type*} [Fintype ι] [Countable J]
    (K : Set X) (hK : IsCompact K) (O : J → Set (Param × X)) (hO : ∀ j, IsOpen (O j))
    (pos cov : J → Param × X → G → Matrix ι (Fin 96) ℂ)
    (hs : ∀ j, ContDiffOn ℝ ∞ (fun z g => physicalCubicTarget (pos j z g) (cov j z g)) (O j))
    (hcenters : ∀ x ∈ K, ∃ j, (0,x) ∈ O j ∧
      Function.Surjective (fderiv ℝ (fun z g => physicalCubicTarget (pos j z g) (cov j z g)) (0,x)))
    (hdim : finrank ℝ X < Fintype.card G * 3916)
    (prior : Set Param) (hprior : volume prior = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ p' ∈ Metric.ball (0 : Param) ε, p' ∉ prior ∧ ∀ x ∈ K, ∃ j, (p',x) ∈ O j ∧ ∃ g : G,
      9 ≤ ((phaseRowGram (pos j (p',x) g) (cov j (p',x) g)).map Complex.re).rank ∧
      ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms (pos j (p',x) g) (cov j (p',x) g) i a) := by
  classical
  let F := fun j (z : Param × X) (g : G) => physicalCubicTarget (pos j z g) (cov j z g)
  let W := fun j => interior {z ∈ O j | Function.Surjective (fderiv ℝ (F j) z)}
  have hw (j : J) : W j ⊆ O j := fun _ hz => (interior_subset hz).1
  have hcov : ({0} : Set Param) ×ˢ K ⊆ ⋃ j, W j := by
    rintro ⟨p',x⟩ ⟨hp,hx⟩
    have hz : p' = 0 := hp
    subst p'
    obtain ⟨j,hj,ht⟩ := hcenters x hx
    refine mem_iUnion.mpr ⟨j,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hdiff := (hs j).contDiffAt ((hO j).mem_nhds hj)
    have hc := hdiff.continuousAt_fderiv (by simp)
    exact Filter.inter_mem ((hO j).mem_nhds hj) (hc.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds ht))
  obtain ⟨U,T,hU,_,h₀,hT,hcover⟩ := generalized_tube_lemma isCompact_singleton hK (isOpen_iUnion fun _ => isOpen_interior) hcov
  let B := fun j => Prod.fst '' {z ∈ W j | ∀ g : G,
    ¬ (9 ≤ ((phaseRowGram (pos j z g) (cov j z g)).map Complex.re).rank ∧
      ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms (pos j z g) (cov j z g) i a))}
  have hb (j : J) : volume (B j) = 0 :=
    physical_all_groups_failure_projection_null (O j) (W j) (hO j) (hw j) (pos j) (cov j) (hs j)
      (fun z hz => (interior_subset hz).2) hdim
  have hull : volume (prior ∪ ⋃ j, B j) = 0 := measure_union_null hprior (measure_iUnion_null hb)
  have hregion : Metric.ball (0:Param) ε ∩ U ∈ 𝓝 0 := Filter.inter_mem (Metric.ball_mem_nhds 0 hε) (hU.mem_nhds (h₀ (mem_singleton _)))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hregion
  obtain ⟨p',hp,havoid⟩ := existsAvoidingCountableNull (Metric.ball (0:Param) δ)
    (Metric.measure_ball_pos volume (0:Param) hδ) (fun _ : Unit => prior ∪ ⋃ j, B j) (fun _ => hull)
  have ha := havoid ()
  refine ⟨p',(hball hp).1,fun h => ha (Or.inl h),?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover (show (p',x) ∈ U ×ˢ T from ⟨(hball hp).2,hT hx⟩))
  refine ⟨j,hw j hj,?_⟩
  by_contra hnone
  exact ha (Or.inr (mem_iUnion.mpr ⟨j,(p',x),⟨hj,fun g hg => hnone ⟨g,hg⟩⟩,rfl⟩))

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.CubeCenterRealization.submersive
#print axioms CriticalEmbedding.SignedPencils.P04.elect_common_compact_material_cubic
