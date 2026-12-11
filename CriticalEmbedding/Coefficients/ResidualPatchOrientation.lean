import CriticalEmbedding.Coefficients.ResidualChartTransition

/-!
# Overlap of the actual relative normal groups

On a sufficiently small disk in the first chart, insert its center tangent
coordinate and apply the whole inclusion into the second patch. The
remaining normal coordinate is the original nonlinear transition.
Linearization on this same disk shows that the inclusion of the two
original parameter pairs acts by the normal derivative in every degree.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.ResidualPatchOrientation

open CategoryTheory CategoryTheory.Limits Set Function Filter
open LocalRelativeHomology NormalDisk SingularChainComparison
open NormalProductPatches FlagStarRows.ClosedIncidence
open ResidualHomologyPatch ResidualChartTransition
open scoped Classical Topology

variable {P Y Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : P → Y} {G : P → Z} {a : P} {O V : Set P}
  (H : ResidualCoordinates F a O) (J : ResidualCoordinates G a V) (U : Set P)
  (hU : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0)
  (jU : ∀ p∈J.chart.source,p∈U ↔ (J.chart p).2≠0)
  {s r t u : ℝ}

abbrev Box (H : ResidualCoordinates F a O) (s r : ℝ) :=
  Base (F := F) (a := a) s ×ˢ Metric.closedBall (0:Y) r⊆H.chart.target

def overlapMap (sub : patch H s r⊆patch J t u) : originalPair H U s r ⟶ originalPair J U t u := by
  let m : C(patch H s r,patch J t u) := ⟨Set.inclusion sub,continuous_subtype_val.subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom m) (TopCat.ofHom ⟨fun x => ⟨m x.val,x.property⟩,
    (m.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

def testDisk (hs : 0<s) (box : Box H s r) : diskPair Y r ⟶ originalPair H U s r :=
  insertion (TopCat.of (Base (F := F) (a := a) s)) (X := TopCat.of (Disk Y r)) {v | (v:Y)≠0}
    (⟨0,Metric.mem_ball_self hs⟩ : Base (F := F) (a := a) s) ≫ (patchEquiv H U hU s r box).inv

theorem testDisk_point (hs : 0<s) (box : Box H s r) (v : Disk Y r) :
    (TopPair.Hom.fst (testDisk H U hU hs box) v).val=H.chart.symm (0,v.val) := rfl

theorem testDisk_homology (hs : 0<s) (box : Box H s r) (k : ℕ) :
    (originalDiskIso H U hU s r hs box k).inv=(integral k).map (testDisk H U hU hs box) := by
  let B := TopCat.of (Base (F := F) (a := a) s)
  let v : B := ⟨0,Metric.mem_ball_self hs⟩
  let D : Set (TopCat.of (Disk Y r)) := {v | (v:Y)≠0}
  let slide := convexPatch (Base (F := F) (a := a) s) (convex_ball _ _) v
  change (tubeIso B (X := TopCat.of (Disk Y r)) D v slide IntObject k).inv ≫ (integral k).map (patchEquiv H U hU s r box).inv=_
  rw [tubeIso_inv,← (integral k).map_comp] <;> rfl

theorem slice_continuous (hs : 0<s) (box : Box H s r) (sub : patch H s r⊆patch J t u) :
    ContinuousOn (normalTransition H J) (Metric.closedBall (0:Y) r) := by
  have hit (v) (hv : v∈Metric.closedBall (0:Y) r) : ((0:Tangent F a),v)∈H.chart.target :=
    box ⟨Metric.mem_ball_self hs,hv⟩
  have source (v) (hv : v∈Metric.closedBall (0:Y) r) : H.chart.symm (0,v)∈J.chart.source := by
    apply (sub (show H.chart.symm (0,v)∈patch H s r from ⟨H.chart.map_target (hit _ hv),by
      rw [Set.mem_preimage,H.chart.right_inv (hit _ hv)]
      exact ⟨Metric.mem_ball_self hs,hv⟩⟩)).1
  let ins : Y → Product F a := fun v => ((0:Tangent F a),v)
  have ci : Continuous ins := continuous_const.prodMk continuous_id
  have h₁ : ContinuousOn (H.chart.symm ∘ ins) (Metric.closedBall (0:Y) r) :=
    H.chart.symm.continuousOn.comp ci.continuousOn hit
  have h₂ := J.chart.continuousOn.comp h₁ source
  change ContinuousOn (Prod.snd ∘ (J.chart ∘ (H.chart.symm ∘ ins))) (Metric.closedBall (0:Y) r)
  exact continuous_snd.comp_continuousOn h₂

/-- Before taking homology this is an equality of the actual pair maps
on the disk, including the punctured subspace. -/
theorem actual_nonlinear (hs : 0<s) (box : Box H s r) (sub : patch H s r⊆patch J t u)
    (bound : ∀ y∈Metric.closedBall (0:Y) r,‖normalTransition H J y-normalEquiv H J (same_actual H J U hU jU) y‖≤
      inverseMargin (normalEquiv H J (same_actual H J U hU jU))/2*‖y‖) :
    testDisk H U hU hs box ≫ overlapMap H J U sub ≫ read J U jU t u=
      nonlinearMapOfDisk r (normalTransition H J) (normalEquiv H J (same_actual H J U hU jU))
        (slice_continuous H J hs box sub) bound := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

theorem overlap_square (hs : 0<s) (hr : 0<r) (box : Box H s r) (ht : 0<t) (hu : 0<u) (box' : Box J t u)
    (sub : patch H s r⊆patch J t u)
    (bound : ∀ y∈Metric.closedBall (0:Y) r,‖normalTransition H J y-normalEquiv H J (same_actual H J U hU jU) y‖≤
      inverseMargin (normalEquiv H J (same_actual H J U hU jU))/2*‖y‖) (k : ℕ) :
    (integral k).map (overlapMap H J U sub) ≫ (fullIso J U jU t u ht hu box' k).hom=
      (fullIso H U hU s r hs hr box k).hom ≫ (integral k).map (normalLinear (normalEquiv H J (same_actual H J U hU jU))) := by
  let same := same_actual H J U hU jU
  let A := normalEquiv H J same
  let e := originalDiskIso H U hU s r hs box k
  let g := normalTransition H J
  let cont := slice_continuous H J hs box sub
  have named : (integral k).map (testDisk H U hU hs box) ≫ (integral k).map (overlapMap H J U sub) ≫
      (integral k).map (read J U jU t u)=(integral k).map (nonlinearMapOfDisk r g A cont bound) := by
    rw [← (integral k).map_comp,← (integral k).map_comp,
      actual_nonlinear H J U hU jU hs box sub bound]
  have linear : (integral k).map (nonlinearMapOfDisk r g A cont bound)=(integral k).map (linearMapOfDisk r A) :=
    (linearized_relative_map r hr g A (normal_zero H J) (normal_derivative H J same) cont bound IntObject k).symm
  apply (cancel_epi e.inv).mp
  rw [fullIso_hom J]
  change e.inv ≫ (integral k).map (overlapMap H J U sub) ≫ (integral k).map (read J U jU t u)=
    e.inv ≫ (e.hom ≫ (integral k).map (diskInclusion Y r)) ≫ (integral k).map (normalLinear A)
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [testDisk_homology,named,linear,disk_linear_factor,(integral k).map_comp]

/-- Any actual target patch and any further source neighborhood have a
common smaller source patch on which the original inclusion is the
normal derivative, simultaneously in all homology degrees. -/
theorem cofinal_overlap (ht : 0<t) (hu : 0<u) (box' : Box J t u) (N : Set P) (nhood : N∈𝓝 a) :
    ∃ s r : ℝ,∃ hs : 0<s,∃ hr : 0<r,∃ box : Box H s r,∃ sub : patch H s r⊆patch J t u,
      patch H s r⊆N ∧ ∀ k : ℕ,
        (integral k).map (overlapMap H J U sub) ≫ (fullIso J U jU t u ht hu box' k).hom=
          (fullIso H U hU s r hs hr box k).hom ≫
            (integral k).map (normalLinear (normalEquiv H J (same_actual H J U hU jU))) := by
  obtain ⟨s,r₀,hs,hr₀,box₀,sub₀⟩ := cofinal H (inter_mem (patch_nhds J ht hu) nhood)
  obtain ⟨R,hR,closeF⟩ := nonzero_germ H J (same_actual H J U hU jU)
  let r := min r₀ R
  have hr : 0<r := lt_min hr₀ hR
  have disk₀ : Metric.closedBall (0:Y) r⊆Metric.closedBall 0 r₀ := Metric.closedBall_subset_closedBall (min_le_left ..)
  have diskR : Metric.closedBall (0:Y) r⊆Metric.closedBall 0 R := Metric.closedBall_subset_closedBall (min_le_right ..)
  have box : Box H s r := fun _ h => box₀ ⟨h.1,disk₀ h.2⟩
  have small : patch H s r⊆patch H s r₀ := fun _ h => ⟨h.1,h.2.1,disk₀ h.2.2⟩
  let sub : patch H s r⊆patch J t u := fun _ h => (sub₀ (small h)).1
  exact ⟨s,r,hs,hr,box,sub,fun _ h => (sub₀ (small h)).2,
    overlap_square H J U hU jU hs hr box ht hu box' sub (fun y hy => closeF y (diskR hy))⟩

theorem frame_action {d : ℕ} (A : Y ≃L[ℝ] Z) (v : NormalOrientationClass.Frame Y d)
    (w : NormalOrientationClass.Frame Z d) (x : (integral (d+1)).obj (normalPair Y)) :
    (NormalProductSuspension.basisGenerator Z d w).hom ((integral (d+1)).map (normalLinear A) x)=
      IncidenceOrientation.basisSign v (w.map A.toLinearEquiv.symm)*(NormalProductSuspension.basisGenerator Y d v).hom x := by
  have eq := congrArg (fun b : IncidenceOrientation.OrientationLattice (Fin (d+1)) Z => b.val w)
    (NormalOrientationClass.class_natural (n := d) A x)
  exact eq.trans (NormalOrientationClass.reading_transition v (w.map A.toLinearEquiv.symm) x)

/-- In arbitrary frames on both residual spaces the actual inclusion
between the cofinal original patches acts by the determinant sign.
A single choice of source patch works for every frame and class. -/
theorem cofinal_signed (ht : 0<t) (hu : 0<u) (box' : Box J t u) (N : Set P) (nhood : N∈𝓝 a) (d : ℕ) :
    ∃ s r : ℝ,∃ hs : 0<s,∃ hr : 0<r,∃ box : Box H s r,∃ sub : patch H s r⊆patch J t u,
      patch H s r⊆N ∧ ∀ (v : NormalOrientationClass.Frame Y d) (w : NormalOrientationClass.Frame Z d)
        (x : (integral (d+1)).obj (originalPair H U s r)),
        (NormalProductSuspension.basisGenerator Z d w).hom ((fullIso J U jU t u ht hu box' (d+1)).hom
          ((integral (d+1)).map (overlapMap H J U sub) x))=
          IncidenceOrientation.basisSign v (w.map (normalEquiv H J (same_actual H J U hU jU)).toLinearEquiv.symm)*
            (NormalProductSuspension.basisGenerator Y d v).hom ((fullIso H U hU s r hs hr box (d+1)).hom x) := by
  obtain ⟨s,r,hs,hr,box,sub,inside,all⟩ := cofinal_overlap H J U hU jU ht hu box' N nhood
  refine ⟨s,r,hs,hr,box,sub,inside,?_⟩
  intro v w x
  let A := normalEquiv H J (same_actual H J U hU jU)
  let i := fullIso H U hU s r hs hr box (d+1)
  let j := fullIso J U jU t u ht hu box' (d+1)
  have comm := congrArg (fun g : (integral (d+1)).obj (originalPair H U s r) ⟶
    (integral (d+1)).obj (normalPair Z) => g x) (all (d+1))
  change j.hom ((integral (d+1)).map (overlapMap H J U sub) x)=(integral (d+1)).map (normalLinear A) (i.hom x) at comm
  exact (congrArg (NormalProductSuspension.basisGenerator Z d w).hom comm).trans (frame_action A v w (i.hom x))

#print axioms frame_action
#print axioms cofinal_signed

#print axioms actual_nonlinear
#print axioms overlap_square
#print axioms cofinal_overlap

end CriticalEmbedding.Coefficients.ResidualPatchOrientation
