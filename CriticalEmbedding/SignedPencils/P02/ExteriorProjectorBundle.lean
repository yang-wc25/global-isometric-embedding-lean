import CriticalEmbedding.SignedPencils.P02.ProjectorGrothendieck
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Topology.Instances.Matrix

/-!
# Exterior powers of continuous complex image bundles

The ambient space is the coordinate model of the algebraic exterior
power. Functoriality is that of the ordinary exterior power of linear
maps. Continuity in the family parameter follows by writing each
matrix entry as a minor, including the empty minor in degree zero.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module Set

abbrev ExteriorIndices (q : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] :=
  powersetCard (Fin (finrank ℂ H)) q

abbrev ExteriorCoordinates (q : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] :=
  ExteriorIndices q H → ℂ

def exteriorCoordinatesEquiv (q : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] : (⋀[ℂ]^q H) ≃ₗ[ℂ] ExteriorCoordinates q H :=
  ((Module.finBasis ℂ H).exteriorPower q).equivFun

section Operators

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

def exteriorOperator (q : ℕ) (f : E →L[ℂ] F) :
    ExteriorCoordinates q E →L[ℂ] ExteriorCoordinates q F :=
  ((exteriorCoordinatesEquiv q F).toLinearMap.comp
    ((exteriorPower.map q f.toLinearMap).comp
      (exteriorCoordinatesEquiv q E).symm.toLinearMap)).toContinuousLinearMap

theorem exteriorOperator_apply (q : ℕ) (f : E →L[ℂ] F) (x : ⋀[ℂ]^q E) :
    exteriorOperator q f (exteriorCoordinatesEquiv q E x) =
      exteriorCoordinatesEquiv q F (exteriorPower.map q f.toLinearMap x) := by
  simp [exteriorOperator]

theorem exteriorOperator_comp (q : ℕ) (g : F →L[ℂ] G) (f : E →L[ℂ] F) :
    exteriorOperator q (g.comp f) = (exteriorOperator q g).comp (exteriorOperator q f) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (exteriorCoordinatesEquiv q E).surjective x
  change exteriorOperator q (g.comp f) (exteriorCoordinatesEquiv q E v) =
    exteriorOperator q g (exteriorOperator q f (exteriorCoordinatesEquiv q E v))
  simp only [exteriorOperator_apply]
  change exteriorCoordinatesEquiv q G
    (exteriorPower.map q (g.toLinearMap.comp f.toLinearMap) v) = _
  rw [exteriorPower.map_comp] <;> rfl

theorem exteriorOperator_id (q : ℕ) : exteriorOperator q (1 : E →L[ℂ] E) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (exteriorCoordinatesEquiv q E).surjective x
  rw [exteriorOperator_apply]
  change exteriorCoordinatesEquiv q E (exteriorPower.map q LinearMap.id v) = _
  rw [exteriorPower.map_id] <;> rfl

/-- An entry of the exterior operator is the minor on the selected
input and output coordinates. This formula holds in every degree. -/
theorem exteriorOperator_minor (q : ℕ) (f : E →L[ℂ] F)
    (s : ExteriorIndices q E) (t : ExteriorIndices q F) :
    exteriorOperator q f (exteriorCoordinatesEquiv q E
      ((Module.finBasis ℂ E).exteriorPower q s)) t =
      (Matrix.of fun i j : Fin q =>
        (Module.finBasis ℂ F).coord (powersetCard.ofFinEmbEquiv.symm t j)
          (f ((Module.finBasis ℂ E) (powersetCard.ofFinEmbEquiv.symm s i)))).det := by
  rw [exteriorOperator_apply]
  change ((Module.finBasis ℂ F).exteriorPower q).repr
    (exteriorPower.map q f.toLinearMap ((Module.finBasis ℂ E).exteriorPower q s)) t = _
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti] <;> rfl

theorem continuous_exteriorOperator (q : ℕ) :
    Continuous (exteriorOperator (E := E) (F := F) q) := by
  classical
  have hb (s : ExteriorIndices q E) :
      Continuous (fun f : E →L[ℂ] F => exteriorOperator q f (exteriorCoordinatesEquiv q E
        ((Module.finBasis ℂ E).exteriorPower q s))) := by
    apply continuous_pi
    intro t
    simp_rw [exteriorOperator_minor]
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact ((Module.finBasis ℂ F).coord _).toContinuousLinearMap.continuous.comp
      (continuous_id.clm_apply continuous_const)
  apply continuous_clm_apply.mpr
  intro x
  obtain ⟨y,rfl⟩ := (exteriorCoordinatesEquiv q E).surjective x
  rw [← ((Module.finBasis ℂ E).exteriorPower q).sum_repr y]
  simp only [map_sum, map_smul]
  exact continuous_finsetSum _ (fun s _ =>
    (hb s).const_smul (((Module.finBasis ℂ E).exteriorPower q).repr y s))

/-- The coordinate changes and the scalar topology introduce no rank
loss. On the image factor the exterior power of the corestriction is
onto and that of the inclusion is injective. -/
theorem exteriorOperator_rank (q : ℕ) (f : E →L[ℂ] F) :
    finrank ℂ (exteriorOperator q f).range = (finrank ℂ f.range).choose q := by
  let a := f.toLinearMap
  let j := (exteriorCoordinatesEquiv q F).toLinearMap.comp (exteriorPower.map q a.range.subtype)
  let p := (exteriorPower.map q a.rangeRestrict).comp (exteriorCoordinatesEquiv q E).symm.toLinearMap
  have hj : Function.Injective j := (exteriorCoordinatesEquiv q F).injective.comp
    (exteriorPower.map_injective_field a.range.injective_subtype)
  have hp : Function.Surjective p :=
    (exteriorPower.map_surjective a.surjective_rangeRestrict).comp
      (exteriorCoordinatesEquiv q E).symm.surjective
  have hf : (exteriorOperator q f).toLinearMap = j.comp p := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (exteriorCoordinatesEquiv q E).surjective x
    change exteriorOperator q f (exteriorCoordinatesEquiv q E v) = _
    rw [exteriorOperator_apply]
    simp only [j, p, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp] <;> rfl
  change finrank ℂ (exteriorOperator q f).toLinearMap.range = _
  rw [hf, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp),
    LinearMap.finrank_range_of_inj hj, exteriorPower.finrank_eq]

end Operators

namespace FiniteProjectorBundle

universe u v
variable {B : Type u} [TopologicalSpace B]

/-- Fiberwise exterior power of a finite complex projection bundle. -/
def exterior (P : FiniteProjectorBundle.{u,v} B) (q : ℕ) : FiniteProjectorBundle.{u,0} B where
  space := ExteriorCoordinates q P.space
  projection b := exteriorOperator q (P.projection b)
  continuous_projection := (continuous_exteriorOperator q).comp P.continuous_projection
  idempotent b := by
    change (exteriorOperator q (P.projection b)).comp (exteriorOperator q (P.projection b)) = _
    rw [← exteriorOperator_comp, show (P.projection b).comp (P.projection b) = _ from P.idempotent b]

def Iso.exterior {P Q : FiniteProjectorBundle.{u,v} B} (f : Iso P Q) (q : ℕ) :
    Iso (P.exterior q) (Q.exterior q) where
  forward b := exteriorOperator q (f.forward b)
  backward b := exteriorOperator q (f.backward b)
  continuous_forward := (continuous_exteriorOperator q).comp f.continuous_forward
  continuous_backward := (continuous_exteriorOperator q).comp f.continuous_backward
  left_inv b := (exteriorOperator_comp q (f.backward b) (f.forward b)).symm.trans
    (congrArg (exteriorOperator q) (f.left_inv b))
  right_inv b := (exteriorOperator_comp q (f.forward b) (f.backward b)).symm.trans
    (congrArg (exteriorOperator q) (f.right_inv b))
  source_support b := by
    change (exteriorOperator q (f.forward b)).comp (exteriorOperator q (P.projection b)) = _
    rw [← exteriorOperator_comp, f.source_support]
  target_support b := by
    change (exteriorOperator q (f.backward b)).comp (exteriorOperator q (Q.projection b)) = _
    rw [← exteriorOperator_comp, f.target_support]

theorem exterior_rank (P : FiniteProjectorBundle.{u,v} B) (q : ℕ) (b : B) :
    finrank ℂ ((P.exterior q).projection b).range = (finrank ℂ (P.projection b).range).choose q :=
  exteriorOperator_rank q (P.projection b)

/-- A rank bound in the *image*, rather than in its ambient coordinate
space, is enough to make the entire projection vanish. -/
theorem exterior_projection_eq_zero (P : FiniteProjectorBundle.{u,v} B) (q : ℕ) (b : B)
    (hr : finrank ℂ (P.projection b).range < q) : (P.exterior q).projection b = 0 := by
  have h : finrank ℂ ((P.exterior q).projection b).range = 0 := by
    rw [exterior_rank, Nat.choose_eq_zero_of_lt hr]
  have hbot : ((P.exterior q).projection b).toLinearMap.range = ⊥ :=
    Submodule.finrank_eq_zero.mp h
  exact ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp hbot)

theorem exterior_class_eq_zero (P : FiniteProjectorBundle.{u,v} B) {j q : ℕ}
    (hr : ∀ b, finrank ℂ (P.projection b).range ≤ j) (hq : j < q) :
    kClass (P.exterior q) = 0 := by
  have e : Iso (P.exterior q) zeroBundle :=
    { forward := fun _ => 0
      backward := fun _ => 0
      continuous_forward := continuous_const
      continuous_backward := continuous_const
      left_inv := fun b => by simp [exterior_projection_eq_zero P q b ((hr b).trans_lt hq)]
      right_inv := fun _ => by
        apply ContinuousLinearMap.ext
        intro x
        exact @Subsingleton.elim (ULift.{0} (Fin 0 → ℂ)) inferInstance _ _
      source_support := fun _ => by simp
      target_support := fun _ => by simp }
  have he : classOf (P.exterior q) = 0 := (classOf_eq_iff _ _).mpr ⟨e⟩
  change Algebra.GrothendieckAddGroup.of (classOf (P.exterior q)) = 0
  rw [he, map_zero]

/-- The degree-zero part is the ordinary trivial complex line. -/
def exteriorZeroIso (P : FiniteProjectorBundle.{u,v} B) : Iso (P.exterior 0) (trivial ℂ) := by
  let e := ((exteriorCoordinatesEquiv 0 P.space).symm.trans (exteriorPower.zeroEquiv ℂ P.space))
  apply Iso.ofAmbientEquiv e.toContinuousLinearEquiv
  intro b w
  obtain ⟨a,rfl⟩ := (exteriorCoordinatesEquiv 0 P.space).surjective w
  change e (exteriorOperator 0 (P.projection b) (exteriorCoordinatesEquiv 0 P.space a)) =
    e (exteriorCoordinatesEquiv 0 P.space a)
  rw [exteriorOperator_apply]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (exteriorPower.zeroEquiv_naturality (P.projection b).toLinearMap) a

end FiniteProjectorBundle

#print axioms continuous_exteriorOperator
#print axioms FiniteProjectorBundle.exterior_rank
#print axioms FiniteProjectorBundle.exterior_class_eq_zero
#print axioms FiniteProjectorBundle.exteriorZeroIso

end CriticalEmbedding.SignedPencils.P02
