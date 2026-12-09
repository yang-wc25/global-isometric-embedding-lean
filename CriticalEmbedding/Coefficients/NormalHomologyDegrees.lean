import CriticalEmbedding.Coefficients.LowNormalHomology
import CriticalEmbedding.Coefficients.NormalMatrixCharacter

/-!
# All integral homology degrees of the punctured normal pair

The punctured line deforms onto its actual two-point subset. Its
positive singular homology groups therefore vanish. In dimensions
at least two the low-degree calculation and the suspension exact
sequence then compute every group away from the normal dimension.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalHomologyDegrees

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function
open LocalRelativeHomology NormalDisk SingularChainComparison NormalProductSuspension
open LowNormalHomology NormalMatrixCharacter
open scoped Classical

abbrev Signs := ({(-1:ℝ),1} : Set ℝ)

private local instance signsFinite : Finite Signs := ((Set.finite_singleton (1 : ℝ)).insert (-1)).to_subtype

def readSign : C(Deleted ℝ,Signs) := by
  have hs (x : Deleted ℝ) : x.val / |x.val| ∈ Signs := by
    rcases lt_or_gt_of_ne x.property with neg|pos
    · left
      rw [abs_of_neg neg,div_neg,div_self x.property]
    · right
      rw [abs_of_pos pos,div_self x.property] <;> rfl
  exact ⟨fun x => ⟨x.val / |x.val|,hs x⟩,
    (continuous_subtype_val.div continuous_subtype_val.abs
      (fun x : Deleted ℝ => abs_ne_zero.mpr x.property)).subtype_mk hs⟩

def includeSign : C(Signs,Deleted ℝ) := by
  have hn (x : Signs) : x.val ≠ 0 := by
    rcases x.property with neg|pos
    · rw [neg]; norm_num
    · change x.val=1 at pos
      rw [pos]; norm_num
  exact ⟨fun x => ⟨x.val,hn x⟩, continuous_subtype_val.subtype_mk hn⟩

def factor (s : unitInterval) (x : Deleted ℝ) : ℝ := (1-(s:ℝ))/|x.val|+(s:ℝ)

theorem factor_pos (s : unitInterval) (x : Deleted ℝ) : 0<factor s x := by
  rcases lt_or_eq_of_le s.property.2 with lt|eq
  · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr lt) (abs_pos.mpr x.property)) s.property.1
  · simp [factor,eq]

def retract : TopCat.Homotopy
    (TopCat.ofHom readSign ≫ TopCat.ofHom includeSign) (𝟙 (TopCat.of (Deleted ℝ))) where
  toFun p := ⟨factor p.1 p.2*p.2.val,mul_ne_zero (factor_pos _ _).ne' p.2.property⟩
  continuous_toFun := by
    let v : unitInterval × Deleted ℝ → ℝ := fun p => p.2.val
    have hv : Continuous v := continuous_subtype_val.comp continuous_snd
    have hs : Continuous (fun p : unitInterval × Deleted ℝ => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ((((continuous_const.sub hs).div hv.abs (fun p => abs_ne_zero.mpr p.2.property)).add hs).mul hv).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    change ((1-(0:ℝ))/|x.val|+0)*x.val=x.val/|x.val|
    simp [div_eq_mul_inv,mul_comm]
  map_one_left x := by
    apply Subtype.ext
    change ((1-(1:ℝ))/|x.val|+1)*x.val=x.val
    simp

theorem deleted_line (k : ℕ) : IsZero ((TopCat.toSSet.obj (TopCat.of (Deleted ℝ))).homology IntObject (k+1)) := by
  let H := (singularHomologyFunctor IntMod (k+1)).obj IntObject
  have h := retract.congr_homologyMap_singularChainComplexFunctor IntObject (k+1)
  have z : IsZero (H.obj (TopCat.of Signs)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace IntMod (k+1) IntObject (TopCat.of Signs) (Nat.succ_ne_zero k)
  change IsZero (H.obj (TopCat.of (Deleted ℝ)))
  rw [IsZero.iff_id_eq_zero,← H.map_id (TopCat.of (Deleted ℝ))]
  change H.map (𝟙 (TopCat.of (Deleted ℝ)))=0
  calc
    _=H.map (TopCat.ofHom readSign ≫ TopCat.ofHom includeSign) := h.symm
    _=0 := by rw [H.map_comp,z.eq_of_src (H.map (TopCat.ofHom includeSign)) 0,comp_zero]

theorem line_high (k : ℕ) : IsZero ((integral (k+2)).obj (normalPair ℝ)) :=
  IsZero.of_iso (deleted_line k) (normal_boundary_iso (F := ℝ) IntObject k)

/-- Every integral relative homology group of the original coordinate
normal pair outside its positive dimension is zero. -/
theorem coordinate_off (n : ℕ) : ∀ k : ℕ,k≠n+1 → IsZero ((integral k).obj (normalPair (Vec n))) := by
  induction n with
  | zero =>
    intro k h
    cases k with
    | zero => exact normal_zero _
    | succ k =>
      cases k with
      | zero => exact (h rfl).elim
      | succ j =>
        exact IsZero.of_iso (line_high j) ((integral (j+2)).mapIso (normalLinearIso oneCoordinate))
  | succ n ih =>
    intro k h
    cases k with
    | zero => exact normal_zero _
    | succ k =>
      cases k with
      | zero =>
        apply normal_one
        change 1<Module.finrank ℝ (Fin (n+2) → ℝ)
        rw [Module.finrank_fin_fun]
        omega
      | succ j =>
        have lower : j+1≠n+1 := by omega
        let e := (integral (j+2)).mapIso (normalLinearIso (coordinateSplit (n+1))) ≪≫ suspensionIso (Vec n) j
        exact IsZero.of_iso (ih (j+1) lower) e

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem original_off (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ E=c) (k : ℕ) (hk : k≠c) :
    IsZero ((integral k).obj (normalPair E)) := by
  cases c with
  | zero => omega
  | succ n =>
    let b := (Module.finBasis ℝ E).reindex (finCongr dim)
    exact IsZero.of_iso (coordinate_off n k hk) ((integral k).mapIso (normalLinearIso b.equivFun.toContinuousLinearEquiv))

theorem disk_off (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ E=c) (k : ℕ) (hk : k≠c) (r : ℝ) (hr : 0<r) :
    IsZero ((integral k).obj (diskPair E r)) :=
  IsZero.of_iso (original_off E c pos dim k hk) (diskInclusionIso E r hr IntObject k)

/-- The normal disk calculation has an intrinsic coefficient in its
single surviving degree. No choice of an orientation is made. -/
theorem disk_groups (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ E=c) (r : ℝ) (hr : 0<r) :
    Nonempty ((integral c).obj (diskPair E r) ≃+ IncidenceOrientation.OrientationLattice (Fin c) E) ∧
      ∀ k : ℕ,k≠c → IsZero ((integral k).obj (diskPair E r)) := by
  refine ⟨?_, fun k hk => disk_off E c pos dim k hk r hr⟩
  cases c with
  | zero => omega
  | succ n =>
    let a := (Module.finBasis ℝ E).reindex (finCongr dim)
    let ev := IncidenceOrientation.evaluate IncidenceOrientation.basisSign a
      IncidenceOrientation.basisSign_self IncidenceOrientation.basisSign_comp
    exact ⟨(diskGenerator E n dim r hr).toLinearEquiv.toAddEquiv.trans ev.symm⟩

#print axioms deleted_line
#print axioms coordinate_off
#print axioms original_off
#print axioms disk_groups

end CriticalEmbedding.Coefficients.NormalHomologyDegrees
