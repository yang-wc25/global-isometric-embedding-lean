import CriticalEmbedding.Coefficients.RelativeClassTransport

/-!
# Naturality of suspension for the original normal generator

A linear isomorphism of the horizontal space fixes the vertical
coordinate in the punctured product. It commutes with the actual
absolute-to-relative quotient, excision inclusion and fixed-height
projection. Consequently suspension transports the integral action of a
normal-line reflection to a reflection in every positive dimension.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalSuspensionNaturality

open CategoryTheory CategoryTheory.Limits Set Function NormalDisk
open LocalRelativeHomology NormalProductSuspension SingularChainComparison
open RelativeExcision SupportedSingular RelativeClassTransport
open scoped Classical

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def horizontal (A : E ≃L[ℝ] F) : (E×ℝ) ≃L[ℝ] (F×ℝ) where
  toLinearEquiv := A.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
  continuous_toFun := (A.continuous.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := (A.symm.continuous.comp continuous_fst).prodMk continuous_snd

def deletedMap (A : E ≃L[ℝ] F) : Space E ⟶ Space F :=
  TopPair.Hom.snd (normalLinear (horizontal A))

theorem map_side (A : E ≃L[ℝ] F) (b : ℝ) : MapsTo (deletedMap A) (side E b) (side F b) := by
  intro x hx
  rcases hx with h|h
  · exact Or.inl (fun e => h (A.injective (e.trans (map_zero A).symm)))
  · exact Or.inr h

theorem map_both (A : E ≃L[ℝ] F) : MapsTo (deletedMap A) (both E) (both F) :=
  fun _ h => ⟨map_side A (-1) h.1,map_side A 1 h.2⟩

def upperPairMap (A : E ≃L[ℝ] F) : TopPair.ofSubset (upper E) ⟶ TopPair.ofSubset (upper F) :=
  TopPair.ofHom (deletedMap A) (restrictTo (deletedMap A) (map_side A 1)) rfl

def lowerPairMap (A : E ≃L[ℝ] F) : lowerPair E ⟶ lowerPair F :=
  restrictedPair (deletedMap A) inter_subset_left inter_subset_left (map_side A (-1)) (map_both A)

theorem inclusion_square (A : E ≃L[ℝ] F) : lowerPairMap A ≫ openPairInclusion (lower F) (upper F)=
    openPairInclusion (lower E) (upper E) ≫ upperPairMap A := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

theorem projection_square (A : E ≃L[ℝ] F) :
    lowerPairMap A ≫ projectPair F=projectPair E ≫ normalLinear A := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

/-- Composing commuting squares whose horizontal arrows are
isomorphisms. The two vertical arrows can have arbitrary kernels. -/
private theorem compose_sq {T : Type*} [Category T] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : T}
    (e : X₁ ≅ X₂) (g : X₂ ≅ X₃) (e' : Y₁ ≅ Y₂) (g' : Y₂ ≅ Y₃)
    (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) (c : X₃ ⟶ Y₃)
    (h : a ≫ e'.hom=e.hom ≫ b) (j : b ≫ g'.hom=g.hom ≫ c) :
    a ≫ (e' ≪≫ g').hom=(e ≪≫ g).hom ≫ c := by
  simp only [Iso.trans_hom]
  rw [← Category.assoc,h,Category.assoc,j,← Category.assoc]

private theorem inverse_sq {T : Type*} [Category T] {X₁ X₂ Y₁ Y₂ : T}
    (e : X₁ ≅ X₂) (e' : Y₁ ≅ Y₂) (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂)
    (h : a ≫ e'.hom=e.hom ≫ b) : b ≫ e'.inv=e.inv ≫ a := by
  apply (cancel_mono e'.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,h,Iso.inv_hom_id_assoc]

def upperIso (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    (TopCat.toSSet.obj (Space E)).homology IntObject (k+1) ≅ (integral (k+1)).obj (TopPair.ofSubset (upper E)) := by
  let π := (singularPair (TopPair.ofSubset (upper E))).homologyπ IntObject (k+1)
  exact @asIso _ _ _ _ π (upper_projection_isIso E k)

def excisionIso (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    (integral (k+1)).obj (lowerPair E) ≅ (integral (k+1)).obj (TopPair.ofSubset (upper E)) := by
  let j := (integral (k+1)).map (openPairInclusion (lower E) (upper E))
  exact @asIso _ _ _ _ j (open_excision (lower E) (upper E)
    (side_open E (-1)) (side_open E 1) (cover E) (k+1))

def absMap (A : E ≃L[ℝ] F) (k : ℕ) :=
  SSet.homologyMap (TopCat.toSSet.map (deletedMap A)) IntObject (k+1)

theorem boundary_square (A : E ≃L[ℝ] F) (k : ℕ) :
    (integral (k+2)).map (normalLinear (horizontal A)) ≫ (normal_boundary_iso (F := F×ℝ) IntObject k).hom=
      (normal_boundary_iso (F := E×ℝ) IntObject k).hom ≫ absMap A k :=
  (boundary_natural (normalLinear (horizontal A)) IntObject (k+1)).symm

theorem upper_square (A : E ≃L[ℝ] F) (k : ℕ) :
    absMap A k ≫ (upperIso F k).hom=(upperIso E k).hom ≫ (integral (k+1)).map (upperPairMap A) :=
  inclusion_natural (upperPairMap A) IntObject (k+1)

theorem excision_square (A : E ≃L[ℝ] F) (k : ℕ) :
    (integral (k+1)).map (upperPairMap A) ≫ (excisionIso F k).inv=
      (excisionIso E k).inv ≫ (integral (k+1)).map (lowerPairMap A) := by
  apply inverse_sq
  let H := integral (k+1)
  exact (H.map_comp (lowerPairMap A) (openPairInclusion (lower F) (upper F))).symm.trans
    ((congrArg (fun g => H.map g) (inclusion_square A)).trans
      (H.map_comp (openPairInclusion (lower E) (upper E)) (upperPairMap A)))

theorem lower_square (A : E ≃L[ℝ] F) (k : ℕ) :
    (integral k).map (lowerPairMap A) ≫ (lowerPairIso F k).hom=
      (lowerPairIso E k).hom ≫ (integral k).map (normalLinear A) := by
  change (integral k).map _ ≫ (integral k).map _=(integral k).map _ ≫ (integral k).map _
  rw [← Functor.map_comp,← Functor.map_comp,projection_square]

/-- The actual suspension isomorphism commutes with every horizontal
linear isomorphism, with no condition on its determinant. -/
theorem suspension_natural (A : E ≃L[ℝ] F) (k : ℕ) :
    (integral (k+2)).map (normalLinear (horizontal A)) ≫ (suspensionIso F k).hom=
      (suspensionIso E k).hom ≫ (integral (k+1)).map (normalLinear A) := by
  let δ₁ := normal_boundary_iso (F := E×ℝ) IntObject k
  let δ₂ := normal_boundary_iso (F := F×ℝ) IntObject k
  let h := (integral (k+2)).map (normalLinear (horizontal A))
  let e := (integral (k+1)).map (upperPairMap A)
  let d := (integral (k+1)).map (lowerPairMap A)
  let f := (integral (k+1)).map (normalLinear A)
  let tail := compose_sq (excisionIso E k).symm (lowerPairIso E (k+1))
    (excisionIso F k).symm (lowerPairIso F (k+1)) e d f (excision_square A k) (lower_square A (k+1))
  let middle := compose_sq (upperIso E k) _ (upperIso F k) _ (absMap A k) e f (upper_square A k) tail
  exact compose_sq δ₁ _ δ₂ _ h (absMap A k) f (boundary_square A k) middle

/-- Conjugation by a true change of normal coordinates commutes with
the map to the new coordinates before taking homology. -/
def conjugate {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (C : G ≃L[ℝ] H) (A : H ≃L[ℝ] H) : G ≃L[ℝ] G :=
  (C.trans A).trans C.symm

theorem conjugate_square (C : E ≃L[ℝ] F) (A : F ≃L[ℝ] F) :
    normalLinear (conjugate C A) ≫ normalLinear C=normalLinear C ≫ normalLinear A := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro x
    exact Subtype.ext (C.apply_symm_apply (A (C x.val)))
  · apply TopCat.ext
    intro x
    exact C.apply_symm_apply (A (C x))

theorem homology_conjugate (C : E ≃L[ℝ] F) (A : F ≃L[ℝ] F) (k : ℕ) :
    (integral k).map (normalLinear (conjugate C A)) ≫ ((integral k).mapIso (normalLinearIso C)).hom=
      ((integral k).mapIso (normalLinearIso C)).hom ≫ (integral k).map (normalLinear A) := by
  let H := integral k
  exact (H.map_comp (normalLinear (conjugate C A)) (normalLinear C)).symm.trans
    ((congrArg (fun g : normalPair E ⟶ normalPair F => H.map g) (conjugate_square C A)).trans
      (H.map_comp (normalLinear C) (normalLinear A)))

/-- Insert a normal-line automorphism on the last coordinate, preserving
every other coordinate. The recursive description also specifies an
ordering of all the suspension coordinates. -/
def lastAction (A : ℝ ≃L[ℝ] ℝ) : (n : ℕ) → ((Fin (n+1) → ℝ) ≃L[ℝ] (Fin (n+1) → ℝ))
  | 0 => conjugate oneCoordinate A
  | n+1 => conjugate (coordinateSplit (n+1)) (horizontal (lastAction A n))

theorem conjugate_apply (C : E ≃L[ℝ] F) (A : F ≃L[ℝ] F) (x : E) :
    conjugate C A x=C.symm (A (C x)) := rfl

/-- In all dimensions the last-coordinate action is the original
one-dimensional sign on the full top relative group. -/
theorem last_action (A : ℝ ≃L[ℝ] ℝ) (n : ℕ) (x : (integral (n+1)).obj (normalPair (Fin (n+1) → ℝ))) :
    (coordinateGenerator n).hom ((integral (n+1)).map (normalLinear (lastAction A n)) x)=
      IncidenceOrientation.sign (A 1)*(coordinateGenerator n).hom x := by
  induction n with
  | zero =>
    let D := (integral 1).mapIso (normalLinearIso oneCoordinate)
    have h := congrArg (fun k : (integral 1).obj (normalPair (Fin 1 → ℝ)) ⟶ (integral 1).obj (normalPair ℝ) => k x)
      (homology_conjugate oneCoordinate A 1)
    change D.hom ((integral 1).map (normalLinear (lastAction A 0)) x)=(integral 1).map (normalLinear A) (D.hom x) at h
    change NormalLineGenerator.normalLineIntegral.hom (D.hom ((integral 1).map (normalLinear (lastAction A 0)) x))=
      IncidenceOrientation.sign _*NormalLineGenerator.normalLineIntegral.hom (D.hom x)
    rw [h,line_action]
  | succ n ih =>
    let E₀ := Fin (n+1) → ℝ
    let C := coordinateSplit (n+1)
    let B := lastAction A n
    let D := (integral (n+2)).mapIso (normalLinearIso C)
    let S := suspensionIso E₀ n
    have h := congrArg (fun k : (integral (n+2)).obj (normalPair (Fin (n+2) → ℝ)) ⟶
        (integral (n+2)).obj (normalPair (E₀×ℝ)) => k x) (homology_conjugate C (horizontal B) (n+2))
    have j := congrArg (fun k : (integral (n+2)).obj (normalPair (E₀×ℝ)) ⟶
        (integral (n+1)).obj (normalPair E₀) => k (D.hom x)) (suspension_natural B n)
    change D.hom ((integral (n+2)).map (normalLinear (lastAction A (n+1))) x)=
      (integral (n+2)).map (normalLinear (horizontal B)) (D.hom x) at h
    change S.hom ((integral (n+2)).map (normalLinear (horizontal B)) (D.hom x))=
      (integral (n+1)).map (normalLinear B) (S.hom (D.hom x)) at j
    change (coordinateGenerator n).hom (S.hom (D.hom ((integral (n+2)).map (normalLinear (lastAction A (n+1))) x)))=
      IncidenceOrientation.sign _*(coordinateGenerator n).hom (S.hom (D.hom x))
    rw [h,j]
    exact ih (S.hom (D.hom x))

#print axioms suspension_natural
#print axioms homology_conjugate
#print axioms last_action

end CriticalEmbedding.Coefficients.NormalSuspensionNaturality
