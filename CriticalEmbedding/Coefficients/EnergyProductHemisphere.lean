import CriticalEmbedding.Coefficients.NativeDiscriminantSlice

/-! Independent charts of the prescribed energy spheres before and
after adjoining the finite polynomial coefficients. The coordinates
come from the original four-column matrices on each label. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter Module Manifold Stress Incidence Incidence.OldRows
open scoped Topology ContDiff Classical InnerProductSpace

section IndependentCharts

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev EnergySphereProduct (R : I → ℝ) := {A : I → V // ∀ i,‖A i‖=R i}
abbrev EnergyTangentProduct (a : I → V) := (i : I) → (innerSL ℝ (a i)).ker

def energyHemisphereFamily (R : I → ℝ) (a : I → V) (t : EnergyTangentProduct a) : I → V :=
  fun i => hemispherePoint (R i) (a i) (t i).val

def energyProductInclusion (a : I → V) : EnergyTangentProduct a →L[ℝ] (I → V) :=
  ContinuousLinearMap.pi fun i => ((innerSL ℝ (a i)).ker.subtypeL).comp (ContinuousLinearMap.proj (R := ℝ) i)

theorem energyHemisphere_smooth (R : I → ℝ) (hR : ∀ i,0<R i) (a : I → V) :
    ContDiff ℝ ∞ (energyHemisphereFamily R a) := by
  apply contDiff_pi.mpr
  intro i
  exact (hemispherePoint_contDiff (hR i) (a i) ∞).comp
    (((innerSL ℝ (a i)).ker.subtypeL).contDiff.comp (contDiff_apply ℝ _ i))

theorem energyHemisphere_zero (R : I → ℝ) (hR : ∀ i,0<R i) (a : I → V) : energyHemisphereFamily R a 0=a :=
  funext fun i => hemispherePoint_zero (hR i) (a i)

theorem energyHemisphere_derivative (R : I → ℝ) (hR : ∀ i,0<R i) (a : I → V) :
    HasFDerivAt (energyHemisphereFamily R a) (energyProductInclusion a) 0 := by
  apply hasFDerivAt_pi.mpr
  intro i
  let L := ((innerSL ℝ (a i)).ker.subtypeL).comp (ContinuousLinearMap.proj (R := ℝ) i)
  have h : HasFDerivAt (hemispherePoint (R i) (a i)) (ContinuousLinearMap.id ℝ V) (L 0) := by
    simpa only [map_zero] using hemispherePoint_hasFDerivAt_zero (hR i) (a i)
  simpa only [ContinuousLinearMap.id_comp] using h.comp 0 L.hasFDerivAt

def hemispherePositive (a : I → V) : Set (I → V) := {B | ∀ i,0<inner ℝ (a i) (B i)}

theorem isOpen_hemispherePositive (a : I → V) : IsOpen (hemispherePositive a) := by
  change IsOpen {B : I → V | ∀ i,0<inner ℝ (a i) (B i)}
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => (isOpen_hemisphereHalfSpace (a i)).preimage (continuous_apply i)

def energyProductCoordinates (R : I → ℝ) (a : I → V) (B : I → V) : EnergyTangentProduct a :=
  fun i => ((innerSL ℝ (a i)).ker).orthogonalProjectionOnto (hemisphereCoordinates (R i) (a i) (B i))

theorem energyProductCoordinates_smooth (R : I → ℝ) (a : I → V) :
    ContDiffOn ℝ ∞ (energyProductCoordinates R a) (hemispherePositive a) := by
  apply contDiffOn_pi.mpr
  intro i
  exact ((innerSL ℝ (a i)).ker).orthogonalProjectionOnto.contDiff.contDiffOn.comp
    ((hemisphereCoordinates_contDiffOn (R i) (a i) ∞).comp (contDiff_apply ℝ _ i).contDiffOn
      (fun _ h => h i)) (mapsTo_univ _ _)

theorem energyProductCoordinates_eq (R : I → ℝ) (a : EnergySphereProduct (V := V) R)
    (B : I → V) (good : B∈hemispherePositive a.val) (i : I) :
    (energyProductCoordinates R a.val B i).val=hemisphereCoordinates (R i) (a.val i) (B i) := by
  have mem : hemisphereCoordinates (R i) (a.val i) (B i)∈(innerSL ℝ (a.val i)).ker :=
    hemisphereCoordinates_tangent (a.property i) (good i)
  exact congrArg Subtype.val (((innerSL ℝ (a.val i)).ker).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,mem⟩)

/-- A full open chart on the actual product of all energy spheres. Its
derivative realizes each independent tangent velocity by the identity
on the corresponding sphere coordinate. -/
def energyProductHemisphere (R : I → ℝ) (hR : ∀ i,0<R i) (a : EnergySphereProduct (V := V) R) :
    OpenPartialHomeomorph (EnergyTangentProduct a.val) (EnergySphereProduct (V := V) R) where
  toFun t := ⟨energyHemisphereFamily R a.val t,fun i =>
    (hemispherePoint_mem (hR i) (a.property i) (t i).property).1⟩
  invFun B := energyProductCoordinates R a.val B.val
  source := univ
  target := Subtype.val ⁻¹' hemispherePositive a.val
  map_source' t _ i := (hemispherePoint_mem (hR i) (a.property i) (t i).property).2
  map_target' _ _ := mem_univ _
  left_inv' t _ := by
    have pos : energyHemisphereFamily R a.val t∈hemispherePositive a.val :=
      fun i => (hemispherePoint_mem (hR i) (a.property i) (t i).property).2
    funext i
    apply Subtype.ext
    rw [energyProductCoordinates_eq R a _ pos]
    exact hemisphereCoordinates_point (hR i) (a.property i) (t i).property
  right_inv' B h := by
    apply Subtype.ext
    funext i
    change hemispherePoint (R i) (a.val i) (energyProductCoordinates R a.val B.val i).val=B.val i
    rw [energyProductCoordinates_eq R a _ h]
    exact hemispherePoint_coordinates (hR i) (a.property i) (B.property i) (h i)
  open_source := isOpen_univ
  open_target := (isOpen_hemispherePositive a.val).preimage continuous_subtype_val
  continuousOn_toFun := (Continuous.subtype_mk (energyHemisphere_smooth R hR a.val).continuous _).continuousOn
  continuousOn_invFun := (energyProductCoordinates_smooth R a.val).continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ h => h)

theorem energyChart_center (R : I → ℝ) (hR : ∀ i,0<R i) (a : EnergySphereProduct (V := V) R) :
    energyProductHemisphere R hR a 0=a := Subtype.ext (energyHemisphere_zero R hR a.val)

end IndependentCharts

section Rank

variable {n w : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Dimension of the actual independent sphere parameters, including
all labels and with one radial dimension removed for each. -/
theorem energyTangentProduct_finrank {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (a : I → V) (live : ∀ i,a i≠0) :
    Module.finrank ℝ (EnergyTangentProduct a)=Fintype.card I*(Module.finrank ℝ V-1) := by
  have dim (i : I) : Module.finrank ℝ (innerSL ℝ (a i)).ker=Module.finrank ℝ V-1 := by
    let L := innerSL ℝ (a i)
    have on : Surjective L := by
      intro c
      refine ⟨(c/inner ℝ (a i) (a i)) • a i,?_⟩
      change inner ℝ (a i) ((c/inner ℝ (a i) (a i)) • a i)=c
      rw [real_inner_smul_right,div_mul_cancel₀ _ (real_inner_self_pos.mpr (live i)).ne']
    have rk := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr on,finrank_top,Module.finrank_self] at rk
    change Module.finrank ℝ L.ker=_
    omega
  simp only [EnergyTangentProduct,Module.finrank_pi_fintype,dim,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Holding the entire polynomial fixed, the marked section derivative
on the product-sphere variables is onto. It uses the same four-column
family at the chart center. -/
theorem energyProduct_read_onto (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (a : EnergySphereProduct (V := EnergyColumnSpace V) R)
    (row : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l : V) (hl : l≠0)
    (r : OldLine n → FourEnergy) (hr : ∀ i,r i≠0) (offset : Fin w → ℝ)
    (detect : ∀ u : Fin w → ℝ,(∀ i,row i u=0) → u=0)
    (rank : ∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := V)).symm (a.val i)).range) :
    Surjective (fderiv ℝ (fun t => columnFirstRead row l r (energyHemisphereFamily R a.val t)+offset) 0) := by
  let B i := (energyColumnEquiv (V := V)).symm (a.val i)
  have hB (i) : fourEnergyColumns (B i)=a.val i := (energyColumnEquiv (V := V)).apply_symm_apply _
  have de := (((columnFirstRead row l r).hasFDerivAt.comp 0 (energyHemisphere_derivative R hR a.val)).add_const offset).fderiv
  intro y
  obtain ⟨v,hv⟩ := energySphereReading_onto B row l hl r hr detect rank ((dualEntries w).symm y)
  let t : EnergyTangentProduct a.val := fun i => ⟨fourEnergyColumns (v.val i),by
    change inner ℝ (a.val i) (fourEnergyColumns (v.val i))=0
    rw [← hB i]
    exact v.property i (Finset.mem_univ _)⟩
  have iden (i) : (energyColumnEquiv (V := V)).symm (energyProductInclusion a.val t i)=v.val i :=
    (energyColumnEquiv (V := V)).symm_apply_apply _
  refine ⟨t,?_⟩
  rw [de]
  change dualEntries w (scalarIncidenceVariation row l r
    (fun i => (energyColumnEquiv (V := V)).symm (energyProductInclusion a.val t i)))=y
  rw [show (fun i => (energyColumnEquiv (V := V)).symm (energyProductInclusion a.val t i))=v.val from funext iden]
  change dualEntries w (energySphereReading B row l r v)=y
  rw [hv,(dualEntries w).apply_symm_apply]

end Rank

#print axioms energyProductHemisphere
#print axioms energyHemisphere_derivative
#print axioms energyProduct_read_onto
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
