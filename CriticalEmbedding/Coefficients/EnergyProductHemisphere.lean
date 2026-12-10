import CriticalEmbedding.Coefficients.NativeDiscriminantSlice

/-! Independent charts of the prescribed energy spheres before and
after adjoining the finite polynomial coefficients. The coordinates
come from the original four-column matrices on each label. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter Module Manifold Stress Incidence Incidence.OldRows Incidence.FundedGraph
open scoped Topology ContDiff Classical InnerProductSpace BigOperators

section IndependentCharts

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev EnergySphereProduct (R : I → ℝ) := {A : I → V // ∀ i,‖A i‖=R i}
abbrev EnergyTangentProduct (a : I → V) := (i : I) → (innerSL ℝ (a i)).toLinearMap.ker

def energyHemisphereFamily (R : I → ℝ) (a : I → V) (t : EnergyTangentProduct a) : I → V :=
  fun i => hemispherePoint (R i) (a i) (t i).val

def energyProductInclusion (a : I → V) : EnergyTangentProduct a →L[ℝ] (I → V) :=
  ContinuousLinearMap.pi fun i =>
    (innerSL ℝ (a i)).toLinearMap.ker.subtypeL.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : I => (innerSL ℝ (a j)).toLinearMap.ker) i)

theorem energyHemisphere_smooth (R : I → ℝ) (hR : ∀ i,0<R i) (a : I → V) :
    ContDiff ℝ ∞ (energyHemisphereFamily R a) := by
  apply contDiff_pi.mpr
  intro i
  let L : EnergyTangentProduct a →L[ℝ] V :=
    (innerSL ℝ (a i)).toLinearMap.ker.subtypeL.comp (ContinuousLinearMap.proj (R := ℝ) i)
  exact (hemispherePoint_contDiff (hR i) (a i) ∞).comp L.contDiff

theorem energyHemisphere_zero (R : I → ℝ) (hR : ∀ i,0<R i) (a : I → V) : energyHemisphereFamily R a 0=a :=
  funext fun i => hemispherePoint_zero (hR i) (a i)

theorem energyHemisphere_derivative (R : I → ℝ) (hR : ∀ i,0<R i) (a : I → V) :
    HasFDerivAt (energyHemisphereFamily R a) (energyProductInclusion a) 0 := by
  apply hasFDerivAt_pi.mpr
  intro i
  let ev : EnergyTangentProduct a →L[ℝ] (innerSL ℝ (a i)).toLinearMap.ker :=
    ContinuousLinearMap.proj (R := ℝ) i
  have hi : HasFDerivAt (fun v : (innerSL ℝ (a i)).toLinearMap.ker => hemispherePoint (R i) (a i) v)
      (innerSL ℝ (a i)).toLinearMap.ker.subtypeL (ev 0) := by
    simpa only [map_zero] using hemispherePoint_tangent_hasFDerivAt_zero (hR i) (a i)
  exact hi.comp 0 ev.hasFDerivAt

def hemispherePositive (a : I → V) : Set (I → V) := {B | ∀ i,0 < inner ℝ (a i) (B i)}

theorem isOpen_hemispherePositive (a : I → V) : IsOpen (hemispherePositive a) := by
  change IsOpen {B : I → V | ∀ i,0 < inner ℝ (a i) (B i)}
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  have eval : Continuous (fun B : I → V => B i) := continuous_apply i
  exact (isOpen_hemisphereHalfSpace (a i)).preimage eval

def energyProductCoordinates (R : I → ℝ) (a : I → V) (B : I → V) : EnergyTangentProduct a :=
  fun i => (innerSL ℝ (a i)).toLinearMap.ker.orthogonalProjectionOnto (hemisphereCoordinates (R i) (a i) (B i))

theorem energyProductCoordinates_smooth (R : I → ℝ) (a : I → V) :
    ContDiffOn ℝ ∞ (energyProductCoordinates R a) (hemispherePositive a) := by
  apply contDiffOn_pi.mpr
  intro i
  let ev : (I → V) → V := fun B => B i
  have he : ContDiff ℝ ∞ ev := contDiff_apply ℝ (fun _ : I => V) i
  have hp : MapsTo ev (hemispherePositive a) {v : V | 0 < inner ℝ (a i) v} :=
    fun _ h => h i
  have hc := (hemisphereCoordinates_contDiffOn (R i) (a i) ∞).comp he.contDiffOn hp
  exact (innerSL ℝ (a i)).toLinearMap.ker.orthogonalProjectionOnto.contDiff.comp_contDiffOn hc

theorem energyProductCoordinates_eq (R : I → ℝ) (a : EnergySphereProduct (V := V) R)
    (B : I → V) (good : B∈hemispherePositive a.val) (i : I) :
    (energyProductCoordinates R a.val B i).val=hemisphereCoordinates (R i) (a.val i) (B i) := by
  let T : Submodule ℝ V := (innerSL ℝ (a.val i)).toLinearMap.ker
  have mem : hemisphereCoordinates (R i) (a.val i) (B i)∈T :=
    hemisphereCoordinates_tangent (a.property i) (good i)
  let t : T := ⟨hemisphereCoordinates (R i) (a.val i) (B i),mem⟩
  exact congrArg (fun h : T => (h : V)) (T.orthogonalProjectionOnto_mem_subspace_eq_self t)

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
    change (energyProductCoordinates R a.val (energyHemisphereFamily R a.val t) i).val=(t i).val
    exact (energyProductCoordinates_eq R a _ pos i).trans
      (hemisphereCoordinates_point (hR i) (a.property i) (t i).property)
  right_inv' B h := by
    apply Subtype.ext
    funext i
    change hemispherePoint (R i) (a.val i) (energyProductCoordinates R a.val B.val i).val=B.val i
    rw [energyProductCoordinates_eq R a B.val h i]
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
  have dim (i : I) : Module.finrank ℝ (innerSL ℝ (a i)).toLinearMap.ker=Module.finrank ℝ V-1 := by
    let L : V →L[ℝ] ℝ := innerSL ℝ (a i)
    have ontoL : Surjective L := by
      intro c
      refine ⟨(c/inner ℝ (a i) (a i)) • a i,?_⟩
      calc
        L ((c / inner ℝ (a i) (a i)) • a i) =
            (c / inner ℝ (a i) (a i)) * inner ℝ (a i) (a i) := real_inner_smul_right _ _ _
        _ = c := div_mul_cancel₀ _ (real_inner_self_pos.mpr (live i)).ne'
    have rk := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoL,finrank_top,Module.finrank_self] at rk
    change Module.finrank ℝ L.toLinearMap.ker=_
    omega
  calc
    Module.finrank ℝ (EnergyTangentProduct a) = ∑ i : I, Module.finrank ℝ (innerSL ℝ (a i)).toLinearMap.ker :=
      Module.finrank_pi_fintype ℝ
    _ = ∑ _ : I, (Module.finrank ℝ V - 1) := Finset.sum_congr rfl (fun i _ => dim i)
    _ = _ := by simp [nsmul_eq_mul]

/-- Holding the entire polynomial fixed, the marked section derivative
on the product-sphere variables is onto. It uses the same four-column
family at the chart center. -/
theorem energyProduct_read_onto (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (a : EnergySphereProduct (V := EnergyColumnSpace V) R)
    (row : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l : V) (hl : l≠0)
    (r : OldLine n → FourEnergy) (hr : ∀ i,r i≠0) (offset : Fin w → ℝ)
    (detect : ∀ u : Fin w → ℝ,(∀ i,row i u=0) → u=0)
    (rank : ∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := V)).symm (a.val i)).range) :
    Surjective (fderiv ℝ (fun t : EnergyTangentProduct a.val => columnFirstRead row l r (energyHemisphereFamily R a.val t)+offset) 0) := by
  let B (i : OldLine n) : FourEnergy →ₗ[ℝ] V := (energyColumnEquiv (V := V)).symm (a.val i)
  have hB (i) : fourEnergyColumns (B i)=a.val i := (energyColumnEquiv (V := V)).apply_symm_apply _
  let read : FourColumnFamily n V →L[ℝ] (Fin w → ℝ) := columnFirstRead row l r
  have derivative : HasFDerivAt (fun t : EnergyTangentProduct a.val => read (energyHemisphereFamily R a.val t))
      (read.comp (energyProductInclusion a.val)) 0 :=
    read.hasFDerivAt.comp 0 (energyHemisphere_derivative R hR a.val)
  have de : fderiv ℝ (fun t : EnergyTangentProduct a.val => read (energyHemisphereFamily R a.val t)+offset) 0 =
      read.comp (energyProductInclusion a.val) := (derivative.add_const offset).fderiv
  intro y
  obtain ⟨v,hv⟩ := energySphereReading_onto B row l hl r hr detect rank ((dualEntries w).symm y)
  let t : EnergyTangentProduct a.val := fun i => ⟨fourEnergyColumns (v.val i),by
    change inner ℝ (a.val i) (fourEnergyColumns (v.val i))=0
    rw [← hB i]
    exact v.property i (Set.mem_univ i)⟩
  have embedded : energyProductInclusion a.val t = fun i => fourEnergyColumns (v.val i) :=
    funext fun _ => rfl
  refine ⟨t,?_⟩
  calc
    _ = read (energyProductInclusion a.val t) := DFunLike.congr_fun de t
    _ = read (fun i => fourEnergyColumns (v.val i)) := congrArg read embedded
    _ = dualEntries w (energySphereReading B row l r v) := columnFirstRead_on_columns row l r v.val
    _ = y := (congrArg (dualEntries w) hv).trans ((dualEntries w).apply_symm_apply y)

end Rank

#print axioms EnergySphereProduct
#print axioms EnergyTangentProduct
#print axioms energyHemisphereFamily
#print axioms energyProductInclusion
#print axioms energyHemisphere_smooth
#print axioms energyHemisphere_zero
#print axioms energyHemisphere_derivative
#print axioms hemispherePositive
#print axioms isOpen_hemispherePositive
#print axioms energyProductCoordinates
#print axioms energyProductCoordinates_smooth
#print axioms energyProductCoordinates_eq
#print axioms energyProductHemisphere
#print axioms energyChart_center
#print axioms energyTangentProduct_finrank
#print axioms energyProduct_read_onto
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

