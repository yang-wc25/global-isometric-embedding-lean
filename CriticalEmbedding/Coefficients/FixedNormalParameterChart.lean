import CriticalEmbedding.Coefficients.NormalCoefficientParameters

/-! A hemisphere chart of the energy sphere has full tangent image at
each raw parameter of the original chart. Its inverse is smooth on the
positive half-space, so a curve based at a moved coefficient lifts
through the same raw parameterization. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter Manifold GlobalEmbedding.Paper Stress
open scoped Classical BigOperators Topology ContDiff InnerProductSpace

section Hemisphere

variable {F P : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def energyTangentProjection (A : F) : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - (innerSL ℝ A).smulRight A

theorem energyTangentProjection_apply (A v : F) :
    energyTangentProjection A v = v - (inner ℝ A v) • A := rfl

theorem energyTangentProjection_radial (A v : F) (hA : ‖A‖=1) :
    inner ℝ A (energyTangentProjection A v) = 0 := by
  rw [energyTangentProjection_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hA]
  ring

theorem energyTangentProjection_fixes (A v : F) (h : inner ℝ A v=0) : energyTangentProjection A v=v := by
  rw [energyTangentProjection_apply,h,zero_smul,sub_zero]

def fixedParameterHemisphere (A : F) (L : P →L[ℝ] F) (p : P) : F :=
  hemispherePoint 1 A (energyTangentProjection A (L p))

/-- The raw derivative here is at p, with the original chart based at A
throughout the proof. -/
theorem fixedParameterHemisphere_lifts (A : F) (hA : ‖A‖=1) (L : P →L[ℝ] F) (hL : Surjective L)
    (p : P) (K : F) (hK : inner ℝ (fixedParameterHemisphere A L p) K=0) :
    ∃ v : P, fderiv ℝ (fixedParameterHemisphere A L) p v = K := by
  let F₀ := fixedParameterHemisphere A L
  let J := energyTangentProjection A
  let B := F₀ p
  have hm := hemispherePoint_mem zero_lt_one hA (energyTangentProjection_radial A (L p) hA)
  have hB : ‖B‖=1 := hm.1
  have hp : 0 < inner ℝ A B := hm.2
  let U := hemisphereCoordinates 1 A
  have hU₀ : U B = J (L p) := hemisphereCoordinates_point zero_lt_one hA (energyTangentProjection_radial A (L p) hA)
  let path (s : ℝ) := hemispherePoint 1 B (s • K)
  have hz : path 0=B := by simp [path,hemispherePoint_zero zero_lt_one]
  have ray : HasDerivAt (fun s : ℝ => s • K) K 0 := by simpa only [one_smul, id_eq] using (hasDerivAt_id (0:ℝ)).smul_const K
  have hP : HasFDerivAt (hemispherePoint 1 B) (ContinuousLinearMap.id ℝ F) ((0:ℝ) • K) := by
    simpa only [zero_smul] using hemispherePoint_hasFDerivAt_zero zero_lt_one B
  have dpath : HasDerivAt path K 0 := by
    change HasDerivAt ((hemispherePoint 1 B) ∘ fun s : ℝ => s • K) ((ContinuousLinearMap.id ℝ F) K) 0
    exact hP.comp_hasDerivAt 0 ray
  have nh : {v : F | 0 < inner ℝ A v} ∈ 𝓝 (path 0) :=
    (isOpen_hemisphereHalfSpace A).mem_nhds (by
      change 0 < inner ℝ A (path 0)
      rw [hz]
      exact hp)
  have «near» : ∀ᶠ s in 𝓝 (0:ℝ), 0 < inner ℝ A (path s) := dpath.continuousAt.preimage_mem_nhds nh
  have hs : DifferentiableAt ℝ U (path 0) :=
    ((hemisphereCoordinates_contDiffOn 1 A 1).contDiffAt nh).differentiableAt (by simp)
  let u (s : ℝ) := U (path s)
  have du : DifferentiableAt ℝ u 0 := hs.comp 0 dpath.differentiableAt
  obtain ⟨g,hg⟩ := L.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  let lift := g.toContinuousLinearMap
  have right : RightInverse lift L := LinearMap.ext_iff.mp hg
  let q (s : ℝ) := p+lift (u s-u 0)
  have q0 : q 0=p := by simp [q]
  have dq : DifferentiableAt ℝ q 0 := (differentiableAt_const p).add
    (lift.differentiableAt.comp 0 (du.sub (differentiableAt_const (u 0))))
  have equal : (fun s => F₀ (q s)) =ᶠ[𝓝 0] path := by
    filter_upwards [«near»] with s hpos
    have uk : inner ℝ A (u s)=0 := hemisphereCoordinates_tangent hA hpos
    have uk₀ : inner ℝ A (u 0)=0 := hemisphereCoordinates_tangent hA (by simpa only [hz] using hp)
    have tt : J (L (q s))=u s := by
      simp only [q,map_add,map_sub]
      rw [right (u s),right (u 0)]
      change J (L p) +
        (energyTangentProjection A (u s) - energyTangentProjection A (u 0)) = u s
      rw [energyTangentProjection_fixes A _ uk,energyTangentProjection_fixes A _ uk₀]
      have eq : u 0 = J (L p) := by simpa only [u,hz] using hU₀
      rw [eq]
      abel
    have unit : ‖path s‖=1 := (hemispherePoint_mem zero_lt_one hB (by rw [real_inner_smul_right,hK,mul_zero])).1
    change hemispherePoint 1 A (J (L (q s))) = path s
    rw [tt]
    exact hemispherePoint_coordinates zero_lt_one hA unit hpos
  have diff : DifferentiableAt ℝ F₀ p :=
    ((hemispherePoint_contDiff zero_lt_one A 1).comp (J.comp L).contDiff).differentiable (by simp) p
  have dbase : HasFDerivAt F₀ (fderiv ℝ F₀ p) (q 0) := by simpa only [q0] using diff.hasFDerivAt
  exact ⟨deriv q 0,(dbase.comp_hasDerivAt 0 dq.hasDerivAt).unique (dpath.congr_of_eventuallyEq equal)⟩

end Hemisphere

section Columns

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev EnergyColumnSpace (V : Type*) [NormedAddCommGroup V] := PiLp 2 (fun _ : Fin 4 => V)

/-- The Euclidean four-column coordinates of a linear operator, including
their inverse on the same orthonormal source basis. -/
def energyColumnEquiv : (FourEnergy →ₗ[ℝ] V) ≃ₗ[ℝ] EnergyColumnSpace V where
  toFun := fourEnergyColumns
  invFun H := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr ℝ (fun j => H j)
  left_inv A := by
    apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext
    intro i
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr_basis ℝ _ i
  right_inv H := PiLp.ext (fun i => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr_basis ℝ _ i)
  map_add' _ _ := PiLp.ext fun _ => rfl
  map_smul' _ _ := PiLp.ext fun _ => rfl

theorem energyColumn_norm_sq (A : FourEnergy →ₗ[ℝ] V) :
    ‖fourEnergyColumns A‖^2 = columnEnergy (fun j : Fin 4 => A (EuclideanSpace.single j 1)) := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖A (EuclideanSpace.basisFun (Fin 4) ℝ i)‖^2)=_
  simp only [columnEnergy,EuclideanSpace.basisFun_apply]

theorem energyColumn_path (A T : FourEnergy →ₗ[ℝ] V) :
    fourEnergyColumns (coefficientSpherePath 1 A T 1) = hemispherePoint 1 (fourEnergyColumns A) (fourEnergyColumns T) := by
  calc
    _ = energyRadiusFactor 1 (columnEnergy (fun i : Fin 4 => T (EuclideanSpace.single i 1))) 1 •
        (fourEnergyColumns A + (1:ℝ) • fourEnergyColumns T) := PiLp.ext (fun _ => rfl)
    _ = hemispherePoint 1 (fourEnergyColumns A) ((1:ℝ) • fourEnergyColumns T) := by
      rw [← energyColumn_norm_sq T,hemispherePoint_smul]
    _ = _ := by rw [one_smul]

end Columns

section Normal

open Incidence Incidence.OldRows Incidence.OldClassification
variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E) M] [CompactSpace M]

variable {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := E) f)
local notation "Sₓ" => normalSpace (I := 𝓘(ℝ,E)) f
local notation "RawOp" => (FourEnergy →L[ℝ] ReferenceAmbient n)

attribute [local instance 2100] Submodule.innerProductSpace PiLp.innerProductSpace

local instance (priority := 2101) normalColumnInner (x : M) :
    InnerProductSpace ℝ (EnergyColumnSpace (Sₓ x)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : Fin 4 => Sₓ x)

local instance (priority := 2102) normalColumnNormed (x : M) :
    NormedSpace ℝ (EnergyColumnSpace (Sₓ x)) :=
  PiLp.normedSpace (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => Sₓ x)

/-- First project ambient coefficients into the same actual normal fiber. -/
def referenceColumnProjection (x : M) : RawOp →L[ℝ] EnergyColumnSpace (Sₓ x) :=
  let p : RawOp →ₗ[ℝ] (FourEnergy →ₗ[ℝ] Sₓ x) := {
    toFun a := ((referenceNormalFourColumns (I := 𝓘(ℝ,E)) f x a).codRestrict (Sₓ x)
      (referenceNormalFourColumns_mem (I := 𝓘(ℝ,E)) f x a)).toLinearMap
    map_add' a b := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact congrArg (fun H : RawOp => H v) ((referenceNormalFourColumns (I := 𝓘(ℝ,E)) f x).map_add a b)
    map_smul' c a := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact congrArg (fun H : RawOp => H v) ((referenceNormalFourColumns (I := 𝓘(ℝ,E)) f x).map_smul c a) }
  (energyColumnEquiv.toLinearMap.comp p).toContinuousLinearMap

theorem referenceColumnProjection_surjective (x : M) : Surjective (referenceColumnProjection (E := E) (f := f) x) := by
  intro H
  let K := (energyColumnEquiv (V := Sₓ x)).symm H
  let a := (Sₓ x).subtypeL.comp K.toContinuousLinearMap
  have hfix := referenceNormalFourColumns_fixes (I := 𝓘(ℝ,E)) f x K.toContinuousLinearMap
  have eq : referenceColumnProjection (E := E) (f := f) x a = fourEnergyColumns K := by
    apply PiLp.ext
    intro i
    apply Subtype.ext
    change referenceNormalFourColumns (I := 𝓘(ℝ,E)) f x a (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
    rw [hfix]
    rfl
  exact ⟨a,eq.trans ((energyColumnEquiv (V := Sₓ x)).apply_symm_apply H)⟩

def UnitReferenceSeed.parameterNormal (x : M) (p : RawOp) : FourEnergy →ₗ[ℝ] Sₓ x :=
  ((seed.parameterOperator x p).codRestrict (Sₓ x)
    (referenceNormalSphereSpray_normal (I := 𝓘(ℝ,E)) f id (fun _ => 1) (fun _ => 1) seed.columns p 1 x (seed.normal x))).toLinearMap

def UnitReferenceSeed.parameterColumns (x : M) (p : RawOp) : EnergyColumnSpace (Sₓ x) :=
  fourEnergyColumns (seed.parameterNormal x p)

theorem UnitReferenceSeed.parameterColumns_eq (x : M) :
    seed.parameterColumns x = fixedParameterHemisphere (fourEnergyColumns (seed.normalColumn x).toLinearMap)
      (referenceColumnProjection (E := E) (f := f) x) := by
  funext p
  let A := (seed.normalColumn x).toLinearMap
  let Q := referenceNormalFourColumns (I := 𝓘(ℝ,E)) f x p
  let B := (Q.codRestrict (Sₓ x) (referenceNormalFourColumns_mem (I := 𝓘(ℝ,E)) f x p)).toLinearMap
  let rad := coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A B
  let T := B-rad • A
  let T₀ := referenceNormalSphereTangent (I := 𝓘(ℝ,E)) f id (fun _ => 1) (fun _ => 1) seed.columns p x
  have value (v : FourEnergy) : T₀ v = (T v : ReferenceAmbient n) := by
    simp only [T₀,referenceNormalSphereTangent,supportedCoefficientTangent,id_eq,one_pow,div_one,one_smul]
    rfl
  have energy : columnEnergy (fun j : Fin 4 => T₀ (EuclideanSpace.single j 1)) =
      columnEnergy (fun j : Fin 4 => T (EuclideanSpace.single j 1)) := by simp only [columnEnergy,value,Submodule.norm_coe]
  have path : seed.parameterNormal x p = coefficientSpherePath 1 A T 1 := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change coefficientSpherePath 1 (seed.columns x).toLinearMap T₀ 1 u = _
    simp only [coefficientSpherePath,energy,one_smul,LinearMap.smul_apply,LinearMap.add_apply,value]
    rfl
  have tangent : fourEnergyColumns T = energyTangentProjection (fourEnergyColumns A) (referenceColumnProjection (E := E) (f := f) x p) :=
    PiLp.ext (fun _ => rfl)
  change fourEnergyColumns (seed.parameterNormal x p) = _
  rw [path,energyColumn_path,tangent]
  rfl

theorem UnitReferenceSeed.parameterColumns_contDiff (x : M) : ContDiff ℝ ∞ (seed.parameterColumns x) := by
  rw [seed.parameterColumns_eq]
  exact (hemispherePoint_contDiff zero_lt_one _ ∞).comp
    ((energyTangentProjection _).comp (referenceColumnProjection (E := E) (f := f) x)).contDiff

theorem UnitReferenceSeed.parameterColumns_lifts (x : M) (p : RawOp) (H : FourEnergy →ₗ[ℝ] Sₓ x)
    (hrad : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (seed.parameterNormal x p) H=0) :
    ∃ d : RawOp, fderiv ℝ (seed.parameterColumns x) p d = fourEnergyColumns H := by
  let A := fourEnergyColumns (seed.normalColumn x).toLinearMap
  have unit : ‖A‖=1 := by
    have eq : ‖A‖^2=1 := (energyColumn_norm_sq (seed.normalColumn x).toLinearMap).trans (seed.energy x)
    nlinarith [norm_nonneg A]
  have h : inner ℝ (seed.parameterColumns x p) (fourEnergyColumns H)=0 := hrad
  rw [seed.parameterColumns_eq] at h ⊢
  exact fixedParameterHemisphere_lifts A unit _ (referenceColumnProjection_surjective (E := E) (f := f) x) p (fourEnergyColumns H) h

end Normal

#print axioms UnitReferenceSeed.parameterColumns_lifts
end CriticalEmbedding.Coefficients.FlagStarRows
