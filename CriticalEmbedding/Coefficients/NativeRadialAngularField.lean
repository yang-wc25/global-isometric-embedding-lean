import CriticalEmbedding.Coefficients.NativeRadialGaussianParameters
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial

/-!
# Balanced radial fields on the original angular sheet

The two real kernel frames are rescaled reciprocally. The frequency and
Hessian use the same positive radial factor, and the determinant gain
preserves the unit mean column and the original physical spectral ratio.
-/

noncomputable section

open Set Function Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology InnerProductSpace Matrix.Norms.Elementwise
  ComplexOrder MatrixOrder

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Endpoint

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)

local notation "Model" => CriticalEmbedding.E n

section RadialField

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [MeasurableSpace Z₀] [BorelSpace Z₀]
  {eb₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {dRow : CriticalEmbedding.E n → CriticalEmbedding.E n →L[ℝ] Vg →L[ℝ] CriticalEmbedding.E qFrame}
  {ξ₀ : CriticalEmbedding.E n × Z₀ → StrongDual ℝ (CriticalEmbedding.E n)}
  {o₀ : CriticalEmbedding.E n × Z₀}

abbrev radialBasePoint (p : Model × (Z₀ × ℝ)) : Model × Z₀ := (p.1,p.2.1)

abbrev radialFactor (p : Model × (Z₀ × ℝ)) : ℝ := 1+p.2.2

/-- The native physical pencil on the product of its angular chart and
one independent positive radial coordinate. The Hessian dilates with
the phase. A reciprocal change of the two real kernel frames keeps the
position matrix fixed. -/
def radialAngularField (G : NativeAngularField N eb₀ dRow ξ₀ o₀)
    (coeff : Model × (Z₀ × ℝ) → ℝ)
    (reg : ContDiffOn ℝ ∞ coeff (radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p}))
    (nz : ∀ p ∈ radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p},coeff p ≠ 0) :
    NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
      (o₀.1,(o₀.2,0)) := by
  let base := fun p : Model × (Z₀ × ℝ) => radialBasePoint p
  let a := fun p : Model × (Z₀ × ℝ) => radialFactor p
  let O := base ⁻¹' G.guard ∩ {p | 0 < a p}
  have bs : ContDiff ℝ ∞ base := by dsimp [base,radialBasePoint]; fun_prop
  have asmo : ContDiff ℝ ∞ a := by dsimp [a,radialFactor]; fun_prop
  have maps : MapsTo base O G.guard := fun _ hp => hp.1
  refine
    { guard := O
      isOpen_guard := (G.isOpen_guard.preimage bs.continuous).inter (isOpen_lt continuous_const asmo.continuous)
      anchor := ⟨G.anchor,by simp [a,radialFactor]⟩
      inDomain := fun _ hp => G.inDomain _ hp.1
      right := fun p l => coeff p • G.right (base p) l
      left := fun p l => (coeff p)⁻¹ • G.left (base p) l
      hessian := fun p => a p • G.hessian (base p)
      face := asmo.contDiffOn.smul (G.face.comp bs.contDiffOn maps)
      smoothRight := fun l => reg.smul ((G.smoothRight l).comp bs.contDiffOn maps)
      smoothLeft := fun l => (reg.inv nz).smul ((G.smoothLeft l).comp bs.contDiffOn maps)
      smoothHessian := asmo.contDiffOn.smul (G.smoothHessian.comp bs.contDiffOn maps)
      physical := fun p hp => (native_sample_radial N.stress (N.metric p.1) eb₀ (N.row p.1)
        (dRow p.1) _ _ _ _ (G.physical _ hp.1) (a p) (coeff p) hp.2 (nz p hp)).1 }

/-- Joint angular-radial source with the original full covector as its
pointwise unit mean. The rescaling uses the two actual Gaussian masses,
so the radial law may be any fixed probability on the admitted interval. -/
theorem exists_balanced_radial_field_with_frames (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      (∀ p,let gain:=radialGroundGain n (radialFactor p)/(radialFactor p)
        R.right p=(fun i=>gain • G.right (radialBasePoint p) i) ∧
        R.left p=(fun i=>gain⁻¹ • G.left (radialBasePoint p) i)) ∧
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      (∀ p,0<radialFactor p → ∀l:Fin 2,R.realGround l p =
        radialGroundGain n (radialFactor p) • G.realGround l (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  classical
  let base := fun p : Model × (Z₀ × ℝ) => radialBasePoint p
  let a := fun p : Model × (Z₀ × ℝ) => radialFactor p
  let O := base ⁻¹' G.guard ∩ {p | 0 < a p}
  have asmo : ContDiff ℝ ∞ a := by dsimp [a,radialFactor]; fun_prop
  let c := fun p => radialGroundGain n (a p)/(a p)
  have cpos (p) (hp:p∈O) : 0<c p := div_pos (radialGroundGain_pos n hp.2) hp.2
  have reg : ContDiffOn ℝ ∞ c O :=
    ((radialGroundGain_smooth n).comp asmo.contDiffOn (fun p hp=>hp.2)).div
      asmo.contDiffOn (fun p hp=>hp.2.ne')
  let R := radialAngularField N G c reg (fun p hp => (cpos p hp).ne')
  let m := fun p => G.gaussianMass (base p)
  let m' := R.gaussianMass
  have mixed (t s : ℝ) (ξ β : StrongDual ℝ Model) :
      mixedStressCovector N.stress (t • ξ) (s • β) =
        (t*s) • mixedStressCovector N.stress ξ β := by
    ext q
    simp [mixedStressCovector_apply, mul_assoc]
  have groundScale (z : Model) (t s : ℝ) (ξ β : StrongDual ℝ Model) :
      N.groundVector z (t • ξ) (s • β) = (t*s) • N.groundVector z ξ β := by
    simp only [NormalMeanChart.groundVector, mixed, metricRowCoefficient,
      ContinuousLinearMap.smul_comp, map_smul]
  refine ⟨R,fun _=>⟨rfl,rfl⟩,rfl,fun _ => rfl,?_,?_⟩
  · intro p pos l
    change 0 < a p at pos
    change N.groundVector p.1 (a p • ξ₀ (base p)) (c p • G.right (base p) l) =
      radialGroundGain n (a p) • N.groundVector p.1 (ξ₀ (base p)) (G.right (base p) l)
    have gain : a p*c p=radialGroundGain n (a p) := mul_div_cancel₀ _ pos.ne'
    rw [groundScale, gain]
  intro p hp
  have hpO : p ∈ O := hp
  have ht : 0 < a p := hpO.2
  have hc := cpos p hpO
  let orig := ξ₀ (base p)
  let b := G.right (base p)
  have ground (l : Fin 2) : N.groundVector p.1 (a p • orig) (c p • b l) =
      (a p*c p) • N.groundVector p.1 orig (b l) :=
    groundScale p.1 (a p) (c p) orig (b l)
  have energy : N.groundEnergy p.1 (a p • orig) (c p • b 0) (c p • b 1) =
      (a p*c p)^2 * N.groundEnergy p.1 orig (b 0) (b 1) := by
    simp only [NormalMeanChart.groundEnergy,ground,norm_smul,Real.norm_eq_abs,
      abs_of_pos (mul_pos ht hc)]
    ring
  have balance : m' p * ((a p)^2 * c p)^2 = m p := by
    let H₀:=G.hessian (base p)
    have mass := nativeHessian_standard_mass H₀ (G.physical _ hpO.1).2.2.1
      (G.physical _ hpO.1).2.2.2.2.1
    have mass' := nativeHessian_standard_mass (R.hessian p) (R.physical p hp).2.2.1
      (R.physical p hp).2.2.2.2.1
    change m p = _ at mass
    change m' p = _ at mass'
    have matrix : realDampingMatrix (R.hessian p) = a p • realDampingMatrix H₀ := by
      ext i j
      change ((a p) • H₀ i j).im=a p*(H₀ i j).im
      simp [Complex.real_smul]
    have scaled : m' p * Real.sqrt ((a p)^n)=m p := by
      rw [mass,mass',matrix,Matrix.det_smul,Fintype.card_fin,Real.sqrt_mul (pow_nonneg ht.le n)]
      have hdet := (realDampingMatrix_pos H₀ (G.physical _ hpO.1).2.2.1
        (G.physical _ hpO.1).2.2.2.2.1).det_pos
      field_simp [(Real.sqrt_pos.mpr (pow_pos ht n)).ne',(Real.sqrt_pos.mpr hdet).ne']
    have gain : (a p)^2*c p = a p * radialGroundGain n (a p) := by
      dsimp only [c]
      rw [sq, mul_assoc, mul_div_cancel₀ _ ht.ne']
    rw [gain, radialGroundGain_sq n ht, scaled]
  constructor
  · change (m' p*(1/2:ℝ)*N.groundEnergy p.1 (a p • orig) (c p • b 0) (c p • b 1)) •
        mixedStressCovector N.stress (a p • orig) (a p • orig) =
      (m p*(1/2:ℝ)*N.groundEnergy p.1 orig (b 0) (b 1)) • mixedStressCovector N.stress orig orig
    rw [energy,mixed,smul_smul,← balance]
    congr 1
    ring
  · exact (native_sample_radial N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
      _ _ _ _ (G.physical _ hpO.1) (a p) (c p) ht hc.ne').2

theorem exists_balanced_radial_field_with_ground (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      (∀ p,0<radialFactor p → ∀l:Fin 2,R.realGround l p =
        radialGroundGain n (radialFactor p) • G.realGround l (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  obtain ⟨R,_,ground⟩:=exists_balanced_radial_field_with_frames N G
  exact ⟨R,ground⟩

/-- Forget only the explicit formula for the two ground polarizations. -/
theorem exists_balanced_radial_field (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  obtain ⟨R,guard,hessian,_,law⟩:=exists_balanced_radial_field_with_ground N G
  exact ⟨R,guard,hessian,law⟩

end RadialField

#print axioms radialAngularField
#print axioms exists_balanced_radial_field_with_frames
#print axioms exists_balanced_radial_field_with_ground
#print axioms exists_balanced_radial_field

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
