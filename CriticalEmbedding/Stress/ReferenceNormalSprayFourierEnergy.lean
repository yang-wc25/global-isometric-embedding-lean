import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Installation.FourPartMeanInitialGraph
import CriticalEmbedding.Stress.FourHarmonicReadings
import CriticalEmbedding.NewBatch05.AngleAtlas
import CriticalEmbedding.Stress.CharacterHarmonicVariation

open Bundle Manifold GlobalEmbedding.Paper
open CriticalEmbedding.Installation CriticalEmbedding.Installation.SlowDebit
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Stress

noncomputable section

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "RawCol" m:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin m))

/-- Decode the four energy coordinates into the physical cosine and sine acceleration pairs. -/
private theorem weighted_four_columns {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Fin 4 → V) :
    (∑ k : Fin 2,
      (‖(Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • v (![0, 2] k)‖ ^ 2 +
       ‖(Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • v (![1, 3] k)‖ ^ 2) /
        (TerminalFourierData.harmonicOrder k : ℝ) ^ 2) = 2 * ∑ a : Fin 4, ‖v a‖ ^ 2 := by
  norm_num [Fin.sum_univ_succ, TerminalFourierData.harmonicOrder, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring

/-- Every raw parameter and every reading of the old pulse give the same installed H5 data
as the prescribed seed. With the elected row separation they give the same physical mean
on both tangent arguments of the already selected initial graph. -/
theorem referenceNormalSprayGlobalFamily_preserves_fourier_install
    {n : ℕ} {M Pulse Res P O Ax Mode Site : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [Fintype P]
    (fRef : M → EuclideanSpace ℝ (Fin (2 * n - 1)))
    (T : TerminalFourierData P Res Mode M (fun x ↦ normalSpace
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef x))
    (D : FourPartData O Res Ax Mode Site M)
    (R χ : Res → M × Pulse → ℝ)
    (A : Res → M × Pulse → RawCol (2 * n - 1))
    (hn : ∀ y i v, A i y v ∈ normalSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef y.1)
    (hR : ∀ i y, 0 < R i y)
    (hseed : ∀ i y, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2)
    (hpaid : ∀ i (y : M × Pulse), (T.install D).residualEnergy i y.1 = R i y ^ 2) :
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      fRef (Prod.fst : M × Pulse → M) R χ A
    ∃ hΩ : ∀ ρ y i v, Ω ρ y i v ∈ normalSpace
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef y.1,
      ∀ (ρ : Res → RawCol (2 * n - 1)) (d : M → Pulse),
        let v := fun (i : Res) (x : M) (a : Fin 4) ↦
          (⟨Ω ρ (x, d x) i (EuclideanSpace.single a 1), hΩ ρ (x, d x) i _⟩ :
            normalSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef x)
        let C := fun i x (k : Fin 2) ↦
          (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • v i x (![0, 2] k)
        let B := fun i x (k : Fin 2) ↦
          (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • v i x (![1, 3] k)
        let T' := { T with cosAccel := C, sinAccel := B }
        T.PreservesEnergy C B ∧ T'.install D = T.install D ∧
          (T.RowSeparation D → ∀ a x (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x),
            T'.meanValue D a x v w = T.meanValue D a x v w) := by
  intro Ω
  have hev (ρ : Res → RawCol (2 * n - 1)) (y : M × Pulse) (i : Res) (v : D₄) :
      Ω ρ y i v = referenceNormalSphereSpray (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        fRef Prod.fst (R i) (χ i) (A i) (ρ i) 1 y v := by
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) v
  have hΩ (ρ : Res → RawCol (2 * n - 1)) (y : M × Pulse) (i : Res) (v : D₄) :
      Ω ρ y i v ∈ normalSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef y.1 := by
    rw [hev]
    exact referenceNormalSphereSpray_normal (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      fRef Prod.fst (R i) (χ i) (A i) (ρ i) 1 y (hn y i) v
  refine ⟨hΩ, ?_⟩
  intro ρ d v C B T'
  have he : T.PreservesEnergy C B := by
    intro i x
    have hsum : (∑ k : Fin 4, ‖v i x k‖ ^ 2) = R i (x, d x) ^ 2 := by
      change (∑ k : Fin 4, ‖Ω ρ (x, d x) i (EuclideanSpace.single k 1)‖ ^ 2) = _
      simp only [hev]
      exact referenceNormalSphereSpray_energy (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        fRef Prod.fst (R i) (χ i) (A i) (ρ i) 1 (x, d x) (hR i _) (hseed i _)
    have hbase := hpaid i (x, d x)
    change (1/2 : ℝ) * (∑ k : Fin 2,
      (‖T.cosAccel i x k‖ ^ 2 + ‖T.sinAccel i x k‖ ^ 2) /
        (TerminalFourierData.harmonicOrder k : ℝ) ^ 2) = R i (x, d x) ^ 2 at hbase
    exact (weighted_four_columns (v i x)).trans (by rw [hsum, ← hbase]; ring)
  exact ⟨he, T.install_eq_of_preserved_energy D C B he,
    fun hs a x v w ↦ T.meanValue_eq_of_preserved_energy D hs C B he a x v w⟩

private def accelerationWeight (i : Fin 4) : ℝ :=
  if i.val < 2 then Real.sqrt 2 else 2 * Real.sqrt 2

private theorem accelerationWeight_ne_zero (i : Fin 4) : accelerationWeight i ≠ 0 := by
  unfold accelerationWeight
  split <;> positivity

/-- Convert the four energy coordinates to acceleration coordinates. The second
harmonic has twice the weight of the first. -/
def fourHarmonicAccelerationCoordinates : D₄ ≃ₗ[ℝ] D₄ where
  toFun v := WithLp.toLp 2 (fun i ↦ accelerationWeight i * v i)
  invFun v := WithLp.toLp 2 (fun i ↦ (accelerationWeight i)⁻¹ * v i)
  left_inv v := by
    apply PiLp.ext
    intro i
    change (accelerationWeight i)⁻¹ * (accelerationWeight i * v i) = v i
    rw [← mul_assoc, inv_mul_cancel₀ (accelerationWeight_ne_zero i), one_mul]
  right_inv v := by
    apply PiLp.ext
    intro i
    change accelerationWeight i * ((accelerationWeight i)⁻¹ * v i) = v i
    rw [← mul_assoc, mul_inv_cancel₀ (accelerationWeight_ne_zero i), one_mul]
  map_add' v w := by
    apply PiLp.ext
    intro i
    exact mul_add (accelerationWeight i) (v i) (w i)
  map_smul' c v := by
    apply PiLp.ext
    intro i
    change accelerationWeight i * (c * v i) = c * (accelerationWeight i * v i)
    ring

@[simp] theorem fourHarmonicAccelerationCoordinates_apply (v : D₄) (i : Fin 4) :
    fourHarmonicAccelerationCoordinates v i =
      (if i.val < 2 then Real.sqrt 2 else 2 * Real.sqrt 2) * v i := rfl

/-- The physical acceleration reading at one angle. -/
def fourHarmonicAccelerationColumn (θ : Real.Angle) : D₄ :=
  fourHarmonicAccelerationCoordinates (fourHarmonicColumn θ)

/-- The derivative of the same reading in its real angular lift. -/
def fourHarmonicAccelerationVelocity (θ : Real.Angle) : D₄ :=
  fourHarmonicAccelerationCoordinates (fourHarmonicVelocity θ)

attribute [local instance] NewBatch05.realAngleChartedSpace

/-- Both physical readings are smooth on the transported angle atlas. On the
real lift the second is the derivative of the first. The two readings at one
angle, and the first readings at two distinct angles, are independent. -/
theorem fourHarmonicAcceleration_readings :
    ContMDiff (𝓡 1) 𝓘(ℝ, D₄) ∞ fourHarmonicAccelerationColumn ∧
    ContMDiff (𝓡 1) 𝓘(ℝ, D₄) ∞ fourHarmonicAccelerationVelocity ∧
    (∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ fourHarmonicAccelerationColumn (x : Real.Angle))
      (fourHarmonicAccelerationVelocity t) t) ∧
    (∀ θ, LinearIndependent ℝ ![fourHarmonicAccelerationColumn θ,
      fourHarmonicAccelerationVelocity θ]) ∧
    ∀ θ φ, θ ≠ φ → LinearIndependent ℝ ![fourHarmonicAccelerationColumn θ,
      fourHarmonicAccelerationColumn φ] := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hinc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
  have hz : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun θ : Real.Angle ↦ (θ.toCircle : ℂ)) :=
    hinc.comp (NewBatch05.realAngleCircleDiffeomorph ∞).contMDiff
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Real.Angle.cos := by
    apply (Complex.reCLM.contDiff.contMDiff.comp hz).congr
    intro θ
    simp [Real.Angle.coe_toCircle]
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Real.Angle.sin := by
    apply (Complex.imCLM.contDiff.contMDiff.comp hz).congr
    intro θ
    simp [Real.Angle.coe_toCircle]
  have hc₂ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun θ : Real.Angle ↦ ((2 : ℕ) • θ).cos) := by
    apply ((hc.mul hc).sub (hs.mul hs)).congr
    intro θ
    simp only [Pi.sub_apply, Pi.mul_apply, two_nsmul, Real.Angle.cos_add]
  have hs₂ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun θ : Real.Angle ↦ ((2 : ℕ) • θ).sin) := by
    apply ((hs.mul hc).add (hc.mul hs)).congr
    intro θ
    simp only [Pi.add_apply, Pi.mul_apply, two_nsmul, Real.Angle.sin_add]
  let pack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap
  let send := fourHarmonicAccelerationCoordinates.toLinearMap.toContinuousLinearMap.comp pack
  have hcol : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun θ : Real.Angle ↦ ![θ.cos, θ.sin, ((2 : ℕ) • θ).cos, ((2 : ℕ) • θ).sin]) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    fin_cases i
    · exact hc
    · exact hs
    · exact hc₂
    · exact hs₂
  have hvel : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun θ : Real.Angle ↦ ![-θ.sin, θ.cos, -(2 * ((2 : ℕ) • θ).sin),
        2 * ((2 : ℕ) • θ).cos]) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    fin_cases i
    · exact hs.neg
    · exact hc
    · exact ((contMDiff_const (c := (2 : ℝ))).mul hs₂).neg
    · exact (contMDiff_const (c := (2 : ℝ))).mul hc₂
  exact ⟨send.contDiff.contMDiff.comp hcol, send.contDiff.contMDiff.comp hvel,
    (fourHarmonic_energy_coordinates fourHarmonicAccelerationCoordinates).2⟩

/-- The installed cosine and sine acceleration pairs evaluate the same four-column
operator. Their derivatives use the physical angular velocity and the actual
integer-character rate along a torus direction. -/
theorem trigWave_decoded_fourHarmonicAcceleration
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (B : D₄ →L[ℝ] V) :
    let C := fun k : Fin 2 ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
      B (EuclideanSpace.single (![0, 2] k) 1)
    let S := fun k : Fin 2 ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
      B (EuclideanSpace.single (![1, 3] k) 1)
    let wave := fun t : ℝ ↦ trigWave Finset.univ TerminalFourierData.harmonicOrder C S
      (fun n : ℤ ↦ (n : ℝ) * t)
    (∀ t : ℝ, wave t = B (fourHarmonicAccelerationColumn (t : Real.Angle))) ∧
      (∀ t : ℝ, HasDerivAt wave (B (fourHarmonicAccelerationVelocity (t : Real.Angle))) t) ∧
      ∀ {P : Type*} [Fintype P] (b : P → ℤ) (θ : P → Real.Angle) («ω» : P → ℝ),
        HasDerivAt (fun s : ℝ ↦ wave (markedIntegerAngle b
            (fun j ↦ θ j + ((s * «ω» j : ℝ) : Real.Angle))).toReal)
          ((markedIntegerRate b «ω») • B (fourHarmonicAccelerationVelocity (markedIntegerAngle b θ))) 0 := by
  intro C S wave
  have hrepr (v : D₄) : (∑ j : Fin 4, v j • B (EuclideanSpace.single j 1)) = B v := by
    simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      congrArg (fun a : D₄ ↦ B a) ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  have hw (t : ℝ) : wave t = B (fourHarmonicAccelerationColumn (t : Real.Angle)) := by
    have hdouble : (2 : ℕ) • (t : Real.Angle) = ((2*t : ℝ) : Real.Angle) := by
      rw [← Real.Angle.coe_nsmul, two_nsmul, two_mul]
    refine Eq.trans ?_ (hrepr (fourHarmonicAccelerationColumn (t : Real.Angle)))
    norm_num [wave, trigWave, C, S, Fin.sum_univ_succ, TerminalFourierData.harmonicOrder,
      fourHarmonicAccelerationColumn, fourHarmonicAccelerationCoordinates_apply, fourHarmonicColumn,
      hdouble, Real.Angle.cos_coe, Real.Angle.sin_coe, smul_smul] <;> module
  refine ⟨hw, ?_, ?_⟩
  · intro t
    rw [funext hw]
    exact B.hasFDerivAt.comp_hasDerivAt t (fourHarmonicAcceleration_readings.2.2.1 t)
  · intro P _ b θ «ω»
    let angle := fun s : ℝ ↦ markedIntegerAngle b (fun j ↦ θ j + ((s * «ω» j : ℝ) : Real.Angle))
    have hline : (fun s : ℝ ↦ wave (angle s).toReal) =
        (fun s ↦ B (fourHarmonicAccelerationColumn (angle s))) := by
      funext s
      rw [hw, Real.Angle.coe_toReal]
    rw [hline]
    have hd := B.hasFDerivAt.comp_hasDerivAt 0
      (character_fourHarmonic_hasDerivAt fourHarmonicAccelerationCoordinates b θ «ω»)
    simpa only [angle, Function.comp_def, map_smul, fourHarmonicAccelerationColumn,
      fourHarmonicAccelerationVelocity] using hd

/-- At each material point, the cosine and sine accelerations of the global spray
give its two physical readings in the same normal fiber. Along a marked integer
character, the angular derivative is multiplied by that character's rate. -/
theorem referenceNormalSprayGlobalFamily_decoded_acceleration_readings
    {E : Type*} {H : Type*} {M : Type*} {Y : Type*} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N)) («π» : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → RawCol N) (hn : ∀ y i u, A i y u ∈ normalSpace (I := I) f («π» y)) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f «π» R χ A
    ∃ hΩ : ∀ ρ y i u, Ω ρ y i u ∈ normalSpace (I := I) f («π» y),
      ∀ (ρ : ι → RawCol N) (y : Y) (i : ι),
        let B := (Ω ρ y i).codRestrict (normalSpace (I := I) f («π» y)) (hΩ ρ y i)
        let C := fun k : Fin 2 ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B (EuclideanSpace.single (![0, 2] k) 1)
        let S := fun k : Fin 2 ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B (EuclideanSpace.single (![1, 3] k) 1)
        let wave := fun t : ℝ ↦ trigWave Finset.univ TerminalFourierData.harmonicOrder C S
          (fun n : ℤ ↦ (n : ℝ) * t)
        (∀ t : ℝ, wave t = B (fourHarmonicAccelerationColumn (t : Real.Angle))) ∧
          (∀ t : ℝ, HasDerivAt wave (B (fourHarmonicAccelerationVelocity (t : Real.Angle))) t) ∧
          ∀ {P : Type*} [Fintype P] (b : P → ℤ) (θ : P → Real.Angle) («ω» : P → ℝ),
            HasDerivAt (fun s : ℝ ↦ wave (markedIntegerAngle b
                (fun j ↦ θ j + ((s * «ω» j : ℝ) : Real.Angle))).toReal)
              ((markedIntegerRate b «ω») •
                B (fourHarmonicAccelerationVelocity (markedIntegerAngle b θ))) 0 := by
  intro Ω
  have hΩ (ρ : ι → RawCol N) (y : Y) (i : ι) (u : D₄) :
      Ω ρ y i u ∈ normalSpace (I := I) f («π» y) := by
    have hev : Ω ρ y i u =
        referenceNormalSphereSpray (I := I) f «π» (R i) (χ i) (A i) (ρ i) 1 y u := by
      with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) u
    rw [hev]
    exact referenceNormalSphereSpray_normal (I := I) f «π» (R i) (χ i) (A i) (ρ i) 1 y (hn y i) u
  refine ⟨hΩ, ?_⟩
  intro ρ y i B
  exact trigWave_decoded_fourHarmonicAcceleration B

/-- In native coordinates the acceleration has both the actual angular
velocity and the derivative of its four changing material columns. -/
theorem trigWave_decoded_fourHarmonicAcceleration_native_fderiv
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : X → D₄ →L[ℝ] V) (φ : X → ℝ) (c : X) (s : ℝ) (hs : 0 < s) (y : X)
    (hB : DifferentiableAt ℝ B (c + s • y)) (hφ : DifferentiableAt ℝ φ (c + s • y)) :
    let p := fun z : X ↦ c + s • z
    let t := fun z : X ↦ φ (p z) / s
    let C := fun z (k : Fin 2) ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
      B (p z) (EuclideanSpace.single (![0, 2] k) 1)
    let S := fun z (k : Fin 2) ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
      B (p z) (EuclideanSpace.single (![1, 3] k) 1)
    let wave := fun z ↦ trigWave Finset.univ TerminalFourierData.harmonicOrder (C z) (S z)
      (fun k : ℤ ↦ (k : ℝ) * t z)
    let r := fourHarmonicAccelerationColumn (t y : Real.Angle)
    let v := fourHarmonicAccelerationVelocity (t y : Real.Angle)
    HasFDerivAt wave ((fderiv ℝ φ (p y)).smulRight (B (p y) v) +
      s • (fderiv ℝ B (p y)).flip r) y ∧
      ∀ h : X, fderiv ℝ wave y h =
        (fderiv ℝ φ (p y) h) • B (p y) v + s • (fderiv ℝ B (p y) h) r := by
  intro p t C S wave r v
  let L := s • ContinuousLinearMap.id ℝ X
  let dφ := fderiv ℝ φ (p y)
  let dB := fderiv ℝ B (p y)
  have hp : HasFDerivAt p L y := (hasFDerivAt_const_add_iff c).2 (L.hasFDerivAt)
  have hφp : HasFDerivAt (fun z ↦ φ (p z)) (dφ.comp L) y :=
    hφ.hasFDerivAt.comp y hp
  have hcancel : s⁻¹ • dφ.comp L = dφ := by
    apply ContinuousLinearMap.ext
    intro h
    change s⁻¹ * dφ (s • h) = dφ h
    rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have ht : HasFDerivAt t dφ y := by
    have hscaled := hφp.const_smul s⁻¹
    rw [hcancel] at hscaled
    change HasFDerivAt (fun z ↦ s⁻¹ * φ (p z)) dφ y at hscaled
    simpa only [t, div_eq_mul_inv, mul_comm] using hscaled
  have hcol : HasFDerivAt (fun z ↦ fourHarmonicAccelerationColumn (t z : Real.Angle))
      ((ContinuousLinearMap.toSpanSingleton ℝ v).comp dφ) y :=
    ((fourHarmonicAcceleration_readings.2.2.1 (t y)).hasFDerivAt).comp y ht
  have hBp : HasFDerivAt (fun z ↦ B (p z)) (dB.comp L) y := hB.hasFDerivAt.comp y hp
  have hrepr : wave = fun z ↦ B (p z) (fourHarmonicAccelerationColumn (t z : Real.Angle)) :=
    funext fun z ↦ (trigWave_decoded_fourHarmonicAcceleration.{_, 0} (B (p z))).1 (t z)
  have hlinear : (B (p y)).comp ((ContinuousLinearMap.toSpanSingleton ℝ v).comp dφ) +
      (dB.comp L).flip r = dφ.smulRight (B (p y) v) + s • dB.flip r := by
    apply ContinuousLinearMap.ext
    intro h
    change B (p y) (dφ h • v) + (dB (s • h)) r = dφ h • B (p y) v + s • (dB h) r
    simp only [map_smul, ContinuousLinearMap.smul_apply]
  have hw : HasFDerivAt wave (dφ.smulRight (B (p y) v) + s • dB.flip r) y := by
    rw [hrepr, ← hlinear]
    exact hBp.clm_apply hcol
  refine ⟨hw, fun h ↦ ?_⟩
  exact DFunLike.congr_fun hw.fderiv h


def decodedFourHarmonicAcceleration {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : D₄ →L[ℝ] V) (t : ℝ) : V :=
  trigWave Finset.univ TerminalFourierData.harmonicOrder
    (fun k : Fin 2 ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
      B (EuclideanSpace.single (![0, 2] k) 1))
    (fun k : Fin 2 ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
      B (EuclideanSpace.single (![1, 3] k) 1))
    (fun k : ℤ ↦ (k : ℝ) * t)

/-- The target isometry may vary over the chart. The normality witness precedes
the choice of raw parameter and restricts the very same four-column operator. -/
theorem referenceNormalSprayGlobalFamily_decoded_acceleration_transport
    {E : Type*} {H : Type*} {M : Type*} {Pulse : Type*} {Res : Type*} {X : Type*}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N)) (point : X → M) (pulse : X → Pulse)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hn : ∀ y i u, A i y u ∈ normalSpace (I := I) f y.1)
    (Q : (x : X) → normalSpace (I := I) f (point x) →ₗᵢ[ℝ] Z) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f (Prod.fst : M × Pulse → M) R χ A
    ∃ hΩ : ∀ q y i v, Ω q y i v ∈ normalSpace (I := I) f y.1,
      ∀ q x i,
        let B := (Ω q (point x, pulse x) i).codRestrict (normalSpace (I := I) f (point x))
          (hΩ q (point x, pulse x) i)
        let BQ := (Q x).toContinuousLinearMap.comp B
        ∀ t, decodedFourHarmonicAcceleration BQ t = Q x (decodedFourHarmonicAcceleration B t) ∧
          decodedFourHarmonicAcceleration BQ t = Q x (B (fourHarmonicAccelerationColumn (t : Real.Angle))) := by
  intro Ω
  obtain ⟨hΩ, hdecode⟩ := referenceNormalSprayGlobalFamily_decoded_acceleration_readings.{_,_,_,_,_,0}
    (I := I) f (Prod.fst : M × Pulse → M) R χ A hn
  refine ⟨hΩ, ?_⟩
  intro q x i B BQ t
  have hnormal : decodedFourHarmonicAcceleration B t = B (fourHarmonicAccelerationColumn (t : Real.Angle)) :=
    (hdecode q (point x, pulse x) i).1 t
  have hamb : decodedFourHarmonicAcceleration BQ t = Q x (B (fourHarmonicAccelerationColumn (t : Real.Angle))) :=
    (trigWave_decoded_fourHarmonicAcceleration.{_,0} BQ).1 t
  exact ⟨hamb.trans (congrArg (fun z ↦ Q x z) hnormal.symm), hamb⟩

/-- The reader is evaluated in the native coordinate. The weight consists of
the mask and the two material covector readings on fixed input vectors. -/
theorem decodedFourHarmonicAcceleration_weighted_reader_native_fderiv
    {X V F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : X → D₄ →L[ℝ] V) (φ weight : X → ℝ) (L : X → V →L[ℝ] F)
    (c : X) (s : ℝ) (hs : 0 < s) (y : X)
    (hB : DifferentiableAt ℝ B (c + s • y)) (hφ : DifferentiableAt ℝ φ (c + s • y))
    (hw : DifferentiableAt ℝ weight (c + s • y)) (hL : DifferentiableAt ℝ L y) :
    let p := fun z : X ↦ c + s • z
    let x := p y
    let t := (φ x / s : ℝ)
    let r := fourHarmonicAccelerationColumn (t : Real.Angle)
    let v := fourHarmonicAccelerationVelocity (t : Real.Angle)
    let wave := fun z ↦ decodedFourHarmonicAcceleration (B (p z)) (φ (p z) / s)
    let term := fun z ↦ weight (p z) • L z (wave z)
    DifferentiableAt ℝ term y ∧ ∀ h : X,
      fderiv ℝ term y h =
        (weight x * fderiv ℝ φ x h) • L y (B x v) +
          weight x • ((fderiv ℝ L y h) (B x r)) +
          s • ((fderiv ℝ weight x h) • L y (B x r) +
            weight x • L y ((fderiv ℝ B x h) r)) := by
  intro p x t r v wave term
  have hp : HasFDerivAt p (s • ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_const_add_iff c).2 (s • ContinuousLinearMap.id ℝ X).hasFDerivAt
  have hcore := trigWave_decoded_fourHarmonicAcceleration_native_fderiv B φ c s hs y hB hφ
  have hWave : HasFDerivAt wave (fderiv ℝ wave y) y := hcore.1.differentiableAt.hasFDerivAt
  have hvelocity (h : X) :
      fderiv ℝ wave y h = (fderiv ℝ φ x h) • B x v + s • ((fderiv ℝ B x h) r) := hcore.2 h
  have hvalue : wave y = B x r := (trigWave_decoded_fourHarmonicAcceleration.{_,0} (B x)).1 t
  have hweight := hw.hasFDerivAt.comp y hp
  have hread := hL.hasFDerivAt.clm_apply hWave
  have hterm := hweight.smul hread
  refine ⟨hterm.differentiableAt, fun h ↦ ?_⟩
  have hjet := DFunLike.congr_fun hterm.fderiv h
  change fderiv ℝ term y h =
    weight x • (L y (fderiv ℝ wave y h) + (fderiv ℝ L y h) (wave y)) +
    fderiv ℝ weight x (s • h) • L y (wave y) at hjet
  rw [hjet, hvelocity h, hvalue]
  simp only [map_add, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_add, smul_smul]
  module

/-- The whole finite weak sum at the same chart point and scale, with separate
angular, native reader, and material terms. -/
theorem decodedFourHarmonicAcceleration_weighted_reader_sum_native_fderiv
    {ι X V F : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ι → X → D₄ →L[ℝ] V) (φ weight : ι → X → ℝ) (L : X → V →L[ℝ] F)
    (c : X) (s : ℝ) (hs : 0 < s) (y : X)
    (hB : ∀ i, DifferentiableAt ℝ (B i) (c + s • y))
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) (c + s • y))
    (hw : ∀ i, DifferentiableAt ℝ (weight i) (c + s • y)) (hL : DifferentiableAt ℝ L y) :
    let p := fun z : X ↦ c + s • z
    let x := p y
    let r := fun i ↦ fourHarmonicAccelerationColumn ((φ i x / s : ℝ) : Real.Angle)
    let v := fun i ↦ fourHarmonicAccelerationVelocity ((φ i x / s : ℝ) : Real.Angle)
    let term := fun i (z : X) ↦ weight i (p z) •
      L z (decodedFourHarmonicAcceleration (B i (p z)) (φ i (p z) / s))
    let total := fun z ↦ ∑ i, term i z
    DifferentiableAt ℝ total y ∧ ∀ h : X,
      fderiv ℝ total y h =
        (∑ i, (weight i x * fderiv ℝ (φ i) x h) • L y (B i x (v i))) +
        (∑ i, weight i x • ((fderiv ℝ L y h) (B i x (r i)))) +
        s • ∑ i, ((fderiv ℝ (weight i) x h) • L y (B i x (r i)) +
          weight i x • L y ((fderiv ℝ (B i) x h) (r i))) := by
  intro p x r v term total
  have hi (i : ι) := decodedFourHarmonicAcceleration_weighted_reader_native_fderiv
    (B i) (φ i) (weight i) L c s hs y (hB i) (hφ i) (hw i) hL
  have htotal : HasFDerivAt total (∑ i, fderiv ℝ (term i) y) y :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hi i).1.hasFDerivAt
  refine ⟨htotal.differentiableAt, fun h ↦ ?_⟩
  rw [htotal.fderiv, ContinuousLinearMap.sum_apply]
  calc
    ∑ i, fderiv ℝ (term i) y h =
        ∑ i, ((weight i x * fderiv ℝ (φ i) x h) • L y (B i x (v i)) +
          weight i x • ((fderiv ℝ L y h) (B i x (r i))) +
          s • ((fderiv ℝ (weight i) x h) • L y (B i x (r i)) +
            weight i x • L y ((fderiv ℝ (B i) x h) (r i)))) :=
      Finset.sum_congr rfl fun i _ ↦ (hi i).2 h
    _ = _ := by simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]



/-- For each raw parameter the installed acceleration coefficients preserve the energy of
the input terminal data along the specified material-point and pulse maps. -/
theorem referenceNormalSprayGlobalFamily_terminalSlice_preservesEnergy
    {E H M X Pulse Reg Res Mode : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (fRef : M → EuclideanSpace ℝ (Fin N)) (point : X → M) (pulse : X → Pulse)
    (T : TerminalFourierData Reg Res Mode X
      (fun x ↦ normalSpace (I := I) fRef (point x)))
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → RawCol N)
    (hR : ∀ i x, 0 < R i (point x, pulse x))
    (hseed : ∀ i x, (∑ k : Fin 4, ‖A i (point x, pulse x) (EuclideanSpace.single k 1)‖ ^ 2) =
      R i (point x, pulse x) ^ 2)
    (hpaid : ∀ i x, (1/2 : ℝ) * (∑ k : Fin 2,
      (‖T.cosAccel i x k‖ ^ 2 + ‖T.sinAccel i x k‖ ^ 2) /
        (TerminalFourierData.harmonicOrder k : ℝ) ^ 2) = R i (point x, pulse x) ^ 2) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) fRef (Prod.fst : M × Pulse → M) R χ A
    ∀ (hΩ : ∀ ρ z i u, Ω ρ z i u ∈ normalSpace (I := I) fRef z.1)
      (ρ : Res → RawCol N),
      let B := fun (j : Res) (x : X) ↦ (Ω ρ (point x, pulse x) j).codRestrict
        (normalSpace (I := I) fRef (point x)) (hΩ ρ (point x, pulse x) j)
      let C := fun (j : Res) (x : X) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j x (EuclideanSpace.single (![0, 2] k) 1)
      let S := fun (j : Res) (x : X) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j x (EuclideanSpace.single (![1, 3] k) 1)
      T.PreservesEnergy C S := by
  intro Ω hΩ ρ B C S i x
  let v := fun k : Fin 4 ↦ B i x (EuclideanSpace.single k 1)
  have hev (u : D₄) : Ω ρ (point x, pulse x) i u =
      referenceNormalSphereSpray (I := I) fRef Prod.fst (R i) (χ i) (A i) (ρ i) 1
        (point x, pulse x) u := by
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) u
  have hs : (∑ k : Fin 4, ‖v k‖ ^ 2) = R i (point x, pulse x) ^ 2 := by
    change (∑ k : Fin 4, ‖Ω ρ (point x, pulse x) i (EuclideanSpace.single k 1)‖ ^ 2) = _
    simp only [hev]
    exact referenceNormalSphereSpray_energy (I := I) fRef Prod.fst (R i) (χ i) (A i) (ρ i) 1
      (point x, pulse x) (hR i x) (hseed i x)
  have hw : (∑ k : Fin 2, (‖C i x k‖ ^ 2 + ‖S i x k‖ ^ 2) /
      (TerminalFourierData.harmonicOrder k : ℝ) ^ 2) = 2 * ∑ j : Fin 4, ‖v j‖ ^ 2 := weighted_four_columns v
  exact hw.trans (by rw [hs, ← hpaid i x]; ring)


end

end CriticalEmbedding.Stress
