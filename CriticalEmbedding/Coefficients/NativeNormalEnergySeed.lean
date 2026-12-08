import CriticalEmbedding.Coefficients.NativeAngularReadings
import CriticalEmbedding.Stress.ReferenceSeedEnergy
import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy
import CriticalEmbedding.Installation.CoefficientSphereRotation

/-! The prescribed residual energy is one. An orthonormal coefficient
column of frequency a contributes sqrt(2)*a times that column to the
acceleration profile, whose primitive energy divides its squared norm
by 2*a^2. The moving target space is the original reference normal. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Matrix Bundle Function Filter Manifold GlobalEmbedding.Paper Stress Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open scoped Classical BigOperators InnerProductSpace ContDiff Topology AtlasParameterInstances

def residualFrequency (i : Fin 4) : ℝ := if i.val < 2 then 1 else 2

private theorem residualFrequency_pos (i : Fin 4) : 0 < residualFrequency i := by
  simp only [residualFrequency]; split <;> norm_num

def energyReadScale (i : Fin 4) : ℝ := Real.sqrt 2 * residualFrequency i

/-- The same orthonormal change of coordinates used by the terminal
Fourier acceleration reader of the reference-normal family. -/
abbrev accelerationEnergyCoordinates : FourEnergy ≃ₗ[ℝ] FourEnergy :=
  Stress.fourHarmonicAccelerationCoordinates

theorem energyCoordinates_apply (u : FourEnergy) (j : Fin 4) :
    accelerationEnergyCoordinates u j = energyReadScale j * u j := by
  rw [Stress.fourHarmonicAccelerationCoordinates_apply]
  by_cases h : j.val < 2 <;> simp [energyReadScale,residualFrequency,h,mul_comm]

def accelerationColumn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : FourEnergy →ₗ[ℝ] F) (i : Fin 4) : F :=
  energyReadScale i • L (EuclideanSpace.single i 1)

theorem accelerationEnergyCoordinates_single (i : Fin 4) :
    accelerationEnergyCoordinates (EuclideanSpace.single i 1) = energyReadScale i • EuclideanSpace.single i 1 := by
  apply PiLp.ext
  intro j
  rw [energyCoordinates_apply]
  change energyReadScale j * EuclideanSpace.single i (1:ℝ) j =
    energyReadScale i * EuclideanSpace.single i (1:ℝ) j
  by_cases h : i = j
  · rw [h]
  · simp [PiLp.single_apply,h,Ne.symm h]

theorem acceleration_energy_identity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : FourEnergy →ₗ[ℝ] F) :
    (1/2 : ℝ)*∑ i : Fin 4, ‖accelerationColumn L i‖^2/(residualFrequency i)^2 =
    ∑ i : Fin 4, ‖L (EuclideanSpace.single i 1)‖^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn := (residualFrequency_pos i).ne'
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  rw [accelerationColumn,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold energyReadScale
  rw [mul_pow,hs]
  field_simp [hn]
  <;> ring

section Reference

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E) M] [CompactSpace M]

abbrev ReferenceAmbient (n : ℕ) := EuclideanSpace ℝ (Fin (2*n-1))

/-- The same smooth coefficient field is initially available for each
label and each pulse. Its finite-dimensional tangent directions may
then be varied independently in the reference sphere spray. -/
structure UnitReferenceSeed (f : M → ReferenceAmbient n) where
  columns : M → FourEnergy →L[ℝ] ReferenceAmbient n
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,FourEnergy →L[ℝ] ReferenceAmbient n) ∞ columns
  normal : ∀ x u, columns x u ∈ normalSpace (I := 𝓘(ℝ,E)) f x
  energy : ∀ x, seedColumnEnergy (columns x) = 1
  rank : ∀ x, 3 ≤ Module.finrank ℝ (columns x).toLinearMap.range

theorem exists_unitReferenceSeed (hn : 11 ≤ n) (hdim : Module.finrank ℝ E=n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x)) :
    Nonempty (UnitReferenceSeed (E := E) f) := by
  obtain ⟨a,ha⟩ := exists_reference_rank_three_energy_seed (IY := 𝓘(ℝ,E)) hn hdim f hf hi
    (id : M → M) contMDiff_id
  obtain ⟨hs,hnorm,he,hrank⟩ := ha (fun _ => 1) (fun _ => zero_lt_one) contMDiff_const
  exact ⟨⟨_,hs,hnorm,fun x => by simpa only [one_pow] using he x,hrank⟩⟩

variable {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := E) f)

def UnitReferenceSeed.normalColumn (x : M) :
    FourEnergy →L[ℝ] normalSpace (I := 𝓘(ℝ,E)) f x :=
  (seed.columns x).codRestrict _ (seed.normal x)

theorem UnitReferenceSeed.normal_rank (x : M) :
    3 ≤ Module.finrank ℝ (seed.normalColumn x).toLinearMap.range := by
  let A := (seed.columns x).toLinearMap
  let B := (seed.normalColumn x).toLinearMap
  let S := normalSpace (I := 𝓘(ℝ,E)) f x
  let U : A.range →ₗ[ℝ] S := A.range.subtype.codRestrict S (by
    rintro ⟨_,u,rfl⟩
    exact seed.normal x u)
  let e : A.range →ₗ[ℝ] B.range := U.codRestrict B.range (by
    rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩)
  have hi : Injective e := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun s : B.range => s.val.val) h
  exact (seed.rank x).trans (LinearMap.finrank_le_finrank_of_injective hi)

theorem UnitReferenceSeed.normal_energy (x : M) :
    (1/2 : ℝ)*∑ i : Fin 4, ‖accelerationColumn (seed.normalColumn x).toLinearMap i‖^2/(residualFrequency i)^2 = 1 :=
  (acceleration_energy_identity _).trans (seed.energy x)

theorem UnitReferenceSeed.angular_velocity (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (x : M) (θ : Fin (n/20) → Real.Angle) («ω» : Fin (n/20) → ℝ)
    (v : OldLine n → normalSpace (I := 𝓘(ℝ,E)) f x) :
    ∃ H : OldLine n → FourEnergy →ₗ[ℝ] normalSpace (I := 𝓘(ℝ,E)) f x,
      H ∈ sphereCoefficientTangents (fun _ => (seed.normalColumn x).toLinearMap) ∧
      (∀ i, H i (accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (A i) θ)))=0) ∧
      ∀ i ∈ varyingTorusRows A «ω», HasDerivAt (fun t : ℝ => H i (accelerationEnergyCoordinates (fourHarmonicColumn
        (markedIntegerAngle (A i) (fun j => θ j + ((t*«ω» j : ℝ) : Real.Angle)))))) (v i) 0 :=
  varying_four_harmonic_variations A (fun _ => accelerationEnergyCoordinates) θ «ω»
    (fun _ => (seed.normalColumn x).toLinearMap) (fun _ => seed.normal_rank x) v

/-- Every normal tangent just obtained is a direction in the public
reference sphere spray. All times stay on the unit sphere; the explicit
orthogonal rotation sends the seed to that same spray value. -/
theorem UnitReferenceSeed.spray_rotation (x : M)
    (K : FourEnergy →ₗ[ℝ] normalSpace (I := 𝓘(ℝ,E)) f x)
    (hk : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (seed.normalColumn x).toLinearMap K=0)
    (s : ℝ) :
    let S := normalSpace (I := 𝓘(ℝ,E)) f x
    let a := fourEnergyColumns (seed.normalColumn x).toLinearMap
    let P := fourEnergyColumns
      ((referenceNormalSphereSpray (I := 𝓘(ℝ,E)) f id (fun _ => 1) (fun _ => 1) seed.columns
        (s • (S.subtypeL.comp K.toContinuousLinearMap)) 1 x).codRestrict S
        (referenceNormalSphereSpray_normal (I := 𝓘(ℝ,E)) f id (fun _ => 1) (fun _ => 1) seed.columns
          (s • (S.subtypeL.comp K.toContinuousLinearMap)) 1 x (seed.normal x)))
    ‖P‖ = 1 ∧ 0 < inner ℝ a P ∧ 1 < 1 + inner ℝ a P ∧ Installation.PulseRotation.rotation a P a = P := by
  intro S a P
  have he : (∑ j : Fin 4, ‖seed.columns x (EuclideanSpace.single j 1)‖^2) = (1:ℝ)^2 := by
    have energy := seed.energy x
    change (∑ j : Fin 4, ‖seed.columns x (EuclideanSpace.single j 1)‖^2) = 1 at energy
    simpa only [one_pow] using energy
  have h := Installation.PulseRotation.rotation_referenceNormalSphereSpray (I := 𝓘(ℝ,E))
    f id (fun _ => 1) (fun _ => 1) seed.columns x zero_lt_one rfl (seed.normal x) he K.toContinuousLinearMap hk s
  change ‖P‖ = 1 ∧ 0 < inner ℝ a P ∧
    1 < 1 + inner ℝ ((1 : ℝ)⁻¹ • a) ((1 : ℝ)⁻¹ • P) ∧
      Installation.PulseRotation.rotation ((1 : ℝ)⁻¹ • a) ((1 : ℝ)⁻¹ • P) a = P at h
  simpa only [inv_one,one_smul] using h

end Reference

private local instance nativeNormalEnergySeedCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section Marked

variable {E M Site Color : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
  {n q : ℕ} [Fintype Site] {lo hi : ℝ} {V : ℝ × PaidMark n M lo hi → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

def NormalMarkedTests (f : M → ReferenceAmbient n) (seed : UnitReferenceSeed (E := E) f)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (B : (z : ℝ × PaidMark n M lo hi) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × PaidMark n M lo hi) → OldLine n → V z →L[ℝ] ℝ)
    (mask : ℝ × PaidMark n M lo hi → OldLine n → ℝ) (ε : ℝ) : Prop :=
  letI : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  ∀ (x : M) (p : Icc lo hi) (θ : Fin (n/20) → Real.Angle),
  let z₀ : ℝ × PaidMark n M lo hi := (ε,x,θ,p)
  let R₀ := maskedRestriction (B z₀) (row z₀) (mask z₀)
  let C (_ : OldLine n) := (seed.normalColumn x).toLinearMap
  let r (i : OldLine n) := accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (A i) θ))
  let dr (i : OldLine n) := accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (A i) θ))
  (∀ (D : (B z₀).toLinearMap.ker →ₗ[ℝ] normalSpace (I := 𝓘(ℝ,E)) f x)
      (v : OldLine n → normalSpace (I := 𝓘(ℝ,E)) f x),
    ∃ H : OldLine n → FourEnergy →ₗ[ℝ] normalSpace (I := 𝓘(ℝ,E)) f x,
      H ∈ sphereCoefficientTangents C ∧ (∀ w, ∑ i, R₀ i w • H i (r i) = D w) ∧ ∀ i, H i (dr i)=v i) ∧
  ∀ φ : Fin (n/20) → Real.Angle, θ ≠ φ →
    ∀ l : normalSpace (I := 𝓘(ℝ,E)) f x, l ≠ 0 →
    let z₁ : ℝ × PaidMark n M lo hi := (ε,x,φ,p)
    let R₁ := maskedRestriction (B z₁) (row z₁) (mask z₁)
    let r' := electedReadings A (fun _ => accelerationEnergyCoordinates) θ φ
    Module.finrank ℝ (B z₀).toLinearMap.ker + 2*(n/20)+8 < Module.finrank ℝ
      (((scalarIncidenceVariation R₀ l (fun i => r' i 0)).domRestrict (sphereCoefficientTangents C)).prod
       ((scalarIncidenceVariation R₁ l (fun i => r' i 1)).domRestrict (sphereCoefficientTangents C))).range

theorem normal_marked_tests_of_paid_window (hn : 100 ≤ n) (hq : q=(n-1).choose 2)
    (f : M → ReferenceAmbient n) (seed : UnitReferenceSeed (E := E) f)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (hA : ElectedOldRowTests n A) (paid : ℝ → Prop)
    (layout : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ) (base : M → Fin q → ℝ)
    (B : (z : ℝ × PaidMark n M lo hi) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × PaidMark n M lo hi) → OldLine n → V z →L[ℝ] ℝ)
    (mask : ℝ × PaidMark n M lo hi → OldLine n → ℝ)
    (win : PaidPhysicalWindow (I := 𝓘(ℝ,E)) paid layout sw base B row mask) :
    ∃ a : ℝ, 0<a ∧ (∀ ε ∈ Ioc 0 a, paid ε) ∧ ∀ ε, |ε|≤a → NormalMarkedTests f seed A B row mask ε := by
  letI : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  obtain ⟨_,_,a,κ,ha,hκ,_,_,_,_,main,ret⟩ := win
  refine ⟨a,ha,ret,?_⟩
  intro ε hε
  dsimp only [NormalMarkedTests]
  intro x p θ
  let mark (θ : Fin (n/20) → Real.Angle) : ℝ × PaidMark n M lo hi := (ε,x,θ,p)
  let R (θ : Fin (n/20) → Real.Angle) := maskedRestriction (B (mark θ)) (row (mark θ)) (mask (mark θ))
  let C (_ : OldLine n) := (seed.normalColumn x).toLinearMap
  have hf (φ : Fin (n/20) → Real.Angle) (s : Finset (OldLine n)) (hs : s.card=(31*n+9)/10)
      (w : (B (mark φ)).toLinearMap.ker) : κ*‖w‖^2 ≤ ∑ i ∈ s,(R φ i w)^2 :=
    ((main ε hε).2.2 (x,φ,p)).1 s hs w.val w.property
  have hc : ∀ i, 3 ≤ Module.finrank ℝ (C i).range := fun _ => seed.normal_rank x
  constructor
  · intro D v
    let r (i : OldLine n) : Fin 2 → FourEnergy := ![
      accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (A i) θ)),
      accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (A i) θ))]
    have hl (i : OldLine n) : LinearIndependent ℝ (r i) :=
      (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).2.2.1 _
    have hsize : (31*n+9)/10 ≤ Fintype.card (OldLine n) := by
      simp only [OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
      omega
    obtain ⟨H,hrad,hD,hv⟩ := exists_compression_tangent_of_named_list_floor (R θ) _ hsize κ hκ
      (hf θ) C r hl hc D v
    refine ⟨H,?_,hD,hv⟩
    intro i _
    change coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (C i) (H i) = 0
    change (∑ j : Fin 4, inner ℝ (C i (EuclideanSpace.basisFun (Fin 4) ℝ j))
      (H i (EuclideanSpace.basisFun (Fin 4) ℝ j))) = 0
    simp_rw [EuclideanSpace.basisFun_apply]
    exact hrad i
  · intro φ hne l hl
    let z := mark φ
    have hV : Module.finrank ℝ (V z) = (n+1).choose 2 := by
      let e := (trivializationAt (StressCoordinateModel n) V z).continuousLinearEquivAt ℝ z
        (mem_baseSet_trivializationAt (StressCoordinateModel n) V z)
      simpa [StressCoordinateModel] using e.toLinearEquiv.finrank_eq
    have hr : Module.finrank ℝ (B z).toLinearMap.range ≤ q := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (B z).toLinearMap.range
    have hk := (B z).toLinearMap.finrank_range_add_finrank_ker
    have hd := stressHeldCount (by omega : 0<n)
    have hker : 2*n-1 ≤ Module.finrank ℝ (B z).toLinearMap.ker := by omega
    exact actual_two_mark_joint_rank hn A hA (R θ) (R φ) κ hκ (hf θ) (hf φ) hker
      (fun _ => accelerationEnergyCoordinates) θ φ hne C hc l hl

end Marked

section Selected

variable {E M I₀ R U Flag : Type*} [Fintype I₀] [Fintype R] [Fintype U] [Fintype Flag]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] {n q : ℕ}

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def NativeNormalSeedWindow (f : M → ReferenceAmbient n) (seed : UnitReferenceSeed (E := E) f) {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n q → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (pulse : Fin q) (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (detector : Fin q → Fin (colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,E)) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := 𝓘(ℝ,E)) b foot continuous_fst
  let G := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos name (upperSiteLabel (p := q) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base (x : M) (i : Fin q) := restoredScalarList pos axis z m name ρ θ raw i x
  let ren := name.trans expandName
  let tag (s : RetainedSite n q) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  ∃ a : ℝ, 0<a ∧ (∀ ε ∈ Ioc 0 a, CoupledQuint.Returns (I := 𝓘(ℝ,E)) pos name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε)) ∧ ∀ ε, |ε| ≤ a →
    NormalMarkedTests f seed z.oldRows
    (coupledPhysicalHeld (n := n) foot σ A ds d base (fundedReceiver name) (paidPulse pulse) δ C detector harm)
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2)) ε

theorem NativeFourierCandidate.normal_seed_window (f : M → ReferenceAmbient n) (seed : UnitReferenceSeed (E := E) f)
    {pos : 0<n} (D : NativeInventory 𝓘(ℝ,E) M n pos) (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m) (δ : ℝ) :
    NativeNormalSeedWindow f seed (fundedTorusAxis n) z m (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      D.name ρ sf θ d ds b g (Fin.last D.beforePulse) lo hi δ C
      (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code)) := by
  obtain ⟨hn,_⟩ := cand.2.2.2.2.2
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,E)) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  exact normal_marked_tests_of_paid_window hn D.heldCount f seed z.oldRows z.primeTests _ _ _ _ _ _ _
    (cand.2.2.2.2.1 δ)


theorem NativeFourierCandidate.exists_normal_seed_window [BoundarylessManifold 𝓘(ℝ,E) M]
    (f : M → ReferenceAmbient n) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x))
    {pos : 0<n} (D : NativeInventory 𝓘(ℝ,E) M n pos) (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m) :
    ∃ seed : UnitReferenceSeed (E := E) f, ∀ δ : ℝ,
    NativeNormalSeedWindow f seed (fundedTorusAxis n) z m (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      D.name ρ sf θ d ds b g (Fin.last D.beforePulse) lo hi δ C
      (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code)) := by
  obtain ⟨hn,_⟩ := cand.2.2.2.2.2
  have hd : Module.finrank ℝ E = n := by simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  obtain ⟨seed⟩ := exists_unitReferenceSeed (by omega : 11≤n) hd f hf (by assumption)
  exact ⟨seed,fun δ => NativeFourierCandidate.normal_seed_window f seed D Cdrop f₀ t b g
    ρ sf θ sw d ds lo hi C code z m cand δ⟩

end Selected

#print axioms exists_unitReferenceSeed
#print axioms UnitReferenceSeed.spray_rotation
#print axioms NativeFourierCandidate.exists_normal_seed_window

end CriticalEmbedding.Coefficients.FlagStarRows

