import CriticalEmbedding.Feedback.CovectorJets
import CriticalEmbedding.Feedback.NormalReaderJets
import CriticalEmbedding.Feedback.CarrierDifference

/-! Strip the common clock before differentiating the actual
two covectors and their connection and phase contributions. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



variable {h : ℕ}


open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


open Installation.FirstJetClass CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open SignedPencils.P04
variable {L : Type*} [Fintype L]
set_option maxHeartbeats 3100000
set_option maxRecDepth 16000

/-- Remove the measured carrier from both representatives without
selecting any new fields. The phase term acts on the opposite column. -/
theorem registered_fine_slow_rotate
    {dim : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E dim →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim)
    (ob : OpenPartialHomeomorph M X) (Ω : Set X)
    (c : X) (d₀ : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (U V : M → Y) :
    let φ := fun _ : Unit => fun y => ξ (y-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
    let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) A B a b
    let C := fun y => χ y • (cov y).1
    let Dᵢ := fun y => χ y • (cov y).2
    let lift := registeredHarmonicSynthesis j met μ G frame strength
    let R := fun y => homogeneousStress j G C y - registeredPhaseStress j α Dᵢ y
    let I := fun y => homogeneousStress j G Dᵢ y + registeredPhaseStress j α C y
    RegisteredSlotRepresentatives j met μ G frame strength ob Ω χ
      (ordinaryReturnCovectors c d₀ β carrier A B a b) carrier 0 0 U V →
    ∀ x ∈ Ω, DifferentiableAt ℝ C x → DifferentiableAt ℝ Dᵢ x →
      U (ob.symm x) = (carrier x).re • lift C R x + (-(carrier x).im) • lift Dᵢ I x ∧
      V (ob.symm x) = (carrier x).im • lift C R x + (carrier x).re • lift Dᵢ I x := by
  intro φ wave carrier α cov C Dᵢ lift R I fields x hx dc dd
  let r := fun z => (carrier z).re
  let s := fun z => (carrier z).im
  have rotate : ordinaryReturnCovectors c d₀ β carrier A B a b =
      fun z => (r z • (cov z).1 + (-s z) • (cov z).2,
        s z • (cov z).1 + r z • (cov z).2) := by
    funext z
    let y := (d₀:ℝ)⁻¹ • (z-c)
    exact registered_harmonic_profile_rotation (d₀:ℝ) (carrier z) (A y) (B y) β (a y) (b y)
  rw [rotate] at fields
  obtain ⟨dr,ds⟩ := registered_fine_slow_clock c d₀ ξ x
  have neg : HasFDerivAt (fun z => -s z) ((-r x) • α x) x := by
    convert ds.neg using 1
    exact neg_smul (r x) (α x)
  have realVec : (fun z => χ z • (r z • (cov z).1 + (-s z) • (cov z).2)) =
      fun z => r z • C z + (-s z) • Dᵢ z := by
    funext z
    dsimp only [C,Dᵢ]
    module
  have imagVec : (fun z => χ z • (s z • (cov z).1 + r z • (cov z).2)) =
      fun z => s z • C z + r z • Dᵢ z := by
    funext z
    dsimp only [C,Dᵢ]
    module
  have ur := registered_rotating_quadrature j met μ G frame strength C Dᵢ 0 0
    r (fun z => -s z) α x dr neg dc dd
  have vi := registered_rotating_quadrature j met μ G frame strength C Dᵢ 0 0
    s r α x ds dr dc dd
  constructor
  · refine (fields.1 hx).trans ?_
    change registeredSlotVector j met μ G frame strength
      (fun z => χ z • (r z • (cov z).1 + (-s z) • (cov z).2))
      (fun z => r z • (0 : StrongDual ℝ S) - s z • (0 : StrongDual ℝ S)) x = _
    rw [realVec]
    simpa only [registeredSlotVector,registeredHarmonicSynthesis,metricRowCoefficient,Pi.zero_apply,
      smul_zero,sub_zero,add_zero,lift,R,I,r,s] using ur
  · refine (fields.2 hx).trans ?_
    change registeredSlotVector j met μ G frame strength
      (fun z => χ z • (s z • (cov z).1 + r z • (cov z).2))
      (fun z => s z • (0 : StrongDual ℝ S) + r z • (0 : StrongDual ℝ S)) x = _
    rw [imagVec]
    simpa only [registeredSlotVector,registeredHarmonicSynthesis,metricRowCoefficient,Pi.zero_apply,
      smul_zero,sub_zero,add_zero,lift,R,I,r,s] using vi

#print axioms registered_fine_slow_rotate

/-- The slow covectors use the constant phase. The spectral cost
still comes from the same two-column solution at the same visit. -/
theorem registered_fine_slow_cov
    (c : X) (d₀ : Pos) (β : Fin 2 → StrongDual ℝ X)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {J grade : ℕ} {mesh : Pos} {U₀ : Set X} {Bβ Cχ bill : ℝ}
    (op : IsOpen U₀) (order : J ≤ grade) (fits : (d₀:ℝ) ≤ mesh) (small : (d₀:ℝ) ≤ 1)
    (right : ‖β‖ ≤ Bβ) (cut : ForcingJet (grade+1) mesh U₀ U₀ χ Cχ)
    (cost : RegisteredProfileCosts grade 0 A B a b ((d₀:ℝ)^3*bill)) :
    let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) A B a b
    let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
    0 ≤ bill ∧
    ForcingJet (J+1) d₀ U₀ U₀ (fun x => χ x • (cov x).1) (L₁*(d₀:ℝ)^4*bill) ∧
    ForcingJet (J+1) d₀ U₀ U₀ (fun x => χ x • (cov x).2) (L₁*(d₀:ℝ)^4*bill) := by
  intro cov L₁
  have mask : ForcingJet (J+1) d₀ U₀ U₀ χ Cχ := by
    simpa only [max_eq_left ((div_le_one mesh.2).mpr fits),one_pow,one_mul] using
      cut.change_width (v:=d₀) (Nat.succ_le_succ order) Subset.rfl Subset.rfl
  have nn : 0 ≤ bill := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 3)
    rw [mul_zero]
    exact (apply_nonneg _ _).trans ((cost.2 0 (Nat.zero_le _)).2.1)
  have phase : ForcingJet (J+1) d₀ U₀ U₀ (fun _ => (1:ℂ)) ‖(1:ℂ)‖ := ForcingJet.const _
  obtain ⟨re,im⟩ := registered_fine_covector_jets c d₀ β (fun _ => 1)
    A B a b op Subset.rfl order le_rfl small right phase cost one_pos (Or.inl rfl)
  have price : (2:ℝ)^(J+1)*Cχ*((d₀:ℝ)*registeredFineCovectorPrice J ‖(1:ℂ)‖ Bβ*
      ((d₀:ℝ)^3*bill/(1:ℝ)^0)) ≤ L₁*(d₀:ℝ)^4*bill := by
    unfold L₁ registeredFineGatedPrice
    exact le_of_eq (by ring)
  exact ⟨nn,
    (ForcingJet.product op Subset.rfl mask
      (registered_fine_covector_vector op (fun x => (cov x).1) re)).increase price,
    (ForcingJet.product op Subset.rfl mask
      (registered_fine_covector_vector op (fun x => (cov x).2) im)).increase price⟩

#print axioms registered_fine_slow_cov

/-- A slow derivative costs only one inverse power of the Gaussian
width. This identity precedes the estimate of the phase derivative. -/
theorem registered_fine_slow_stress_scale (j : S ≃ₗ[ℝ] SymmetricSquare X) (J : ℕ)
    (d₀ : Pos) (cG G₀ L₁ bill : ℝ) :
    registeredSlotStressFee j J d₀ cG G₀ (L₁*(d₀:ℝ)^4*bill) =
      registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁*(d₀:ℝ)^3*bill := by
  dsimp only [registeredSlotStressFee]
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul,add_mul,Finset.sum_mul,Finset.sum_mul]
  congr 1
  · rw [div_one]
    field_simp [d₀.property.ne']
    <;> ring
  · apply Finset.sum_congr rfl
    intro l _
    rw [div_one]
    field_simp [d₀.property.ne']
    <;> ring

#print axioms registered_fine_slow_stress_scale

def registeredFineSlowStressPrice (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (cG G₀ L₁ freq : ℝ) : ℝ :=
  let read := (contractionKernelCovectorOperator j.toLinearMap).comp
    (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
  registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁ + (2:ℝ)^J*(2*freq)*(‖read‖*L₁)

/-- At width d₀ the derivative of the carrier has been removed from
the argument. It appears once in the explicit phase stress. -/
theorem registered_fine_slow_residual
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F G : X → Y)
    (scale : ℝ) (nz : scale ≠ 0) (same : F = scale • G)
    {dim ord J : ℕ} {frame : X → CriticalEmbedding.E dim →L[ℝ] Y}
    {str : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z U₀ : Set X} {d₀ : Pos} {μ ℓ Δ cG G₀ R₀ R_B F₀ E₀ L₁ bill freq : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z) (order : J+1 ≤ ord)
    (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (hc : 0 < cG) (hg : 0 ≤ G₀)
    (ξ : StrongDual ℝ X) (hf : ‖ξ‖ ≤ freq) (C Dᵢ : X → X)
    (left : ForcingJet (J+1) d₀ U₀ U₀ C (L₁*(d₀:ℝ)^4*bill))
    (right : ForcingJet (J+1) d₀ U₀ U₀ Dᵢ (L₁*(d₀:ℝ)^4*bill)) :
    let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
    let R := fun y => homogeneousStress j F C y - registeredPhaseStress j α Dᵢ y
    let I := fun y => homogeneousStress j F Dᵢ y + registeredPhaseStress j α C y
    let H := registeredFineSlowStressPrice j J cG G₀ L₁ freq
    ForcingJet J d₀ U₀ U₀ R (H*(d₀:ℝ)^2*bill) ∧
    ForcingJet J d₀ U₀ U₀ I (H*(d₀:ℝ)^2*bill) := by
  intro α R I H
  let S₀ := registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁
  let read := (contractionKernelCovectorOperator j.toLinearMap).comp
    (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
  have wp := d₀.2.trans_le narrow
  have geom := registered_slot_geometry geo inside sample order wp d₀
  have one : (max 1 ((d₀:ℝ)/ℓ))^(J+1) = 1 := by
    rw [max_eq_left ((div_le_one wp).mpr narrow),one_pow]
  simp only [one,one_mul,abs_of_nonneg hg] at geom
  have conn := PhysicalSourceRowGeometry.harmonic_connection (N:=J) (b:=d₀) (w:=d₀)
    geom op Subset.rfl hc hg le_rfl
  have slow (v : X → X) (jet : ForcingJet (J+1) d₀ U₀ U₀ v (L₁*(d₀:ℝ)^4*bill)) :
      ForcingJet J d₀ U₀ U₀ (homogeneousStress j F v) (S₀*(d₀:ℝ)^3*bill) := by
    unfold S₀
    rw [← registered_fine_slow_stress_scale j J d₀ cG G₀ L₁ bill]
    exact ForcingJet.harmonic_covector_stress j F op Subset.rfl jet
      (fun i => ForcingJet.congr op Subset.rfl (conn (EuclideanSpace.basisFun (Fin n) ℝ i))
        (registered_offset_connection_scale j F G scale nz same op geom.smooth geom.immersion
          (EuclideanSpace.basisFun (Fin n) ℝ i)))
  have twice : ‖(2/(d₀:ℝ)^2) • ξ‖ ≤ 2/(d₀:ℝ)^2*freq := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2/(d₀:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have phase : ForcingJet J d₀ U₀ U₀ α (2/(d₀:ℝ)^2*freq) :=
    (ForcingJet.const _).increase twice
  have weaken : S₀*(d₀:ℝ)^3*bill ≤ S₀*(d₀:ℝ)^2*bill := by
    have nn : 0 ≤ S₀*(d₀:ℝ)^2*bill := by
      apply le_of_mul_le_mul_left _ d₀.property
      rw [mul_zero]
      exact (slow C left).budget.2.1.trans_eq (by ring)
    exact (le_of_eq (by ring : S₀*(d₀:ℝ)^3*bill = (d₀:ℝ)*(S₀*(d₀:ℝ)^2*bill))).trans
      (mul_le_of_le_one_left nn small)
  have sum : S₀*(d₀:ℝ)^2*bill + (2:ℝ)^J*(2/(d₀:ℝ)^2*freq)*
      (‖read‖*(L₁*(d₀:ℝ)^4*bill)) ≤ H*(d₀:ℝ)^2*bill := by
    unfold H registeredFineSlowStressPrice S₀ read
    apply le_of_eq
    field_simp [d₀.property.ne']
    <;> ring
  exact ⟨(ForcingJet.sub op Subset.rfl ((slow C left).increase weaken)
      (registeredPhaseStress_jet j op Subset.rfl phase (registered_lower_jet right))).increase sum,
    (ForcingJet.add op Subset.rfl ((slow Dᵢ right).increase weaken)
      (registeredPhaseStress_jet j op Subset.rfl phase (registered_lower_jet left))).increase sum⟩

#print axioms registered_fine_slow_residual

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
