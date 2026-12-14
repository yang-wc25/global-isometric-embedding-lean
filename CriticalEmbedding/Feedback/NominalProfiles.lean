import CriticalEmbedding.Feedback.GroundParameterMenu

/-! The physical weight is pulled to the mark's normalized chart.
The fixed compact menu then pays both positions with the original
coefficient vectors, damping, and chirp. -/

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



local notation "Model" => CriticalEmbedding.E n




open Endpoint GaussianPrimary CriticalEmbedding.Convergence Metric


local notation "oneWidth" => (⟨1,one_pos⟩ : Pos)

theorem weight_on_offset {J : ℕ} {w v : Pos} (within : (w:ℝ) ≤ v)
    (z : X) {weight : X → ℝ} {L : ℝ}
    (cost : ForcingJet J v univ univ weight L) :
    ForcingJet J oneWidth univ univ (fun y => weight (z+(w:ℝ) • y)) L := by
  have reg : ContDiff ℝ ∞ (fun y => weight (z+(w:ℝ) • y)) :=
    (contDiffOn_univ.mp cost.smooth).comp (contDiff_const.add (contDiff_id.const_smul _))
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),cost.budget.2.1,?_⟩
  intro i hi y _
  change (1:ℝ)^i*‖iteratedFDeriv ℝ i (fun y => weight (z+(w:ℝ) • y)) y‖ ≤ L
  rw [one_pow,one_mul,registered_affine_jet_norm]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.property.le within i)
    (norm_nonneg _)) (cost.budget.2.2 i hi _ (mem_univ _))

#print axioms weight_on_offset

def fixedMarkPrice (n J : ℕ) (rate B L : ℝ) (hp : 0 < rate) : ℝ :=
  (2:ℝ)^J*L*((groundParameterMenu n rate B hp).positionPrice J:ℝ)

theorem nominal_profiles (J : ℕ) (m : PolynomialMark (Fin 1) n (criticalDim n))
    (coord : Fin n → StrongDual ℝ X) (weight : X → ℝ)
    (z : X) (w v : Pos) (within : (w:ℝ) ≤ v)
    {rate B L scale : ℝ} (positive : 0 < rate)
    (floor : ∀ y : X, rate*‖y‖^2 ≤ m.damping y y)
    (freq : ‖m.frequency‖ ≤ B) (forms : ‖m.damping‖+‖m.chirp‖ ≤ B)
    (amplitude : ‖m.realCoeff 0‖+‖m.imagCoeff 0‖ ≤ B)
    (hs : scale ∈ Icc (0:ℝ) 1)
    (cost : ForcingJet J v univ univ weight L) (im : Bool) :
    let shape := fun y => weight (z+(w:ℝ) • y) * physicalGroundCutoff n (scale • y)
    let amp := shape • m.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false im 0
    ForcingJet J oneWidth univ univ (fun y => GaussianPrimary.envelope y • amp y)
      (fixedMarkPrice n J rate B L positive) := by
  intro shape amp
  let A := groundParameterMenu n rate B positive
  let p : GroundParameterSpace n :=
    ((0,0),m.frequency,m.damping,m.chirp,m.realCoeff 0,m.imagCoeff 0)
  have inside : p ∈ A.parameters := by
    change p ∈ groundParameterBody n rate B
    refine ⟨?_,Set.mem_iInter.mpr floor⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    have cap : B ≤ max 1 B := le_max_right ..
    have zero := zero_le_one.trans (le_max_left (1:ℝ) B)
    change max (max ‖(0:ℝ)‖ ‖(0:ℝ)‖)
      (max ‖m.frequency‖ (max ‖m.damping‖
        (max ‖m.chirp‖ (max ‖m.realCoeff 0‖ ‖m.imagCoeff 0‖)))) ≤ max 1 B
    simp only [max_le_iff,norm_zero]
    exact ⟨⟨zero,zero⟩,freq.trans cap,(le_add_of_nonneg_right (norm_nonneg _)).trans (forms.trans cap),
      (le_add_of_nonneg_left (norm_nonneg _)).trans (forms.trans cap),
      (le_add_of_nonneg_right (norm_nonneg _)).trans (amplitude.trans cap),
      (le_add_of_nonneg_left (norm_nonneg _)).trans (amplitude.trans cap)⟩
  have paid := (A.paid J hs inside univ).2 true im
  have product := ForcingJet.product isOpen_univ (subset_univ _) (weight_on_offset within z cost) paid
  apply ForcingJet.congr isOpen_univ (subset_univ _) product
  intro y _
  have same : (A.mark p).chirped A.coordinate A.grade A.powers im y =
      m.chirped coord (fun _ => 0) (fun _ _ => 0) im y := by
    have poly (f : Fin 1 → Y) :
        (A.mark p).polynomial A.coordinate A.grade A.powers f y = f 0 := by
      change (A.mark p).polynomial A.coordinate (fun _ => 0) (fun _ _ => 0) f y = _
      simp [PolynomialMark.polynomial,Fin.sum_univ_one]
    have chirp : (A.mark p).chirp = m.chirp := rfl
    have re : (A.mark p).realCoeff 0 = m.realCoeff 0 := rfl
    have ix : (A.mark p).imagCoeff 0 = m.imagCoeff 0 := rfl
    simp only [PolynomialMark.chirped,poly,re,ix,chirp]
    simp [PolynomialMark.polynomial,Fin.sum_univ_one]
  have damp : (A.mark p).damping = m.damping := rfl
  have cut : A.cutoff = physicalGroundCutoff n := rfl
  change GaussianPrimary.envelope y • amp y = weight (z+(w:ℝ) • y) •
    growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers true im scale y
  rw [growingPrimaryProfile_eq,same,damp,cut]
  change GaussianPrimary.envelope y •
    (shape y • m.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false im 0 y) = _
  rw [smul_comm (GaussianPrimary.envelope y) (shape y)]
  change shape y • growingPrimaryProfile m shape coord (fun _ => 0) (fun _ _ => 0) false im 0 y = _
  rw [growingPrimaryProfile_eq]
  simp only [shape,Bool.false_eq_true,if_true,if_false,one_smul,smul_smul]
  congr 1
  ring

#print axioms nominal_profiles

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
