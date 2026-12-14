import CriticalEmbedding.Feedback.GroundPacketEnvelope

/-! The old expanding packet already prices the exact sum of the two
squared velocities. Read those velocities at arbitrary observation points
and arbitrary directions, with the same damping and the physical cutoff. -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev ownerMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev ownerMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev ownerMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] ownerMapNorm ownerMapSeminorm ownerMapSpace

private abbrev ownerMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev ownerMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := ownerMapNorm A B
  infer_instance

attribute [local instance 2300] ownerMapOpNorm ownerMapTopology

private abbrev ownerDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] ownerDualSeminorm

private abbrev ownerFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev ownerFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ownerFormNorm ownerFormSeminorm

private abbrev ownerFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ownerFormSpace

open CriticalEmbedding.Endpoint.SpatialGaussianFamily

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

private def velocityForm (L : X →L[ℝ] Y) : ChartForm X :=
  ((ContinuousLinearMap.compL ℝ X Y ℝ).flip L).comp ((innerSL ℝ).comp L)

private theorem owner_velocity_form (c L : ℝ) (hc : 0 < c)
    (p : GroundParameterSpace n) (w : Pos) (width : p.1.1 = (w:ℝ))
    (weight : p.1.2 = 1) (ρ : ℝ) (x z : X) :
    let A := groundParameterMenu n c L hc
    let m := A.mark p
    let amp := fun side => m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true side ρ
    let y := siteOffset w x z
    let R := fderiv ℝ (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w) x
    let I := fderiv ℝ (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w) x
    expandingForm A ρ (p,y) = (1/2:ℝ) • (velocityForm R + velocityForm I) := by
  intro A m amp y R I
  have reg (side : Bool) : ContDiff ℝ ∞ (amp side) :=
    (chartAmplitude_joint A.mark A.smoothMark A.cutoff A.smoothCutoff A.coordinate A.grade
      A.powers (fun _ => ρ) contDiff_const side).comp (f:=fun t : X => (p,t))
        (contDiff_const.prodMk contDiff_id)
  have center : z+(w:ℝ) • y = x := by
    unfold y siteOffset
    rw [smul_inv_smul₀ w.property.ne',add_comm,sub_add_cancel]
  apply flight_reader_ext
  intro i j
  unfold expandingForm
  rw [flight_reader_entry]
  let u := nativeSlotBasis n i
  let v := nativeSlotBasis n j
  change m.weight*kernel m.frequency (amp false) (amp true) m.width y u v =
    (1/2:ℝ)*(inner ℝ (R u) (R v) + inner ℝ (I u) (I v))
  rw [show m.weight = 1 from weight,one_mul,show m.width = (w:ℝ) from width]
  have value := actual_hermitian m.frequency (amp false) (amp true) w.property.ne'
    z y u v ((reg false).differentiable (by simp) y) ((reg true).differentiable (by simp) y)
  dsimp only at value
  rw [center] at value
  exact value.symm

theorem owner_gaussian_velocity (n : ℕ) (c L : ℝ) (hc : 0 < c) :
    ∃ fee ≥ (0:ℝ), ∀ (m : PolynomialMark (Fin 1) n (criticalDim n)),
      ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ L →
      (∀ y : CriticalEmbedding.E n, c*‖y‖^2 ≤ m.damping y y) →
      ∀ (coord : Fin n → StrongDual ℝ (CriticalEmbedding.E n))
        (w : Pos), (w:ℝ) ≤ 1 → ∀ ρ ∈ Ioc (0:ℝ) 1,
      let cut := fun y => physicalGroundCutoff n (ρ • y)
      let amp := fun side => cut • m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0
      ∀ x z u : CriticalEmbedding.E n,
      let R := fderiv ℝ (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w) x
      let I := fderiv ℝ (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w) x
      let price := fee*Real.exp (-(c/4)*‖siteOffset w x z‖^2)*‖u‖
      ‖R u‖ ≤ price ∧ ‖I u‖ ≤ price := by
  let A := groundParameterMenu n c L hc
  obtain ⟨B,nn,bill⟩ := expanding_form_price A (groundParameterMenu_plateau c L hc) 0
  refine ⟨Real.sqrt (2*B),Real.sqrt_nonneg _,?_⟩
  intro m bound damp coord w small ρ hr cut amp x z u R I price
  let p : GroundParameterSpace n :=
    (((w:ℝ),1),m.frequency,m.damping,m.chirp,m.realCoeff 0,m.imagCoeff 0)
  have body : p ∈ A.parameters := by
    refine ⟨?_,Set.mem_iInter.mpr damp⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖(((w:ℝ),(1:ℝ)),(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0)))))‖ ≤ _
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,abs_of_pos w.property,norm_one]
    exact max_le ((max_le small le_rfl).trans (le_max_left ..)) (bound.trans (le_max_right ..))
  have eq (side : Bool) : (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade
      A.powers true side ρ = amp side := by
    funext y
    change (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true side ρ y =
      cut y • m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0 y
    simp only [A,p,cut,groundParameterMenu,parameterMark,PolynomialMark.chartAmplitude,
      PolynomialMark.chirped,PolynomialMark.polynomial,Bool.false_eq_true,if_false,if_true,
      pow_zero,Finset.prod_const_one,Fin.sum_univ_one]
    rw [smul_comm]
  let y := siteOffset w x z
  let F := expandingForm A ρ (p,y)
  have herm : F = (1/2:ℝ) • (velocityForm R + velocityForm I) := by
    have read := owner_velocity_form c L hc p w rfl rfl ρ x z
    change F = (1/2:ℝ) • (velocityForm (fderiv ℝ (GaussianPrimary.realPosition m.frequency
      ((A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true false ρ)
      ((A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true true ρ) z w) x) +
      velocityForm (fderiv ℝ (GaussianPrimary.imagPosition m.frequency
      ((A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true false ρ)
      ((A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true true ρ) z w) x)) at read
    rw [eq false,eq true] at read
    exact read
  have size : ‖F‖ ≤ B*Real.exp (-(c/2)*‖y‖^2) := by
    have b := bill ρ hr p body y 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at b
    exact b
  have square : price^2 = 2*(B*Real.exp (-(c/2)*‖y‖^2)*‖u‖*‖u‖) := by
    change (Real.sqrt (2*B)*Real.exp (-(c/4)*‖y‖^2)*‖u‖)^2 = _
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),pow_two (Real.exp _),← Real.exp_add,
      show -(c/4)*‖y‖^2 + -(c/4)*‖y‖^2 = -(c/2)*‖y‖^2 by ring]
    ring
  have pos : 0 ≤ price := by unfold price; positivity
  have diag : (1/2:ℝ)*(‖R u‖^2 + ‖I u‖^2) ≤ B*Real.exp (-(c/2)*‖y‖^2)*‖u‖*‖u‖ := by
    have fund : (F u) u ≤ B*Real.exp (-(c/2)*‖y‖^2)*‖u‖*‖u‖ :=
      (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact ((F u).le_opNorm u).trans (mul_le_mul_of_nonneg_right
          ((F.le_opNorm u).trans (mul_le_mul_of_nonneg_right size (norm_nonneg _))) (norm_nonneg _)))
    rw [herm] at fund
    change (1/2:ℝ)*(inner ℝ (R u) (R u) + inner ℝ (I u) (I u)) ≤ _ at fund
    rwa [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at fund
  exact ⟨(sq_le_sq₀ (norm_nonneg _) pos).mp (by linarith only [diag,square,sq_nonneg ‖I u‖]),
    (sq_le_sq₀ (norm_nonneg _) pos).mp (by linarith only [diag,square,sq_nonneg ‖R u‖])⟩

#print axioms owner_gaussian_velocity
end CriticalEmbedding.Feedback.PhysicalBand
