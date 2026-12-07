import CriticalEmbedding.SignedPencils.P04.PhysicalCubicElection
import CriticalEmbedding.SignedPencils.P04.OpenedMaterialPhase
import CriticalEmbedding.SignedPencils.P04.PhysicalDerivative
import Mathlib.Topology.Instances.Matrix

/-! # The residual cubic in the actual shape derivative

At fixed material position and angular label, the weak normal coefficient
reads the derivative of each residual slot. The exact discrepancy from the
true derivative is the same normal coefficient applied to the remaining
operator. An upper bound on the full derivative alone is not a bound on this
difference. The determinant tests below persist for small actual row errors.
-/

noncomputable section
open Filter Topology Module Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N E J ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J] [Fintype ι] [DecidableEq ι]

/-- The cubic stress form is evaluated on actual cotangent directions. -/
def materialStressForm (j : S ≃ₗ[ℝ] SymmetricSquare V) (q : S) :
    LinearMap.BilinForm ℝ (StrongDual ℝ V) :=
  LinearMap.mk₂ ℝ (fun α β => α (contractionKernelCovectorOperator j.toLinearMap β q))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- The material basis used to contract the shape derivative induces the
same cotangent basis as the one used for the four position tables. -/
def materialCovectorBasis (e : Basis ι ℝ V) : Basis ι ℝ (StrongDual ℝ V) :=
  e.dualBasis.map LinearMap.toContinuousLinearMap

@[simp] theorem materialCovectorBasis_repr (e : Basis ι ℝ V) (β : StrongDual ℝ V) (i : ι) :
    (materialCovectorBasis e).repr β i = β (e i) := by
  change e.dualBasis.repr β.toLinearMap i = _
  exact e.dualBasis_repr β.toLinearMap i

/-- An explicit linear shape derivative for the residual velocity slots.
At k,Q its j-th summand uses the genuine angle derivative βⱼ(k), the
diagonal stress Q(βⱼ,βⱼ), and the native weak slot injected in the full normal. -/
def residualShapeDerivative (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (β : J → StrongDual ℝ V) (mask : J → ℝ) (inj : E →L[ℝ] N) (vel : J → E) :
    V →L[ℝ] S →L[ℝ] N :=
  ∑ l, (β l).smulRight ((mixedStressCovector j (β l) (β l)).smulRight (mask l • inj (vel l)))

theorem residualShapeDerivative_read (j : S ≃ₗ[ℝ] SymmetricSquare V) (β : J → StrongDual ℝ V)
    (mask : J → ℝ) (inj : E →L[ℝ] N) (vel : J → E) (ell : StrongDual ℝ N) (k : V) (q : S) :
    ell (residualShapeDerivative j β mask inj vel k q) =
      ∑ l, (mask l * ell (inj (vel l)) * materialStressForm j q (β l) (β l)) * β l k := by
  simp only [residualShapeDerivative,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  change β l k * (mixedStressCovector j (β l) (β l) q * (mask l * ell (inj (vel l)))) = _
  change β l k * (β l (contractionKernelCovectorOperator j.toLinearMap (β l) q) *
    (mask l * ell (inj (vel l)))) = mask l * ell (inj (vel l)) *
      β l (contractionKernelCovectorOperator j.toLinearMap (β l) q) * β l k
  ring

/-- Differentiate an actual moving stress section and split its covector
into the held derivative, the sphere cubic, and the true residual error.
There is no assumed equality between leading and realized jets. -/
theorem physical_derivative_held_cubic_remainder
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hmetric : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (B : V → S →L[ℝ] N) (q : V → S) (x : V) (hB : DifferentiableAt ℝ B x)
    (hq : DifferentiableAt ℝ q x) (hker : (fun y => B y (q y)) =ᶠ[𝓝 x] fun _ => 0)
    (hC : Function.Surjective (B x)) (ξ b : StrongDual ℝ V)
    (hb : b ∈ (normedMixedStressPencil j (B x) ξ).ker)
    (held : V →L[ℝ] S →L[ℝ] N) (β : J → StrongDual ℝ V) (mask : J → ℝ)
    (inj : E →L[ℝ] N) (vel : J → E) (k : V) :
    let ell := metricRowCoefficient metric (B x) (mixedStressCovector j ξ b)
    let err := fderiv ℝ B x - held - residualShapeDerivative j β mask inj vel
    let f := -ξ ((fderiv ℝ (fun y => contractionKernelCovectorEval (j (q y))) x k) b)
    let lead := ell (held k (q x)) +
      ∑ l, (mask l * ell (inj (vel l)) * materialStressForm j (q x) (β l) (β l)) * β l k
    f - lead = ell (err k (q x)) ∧ |f - lead| ≤ ‖ell‖ * (‖err‖ * ‖k‖ * ‖q x‖) := by
  let ell := metricRowCoefficient metric (B x) (mixedStressCovector j ξ b)
  let res := residualShapeDerivative j β mask inj vel
  let err := fderiv ℝ B x - held - res
  have h := metricRowCoefficient_mixedStress_derivative j B q hB hq hker hC metric hmetric ξ b hb k
  have hres := residualShapeDerivative_read j β mask inj vel ell k (q x)
  have heq : ell (fderiv ℝ B x k (q x)) - (ell (held k (q x)) + ell (res k (q x))) =
      ell (err k (q x)) := by
    simp [err,sub_sub]
  dsimp only
  rw [h,← hres,heq]
  refine ⟨rfl,?_⟩
  change |ell (err k (q x))| ≤ ‖ell‖ * (‖err‖ * ‖k‖ * ‖q x‖)
  rw [← Real.norm_eq_abs]
  exact (ell.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
    (((err k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (err.le_opNorm _) (norm_nonneg _)))
    (norm_nonneg _)

/-- The mixed-stress position from the actual material basis is exactly
the position table whose transpose was used in the four-slot submersion. -/
theorem materialShapeTables_position_eq_markedPosition {I : Type*}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N)
    (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (ξ b : StrongDual ℝ V)
    (rows : I → StrongDual ℝ C.ker) :
    (materialShapeTables j metric C dC e ξ b rows).1 =
      markedPositionTable (materialCovectorBasis e)
        (fun k => materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (rows k) : S)) b := by
  apply Matrix.ext
  intro i k
  change (e.coord i) _ = (e.dualBasis i) _
  rw [Basis.dualBasis_apply] <;> rfl

/-- The full covector matrix for the shape jet differs from the
held-plus-residual sphere matrix by the reading of the actual operator
difference at those same stresses and right vector, entry by entry. -/
theorem materialShapeTables_covector_eq_held_cubic_error {I : Type*}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N)
    (dC held : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (ξ b : StrongDual ℝ V)
    (rows : I → StrongDual ℝ C.ker) (β : J → StrongDual ℝ V) (mask : J → ℝ)
    (inj : E →L[ℝ] N) (vel : J → E) :
    let Q := fun k => materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (rows k) : S)
    let ell := metricRowCoefficient metric C (mixedStressCovector j ξ b)
    let err := dC - held - residualShapeDerivative j β mask inj vel
    (materialShapeTables j metric C dC e ξ b rows).2 =
      (materialShapeTables j metric C held e ξ b rows).2 +
      residualCovectorTable (materialCovectorBasis e) Q β mask (ell.comp inj).toLinearMap vel +
      (materialShapeTables j metric C err e ξ b rows).2 := by
  let ell := metricRowCoefficient metric C (mixedStressCovector j ξ b)
  apply Matrix.ext
  intro i k
  let q : S := (InnerProductSpace.toDual ℝ C.ker).symm (rows k)
  let res := residualShapeDerivative j β mask inj vel
  change ell (dC (e i) q) = ell (held (e i) q) +
    (∑ l, (mask l * ell (inj (vel l)) * materialStressForm j q (β l) (β l)) *
      (materialCovectorBasis e).repr (β l) i) + ell ((dC - held - res) (e i) q)
  simp only [materialCovectorBasis_repr]
  rw [← residualShapeDerivative_read j β mask inj vel ell (e i) q]
  simp [res]
  <;> abel


/-- At the leading shape derivative itself the full remainder is exactly
zero. This identifies its covectors with the true held-plus-cubic arrays. -/
theorem materialShapeTables_leading_covector {I : Type*}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N)
    (held : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (ξ b : StrongDual ℝ V)
    (rows : I → StrongDual ℝ C.ker) (β : J → StrongDual ℝ V) (mask : J → ℝ)
    (inj : E →L[ℝ] N) (vel : J → E) :
    let Q := fun k => materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (rows k) : S)
    let ell := metricRowCoefficient metric C (mixedStressCovector j ξ b)
    (materialShapeTables j metric C (held + residualShapeDerivative j β mask inj vel) e ξ b rows).2 =
      (materialShapeTables j metric C held e ξ b rows).2 +
      residualCovectorTable (materialCovectorBasis e) Q β mask (ell.comp inj).toLinearMap vel := by
  let Z := residualShapeDerivative j β mask inj vel
  have h := materialShapeTables_covector_eq_held_cubic_error j metric C (held+Z) held e ξ b rows β mask inj vel
  have hz : held+Z-held-Z = 0 := by abel
  have hzero : (materialShapeTables j metric C 0 e ξ b rows).2 = 0 := by
    apply Matrix.ext
    intro i k
    simp [materialShapeTables]
  dsimp only at h ⊢
  simpa only [show held+Z-held-residualShapeDerivative j β mask inj vel = 0 from hz,hzero,add_zero] using h

/-- The four real sphere contractions at the very parameter p recover
the physical symplectic and Hermitian readings of its leading operator.
The weak reading is the actual full metric row coefficient restricted
to the residual normal slot, and the two held masters stay in dHeld. -/
theorem sphere_contractions_eq_leading_material_readings {G : Type*} [Fintype G] [Fintype κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N)
    (e : Basis ι ℝ V) (ξ : G → StrongDual ℝ V) (b : G → Fin 2 → StrongDual ℝ V)
    (rows : G → κ → StrongDual ℝ C.ker) (β : J → StrongDual ℝ V) (mask : J → ℝ)
    (inj : E →L[ℝ] N) (dHeld : (J → E) → V →L[ℝ] S →L[ℝ] N)
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (R : J → ℝ)
    (x dx : J → EuclideanSpace ℝ (Fin 4)) (p : CubicSphereParameters A) (g : G) :
    let Q := fun g k => materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (rows g k) : S)
    let Λ := fun i : G × Fin 2 =>
      ((metricRowCoefficient metric C (mixedStressCovector j (ξ i.1) (b i.1 i.2))).comp inj).toLinearMap
    let held := fun val (i : G × Fin 2) =>
      (materialShapeTables j metric C (dHeld val) e (ξ i.1) (b i.1 i.2) (rows i.1)).2
    let obs := physicalCubicObservation (materialCovectorBasis e) Q b β mask Λ A R x dx held
    let val := fun k => fourSlotReading (x k) (cubicSphereFamily A R p k)
    let vel := fun k => fourSlotReading (dx k) (cubicSphereFamily A R p k)
    let lead := dHeld val + residualShapeDerivative j β mask inj vel
    let tab := fun ν => materialShapeTables j metric C lead e (ξ g) (b g ν) (rows g)
    let X := columnsOfRealImag (tab 0).1 (tab 1).1
    let F := columnsOfRealImag (tab 0).2 (tab 1).2
    contractionReadings (fun ν μ => (obs p).2 (g,μ) ν) = (phaseCompatibilityMatrix X F,phaseRowGram X F) := by
  intro Q Λ held obs val vel lead tab X F
  rw [← contractionReadings_physical (tab 0).1 (tab 1).1 (tab 0).2 (tab 1).2]
  apply congrArg contractionReadings
  have h (ν μ : Fin 2) : (obs p).2 (g,μ) ν = (tab ν).1.transpose * (tab μ).2 := by
    change (markedPositionTable (materialCovectorBasis e) (Q g) (b g ν)).transpose *
      (held val (g,μ) + residualCovectorTable (materialCovectorBasis e) (Q g) β mask (Λ (g,μ)) vel) = _
    rw [materialShapeTables_position_eq_markedPosition j metric C lead e (ξ g) (b g ν) (rows g),
      materialShapeTables_leading_covector j metric C (dHeld val) e (ξ g) (b g μ) (rows g) β mask inj vel]
  funext ν μ
  fin_cases ν <;> fin_cases μ <;> exact h _ _

/-- The two finite determinants elected on the four-slot sphere, expressed
on the physical complex columns. -/
def HasPhysicalCubicMinors (X F : Matrix ι (Fin 96) ℂ) : Prop :=
  let Ω := phaseCompatibilityMatrix X F
  let T := phaseRowGram X F
  (T.map Complex.re).det ≠ 0 ∧ (physicalEvaluationMinor (Ω,T)).det ≠ 0

theorem isOpen_physical_cubic_minors :
    IsOpen {z : Matrix ι (Fin 96) ℂ × Matrix ι (Fin 96) ℂ | HasPhysicalCubicMinors z.1 z.2} := by
  let Ω := fun z : Matrix ι (Fin 96) ℂ × Matrix ι (Fin 96) ℂ => phaseCompatibilityMatrix z.1 z.2
  let T := fun z : Matrix ι (Fin 96) ℂ × Matrix ι (Fin 96) ℂ => phaseRowGram z.1 z.2
  have hΩ : Continuous Ω := (continuous_fst.matrix_transpose.matrix_mul continuous_snd).sub
    (continuous_snd.matrix_transpose.matrix_mul continuous_fst)
  have hT : Continuous T := by
    change Continuous (fun z : Matrix ι (Fin 96) ℂ × Matrix ι (Fin 96) ℂ =>
      (2 * Complex.I)⁻¹ • (z.1ᴴ * z.2 - z.2ᴴ * z.1))
    exact (continuous_const (y := (2 * Complex.I)⁻¹)).smul
      ((continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).sub
        (continuous_snd.matrix_conjTranspose.matrix_mul continuous_fst))
  have hminor : Continuous (fun z => physicalEvaluationMinor (Ω z,T z)) := by
    apply continuous_matrix
    intro i k
    fin_cases i
    · exact Complex.continuous_re.comp (hΩ.matrix_elem _ _)
    · exact Complex.continuous_im.comp (hΩ.matrix_elem _ _)
    · exact Complex.continuous_im.comp (hT.matrix_elem _ _)
  exact (isOpen_ne_fun (hT.matrix_map Complex.continuous_re).matrix_det continuous_const).inter
    (isOpen_ne_fun hminor.matrix_det continuous_const)

theorem HasPhysicalCubicMinors.election_inputs {X F : Matrix ι (Fin 96) ℂ}
    (h : HasPhysicalCubicMinors X F) :
    9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
      ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i a) := by
  have hx : columnsOfRealImag (X.map Complex.re) (X.map Complex.im) = X := rfl
  have hf : columnsOfRealImag (F.map Complex.re) (F.map Complex.im) = F := rfl
  have h' := physical_compatibility_of_contraction_minors (X.map Complex.re) (X.map Complex.im)
    (F.map Complex.re) (F.map Complex.im) (by rw [contractionReadings_physical,hx,hf]; exact h)
  simpa only [hx,hf] using h'

theorem continuous_columns_real_imag {Y I K : Type*} [TopologicalSpace Y]
    (A B : Y → Matrix I K ℝ) (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun y => columnsOfRealImag (A y) (B y)) := by
  apply continuous_matrix
  intro i k
  have h : Continuous (fun y => ((A y i k : ℝ) : ℂ) + ((B y i k : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.continuous.comp (hA.matrix_elem i k)).add
      ((Complex.ofRealCLM.continuous.comp (hB.matrix_elem i k)).mul continuous_const)
  convert h using 1
  funext y
  apply Complex.ext <;> simp [columnsOfRealImag,Complex.mul_re,Complex.mul_im]

/-- Closeness of the *actual material derivative* to an elected held
and residual shape derivative is sufficient in operator norm. The same
angular label, right directions, shape operator and metric row coefficient
are used to open the nearby actual jet and solve its finite Gaussian.
The allowed gap is proved from the two genuine finite determinants. -/
theorem exists_opened_phase_shape_derivative_reserve
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (e : Basis ι ℝ V) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (ξ₀ : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V) (σ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C ξ₀ ξ₀ σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ₀)).comp
      ((mixedStressRieszPencil j C).comp D))) (b₁ b₂ : (mixedStressRieszPencil j C ξ₀).ker)
    (target : Basis (Fin 96) ℝ (mixedStressRieszPencil j C ξ₀).rangeᗮ)
    (held : V →L[ℝ] S →L[ℝ] N) (β : J → StrongDual ℝ V) (mask : J → ℝ)
    (inj : E →L[ℝ] N) (vel : J → E)
    (hminor :
      let red := (mixedStressRieszPencil j C ξ₀).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let lead := held + residualShapeDerivative j β mask inj vel
      let A := materialShapeTables j metric C lead e ξ₀ b₁ row
      let B := materialShapeTables j metric C lead e ξ₀ b₂ row
      HasPhysicalCubicMinors (columnsOfRealImag A.1 B.1) (columnsOfRealImag A.2 B.2)) :
    ∃ η : ℝ, 0 < η ∧ ∀ dC : V →L[ℝ] S →L[ℝ] N,
      ‖dC - (held + residualShapeDerivative j β mask inj vel)‖ < η → ∀ δ : ℝ, 0 < δ →
      ∃ d : (mixedStressRieszPencil j C ξ₀).ker, (d = b₂ ∨ d = -b₂) ∧
        SignedOpenedPhysicalPhaseAt j metric C dC e ξ₀ D σ s ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] δ := by
  let lead := held + residualShapeDerivative j β mask inj vel
  let red := (mixedStressRieszPencil j C ξ₀).rangeᗮ.orthogonalProjectionOnto
  let row := fun k => (target.coord k).toContinuousLinearMap.comp red
  let tab := fun (dC : V →L[ℝ] S →L[ℝ] N) (b : StrongDual ℝ V) =>
    materialShapeTables j metric C dC e ξ₀ b row
  let X := columnsOfRealImag (tab lead b₁).1 (tab lead b₂).1
  let F := fun dC => columnsOfRealImag (tab dC b₁).2 (tab dC b₂).2
  have htab (b : StrongDual ℝ V) : Continuous (fun dC => (tab dC b).2) := by
    apply continuous_matrix
    intro i k
    let q := ((InnerProductSpace.toDual ℝ C.ker).symm (row k) : S)
    let ell := metricRowCoefficient metric C (mixedStressCovector j ξ₀ b)
    change Continuous (fun dC : V →L[ℝ] S →L[ℝ] N => ell (dC (e i) q))
    exact ell.continuous.comp ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
  have hF : Continuous F := continuous_columns_real_imag _ _ (htab b₁) (htab b₂)
  let good := {dC : V →L[ℝ] S →L[ℝ] N | HasPhysicalCubicMinors X (F dC)}
  have hopen : IsOpen good := isOpen_physical_cubic_minors.preimage (continuous_const.prodMk hF)
  have hmem : lead ∈ good := hminor
  have hnear : ∃ η > (0 : ℝ), Metric.ball lead η ⊆ good :=
    Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  obtain ⟨η,hη,hball⟩ := hnear
  refine ⟨η,hη,?_⟩
  intro dC hclose δ hδ
  have hin : dist dC lead < η := calc
    dist dC lead = ‖dC - lead‖ := _root_.dist_eq_norm dC lead
    _ < η := hclose
  have hgood : HasPhysicalCubicMinors X (F dC) := hball (Metric.mem_ball.mpr hin)
  exact exists_opened_material_phase_of_rank_and_readings j metric C dC e hC hdim ξ₀ D σ s hsign hn
    b₁ b₂ target hgood.election_inputs hδ

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.physical_derivative_held_cubic_remainder
#print axioms CriticalEmbedding.SignedPencils.P04.materialShapeTables_covector_eq_held_cubic_error
#print axioms CriticalEmbedding.SignedPencils.P04.exists_opened_phase_shape_derivative_reserve

#print axioms CriticalEmbedding.SignedPencils.P04.sphere_contractions_eq_leading_material_readings
