import CriticalEmbedding.SignedPencils.P04.InstalledCubicVelocityElection
import CriticalEmbedding.SignedPencils.P04.StructuredCubicSubmersion

/-! # The derivative with respect to the actual residual slot velocities

With the original values frozen, the entire physical structured target is
affine in the native normal velocities. The full metric row lifts are the
installed weak readings. Their simultaneous independence, the individual
cubic spans and the real structured section prove surjectivity of this
affine map. Its formula holds at every velocity.
-/
noncomputable section
open Set Filter Topology Module Submodule Matrix GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress CriticalEmbedding.ThirdBatch06 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.SignedPencils.P04

private def groupStructuredReading (G : Type*) [Fintype G] :
    (G × Fin 2 → Fin 2 → CubicRankMatrix) →L[ℝ] (G → CubicStructuredTarget) :=
  (ContinuousLinearMap.snd ℝ ℝ (G → CubicStructuredTarget)).comp
    ((cubicValueAndStructured ℝ G).comp (ContinuousLinearMap.inr ℝ ℝ _))

private theorem groupStructuredReading_onto (G : Type*) [Fintype G] :
    Function.Surjective (groupStructuredReading G) := by
  intro f
  choose R hR using fun g => cubicStructuredReading_surjective (f g)
  exact ⟨fun i ν => R i.1 ν i.2,funext hR⟩

variable {n : ℕ} {X S F Y I ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
  {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
  {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)
  [Fintype ι] [DecidableEq ι] [Fintype I] {hC : Function.Surjective C}
  {σ : C.ker} {sign : ℝ} {sheet : Set (StrongDual ℝ X)} {β : I → StrongDual ℝ X} {mask : I → ℝ}

def installedVelocityTarget (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ X)
    (f : InstalledGroupFrames a hC σ sign sheet β mask) (held : X →L[ℝ] S →L[ℝ] F) (vel : I → Y)
    (g : Fin (installedGroupCount n)) : CubicStructuredTarget :=
  let dC := held + residualShapeDerivative j β mask (installedResidualInclusion a) vel
  let tab := fun ν => materialShapeTables j metric C dC e (f.mark g).u (installedCubicRight a f g ν) (installedCubicRows a f g)
  physicalCubicTarget (columnsOfRealImag (tab 0).1 (tab 1).1) (columnsOfRealImag (tab 0).2 (tab 1).2)

theorem installedVelocityTarget_affine_onto (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ X) (hrows : a.heldTensorEntries)
    (f : InstalledGroupFrames a hC σ sign sheet β mask) (held : X →L[ℝ] S →L[ℝ] F) :
    ∃ L : (I → Y) →L[ℝ] (Fin (installedGroupCount n) → CubicStructuredTarget), Function.Surjective L ∧
      ∀ vel, installedVelocityTarget a metric e f held vel = installedVelocityTarget a metric e f held 0 + L vel := by
  classical
  let G := Fin (installedGroupCount n)
  let W := measuredHeldForms b B
  let C₀ := measuredHeldResidual b B (R.domRestrict B.ker)
  let right := installedCubicRight a f
  let v := fun (g : G) (ν : Fin 2) => (right g ν : StrongDual ℝ X)
  let row := installedCubicRows a f
  let u := fun g : G => (f.mark g).u
  let Q := fun g k => materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (row g k) : S)
  let Λ := fun s : G × Fin 2 => weakReading W C₀ (a.group_surjective hC) (u s.1) (right s.1 s.2)
  let col := fun g i => mask i • markedCubicColumn (Q g) (v g) (β i)
  let O := maskedCubicReadings Λ col
  have hQ (g : G) : Q g = fun k => physicalStressBilinear j C (a.groupKernel.symm ((f.mark g).leftVector k)) := by
    funext k
    change materialStressForm j ((InnerProductSpace.toDual ℝ C.ker).symm (installedCubicRows a f g k) : S) = _
    rw [installedCubicRows_stress]
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; rfl
  have hspan (g : G) : span ℝ (range (col g)) = ⊤ := by
    unfold col
    rw [hQ]
    exact f.cubic g
  have ho : Function.Surjective O := maskedCubicReadings_surjective Λ f.weak_independent col hspan
  let A := fun g ν => markedPositionTable (materialCovectorBasis e) (Q g) (v g ν)
  let H := fun g μ => (materialShapeTables j metric C held e (u g) (v g μ) (row g)).2
  let fixed := fun (s : G × Fin 2) ν => (A s.1 ν).transpose * H s.1 s.2
  let inj := installedResidualInclusion a
  let tab := fun vel g ν => materialShapeTables j metric C (held + residualShapeDerivative j β mask inj vel)
    e (u g) (v g ν) (row g)
  have hread (vel : I → Y) (g : G) (μ ν : Fin 2) :
      (tab vel g ν).1.transpose * (tab vel g μ).2 = fixed (g,μ) ν + O vel (g,μ) ν := by
    have hpos := materialShapeTables_position_eq_markedPosition j metric C
      (held + residualShapeDerivative j β mask inj vel) e (u g) (v g ν) (row g)
    have hf := materialShapeTables_leading_covector j metric C held e (u g) (v g μ) (row g) β mask inj vel
    have he := installed_metric_weak_reading a metric hm hC hrows (u g) (right g μ)
    change (tab vel g μ).2 = H g μ + residualCovectorTable (materialCovectorBasis e)
      (Q g) β mask ((metricRowCoefficient metric C (mixedStressCovector j (u g) (v g μ))).comp inj).toLinearMap vel at hf
    rw [he] at hf
    change (tab vel g ν).1 = A g ν at hpos
    rw [hpos,hf,Matrix.mul_add,transpose_mul_residualCovectorTable]
    have hO : O vel (g,μ) = ∑ i : I, Λ (g,μ) (vel i) • col g i := by
      change (∑ i : I, (((Λ (g,μ)).toContinuousLinearMap).comp (ContinuousLinearMap.proj i)).smulRight (col g i)) vel = _
      rw [ContinuousLinearMap.sum_apply] <;> rfl
    rw [hO]
  have heq (vel : I → Y) : installedVelocityTarget a metric e f held vel = groupStructuredReading G (fixed + O vel) := by
    funext g
    symm
    apply cubicStructuredReading_physical
    rw [← contractionReadings_physical (tab vel g 0).1 (tab vel g 1).1 (tab vel g 0).2 (tab vel g 1).2]
    apply congrArg contractionReadings
    funext ν μ
    fin_cases ν <;> fin_cases μ <;> exact (hread vel g _ _).symm
  refine ⟨(groupStructuredReading G).comp O,(groupStructuredReading_onto G).comp ho,?_⟩
  intro vel
  rw [heq vel,heq 0,map_zero,add_zero,map_add]
  rfl

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.installedVelocityTarget_affine_onto
