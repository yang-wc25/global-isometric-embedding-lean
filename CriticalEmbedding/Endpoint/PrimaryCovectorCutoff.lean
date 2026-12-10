import CriticalEmbedding.Endpoint.PrimaryGaussianTransport
import CriticalEmbedding.Endpoint.GaussianGrowingTail
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-!
# Cut the primary covector before its physical normal reconstruction

The derivative of the cutoff contributes a normal displacement.  This
file computes that displacement with the same divided shape row and
Riesz inverse as the uncut primary.  Its support is in the transition
region of the actual cutoff.  An outer placement cutoff equal to one
on the inner support preserves the whole reconstructed field.
-/

noncomputable section
open Set Filter Function Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Phase1

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance pccChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance pccChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))
variable {n k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "N" => E k
local notation "Pos" => {d : ℝ // 0 < d}

/-- The genuine symmetric product of the differentiated cutoff and the
covector representative.  The factor one half agrees with sym ∇c. -/
def cutoffSymmetricProduct : StrongDual ℝ X →L[ℝ] X →L[ℝ] ChartForm X :=
  (LinearMap.mk₂ ℝ
    (fun (l : StrongDual ℝ X) (c : X) =>
      (1/2:ℝ) • (l.smulRight (innerSL ℝ c) + (innerSL ℝ c).smulRight l))
    (by
      intro l r c
      ext u v
      change (1/2:ℝ)*((l+r) u*inner ℝ c v+inner ℝ c u*(l+r) v) =
        (1/2:ℝ)*(l u*inner ℝ c v+inner ℝ c u*l v)+
          (1/2:ℝ)*(r u*inner ℝ c v+inner ℝ c u*r v)
      simp only [ContinuousLinearMap.add_apply]
      ring)
    (by
      intro a l c
      ext u v
      change (1/2:ℝ)*((a • l) u*inner ℝ c v+inner ℝ c u*(a • l) v) =
        a*((1/2:ℝ)*(l u*inner ℝ c v+inner ℝ c u*l v))
      simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring)
    (by
      intro l c d
      ext u v
      change (1/2:ℝ)*(l u*inner ℝ (c+d) v+inner ℝ (c+d) u*l v) =
        (1/2:ℝ)*(l u*inner ℝ c v+inner ℝ c u*l v)+
          (1/2:ℝ)*(l u*inner ℝ d v+inner ℝ d u*l v)
      simp only [inner_add_left]
      ring)
    (by
      intro a l c
      ext u v
      change (1/2:ℝ)*(l u*inner ℝ (a • c) v+inner ℝ (a • c) u*l v) =
        a*((1/2:ℝ)*(l u*inner ℝ c v+inner ℝ c u*l v))
      simp only [real_inner_smul_left]
      ring)).toContinuousBilinearMap

theorem cutoffSymmetricProduct_apply (l : StrongDual ℝ X) (c u v : X) :
    cutoffSymmetricProduct l c u v =
      (1/2:ℝ)*(l u*inner ℝ c v+inner ℝ c u*l v) := rfl

theorem cutoffSymmetricProduct_norm : ‖cutoffSymmetricProduct (n:=n)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro l
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro c
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let T := ‖l‖*‖c‖*‖u‖*‖v‖
  have first : ‖l u*inner ℝ c v‖ ≤ T := by
    rw [norm_mul]
    exact (mul_le_mul (l.le_opNorm u) (norm_inner_le_norm c v)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [T]; ring)
  have second : ‖inner ℝ c u*l v‖ ≤ T := by
    rw [norm_mul]
    exact (mul_le_mul (norm_inner_le_norm c u) (l.le_opNorm v)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [T]; ring)
  change ‖(1/2:ℝ)*(l u*inner ℝ c v+inner ℝ c u*l v)‖ ≤ 1*‖l‖*‖c‖*‖u‖*‖v‖
  calc
    _ = (1/2:ℝ)*‖l u*inner ℝ c v+inner ℝ c u*l v‖ := by rw [norm_mul]; norm_num
    _ ≤ (1/2:ℝ)*(T+T) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add first second)) (by norm_num)
    _ = _ := by dsimp [T]; ring

theorem cutoffSymmetricProduct_bound (l : StrongDual ℝ X) (c : X) :
    ‖cutoffSymmetricProduct l c‖ ≤ ‖l‖*‖c‖ := by
  apply ((cutoffSymmetricProduct l).le_opNorm c).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg c)
  exact (cutoffSymmetricProduct.le_opNorm l).trans
    ((mul_le_mul_of_nonneg_right cutoffSymmetricProduct_norm (norm_nonneg l)).trans_eq (one_mul _))

/-- The commutator in the original stress dual.  It has no Christoffel
term: that term scales pointwise with the uncut covector. -/
def cutoffStress (j : S ≃ₗ[ℝ] SymmetricSquare X) (χ : X → ℝ) (C : X → X)
    (z : X) : StrongDual ℝ S :=
  integerFeedbackStressRead j (cutoffSymmetricProduct (fderiv ℝ χ z) (C z))

theorem cutoffStress_bound (j : S ≃ₗ[ℝ] SymmetricSquare X) (χ : X → ℝ) (C : X → X) (z : X) :
    ‖cutoffStress j χ C z‖ ≤ ‖integerFeedbackStressRead j‖*‖fderiv ℝ χ z‖*‖C z‖ := by
  exact ((integerFeedbackStressRead j).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (cutoffSymmetricProduct_bound _ _) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)

/-- Product rule for the actual Levi-Civita tensor of G, before any
kernel restriction, division, or normal inverse is taken. -/
theorem packetLeviCivita_cutoff (G : X → Y) (χ : X → ℝ) (C : X → X) {z : X}
    (hc : DifferentiableAt ℝ χ z) (hC : DifferentiableAt ℝ C z) :
    packetLeviCivitaForm G (fun x => χ x • C x) z =
      χ z • packetLeviCivitaForm G C z +
        (2:ℝ) • cutoffSymmetricProduct (fderiv ℝ χ z) (C z) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let A := fderiv ℝ G z
  let H := fderiv ℝ (fderiv ℝ G) z
  change inner ℝ (fderiv ℝ (fun x => χ x • C x) z u) v+
      inner ℝ (fderiv ℝ (fun x => χ x • C x) z v) u-
      2*inner ℝ ((A.adjoint.comp A).inverse (A.adjoint (H u v))) (χ z • C z) =
    χ z*(inner ℝ (fderiv ℝ C z u) v+inner ℝ (fderiv ℝ C z v) u-
      2*inner ℝ ((A.adjoint.comp A).inverse (A.adjoint (H u v))) (C z))+
        2*((1/2:ℝ)*(fderiv ℝ χ z u*inner ℝ (C z) v+inner ℝ (C z) u*fderiv ℝ χ z v))
  rw [fderiv_fun_smul hc hC]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

theorem homogeneousStress_cutoff (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (χ : X → ℝ) (C : X → X) {z : X}
    (hc : DifferentiableAt ℝ χ z) (hC : DifferentiableAt ℝ C z) :
    homogeneousStress j G (fun x => χ x • C x) z =
      χ z • homogeneousStress j G C z + cutoffStress j χ C z := by
  rw [homogeneousStress,packetLeviCivita_cutoff G χ C hc hC,map_add,map_smul,map_smul]
  change (1/2:ℝ) • (χ z • integerFeedbackStressRead j (packetLeviCivitaForm G C z)+
    (2:ℝ) • cutoffStress j χ C z) = _
  unfold homogeneousStress
  module

def cutoffNormalCorrection (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (χ : X → ℝ) (C : X → X) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (z : X) : Y :=
  frame z (strength z ((InnerProductSpace.toDual ℝ N).symm
    (metricRowCoefficient (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
      (physicalMaterialShapeRow j μ G frame strength z) (cutoffStress j χ C z))))

/-- Both normal coefficients use the same row inverse at the same
material point.  The extra coefficient is exactly sym(dχ ⊗ c). -/
theorem reconstructedCoefficient_cutoff (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (χ : X → ℝ) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {z : X}
    (hc : DifferentiableAt ℝ χ z) (hC : DifferentiableAt ℝ C z) :
    reconstructedCoefficient j μ G (fun x => χ x • C x) frame strength z =
      χ z • reconstructedCoefficient j μ G C frame strength z+
        metricRowCoefficient (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
          (physicalMaterialShapeRow j μ G frame strength z) (cutoffStress j χ C z) := by
  unfold reconstructedCoefficient
  rw [homogeneousStress_cutoff j G χ C hc hC]
  ext v
  rfl

/-- The position is reconstructed after cutting the covector.  Cutting
an already reconstructed position omits the displayed normal term. -/
theorem reconstructedPosition_cutoff (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (χ : X → ℝ) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {z : X}
    (hc : DifferentiableAt ℝ χ z) (hC : DifferentiableAt ℝ C z) :
    reconstructedPosition j μ G (fun x => χ x • C x) frame strength z =
      χ z • reconstructedPosition j μ G C frame strength z+
        cutoffNormalCorrection j μ G χ C frame strength z := by
  unfold reconstructedPosition
  rw [reconstructedCoefficient_cutoff j μ G χ C frame strength hc hC]
  simp only [map_add,map_smul,smul_smul]
  unfold cutoffNormalCorrection
  module

/-- A numerical fee from the actual physical shape floor, with every
factor belonging to the original frame, strength and stress reader. -/
theorem cutoffNormalCorrection_bound (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ α : ℝ) (G : X → Y) (χ : X → ℝ) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {Ω : Set X}
    (source : PhysicalShapeRowSource μ α G frame strength Ω) {z : X} (hz : z ∈ Ω) :
    ‖cutoffNormalCorrection j μ G χ C frame strength z‖ ≤
      ‖frame z‖*‖strength z‖*(physicalShapeRieszPrice j/α)*
        (‖integerFeedbackStressRead j‖*‖fderiv ℝ χ z‖*‖C z‖) := by
  let B := physicalMaterialShapeRow j μ G frame strength z
  let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B
  let T := cutoffStress j χ C z
  have inverse : ‖R‖ ≤ physicalShapeRieszPrice j/α :=
    (source.riesz_inverse hz (physicalMaterialShapeRow_read j μ G frame strength
      (source.regular z hz))).2.2
  have inverseNonnegative : 0 ≤ physicalShapeRieszPrice j/α := (norm_nonneg R).trans inverse
  have raw : ‖metricRowCoefficient (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B T‖ ≤
      (physicalShapeRieszPrice j/α)*(‖integerFeedbackStressRead j‖*‖fderiv ℝ χ z‖*‖C z‖) := by
    apply (T.opNorm_comp_le R).trans
    exact (mul_le_mul (cutoffStress_bound j χ C z) inverse (norm_nonneg _) (by positivity)).trans_eq
      (mul_comm _ _)
  change ‖frame z (strength z ((InnerProductSpace.toDual ℝ N).symm
    (metricRowCoefficient (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B T)))‖ ≤ _
  apply ((frame z).le_opNorm _).trans
  have second := (strength z).le_opNorm ((InnerProductSpace.toDual ℝ N).symm
    (metricRowCoefficient (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B T))
  rw [(InnerProductSpace.toDual ℝ N).symm.norm_map] at second
  apply (mul_le_mul_of_nonneg_left second (norm_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left raw (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

section Locality

theorem homogeneousStress_congr_germ (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) {C «D» : X → X} {z : X} (same : C =ᶠ[𝓝 z] «D») :
    homogeneousStress j G C z = homogeneousStress j G «D» z := by
  have forms : packetLeviCivitaForm G C z = packetLeviCivitaForm G «D» z := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change inner ℝ (fderiv ℝ C z u) v+inner ℝ (fderiv ℝ C z v) u-
      2*inner ℝ _ (C z) = inner ℝ (fderiv ℝ «D» z u) v+inner ℝ (fderiv ℝ «D» z v) u-2*inner ℝ _ («D» z)
    rw [same.fderiv_eq,same.eq_of_nhds]
  unfold homogeneousStress
  rw [forms]

theorem reconstructedPosition_congr_germ (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) {C «D» : X → X}
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {z : X}
    (same : C =ᶠ[𝓝 z] «D») :
    reconstructedPosition j μ G C frame strength z = reconstructedPosition j μ G «D» frame strength z := by
  unfold reconstructedPosition reconstructedCoefficient
  rw [homogeneousStress_congr_germ j G same,same.eq_of_nhds]

theorem reconstructedPosition_zero (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) (z : X) :
    reconstructedPosition j μ G (fun _ => 0) frame strength z = 0 := by
  have form : packetLeviCivitaForm G (fun _ : X => 0) z = 0 := by
    ext u v
    change inner ℝ (fderiv ℝ (fun _ : X => (0:X)) z u) v+
      inner ℝ (fderiv ℝ (fun _ : X => (0:X)) z v) u-2*inner ℝ _ (0:X) = 0
    simp
  simp [reconstructedPosition,reconstructedCoefficient,homogeneousStress,form,metricRowCoefficient]

theorem reconstructedPosition_eqOn (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (C «D» : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {U : Set X}
    (op : IsOpen U) (same : EqOn C «D» U) :
    EqOn (reconstructedPosition j μ G C frame strength) (reconstructedPosition j μ G «D» frame strength) U :=
  fun z hz => reconstructedPosition_congr_germ j μ G frame strength
    (same.eventuallyEq_of_mem (op.mem_nhds hz))

/-- All spatial derivatives of the reconstruction agree where the
covectors agree on an open set, with the moving inverse retained. -/
theorem reconstructedPosition_jet_eqOn (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (C «D» : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {U : Set X}
    (op : IsOpen U) (same : EqOn C «D» U) (r : ℕ) {z : X} (hz : z ∈ U) :
    iteratedFDeriv ℝ r (reconstructedPosition j μ G C frame strength) z =
      iteratedFDeriv ℝ r (reconstructedPosition j μ G «D» frame strength) z :=
  (((reconstructedPosition_eqOn j μ G C «D» frame strength op same).eventuallyEq_of_mem
    (op.mem_nhds hz)).iteratedFDeriv ℝ r).eq_of_nhds

/-- The entire reconstructed position, including the normal cutoff
term, has support in the same inner cutoff.  No division by χ occurs. -/
theorem reconstructedPosition_cutoff_support (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (χ : X → ℝ) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) :
    tsupport (reconstructedPosition j μ G (fun z => χ z • C z) frame strength) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra outside
  have «near» := notMem_tsupport_iff_eventuallyEq.mp outside
  have zero : (fun x => χ x • C x) =ᶠ[𝓝 z] fun _ => (0:X) :=
    «near».mono (fun x hx => by change χ x = 0 at hx; change χ x • C x = 0; rw [hx,zero_smul])
  exact hz ((reconstructedPosition_congr_germ j μ G frame strength zero).trans
    (reconstructedPosition_zero j μ G frame strength z))

theorem reconstructedPosition_outer_plateau (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (χ η : X → ℝ) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    (plateau : ∀ z ∈ tsupport χ, η z = 1) :
    (fun z => η z • reconstructedPosition j μ G (fun x => χ x • C x) frame strength z) =
      reconstructedPosition j μ G (fun x => χ x • C x) frame strength := by
  funext z
  by_cases hz : z ∈ tsupport χ
  · rw [plateau z hz,one_smul]
  · have off : z ∉ tsupport (reconstructedPosition j μ G (fun x => χ x • C x) frame strength) :=
      fun h => hz (reconstructedPosition_cutoff_support j μ G χ C frame strength h)
    rw [image_eq_zero_of_notMem_tsupport off,smul_zero]

theorem cutoffStress_constant_germ (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (χ : X → ℝ) (C : X → X) {z : X} {a : ℝ} (constant : χ =ᶠ[𝓝 z] fun _ => a) :
    cutoffStress j χ C z = 0 := by
  simp only [cutoffStress,constant.fderiv_eq,fderiv_const_apply,map_zero,ContinuousLinearMap.zero_apply]

theorem cutoffNormalCorrection_constant_germ (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (χ : X → ℝ) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {z : X} {a : ℝ}
    (constant : χ =ᶠ[𝓝 z] fun _ => a) : cutoffNormalCorrection j μ G χ C frame strength z = 0 := by
  simp only [cutoffNormalCorrection,cutoffStress_constant_germ j χ C constant,
    metricRowCoefficient,ContinuousLinearMap.zero_comp,map_zero]

end Locality

section Prices

/-- Price the exact extra stress in every requested spatial order.
The derivative of χ is charged separately from the covector. -/
theorem cutoffStress_jet (j : S ≃ₗ[ℝ] SymmetricSquare X) (χ : X → ℝ) (C : X → X)
    (r : ℕ) (ell : Pos) (U Z : Set X) (op : IsOpen U) (inside : Z ⊆ U) (a b : ℝ)
    (derivative : ForcingJet r ell U Z (fderiv ℝ χ) a) (covector : ForcingJet r ell U Z C b) :
    ForcingJet r ell U Z (cutoffStress j χ C) (‖integerFeedbackStressRead j‖*((2:ℝ)^r*a*b)) :=
  ForcingJet.linear op inside (integerFeedbackStressRead j)
    (ForcingJet.bilinear op inside cutoffSymmetricProduct cutoffSymmetricProduct_norm derivative covector)

/-- Buying r+1 derivatives of the actual cutoff pays the one extra
derivative in the commutator.  The loss is the original 1/ell. -/
theorem cutoffStress_jet_of_cutoff (j : S ≃ₗ[ℝ] SymmetricSquare X) (χ : X → ℝ) (C : X → X)
    (r : ℕ) (ell : Pos) (U Z : Set X) (op : IsOpen U) (inside : Z ⊆ U) (a b : ℝ)
    (cut : ForcingJet (r+1) ell U Z χ a) (covector : ForcingJet r ell U Z C b) :
    ForcingJet r ell U Z (cutoffStress j χ C)
      (‖integerFeedbackStressRead j‖*((2:ℝ)^r*(a/(ell:ℝ))*b)) := by
  apply cutoffStress_jet j χ C r ell U Z op inside (a/(ell:ℝ)) b _ covector
  apply ForcingJet.derivative op cut.smooth (div_nonneg cut.budget.2.1 ell.property.le)
  intro h hh z hz
  apply (le_div_iff₀ ell.property).2
  have paid := cut.budget.2.2 (h+1) (by omega) z hz
  simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using paid

/-- The original kernel restriction commutes with the pointwise scalar
cutoff.  Only the explicitly priced stress commutator remains. -/
theorem cut_kernel_reading (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (χ : X → ℝ) (C : X → X) {z : X} (hc : DifferentiableAt ℝ χ z)
    (hC : DifferentiableAt ℝ C z) (q : S) :
    homogeneousStress j G (fun x => χ x • C x) z q =
      χ z*homogeneousStress j G C z q+cutoffStress j χ C z q := by
  rw [homogeneousStress_cutoff j G χ C hc hC]
  rfl

/-- The physical metric variation after cutting c.  This is the same
G, normal frame, strength and Riesz inverse as in the uncut solve. -/
theorem original_primary_metric_cutoff (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ α : ℝ) (nonzero : μ ≠ 0) (G : X → Y) (χ : X → ℝ) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {Ω : Set X}
    (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x ∈ Ω, Injective (fderiv ℝ G x))
    (hχ : ContDiffOn ℝ ∞ χ Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ z ∈ Ω, ∀ v : N,
      frame z (strength z v) ∈ (LinearMap.range (fderiv ℝ G z).toLinearMap)ᗮ) :
    let B := physicalMaterialShapeRow j μ G frame strength
    let R := fun x => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B x)
    let V := reconstructedPosition j μ G (fun x => χ x • C x) frame strength
    ContDiffOn ℝ ∞ V Ω ∧ ∀ x ∈ Ω, ∀ u v : X,
      let q := j.symm (symmetricSquareProduct X u v)
      let stress := q-R x (B x q)
      stress ∈ (B x).ker ∧
        HasDerivAt (fun a : ℝ => inducedMetric (I:=𝓘(ℝ,X)) (fun y => G y+a • V y) x
          ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm v))
          (2*μ*(χ x*homogeneousStress j G C x stress+cutoffStress j χ C x stress)) 0 := by
  intro B R V
  obtain ⟨smooth,variation⟩ := original_primary_metric_projection j μ α nonzero G
    (fun x => χ x • C x) frame strength op source imm (hχ.smul hC) hf hs normal
  refine ⟨smooth,?_⟩
  intro x hx u v q stress
  obtain ⟨kernel,derivative⟩ := variation x hx u v
  refine ⟨kernel,?_⟩
  rw [cut_kernel_reading j G χ C ((hχ.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((hC.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)) stress] at derivative
  exact derivative

end Prices

section GrowingSupport

/-- The normal correction vanishes on the whole inner plateau and
outside the original cutoff support, including neighborhoods of both. -/
theorem cutoffNormalCorrection_growing_support (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (χ : X → ℝ) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) (ρ : ℝ)
    (plateau : ∀ y : X, ‖y‖ < 1 → χ y = 1) :
    tsupport (cutoffNormalCorrection j μ G (fun y => χ (ρ • y)) C frame strength) ⊆
      (fun y : X => ρ • y) ⁻¹' tsupport χ ∩ {y : X | 1 ≤ ‖ρ • y‖} := by
  have cont : Continuous (fun y : X => ρ • y) := by fun_prop
  apply closure_minimal _ (((isClosed_tsupport χ).preimage cont).inter (isClosed_le continuous_const cont.norm))
  intro y active
  constructor
  · by_contra outside
    have «near» : (fun z : X => χ (ρ • z)) =ᶠ[𝓝 y] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp outside).comp_tendsto cont.continuousAt
    exact active (cutoffNormalCorrection_constant_germ j μ G _ C frame strength «near»)
  · by_contra small
    have hy : ‖ρ • y‖ < 1 := lt_of_not_ge small
    have inside : ∀ᶠ z : X in 𝓝 y, ‖ρ • z‖ < 1 :=
      cont.norm.continuousAt.eventually_lt continuousAt_const hy
    have «near» : (fun z : X => χ (ρ • z)) =ᶠ[𝓝 y] fun _ => 1 :=
      inside.mono (fun z hz => plateau _ hz)
    exact active (cutoffNormalCorrection_constant_germ j μ G _ C frame strength «near»)

/-- The normal synthesis is an actual bounded linear map in the stress
input.  The material point, frame, strengths and row inverse are fixed
only for this evaluation, and may all vary in the next theorem. -/
def normalSynthesisMap (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) (z : X) : StrongDual ℝ S →L[ℝ] Y :=
  let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    (physicalMaterialShapeRow j μ G frame strength z)
  let right := (ContinuousLinearMap.compL ℝ N S ℝ).flip R
  let sharp := (InnerProductSpace.toDual ℝ N).symm.toContinuousLinearEquiv.toContinuousLinearMap
  (frame z).comp ((strength z).comp (sharp.comp right))

theorem normalSynthesisMap_cutoff (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (χ : X → ℝ) (C : X → X) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) (z : X) :
    normalSynthesisMap j μ G frame strength z (cutoffStress j χ C z) =
      cutoffNormalCorrection j μ G χ C frame strength z := rfl

end GrowingSupport

section GaussianTail
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Mat" => (ℝ × P) × X

private theorem cutoff_growth_derivative {«D» V : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : «D» → V} (h : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨h.1.fderiv_right (by simp),?_⟩
  intro r
  obtain ⟨d,c,price⟩ := h.2 (r+1)
  exact ⟨d,c,fun x => (norm_iteratedFDeriv_fderiv (𝕜:=ℝ)).trans_le (price x)⟩

private def cutoffJointFirst (χ : X → ℝ) (t : Mat) : StrongDual ℝ X :=
  (fderiv ℝ (GaussianPrimary.growingCutoff (P:=P) χ) t).comp (ContinuousLinearMap.inr ℝ (ℝ × P) X)

private theorem cutoffJointFirst_eq (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (t : Mat) :
    cutoffJointFirst χ t = fderiv ℝ (fun y : X => χ (t.1.1 • y)) t.2 := by
  let insert := ContinuousLinearMap.inr ℝ (ℝ × P) X
  have reg : ContDiff ℝ ∞ (GaussianPrimary.growingCutoff (P:=P) χ) := by
    apply smooth.comp
    exact (contDiff_fst.comp contDiff_fst).smul contDiff_snd
  have input : HasFDerivAt (fun y : X => (t.1,y)) insert t.2 :=
    (hasFDerivAt_const t.1 t.2).prodMk (hasFDerivAt_id t.2)
  exact ((reg.differentiable (by simp) (t.1,t.2)).hasFDerivAt.comp t.2 input).fderiv.symm

/-- Read the cutoff commutator of the actual Gaussian covector.  L may
be any moving physical normal synthesis followed by a fixed ambient
reading.  It acts after the same original stress reconstruction. -/
def gaussianCutoffRead (j : S ≃ₗ[ℝ] SymmetricSquare X) (χ : X → ℝ)
    (Q : Mat → ℝ) (a : Mat → X) (L : Mat → StrongDual ℝ S →L[ℝ] ℝ) (t : Mat) : ℝ :=
  L t (cutoffStress j (fun y : X => χ (t.1.1 • y))
    (fun y => Real.exp (-(Q (t.1,y))) • a (t.1,y)) t.2)

/-- Every joint material derivative of the extra normal cutoff term
has an arbitrary power of the inverse window radius.  The Gaussian
dominates the whole unbounded offset space; C is chosen before ρ. -/
theorem gaussianCutoffRead_tail (j : S ≃ₗ[ℝ] SymmetricSquare X) (χ : X → ℝ)
    (compactCut : HasCompactSupport χ) (smoothCut : ContDiff ℝ ∞ χ)
    (plateau : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (Q : Mat → ℝ) (a : Mat → X) (L : Mat → StrongDual ℝ S →L[ℝ] ℝ)
    (hQ : Function.HasTemperateGrowth Q) (ha : Function.HasTemperateGrowth a)
    (hL : Function.HasTemperateGrowth L) (K : Set P) (compactK : IsCompact K)
    {c : ℝ} (positive : 0 < c)
    (floor : ∀ ρ ∈ Icc (0:ℝ) 1, ∀ p ∈ K, ∀ y : X, c*‖y‖^2 ≤ Q ((ρ,p),y)) (r b : ℕ) :
    ∃ C > 0, MeasureTheory.Integrable (fun y : X => C*Real.exp (-(c/2)*‖y‖^2)) ∧
      ∀ ρ ∈ Icc (0:ℝ) 1, ∀ p ∈ K, ∀ y : X, ∀ h ≤ r,
        ‖iteratedFDeriv ℝ h (gaussianCutoffRead j χ Q a L) ((ρ,p),y)‖ ≤
          ρ^b*(C*Real.exp (-(c/2)*‖y‖^2)) := by
  let g := GaussianPrimary.growingCutoff (P:=P) χ
  have radius : Function.HasTemperateGrowth (fun t : Mat => t.1.1) :=
    ((ContinuousLinearMap.fst ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) X)).hasTemperateGrowth
  have offset : Function.HasTemperateGrowth (fun t : Mat => t.2) :=
    (ContinuousLinearMap.snd ℝ (ℝ × P) X).hasTemperateGrowth
  have hg : Function.HasTemperateGrowth g := (compactCut.hasTemperateGrowth smoothCut).comp (radius.smul offset)
  let pre := (ContinuousLinearMap.compL ℝ X Mat ℝ).flip (ContinuousLinearMap.inr ℝ (ℝ × P) X)
  have first : Function.HasTemperateGrowth (cutoffJointFirst (P:=P) χ) :=
    pre.hasTemperateGrowth.comp (cutoff_growth_derivative hg)
  have tensor := cutoffSymmetricProduct.bilinear_hasTemperateGrowth first ha
  have stress := (integerFeedbackStressRead j).hasTemperateGrowth.comp tensor
  let raw := fun t : Mat => L t (integerFeedbackStressRead j (cutoffSymmetricProduct (cutoffJointFirst χ t) (a t)))
  have grow : Function.HasTemperateGrowth raw :=
    (ContinuousLinearMap.apply ℝ ℝ).flip.bilinear_hasTemperateGrowth hL stress
  let field := gaussianCutoffRead j χ Q a L
  have factor : field = fun t => raw t*Real.exp (-(Q t)) := by
    funext t
    dsimp only [field,gaussianCutoffRead,cutoffStress,raw]
    rw [cutoffJointFirst_eq χ smoothCut,map_smul,map_smul,map_smul]
    exact mul_comm _ _
  obtain ⟨C,hC,price⟩ := GaussianPrimary.gaussian_mixed_moment raw Q grow hQ
    (Icc (0:ℝ) 1 ×ˢ K) (isCompact_Icc.prod compactK) positive
    (fun p hp y => floor p.1 hp.1 p.2 hp.2 y) r b
  refine ⟨C,hC,(GaussianPrimary.integrable_floor_gaussian n (half_pos positive)).const_mul C,?_⟩
  intro ρ hρ p hp y h hh
  let t : Mat := ((ρ,p),y)
  by_cases inner : ‖ρ • y‖ < 1
  · have openInner : ∀ᶠ s : Mat in 𝓝 t, ‖s.1.1 • s.2‖ < 1 :=
      (show Continuous (fun s : Mat => ‖s.1.1 • s.2‖) by fun_prop).continuousAt.eventually_lt continuousAt_const inner
    have vanish : field =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [openInner] with s hs
      have «near» : (fun z : X => χ (s.1.1 • z)) =ᶠ[𝓝 s.2] fun _ => 1 := by
        have inside : ∀ᶠ z : X in 𝓝 s.2, ‖s.1.1 • z‖ < 1 :=
          (show Continuous (fun z : X => ‖s.1.1 • z‖) by fun_prop).continuousAt.eventually_lt continuousAt_const hs
        exact inside.mono (fun z hz => plateau _ hz)
      dsimp only [field,gaussianCutoffRead]
      rw [cutoffStress_constant_germ j _ _ «near»,map_zero]
    change ‖iteratedFDeriv ℝ h field t‖ ≤ _
    rw [(vanish.iteratedFDeriv ℝ h).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (pow_nonneg hρ.1 _) (mul_nonneg hC.le (Real.exp_pos _).le)
  · have thick : 1 ≤ ρ*‖y‖ := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ.1] using le_of_not_gt inner
    have gain := one_le_pow₀ thick (n:=b)
    rw [mul_pow] at gain
    have bound := price (ρ,p) ⟨hρ,hp⟩ y h hh
    rw [← factor] at bound
    calc
      _ ≤ (ρ^b*‖y‖^b)*‖iteratedFDeriv ℝ h field t‖ := le_mul_of_one_le_left (norm_nonneg _) gain
      _ = ρ^b*(‖y‖^b*‖iteratedFDeriv ℝ h field t‖) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (pow_nonneg hρ.1 _)

end GaussianTail
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
