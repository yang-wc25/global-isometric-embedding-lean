import CriticalEmbedding.SignedPencils.P04.RegisteredNativeJetWindow

/-! # The three actual summands of the registered reference jet

Both the value and the spatial derivative are read by one fixed target
operator. The three tensor-jet discrepancies therefore pay exactly the
remaining reference-to-leading tolerance in the native sampling theorem.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04
open Set Filter Topology Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence CriticalEmbedding.NewBatch06
open CriticalEmbedding.Endpoint CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Convergence CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.Phase1
open scoped ContDiff Matrix.Norms.Elementwise BigOperators Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private local instance tensorLineNorm {n q : ℕ} : NormedAddCommGroup (Eu n →L[ℝ] Eu q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance tensorLineSpace {n q : ℕ} : NormedSpace ℝ (Eu n →L[ℝ] Eu q) := inferInstance
private local instance heldTensorNorm {n q : ℕ} : NormedAddCommGroup (HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance heldTensorSpace {n q : ℕ} : NormedSpace ℝ (HeldShapeTensor n q) := inferInstance
private local instance heldDerivativeNorm {n q : ℕ} :
    NormedAddCommGroup (Eu n →L[ℝ] HeldShapeTensor n q) := ContinuousLinearMap.toNormedAddCommGroup
private local instance heldDerivativeSpace {n q : ℕ} :
    NormedSpace ℝ (Eu n →L[ℝ] HeldShapeTensor n q) := inferInstance

variable {n q m s d p v : ℕ} {S F Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

abbrev NativeHeldTensorJet (n q : ℕ) := HeldShapeTensor n q × (Eu n →L[ℝ] HeldShapeTensor n q)

def registeredTensorJetRead (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (T : Eu q →L[ℝ] F) :
    NativeHeldTensorJet n q →L[ℝ] ((S →L[ℝ] F) × (Eu n →L[ℝ] S →L[ℝ] F)) :=
  let R := (terminalTargetChange (S:=S) T).comp (terminalTensorStressRead j)
  R.prodMap ((ContinuousLinearMap.compL ℝ (Eu n) (HeldShapeTensor n q) (S →L[ℝ] F)) R)

/-- This identity holds for the original old frame, its actual packet
reader and the registered ordinary covectors at the chosen raw parameter.
The packet term includes the derivative of its moving reader. -/
theorem registeredReferenceShape_spatial_jet_components
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (T : Eu q →L[ℝ] F)
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n) :
    let ordinary := fun z => registeredOrdinaryTensor f rows slots b (P (w.point z)) first
    let old := fun z => ∑ i : Fin q, if f.kind i = .ordinary then 0 else f.rowModel w.C i w.point z
    let packet := fun z => readTensor (f.reader w.C z) (packetAcceleration w.main w.center w.scale z)
    let actual := fun z => T.comp (registeredReferenceShape j w f rows slots b P first z)
    DifferentiableAt ℝ ordinary y → DifferentiableAt ℝ old y → DifferentiableAt ℝ packet y →
      physicalShapeJetAt actual y = registeredTensorJetRead j T
        (physicalShapeJetAt ordinary y + physicalShapeJetAt old y + physicalShapeJetAt packet y) := by
  intro ordinary old packet actual hO hF hP
  let R := (terminalTargetChange (S:=S) T).comp (terminalTensorStressRead j)
  let sum := fun z => ordinary z + old z + packet z
  have heq : actual = R ∘ sum := by
    funext z
    change T.comp (terminalTensorStressRead j (ordinary z+(old z+packet z))) =
      T.comp (terminalTensorStressRead j (ordinary z+old z+packet z))
    rw [add_assoc]
  have hdiff : HasFDerivAt sum (fderiv ℝ ordinary y + fderiv ℝ old y + fderiv ℝ packet y) y :=
    (hO.hasFDerivAt.add hF.hasFDerivAt).add hP.hasFDerivAt
  apply Prod.ext
  · change actual y = R (sum y)
    exact congrFun heq y
  · change fderiv ℝ actual y = R.comp (fderiv ℝ ordinary y + fderiv ℝ old y + fderiv ℝ packet y)
    rw [heq,(R.hasFDerivAt.comp y hdiff).fderiv]

private local instance (priority := 2500) tensorReaderNorm {n q : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup (NativeHeldTensorJet n q →L[ℝ] ((A →L[ℝ] B) × (Eu n →L[ℝ] A →L[ℝ] B))) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := NativeHeldTensorJet n q) (F := (A →L[ℝ] B) × (Eu n →L[ℝ] A →L[ℝ] B))

private theorem read_three_tensor_dist {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : X →L[ℝ] Y) (o d g a b c : X) :
    dist (R (o+d+g)) (R (a+b+c)) ≤ ‖R‖ * (dist o a + dist d b + dist g c) := by
  have rearrange : (o+d+g)-(a+b+c) = (o-a)+(d-b)+(g-c) := by abel
  rw [dist_eq_norm, ← map_sub, rearrange]
  refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg R))
  simp only [dist_eq_norm]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

private theorem read_jet_dist {X Y U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (R : (X × (U →L[ℝ] X)) →L[ℝ] (Y × (U →L[ℝ] Y)))
    (o d g a b c : X × (U →L[ℝ] X)) (y : Y × (U →L[ℝ] Y)) (hy : y = R (o+d+g)) :
    dist y (R (a+b+c)) ≤ ‖R‖ * (dist o a + dist d b + dist g c) := by
  subst y
  exact read_three_tensor_dist (X := X × (U →L[ℝ] X)) (Y := Y × (U →L[ℝ] Y)) R o d g a b c

/-- Pay the complete shape and stress derivative discrepancy by the
three actual material summands. The constant is the norm of the fixed
registered stress and target reading in those same operator norms. -/
theorem registeredReferenceShape_jet_discrepancy
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (T : Eu q →L[ℝ] F)
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n)
    (O B G : NativeHeldTensorJet n q) :
    let ordinary := fun z => registeredOrdinaryTensor f rows slots b (P (w.point z)) first
    let old := fun z => ∑ i : Fin q, if f.kind i = .ordinary then 0 else f.rowModel w.C i w.point z
    let packet := fun z => readTensor (f.reader w.C z) (packetAcceleration w.main w.center w.scale z)
    let actual := fun z => T.comp (registeredReferenceShape j w f rows slots b P first z)
    DifferentiableAt ℝ ordinary y → DifferentiableAt ℝ old y → DifferentiableAt ℝ packet y →
      dist (physicalShapeJetAt actual y) (registeredTensorJetRead j T (O+B+G)) ≤
        ‖registeredTensorJetRead j T‖ * (dist (physicalShapeJetAt ordinary y) O +
          dist (physicalShapeJetAt old y) B + dist (physicalShapeJetAt packet y) G) := by
  intro ordinary old packet actual hO hF hP
  let R := registeredTensorJetRead j T
  let o := physicalShapeJetAt ordinary y
  let d := physicalShapeJetAt old y
  let g := physicalShapeJetAt packet y
  have he := registeredReferenceShape_spatial_jet_components j T w f rows slots b P first y hO hF hP
  exact read_jet_dist (X := HeldShapeTensor n q) (Y := S →L[ℝ] F) (U := Eu n)
    R o d g O B G (physicalShapeJetAt actual y) he

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredReferenceShape_spatial_jet_components
#print axioms CriticalEmbedding.SignedPencils.P04.registeredReferenceShape_jet_discrepancy
