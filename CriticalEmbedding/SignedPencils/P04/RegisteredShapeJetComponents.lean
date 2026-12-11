import CriticalEmbedding.Endpoint.OrdinaryPhaseAnchor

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
  change physicalShapeJetAt actual y = R (o+d+g) at he
  rw [he]
  have hd : dist (R (o+d+g)) (R (O+B+G)) = ‖R (o+d+g) - R (O+B+G)‖ :=
    dist_eq_norm _ _
  refine hd.trans_le ?_
  rw [← map_sub]
  have rearrange : (o+d+g)-(O+B+G) = (o-O)+(d-B)+(g-G) := by abel
  rw [rearrange]
  refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg R))
  have hdist (x y : NativeHeldTensorJet n q) : ‖x - y‖ ≤ dist x y := (dist_eq_norm x y).symm.le
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hdist o O) (hdist d B))) (hdist g G))

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredReferenceShape_spatial_jet_components
#print axioms CriticalEmbedding.SignedPencils.P04.registeredReferenceShape_jet_discrepancy
