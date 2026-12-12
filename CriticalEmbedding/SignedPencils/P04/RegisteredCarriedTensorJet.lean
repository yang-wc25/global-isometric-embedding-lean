import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedMaterialResidualJet
import CriticalEmbedding.SignedPencils.P04.RegisteredShapeJetComponents
import CriticalEmbedding.Stress.ReferenceNormalSprayTerminalAcceleration

/-! # The carried packet tensor in the registered shape-jet estimate

The common frame constructs a packet whose acceleration agrees on the
entire native chart with the installed acceleration. Its genuine
tensor derivative is then the third entry of the registered jet sum.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Matrix Manifold Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Stress CriticalEmbedding.Phase1
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch06
open scoped BigOperators ContDiff Matrix.Norms.Elementwise Classical

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

set_option synthInstance.maxSize 4096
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

private local instance (priority := 2500) carriedTensorReaderNorm {n q : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup (NativeHeldTensorJet n q →L[ℝ] ((A →L[ℝ] B) × (Eu n →L[ℝ] A →L[ℝ] B))) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := NativeHeldTensorJet n q) (F := (A →L[ℝ] B) × (Eu n →L[ℝ] A →L[ℝ] B))

variable {n m N p q s v : ℕ} {M E H Pulse Reg Res Ord Mode Ax Site Donor Copy S Y : Type*}
  [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [Fintype Reg] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem registered_carried_tensor_jet_discrepancy (P : M → Eu N) (foot : Eu n → M) (pulse : Eu n → Pulse)
    (T : TerminalFourierData Reg Res Mode (Eu n) (fun x => normalSpace (I:=I) P (foot x)))
    (four : FourPartData Ord Res Ax Mode Site (Eu n)) (recv : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (transport : ∀ x, WithLp 2 (Eu (m+1) × normalSpace (I:=I) P (foot x)) →ₗᵢ[ℝ] Eu p)
    (phase strength : Fin (m+1) → Eu n → ℝ) (physical : Eu n → Eu p)
    (initial : Window Reg (Label four) Donor Copy n p p)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Eu 4 →L[ℝ] Eu N)
    (f : OldFrame n p q) (y : Eu n) :
    let Ω := referenceNormalSprayGlobalFamily (I:=I) P (Prod.fst : M × Pulse → M) R χ A
    ∀ (hΩ : ∀ raw z i a, Ω raw z i a ∈ normalSpace (I:=I) P z.1) (raw : Res → Eu 4 →L[ℝ] Eu N),
      let B := fun (l : Res) (x : Eu n) =>
        (Ω raw (foot x,pulse x) l).codRestrict (normalSpace (I:=I) P (foot x))
          (hΩ raw (foot x,pulse x) l)
      let F := registeredFourSlotData T B
      let w := carriedTerminalWindow F four transport recv pay phase strength physical initial
      let Q := fun x => terminalWeakReader (transport x)
      let axis := fun i x => terminalNamedAxis (transport x) (recv i)
      let BQ := fun (i : ↥four.residual) (x : Eu n) => (Q x).toContinuousLinearMap.comp (B i x)
      let φ := fun i : ↥four.residual => T.read (T.residualRow i)
      let ψ := fun a : MasterEntry four => T.read (T.masterRow (a.2.2.1,a.2.2.2))
      let x := w.point y
      let packet := fun z => readTensor (f.reader w.C z) (packetAcceleration w.main w.center w.scale z)
      (∀ i, DifferentiableAt ℝ (BQ i) x) →
      (∀ i, DifferentiableAt ℝ (φ i) x) → (∀ i, DifferentiableAt ℝ (fderiv ℝ (φ i)) x) →
      (∀ i : ↥four.residual, DifferentiableAt ℝ (four.residualMask i) x) →
      (∀ a, DifferentiableAt ℝ (ψ a) x) → (∀ a, DifferentiableAt ℝ (fderiv ℝ (ψ a)) x) →
      (∀ a : MasterEntry four, DifferentiableAt ℝ (four.cutoff a.2.1) x) →
      (∀ i : ↥four.axes, DifferentiableAt ℝ (axis i) x) → DifferentiableAt ℝ (f.reader w.C) y →
      DifferentiableAt ℝ packet y ∧
      (∀ u z h : Eu n, fderiv ℝ packet y h u z =
        fderiv ℝ (fun a => f.reader w.C a (installedAcceleration F four Q axis w.center w.scale a u z)) y h) ∧
      ∀ (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (out : Eu q →L[ℝ] Y)
        (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
        (C : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (o d g : NativeHeldTensorJet n q),
        let ord := fun z => registeredOrdinaryTensor f rows slots b (C (w.point z)) first
        let old := fun z => ∑ i : Fin q, if f.kind i = .ordinary then 0 else f.rowModel w.C i w.point z
        let shape := fun z => out.comp (registeredReferenceShape j w f rows slots b C first z)
        DifferentiableAt ℝ ord y → DifferentiableAt ℝ old y →
        dist (physicalShapeJetAt shape y) (registeredTensorJetRead j out (o+d+g)) ≤
          ‖registeredTensorJetRead j out‖ * (dist (physicalShapeJetAt ord y) o +
            dist (physicalShapeJetAt old y) d + dist (physicalShapeJetAt packet y) g) := by
  intro Ω hΩ raw B F w Q axis BQ φ ψ x packet hBQ hφ hβ hm hψ hγ hc ha hL
  have exactPacket (a u z : Eu n) : packetAcceleration w.main w.center w.scale a u z =
      installedAcceleration F four Q axis w.center w.scale a u z :=
    carriedMainPacket_installedAcceleration F four transport recv w.center w.scale a u z
  obtain ⟨hp,deriv⟩ := referenceNormalSprayGlobalFamily_packet_tensor_native_fderiv (I:=I) P foot pulse T
    four Q axis R χ A w.main hΩ raw w.center w.scale y (f.reader w.C) univ isOpen_univ (mem_univ y)
    (fun a _ u z => exactPacket a u z) hBQ hφ hβ hm hψ hγ hc ha hL
  refine ⟨hp,deriv,?_⟩
  intro j out rows slots b C first o d g ord old shape ho hd
  exact registeredReferenceShape_jet_discrepancy j out w f rows slots b C first y o d g ho hd hp

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_tensor_jet_discrepancy
