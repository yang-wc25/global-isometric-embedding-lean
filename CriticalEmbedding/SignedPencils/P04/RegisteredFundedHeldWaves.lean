import CriticalEmbedding.SignedPencils.P04.RegisteredHeldWaveJet
import CriticalEmbedding.SignedPencils.P04.CarriedNamedHeldRows
import CriticalEmbedding.SignedPencils.P03.PhysicalMasterTensorRows

/-! # Every funded primitive held column in the physical chart

Contraction with a primitive symmetric tensor reads both ordered matrix
entries. The old measuring square and all three cosines at every public
mode are read with that same contraction. The old pulse diagonal uses
the norm of the actual carried pulse acceleration.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Matrix Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.SlowDebit CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Convergence CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n d m k a l q t v depth rest : ℕ} {M Ord Res Reg Site Donor Copy : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    [Fintype Reg] [Fintype Site] [Fintype Donor] [Fintype Copy]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Modes" => Fin 2 × Fin l
local notation "Width" => FiniteInstallationFamily.Scale

def registeredPrimitiveMatrixRead (t : PencilStressCoordinates n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
  { toFun := fun M => ∑ i, ∑ j, M i j * materialStressEntries n t i j
    map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [smul_eq_mul,Finset.mul_sum,mul_assoc] }

private theorem held_diagonal_material (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (inv : Eu n → M) (point : Eu n → Eu n)
    (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu d) (accel : M → Eu d) (C : ℝ) (y : Eu n) (i : Fin (m+1)) :
    let f := recipeTerminalFrame names data χ inv point axes accel
    let g := registeredFundedPosition names i
    (if f.kind g=.ordinary then (1:ℝ) else f.gain C g y*f.modelWeight C g y) =
      Fin.lastCases (data.pulseAmplitude (inv (point y))*‖accel (inv (point y))‖) (fun _ => (1:ℝ)) i := by
  intro f g
  change (if f.kind (registeredFundedPosition names i)=.ordinary then (1:ℝ) else
    f.gain C (registeredFundedPosition names i) y*f.modelWeight C (registeredFundedPosition names i) y)=_
  refine Fin.lastCases ?_ (fun a => ?_) i
  · have h := recipeTerminalFrame_pulse names data χ C inv point axes accel y
    simp only [registeredFundedPosition, Fin.lastCases_last]
    change (if f.kind (recipePulseIndex names)=.ordinary then 1 else
      f.gain C (recipePulseIndex names) y*f.modelWeight C (recipePulseIndex names) y)=_
    have hk : f.kind (recipePulseIndex names) = .pulse := h.1
    rw [hk,h.2.2]
    simp [OldFrame.gain,hk]
  · simp [f,registeredFundedPosition,recipeTerminalFrame,recipeKind]

theorem carried_held_primitive_waves {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (data : Recipe M m k) (P u : M → Eu d)
    (bGraph : M → Eu (m+1)) (δ₀ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u)
    (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ bGraph)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (wk : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → wk i x ∈ normalSpace (I:=IM) P x)
    (wt : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (wk i x) (wk i x)=1)
    (r : Fin m → Width) (μ : Fin m → ℝ) (rp : Width) (up : ℝ)
    (inv : Eu n → M) (T : TerminalFourierData Reg Res Modes (Eu n) (fun x => normalSpace (I:=IM) P (inv x)))
    (base : FourPartData Ord Res (Fin (m+1)) Modes Site (Eu n))
    (target : Site → Fin (m+1)) (receiver : Fin (m+1) → Fin 2) (cut : Site → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin l) (Fin a) ℝ) (detector : Fin (m+1) → Fin a → ℝ)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (χ : Fin m → M → ℝ) (accel : M → Eu (d+(m+1)))
    (off : ∀ s x, x ∈ tsupport (cut s) → terminalSlotSwitch χ (target s) x = 0) :
    let F := referenceGraph u bGraph δ₀
    let cols := actualGraphColumns data P u bGraph δ₀ hi door wk hw
    let st := realize (n:=n) data cols F r μ rp up
    let four := registeredFundedMasterData base target receiver (fun s => cut s ∘ inv) δ C detector
    ∀ (doors : ∀ j≤m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F)
      (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x), recipeInitialColumns names F seed cols.weak = cols →
    let valid := actualGraphColumns_valid data P u bGraph δ₀ hu hb hi door wk hw wt unit
    let carr := realize_carries data cols F r μ rp up valid doors (m+1)
    let L := fun x => realizedTerminalSplit data P u bGraph δ₀ hu hb hi door wk hw wt unit r μ rp up doors (inv x)
    ∀ w : Window Reg (InstalledPacket.Label four) Donor Copy n (d+(m+1)) (d+(m+1)),
    w.main = carriedMainPacket T four L id →
    let axes := fun y => recipeCarriedAxes F seed (st (m+1)) carr (inv (w.point y))
    let f := recipeTerminalFrame names data χ inv w.point axes accel
    ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin t) (b₀ : Basis (Fin n) ℝ (Eu n))
      (H : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin t → Fin v → ℝ),
    let slot := fun i => registeredFundedPosition names (order i)
    let cov := fun (i : Fin (verticalSlotCount n)) (x : Eu n) =>
      if hk : f.kind (slot i)=.ordinary then
        (terminalCovectorBasis b₀).equivFun.symm ((H x).mulVec (first (slots (rows ⟨slot i,hk⟩))))
      else fderiv ℝ (f.phase (slot i)) x
    let diag := fun i x => Fin.lastCases (data.pulseAmplitude (inv x)*‖accel (inv x)‖) (fun _ => (1:ℝ)) (order i)
    let φ := fun i (a : Fin l × Fin 3) => T.read (T.masterRow ((receiver (order i),a.1),a.2))
    let weight := fun i (a : Fin l × Fin 3) x =>
      δ*siteAmplitude target cut (order i) (inv x)*C.mulVec (detector (order i)) a.1
    let read := fun h : Fin ((n+1).choose 2) => registeredPrimitiveMatrixRead (Pi.single h 1)
    let old := fun i h x => read h (fun j k => diag i x * (cov i x (b₀ j)*cov i x (b₀ k)))
    let amp := fun i h a x => read h (fun j k => weight i a x *
      (fderiv ℝ (φ i a) x (b₀ j)*fderiv ℝ (φ i a) x (b₀ k)))
    ∀ (h : Fin ((n+1).choose 2)) (i : Fin (verticalSlotCount n)),
      let row := fun y => (registeredNamedGroupData names order w f rows slots b₀ H first y).held (Pi.single h 1) i
      (∀ y, let x := w.point y
        row y=old i h x + ∑ a : Fin l × Fin 3, amp i h a x * (-Real.cos (φ i a x/(w.scale:ℝ)))) ∧
      ∀ y, let x := w.point y
        DifferentiableAt ℝ (old i h) x → (∀ a, DifferentiableAt ℝ (amp i h a) x) →
        (∀ a, DifferentiableAt ℝ (φ i a) x) →
        let W := registeredHeldWaveBlock (old i h) (amp i h)
        let J := registeredHeldWaveAngularJet (φ i) x (w.scale:ℝ)
        DifferentiableAt ℝ row y ∧
          fderiv ℝ row y-(W x).comp J=(w.scale:ℝ) • (fderiv ℝ W x).flip (registeredHeldWaveDirections (φ i) x (w.scale:ℝ)) ∧
          ‖fderiv ℝ row y-(W x).comp J‖≤(w.scale:ℝ)*‖fderiv ℝ W x‖ := by
  intro F cols st four doors seed same valid carr L w actual axes f rows slots b₀ H first slot cov diag φ weight
    read old amp h i row₀
  let model := fun y => old i h (w.point y) + ∑ a : Fin l × Fin 3, amp i h a (w.point y) * (-Real.cos (φ i a (w.point y)/(w.scale:ℝ)))
  have value (y : Eu n) : row₀ y=model y := by
    let A := registeredNamedGroupData names order w f rows slots b₀ H first y
    let x := w.point y
    let t₀ : PencilStressCoordinates n := Pi.single h 1
    let src := registeredStressCoordinates b₀ j
    let row := (LinearMap.proj i).comp (A.held.comp src.toLinearMap)
    let mat := physicalRowMatrix b₀ j row
    let M₀ : Matrix (Fin n) (Fin n) ℝ := fun a b => diag i x * (cov i x (b₀ a)*cov i x (b₀ b))
    let wave := fun (e : Fin l × Fin 3) => -Real.cos (φ i e x/(w.scale:ℝ))
    let CM : Fin l × Fin 3 → Matrix (Fin n) (Fin n) ℝ := fun e a b => weight i e x *
      (fderiv ℝ (φ i e) x (b₀ a)*fderiv ℝ (φ i e) x (b₀ b))
    have hdiag := held_diagonal_material names data χ inv w.point axes accel w.C y (order i)
    have eqM : mat=M₀+∑ e, wave e • CM e := by
      ext a b
      have prod := carried_named_held_product j data P u bGraph δ₀ hu hb hi door wk hw wt unit r μ rp up inv T base
        target receiver cut δ C detector names order χ accel off doors seed same w actual rows slots b₀ H first y (b₀ a) (b₀ b) i
      change A.held (src (j.symm (symmetricSquareProduct (Eu n) (b₀ a) (b₀ b)))) i=_
      rw [prod,hdiag]
      simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,Fintype.sum_prod_type]
      apply congrArg (fun v => M₀ a b+v)
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      simp only [wave,CM,weight,φ,smul_eq_mul]
      ring
    have id₀ : j.symm (physicalCoefficientTensor b₀ t₀)=src.symm t₀ := rfl
    calc
      _ = row (j.symm (physicalCoefficientTensor b₀ t₀)) := by rw [id₀]; change A.held t₀ i=A.held (src (src.symm t₀)) i; rw [src.apply_symm_apply]
      _ = read h mat := physicalRowMatrix_contract b₀ j row t₀
      _ = _ := by
        rw [eqM,map_add,map_sum]
        apply congrArg (fun v => old i h x+v)
        apply Finset.sum_congr rfl
        intro e _
        rw [map_smul]
        exact mul_comm _ _
  refine ⟨value,?_⟩
  intro y x ho ha hφ W J
  rw [show row₀=model from funext value]
  exact registered_held_wave_scale_error (old i h) (amp i h) (φ i) w.center (w.scale:ℝ) w.scale.property y ho ha hφ

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.carried_held_primitive_waves
