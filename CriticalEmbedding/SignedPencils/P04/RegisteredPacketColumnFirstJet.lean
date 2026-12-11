import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedPacketColumns
import CriticalEmbedding.SignedPencils.P03.RegisteredMaterialGroupPatch

/-! # The physical packet atoms in the primitive registered first jet

The old normal frame, the material square and both native velocity
atoms are differentiated at the point stored in the actual registered
group datum. No change of phase or output coordinates is made.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Phase1
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open scoped BigOperators InnerProductSpace Classical ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n p d q m s v : ℕ} {Reg Lab Donor Copy F Y : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p

/-- The old row of the particular stress column, with the actual
registered ordinary covector or the nonordinary model from the frame. -/
def registeredOldColumnEntry (A : Data) (h : Fin ((n+1).choose 2)) (i : Fin q) (y : Eu n) : ℝ :=
  let b := terminalCovectorBasis A.primal
  let ξ := if hk : A.old.kind i = .ordinary then
    b.equivFun.symm ((A.coefficients (A.window.point y)).mulVec (A.first (A.slots (A.rows ⟨i,hk⟩))))
    else fderiv ℝ (A.old.phase i) (A.window.point y)
  let gain := if A.old.kind i = .ordinary then (1:ℝ) else A.old.gain A.window.C i y * A.old.modelWeight A.window.C i y
  gain * materialSquareRow (b.equivFun ξ) h

def registeredPacketColumnWeight (A : Data) (h : Fin ((n+1).choose 2)) (i : Fin q) (a : Lab × Fin 2) (y : Eu n) : ℝ :=
  A.old.gain A.window.C i y * materialSquareRow ((terminalCovectorBasis A.primal).equivFun
    (fderiv ℝ (A.window.main.phase a.1) (A.window.point y))) h

def registeredPacketAtomDerivative (w : Window Reg Lab Donor Copy n d p) (a : Lab × Fin 2) (y t : Eu n) : Eu p :=
  let θ := nativePhase (w.main.phase a.1) w.center w.scale y
  let r := (TerminalFourierData.harmonicOrder a.2 : ℝ)
  let C := fun z => w.main.atomCos a (w.point z)
  let S := fun z => w.main.atomSin a (w.point z)
  (r * Real.cos (r*θ)) • fderiv ℝ S y t - (r * Real.sin (r*θ)) • fderiv ℝ C y t -
    (r^2 * fderiv ℝ (w.main.phase a.1) (w.point y) t) • (Real.sin (r*θ) • S y + Real.cos (r*θ) • C y)

theorem registeredPacketMode_firstJet (w : Window Reg Lab Donor Copy n d p) (a : Lab × Fin 2) (y : Eu n)
    (phase : DifferentiableAt ℝ (w.main.phase a.1) (w.point y))
    (cos : DifferentiableAt ℝ (fun z => w.main.atomCos a (w.point z)) y)
    (sin : DifferentiableAt ℝ (fun z => w.main.atomSin a (w.point z)) y) :
    DifferentiableAt ℝ (fun z => registeredPacketMode w z a) y ∧
      ∀ t, fderiv ℝ (fun z => registeredPacketMode w z a) y t = registeredPacketAtomDerivative w a y t :=
  mainPacket_mode_native_fderiv_of_velocity_atoms w.main a.1 a.2 w.center w.scale y phase cos sin

/-- At a native observation of the registered packet, the two residual
velocity derivatives are supplied by the actual four-column spray.
The chart hypothesis on the material operator is provided by
`exists_registered_packet_frame_transport`. -/
theorem registered_four_slot_mode_firstJet
    {M Pulse Res Ord Ax Mode Site : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [Fintype Reg] (fRef : M → Eu d) (point : Eu n → M) (pulse : Eu n → Pulse)
    (T : TerminalFourierData Reg Res Mode (Eu n) (fun x => normalSpace (I:=𝓘(ℝ,Eu n)) fRef (point x)))
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : (x : Eu n) → normalSpace (I:=𝓘(ℝ,Eu n)) fRef (point x) →ₗᵢ[ℝ] Eu p)
    (axis : Ax → Eu n → Eu p) (R χ : Res → M × Pulse → ℝ)
    (A : Res → M × Pulse → Eu 4 →L[ℝ] Eu d)
    (w : Window Reg (InstalledPacket.Label data) Donor Copy n p p) :
    let Ω := referenceNormalSprayGlobalFamily (I:=𝓘(ℝ,Eu n)) fRef (Prod.fst : M × Pulse → M) R χ A
    ∀ (hΩ : ∀ ρ z i t, Ω ρ z i t ∈ normalSpace (I:=𝓘(ℝ,Eu n)) fRef z.1) (ρ : Res → Eu 4 →L[ℝ] Eu d),
    let B := fun i x => (Ω ρ (point x,pulse x) i).codRestrict (normalSpace (I:=𝓘(ℝ,Eu n)) fRef (point x)) (hΩ ρ (point x,pulse x) i)
    let C := fun i x (k : Fin 2) => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k:ℝ)) • B i x (EuclideanSpace.single (![0,2] k) 1)
    let S := fun i x (k : Fin 2) => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k:ℝ)) • B i x (EuclideanSpace.single (![1,3] k) 1)
    w.main = InstalledPacket.packet { T with cosAccel := C, sinAccel := S } data Q axis →
    ∀ (l : ↥data.residual) (k : Fin 2) (O : Set (Eu n)) (y : Eu n), IsOpen O → w.point y ∈ O →
      ContDiffOn ℝ ∞ (fun x => (Q x).toContinuousLinearMap.comp (B l x)) O →
      DifferentiableAt ℝ (data.residualMask l) (w.point y) →
      DifferentiableAt ℝ (w.main.phase (.inl l)) (w.point y) →
      DifferentiableAt ℝ (fun z => w.main.atomCos (.inl l,k) (w.point z)) y ∧
      DifferentiableAt ℝ (fun z => w.main.atomSin (.inl l,k) (w.point z)) y ∧
      DifferentiableAt ℝ (fun z => registeredPacketMode w z (.inl l,k)) y ∧
        ∀ t, fderiv ℝ (fun z => registeredPacketMode w z (.inl l,k)) y t =
          registeredPacketAtomDerivative w (.inl l,k) y t := by
  intro Ω hΩ ρ B C S actual l k O y op mem smooth mask phase
  have atoms := referenceNormalSprayGlobalFamily_weak_velocity_atoms_native_fderiv
    (I:=𝓘(ℝ,Eu n)) fRef point pulse T data Q axis R χ A hΩ ρ l k w.center w.scale y
    mask ((smooth.contDiffAt (op.mem_nhds mem)).differentiableAt (by simp))
  have co : DifferentiableAt ℝ (fun z => w.main.atomCos (.inl l,k) (w.point z)) y := by
    rw [actual]
    exact atoms.1.differentiableAt
  have si : DifferentiableAt ℝ (fun z => w.main.atomSin (.inl l,k) (w.point z)) y := by
    rw [actual]
    exact atoms.2.differentiableAt
  exact ⟨co,si,registeredPacketMode_firstJet w (.inl l,k) y phase co si⟩

/-- The master branch of the same packet, including the zero sine atom
on the second harmonic and the derivative of the actual received axis. -/
theorem registered_master_mode_firstJet
    {Res Ord Ax Mode Site : Type*} [Fintype Reg]
    {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)] [∀ x, CompleteSpace (Fib x)]
    (T : TerminalFourierData Reg Res Mode (Eu n) Fib) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : ∀ x, Fib x →ₗᵢ[ℝ] Eu p) (axis : Ax → Eu n → Eu p)
    (w : Window Reg (InstalledPacket.Label data) Donor Copy n p p)
    (actual : w.main = InstalledPacket.packet T data Q axis) (a : InstalledPacket.MasterEntry data) (k : Fin 2) (y : Eu n)
    (cut : DifferentiableAt ℝ (data.cutoff a.2.1) (w.point y))
    (ax : DifferentiableAt ℝ (axis a.1) (w.point y))
    (phase : DifferentiableAt ℝ (w.main.phase (.inr a)) (w.point y)) :
    DifferentiableAt ℝ (fun z => w.main.atomCos (.inr a,k) (w.point z)) y ∧
    DifferentiableAt ℝ (fun z => w.main.atomSin (.inr a,k) (w.point z)) y ∧
    DifferentiableAt ℝ (fun z => registeredPacketMode w z (.inr a,k)) y ∧
      ∀ t, fderiv ℝ (fun z => registeredPacketMode w z (.inr a,k)) y t =
        registeredPacketAtomDerivative w (.inr a,k) y t := by
  have atoms := installedPacket_master_velocity_atoms_native_hasFDerivAt T data Q axis a k w.center w.scale y cut ax
  have co : DifferentiableAt ℝ (fun z => w.main.atomCos (.inr a,k) (w.point z)) y := by
    rw [actual]
    exact atoms.1.differentiableAt
  have si : DifferentiableAt ℝ (fun z => w.main.atomSin (.inr a,k) (w.point z)) y := by
    rw [actual]
    exact atoms.2.1.differentiableAt
  exact ⟨co,si,registeredPacketMode_firstJet w (.inr a,k) y phase co si⟩

/-- Directional material derivative of one actual primitive entry.
The four terms arise from the old column, varying scalar weight, the
true packet atoms, and motion of the old frame at the same point. -/
theorem registered_material_entry_velocity_jet (A : Data) (h : Fin ((n+1).choose 2)) (i : Fin q) :
    let w := A.window
    let y := A.point
    let axis := fun z => A.old.frame z (EuclideanSpace.basisFun (Fin q) ℝ i)
    let old := registeredOldColumnEntry A h i
    let weight := registeredPacketColumnWeight A h i
    let mode := fun a z => registeredPacketMode w z a
    let entry := fun z => (registeredMaterialColumn w A.old A.rows A.slots A.primal A.coefficients A.first z h) i
    DifferentiableAt ℝ old y → DifferentiableAt ℝ axis y →
    (∀ a, DifferentiableAt ℝ (weight a) y) →
    (∀ l, DifferentiableAt ℝ (w.main.phase l) (w.point y)) →
    (∀ a, DifferentiableAt ℝ (fun z => w.main.atomCos a (w.point z)) y) →
    (∀ a, DifferentiableAt ℝ (fun z => w.main.atomSin a (w.point z)) y) →
    DifferentiableAt ℝ entry y ∧ ∀ t,
      fderiv ℝ entry y t = fderiv ℝ old y t + ∑ a : Lab × Fin 2,
        (fderiv ℝ (weight a) y t * inner ℝ (axis y) (mode a y) +
          weight a y * (inner ℝ (axis y) (registeredPacketAtomDerivative w a y t) +
            inner ℝ (fderiv ℝ axis y t) (mode a y))) := by
  intro w y axis old weight mode entry ho hd hw hp hc hs
  let pairing := fun a z => inner ℝ (axis z) (mode a z)
  have formula (a) := registeredPacketMode_firstJet w a y (hp a.1) (hc a) (hs a)
  have pair (a) : DifferentiableAt ℝ (pairing a) y := hd.inner ℝ (formula a).1
  let term := fun a z => weight a z * pairing a z
  have terms (a) : DifferentiableAt ℝ (term a) y := (hw a).mul (pair a)
  have total : DifferentiableAt ℝ (fun z => ∑ a, term a z) y := DifferentiableAt.fun_sum fun a _ => terms a
  have eqn : entry = fun z => old z + ∑ a, term a z := by
    funext z
    change registeredOldColumnEntry A h i z + A.old.gain w.C i z * ∑ a : Lab × Fin 2,
      pairing a z * materialSquareRow ((terminalCovectorBasis A.primal).equivFun
        (fderiv ℝ (w.main.phase a.1) (w.point z))) h = _
    rw [Finset.mul_sum]
    apply congrArg (fun v : ℝ => old z+v)
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [term,weight,registeredPacketColumnWeight,w]
    ring
  rw [eqn]
  refine ⟨ho.add total,?_⟩
  intro t
  rw [fderiv_fun_add ho total,fderiv_fun_sum (fun a _ => terms a)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
  apply congrArg (fun v : ℝ => fderiv ℝ old y t + v)
  apply Finset.sum_congr rfl
  intro a _
  change fderiv ℝ (fun z => weight a z * pairing a z) y t = _
  rw [fderiv_fun_mul (hw a) (pair a)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have dj : fderiv ℝ (pairing a) y t = inner ℝ (axis y) (registeredPacketAtomDerivative w a y t) +
      inner ℝ (fderiv ℝ axis y t) (mode a y) := by
    change fderiv ℝ (fun z => inner ℝ (axis z) (mode a z)) y t = _
    rw [fderiv_inner_apply ℝ hd (formula a).1,(formula a).2 t]
  rw [dj]
  dsimp only [pairing]
  ring

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredPacketMode_firstJet
#print axioms CriticalEmbedding.SignedPencils.P04.registered_material_entry_velocity_jet

#print axioms CriticalEmbedding.SignedPencils.P04.registered_four_slot_mode_firstJet
