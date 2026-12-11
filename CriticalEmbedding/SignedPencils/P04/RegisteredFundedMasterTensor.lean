import CriticalEmbedding.SignedPencils.P04.RegisteredMasterInventory

/-! # Master tensors on the named output of the actual carried graph

The terminal four-part packet and the funded table use identical axis,
site and bank names. The three public modes retain their individual
native phase and covector. The tensor formula includes the pulse axis.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Matrix Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open scoped BigOperators Classical ContDiff InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M Res Ord Site Reg : Type*} {n d m k a l : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,Eu n) ∞ M] [Fintype Reg] [Fintype Site]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Modes" => Fin 2 × Fin l

/-- Name the original `m` ordinary receivers and the one pulse receiver
in their physical vertical order. -/
def registeredMasterSlot (j : Fin (m+1)) : Option (Fin m) := Fin.lastCases none some j

@[simp] theorem terminalOptionSlot_registeredMasterSlot (j : Fin (m+1)) :
    terminalOptionSlot (registeredMasterSlot j) = j := by
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [registeredMasterSlot,terminalOptionSlot]

theorem registeredMasterSlot_injective : Function.Injective (registeredMasterSlot (m:=m)) := by
  intro i j h
  simpa only [terminalOptionSlot_registeredMasterSlot] using congrArg terminalOptionSlot h

/-- Evaluate the physical normal acceleration on its very own receiving
axis. The site amplitude here is the original sum over funded sites,
and the code matrix acts on the original detector attached to that axis. -/
theorem realized_funded_master_tensor (data : Recipe M m k) (P u : M → Eu d)
    (b : M → Eu (m+1)) (δ₀ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u)
    (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → FiniteInstallationFamily.Scale) (μ : Fin m → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
    (doors : let cols := actualGraphColumns data P u b δ₀ hi door weak hw
      let st := realize (n:=n) data cols (referenceGraph u b δ₀) r μ rp up
      ∀ j≤m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F)
    (inv : Eu n → M) (T : TerminalFourierData Reg Res Modes (Eu n) (fun x => normalSpace (I:=IM) P (inv x)))
    (base : FourPartData Ord Res (Fin (m+1)) Modes Site (Eu n))
    (target : Site → Fin (m+1)) (receiver : Fin (m+1) → Fin 2) (cut : Site → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin l) (Fin a) ℝ) (detector : Fin (m+1) → Fin a → ℝ)
    (c : Eu n) (s : FiniteInstallationFamily.Scale) (y v w : Eu n) (i : Fin (m+1)) :
    let x := c+(s:ℝ) • y
    let L := fun x => realizedTerminalSplit data P u b δ₀ hu hb hi door weak hw weight unit r μ rp up doors (inv x)
    let four := registeredFundedMasterData base target receiver (fun t => cut t ∘ inv) δ C detector
    let p := carriedMainPacket T four L id
    let φ := fun (t : Modes) (h : Fin 3) => T.read (T.masterRow (t,h))
    inner ℝ (terminalNamedAxis (L x) i) (packetAcceleration p c s y v w) =
      δ * siteAmplitude target cut i (inv x) * ∑ j : Fin l, C.mulVec (detector i) j *
        ∑ h : Fin 3, -Real.cos (φ (receiver i,j) h x/(s:ℝ)) *
          fderiv ℝ (φ (receiver i,j) h) x v * fderiv ℝ (φ (receiver i,j) h) x w := by
  intro x L four p φ
  let mode := fun (t : Modes) (h : Fin 3) => -Real.cos (φ t h x/(s:ℝ)) *
    fderiv ℝ (φ t h) x v * fderiv ℝ (φ t h) x w
  have projection := (realizedGraphTerminal_projections data P u b δ₀ hu hb hi door weak hw weight unit
    r μ rp up doors inv T four registeredMasterSlot c s y v w).1 (registeredMasterSlot i)
  have idx : (terminalOptionSlot ∘ (registeredMasterSlot (m:=m))) = id :=
    funext terminalOptionSlot_registeredMasterSlot
  rw [idx,terminalOptionSlot_registeredMasterSlot] at projection
  rw [projection]
  have sum := registered_funded_master_entry_sum base target receiver (fun t => cut t ∘ inv) δ C detector i x mode
  refine Eq.trans ?_ sum
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : i=e.1.val
  · have hs := congrArg registeredMasterSlot he
    simp only [hs,he,ite_true]
    dsimp only [mode,φ,x,four]
    rw [div_eq_mul_inv]
    try rw [mul_comm ((s : ℝ)⁻¹)]
    ring
  · have hs : registeredMasterSlot i ≠ registeredMasterSlot e.1.val := fun eq => he (registeredMasterSlot_injective eq)
    simp only [hs,ite_false,Ne.symm he]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.realized_funded_master_tensor
