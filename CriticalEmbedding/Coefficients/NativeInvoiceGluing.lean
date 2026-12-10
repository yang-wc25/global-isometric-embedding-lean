import CriticalEmbedding.Coefficients.NativeInvoiceEventBounds
import CriticalEmbedding.Coefficients.FundedMaterialSites
import CriticalEmbedding.Installation.FiniteInstallationFamily
import CriticalEmbedding.Installation.TangentLift
import CriticalEmbedding.Coefficients.CoupledFundedInertia
import CriticalEmbedding.Incidence.CoupledQuintuplePayment
import CriticalEmbedding.Coefficients.OriginalPulseMarkedPacket
import CriticalEmbedding.Endpoint.RealizedShapeHistory
import GlobalEmbedding.Paper.FreeGramRightInverse

/-!
# The original funded invoice as one global material table

The combinatorial funding and partition below use exactly the old-pair,
master-pair and receiver entries of the installed invoice.  The private
potentials are selected once before any chart.  Their chart derivatives
read the original plan, so the resulting global terminal correction and
every local installed window use the same coefficients.

All indexing depends only on the original finite debit sets.  No point
of the manifold is required by the definitions.  The proof that the
global private potentials exist treats the empty manifold explicitly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace CriticalEmbedding.Endpoint

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper
open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget.InstalledPacket Installation.ElectedHarmonics Stress
open Convergence Convergence.Smoothing
open scoped Classical ContDiff BigOperators Topology AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

attribute [local instance] Coefficients.FlagStarRows.rewrittenPlaneFintype
  Coefficients.FlagStarRows.rewrittenFlagFintype

open Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open CriticalEmbedding.NewBatch09 Installation.TerminalShapeBudget Installation.DonorGramJets
open Installation.NativeAccelerationJets
open scoped InnerProductSpace

/- These are the concrete funding, phase and chart rows needed to read
an invoice. They precede all scale choices and the later estimates for
the installed map. -/
namespace InvoicePrimitives

section JetLift

variable {n N d : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

def jetWithNativeTangentLift (w : Window Reg Lab Donor Copy n d N) :
    Window Reg Lab Donor Copy n d N :=
  {w with lift:=fun x => freeGramRightInverse (fderiv ℝ w.old (undoTerminalPoint w x))}

end JetLift
section ReceiptPullbacks

variable {n m N : ℕ} {Reg Ord Res Ax Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]
local notation "Src" => Eu n
local notation "Dst" => Eu N

def receiptCarriedWindow (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (phase : Fin (m+1) → Src → ℝ) (strength : Fin (m+1) → Src → ℝ)
    (physical : Src → Dst) (w : Window Reg (Label data) Donor Copy n N N) :
    Window Reg (Label data) Donor Copy n N N :=
  {w with
    main := fundedCarriedMainPacket T data L receive
    old := nativePosition physical w.center w.scale
    receiverSize := receivingScale data (fun a x => fundedTerminalNamedAxis (L x) (receive a))
      (fun a => strength (receive a))
    receiverFirst := receivingFirst data (fun a => fderiv ℝ (phase (receive a)))
    donorPhase := fun j => phase (pay j).castSucc
    donorStrength := fun j y => strength (pay j).castSucc (w.point y)
    donorColumn := fun j y => fundedTerminalNamedAxis (L (w.point y)) (pay j).castSucc}

/-- Smoothness of the actual receiver bill in a chart. A residual
receiver is zero, and a master receiver uses only the product of the
site cutoff with the held strength. The weak inputs are already masked. -/
private theorem chartInvoiceAmount_smooth
    (T : TerminalFourierData Reg Res Mode Src W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst)
    (receive : Ax → Fin (m+1)) (size : Ax → Src → ℝ) (U : Set Src)
    (cosine : ∀ i ∈ H.residual, ∀ h, ContDiffOn ℝ ∞
      (fun x => H.residualMask i x • fundedTerminalWeakReader (L x) (T.cosAccel i x h)) U)
    (sine : ∀ i ∈ H.residual, ∀ h, ContDiffOn ℝ ∞
      (fun x => H.residualMask i x • fundedTerminalWeakReader (L x) (T.sinAccel i x h)) U)
    (axes : ∀ j, ContDiffOn ℝ ∞ (fun x => fundedTerminalNamedAxis (L x) j) U)
    (cut : ∀ i ∈ H.axes, ∀ j ∈ H.sites i, ContDiffOn ℝ ∞ (H.cutoff j) U)
    (held : ∀ i ∈ H.axes, ∀ j ∈ H.sites i, ContDiffOn ℝ ∞ (fun x => H.cutoff j x * size i x) U) :
    let p := fundedCarriedMainPacket T H L receive
    let scale := receivingScale H (fun i x => fundedTerminalNamedAxis (L x) (receive i)) size
    ∀ o, ContDiffOn ℝ ∞ (p.amplitude scale o) U := by
  classical
  intro p scale o
  have atoms (a : MainPacket.Atom (Label H)) :
      ContDiffOn ℝ ∞ (p.atomCos a) U ∧ ContDiffOn ℝ ∞ (p.atomSin a) U := by
    rcases a with ⟨i,h⟩
    let r := (TerminalFourierData.harmonicOrder h : ℝ)⁻¹
    cases i with
    | inl i =>
      constructor
      · apply ((sine i i.property h).const_smul (-r)).congr
        intro x _
        exact (funded_actual_weak_invoice_atoms T H L receive i h x).1.trans
          (smul_comm (H.residualMask i x) (-r) (fundedTerminalWeakReader (L x) (T.sinAccel i x h)))
      · apply ((cosine i i.property h).const_smul r).congr
        intro x _
        exact (funded_actual_weak_invoice_atoms T H L receive i h x).2.trans
          (smul_comm (H.residualMask i x) r (fundedTerminalWeakReader (L x) (T.cosAccel i x h)))
    | inr i =>
      let axis := fun x => fundedTerminalNamedAxis (L x) (receive i.1)
      let op := p.transport (.inr i)
      let c := H.masterAmplitude * H.code i.1 i.2.2.1
      have fixes (x : Src) : op x (axis x) = axis x := by
        change inner ℝ (axis x) (axis x) • axis x = _
        have unit : ‖axis x‖ = 1 := fundedTerminalNamedAxis_norm _ _
        rw [real_inner_self_eq_norm_sq,unit,one_pow,one_smul]
      have zero : ContDiffOn ℝ ∞ (fun _ : Src => (0 : Dst)) U := contDiffOn_const
      constructor
      · apply zero.congr
        intro x _
        change H.cutoff i.2.1 x • op x ((-r) • (0 : Dst)) = 0
        rw [smul_zero,map_zero,smul_zero]
      · have slot : ContDiffOn ℝ ∞ (fun x => if h = 0 then (-c) • axis x else (0 : Dst)) U := by
          by_cases hz : h = 0
          · simp only [if_pos hz]
            exact (axes (receive i.1)).const_smul (-c)
          · simpa only [if_neg hz] using zero
        apply ((cut i.1 i.1.property i.2.1 i.2.1.property).smul (slot.const_smul r)).congr
        intro x _
        change H.cutoff i.2.1 x • op x (r • (if h=0 then (-c) • axis x else (0 : Dst))) =
          H.cutoff i.2.1 x • (r • (if h=0 then (-c) • axis x else (0 : Dst)))
        split_ifs <;> simp only [map_smul,fixes,map_zero]
  cases o with
  | inl pair =>
    by_cases hz : p.eventRow (.inl pair) = 0
    · have eq : p.amplitude scale (.inl pair) = fun _ => 0 := by
        funext x
        rw [MainPacket.amplitude,if_pos hz]
      rw [eq]
      exact contDiffOn_const
    have eq : p.amplitude scale (.inl pair) = p.quadCoeff pair := by
      funext x
      rw [MainPacket.amplitude,if_neg hz]
    rw [eq]
    rcases pair with ⟨⟨i,j⟩,ch⟩
    obtain ⟨ci,si⟩ := atoms i
    obtain ⟨cj,sj⟩ := atoms j
    have four : ch=0 ∨ ch=1 ∨ ch=2 ∨ ch=3 := by omega
    rcases four with rfl | rfl | rfl | rfl
    · exact ((ci.inner ℝ cj).add (si.inner ℝ sj)).div_const 2
    · exact ((ci.inner ℝ cj).sub (si.inner ℝ sj)).div_const 2
    · exact ((si.inner ℝ cj).sub (ci.inner ℝ sj)).div_const 2
    · exact ((si.inner ℝ cj).add (ci.inner ℝ sj)).div_const 2
  | inr recvr =>
    rcases recvr with ⟨⟨i,h⟩,tag⟩
    have zero : ContDiffOn ℝ ∞ (fun _ : Src => (0 : ℝ)) U := contDiffOn_const
    cases i with
    | inl i =>
      apply zero.congr
      intro x _
      simp [MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,scale,receivingScale]
    | inr i =>
      let a := -2*H.masterAmplitude*H.code i.1 i.2.2.1
      have weighted : ContDiffOn ℝ ∞ (fun x => a * (H.cutoff i.2.1 x * size i.1 x)) U :=
        contDiffOn_const.mul (held i.1 i.1.property i.2.1 i.2.1.property)
      by_cases ht : h=0 ∧ tag=false
      · apply weighted.congr
        intro x _
        exact (funded_receiver_signed_scalar T H L receive size i h tag x).trans
          (by rw [if_pos ht]; exact mul_assoc a _ _)
      · apply zero.congr
        intro x _
        exact (funded_receiver_signed_scalar T H L receive size i h tag x).trans (if_neg ht)

end ReceiptPullbacks

section ConcretePlans
variable {n N : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)

def retainedTerminalTarget (s : RetainedSite n («D».beforePulse+1)) : Fin («D».beforePulse+1) :=
  upperSiteLabel s

private def earlierSlot {m : ℕ} (i : Fin (m+1)) (h : i≠Fin.last m) : Fin m :=
  ⟨i.val,by
    have ne : i.val≠m := fun eq => h (Fin.ext eq)
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) ne⟩

def fundedEarlierSlot (j : FullPositions n pos (Fin «D».ordinaryCount))
    (apart : j ≠ ordinaryName («D».reserve ⟨0,by positivity⟩)) : Fin «D».beforePulse :=
  earlierSlot («D».name.symm j) (fun h => apart ((«D».name.apply_symm_apply j).symm.trans
    ((congrArg «D».name h).trans «D».pulse_is_ordinary)))

def bankPayer (a : Fin 2) (j : PaidName (Quints n) (Triples n)) : Fin «D».beforePulse :=
  fundedEarlierSlot «D» (.inr (a,j)) (by intro h; cases h)

def pointPayer (p : RetainedPlanePoint n) : Fin «D».beforePulse :=
  fundedEarlierSlot «D» (.inl (.inl p)) (by intro h; cases h)

def flagPayer (f : Edge (oldIncidence pos)) : Fin «D».beforePulse :=
  fundedEarlierSlot «D» (.inl (.inr (.inl f))) (by intro h; cases h)

def receiverQuintGroup (s : RetainedSite n («D».beforePulse+1)) (p : Primary (count n)) (c : Fin 2) : Quints n :=
  ((p,paidSiteColor s),c)

def receiverFiveNames (s : RetainedSite n («D».beforePulse+1)) (p : Primary (count n)) (c : Fin 2) :
    Fin 5 → Fin «D».beforePulse :=
  fun t => bankPayer «D» (fundedReceiver «D».name (retainedTerminalTarget «D» s)) (.inl (receiverQuintGroup «D» s p c,t))

def pairThreeNames (a : Fin 2) (j : Triples n) : Fin 3 → Fin «D».beforePulse :=
  fun k => bankPayer «D» a (.inr (j,k))

def rightChannelSign (a : Fin 4) : ℤ := ![-1,1,-1,1] a

def leftHarmonic (h : Fin 2) : OldHarmonic :=
  ⟨TerminalFourierData.harmonicOrder h,by fin_cases h <;> decide⟩

def rightHarmonic (h : Fin 2) (ch : Fin 4) : OldHarmonic :=
  ⟨rightChannelSign ch * TerminalFourierData.harmonicOrder h,by fin_cases h <;> fin_cases ch <;> decide⟩

def reversedPayers {κ : Type*} (names : Fin 3 → κ) (j : Fin 3) : κ :=
  names (![0,2,1] j)

def primaryPairFunding (choices : MasterChoices n) (bank : Fin 2)
    (u v : Primary (count n)) (h k : OldHarmonic) (copy : Fin 2) : Funding (Fin «D».beforePulse) :=
  if lt : u<v then
    let j : Triples n := (⟨(u,v),lt⟩,copy)
    .ordinary (h.val:ℝ) (k.val:ℝ) (choices.val.1 bank j) (choices.val.2 bank j) (pairThreeNames «D» bank j)
  else if gt : v<u then
    let j : Triples n := (⟨(v,u),gt⟩,copy)
    .ordinary (h.val:ℝ) (k.val:ℝ) (choices.val.2 bank j) (choices.val.1 bank j) (reversedPayers (pairThreeNames «D» bank j))
  else .diagonal ((h.val:ℝ)+(k.val:ℝ))

def primaryPairShift (bank : Fin 2) (u v : Primary (count n)) (copy : Fin 2)
    (shift : Fin 2 → Triples n → StrongDual ℝ (Eu n)) : StrongDual ℝ (Eu n) :=
  if lt : u<v then shift bank (⟨(u,v),lt⟩,copy)
  else if gt : v<u then shift bank (⟨(v,u),gt⟩,copy)
  else 0

/-- The partition belongs to the unordered paid pair. Thus changing
the order of the two atoms preserves its two smooth pieces. The
diagonal has one copy and no paid positions. -/
def primaryPairPartition (bank : Fin 2) (u v : Primary (count n)) (copy : Fin 2)
    (piece : Fin 2 → PairIndex (count n) → Fin 2 → ℝ) : ℝ :=
  if lt : u<v then piece bank ⟨(u,v),lt⟩ copy
  else if gt : v<u then piece bank ⟨(v,u),gt⟩ copy
  else if copy=0 then 1 else 0

def oldPairNames (j : DistinctOldPair (OldLine n)) : Fin 3 → Fin «D».beforePulse :=
  ![pointPayer «D» (retainedPairPoint (oldRetainedLines n pos) j),
    flagPayer «D» (retainedPairLeft (oldRetainedLines n pos) j),
    flagPayer «D» (retainedPairRight (oldRetainedLines n pos) j)]
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Src" => Eu n
local notation "BankGroup" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

variable {O : Type*}
variable {four : SlowDebit.FourPartData O (OldLabel n) (Fin («D».beforePulse+1))
  (PublicMode n) (RetainedSite n («D».beforePulse+1)) (EuclideanSpace ℝ (Fin n))}

def invoicePrimary (a : MasterEntry four) : Primary (count n) :=
  primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2)

def invoiceCopyGroup (a : MasterEntry four) : BankGroup :=
  (fundedReceiver «D».name (retainedTerminalTarget «D» a.2.1.val),.inl (invoicePrimary «D» a,paidSiteColor a.2.1.val))

def invoicePrivate (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ) (a : MasterEntry four)
    (copy slot : Fin 2) : M → ℝ :=
  CoupledQuint.bankPotential G (invoiceCopyGroup «D» a).1
    (CoupledQuint.privateCoefficient (receiverQuintGroup «D» a.2.1.val (invoicePrimary «D» a) copy) slot)

/-- Restrict the invoice to receiver events. Both copies use one common
partition for their original group. Every individual payer is an
earlier stage of this particular inventory. -/
def fundedReceiverPlan (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ)
    (inv : Src → M) (ε : ℝ) (ψ : BankGroup → Fin 2 → M → ℝ) :
    CopyPlan (MainPacket.ReceiverEvent (Label four) N) (Fin «D».beforePulse) (Fin 2) n where
  scheme o c := match o.1.1 with
    | .inl _ => .unused
    | .inr a => .measuring ε (receiverFiveNames «D» a.2.1.val (invoicePrimary «D» a) c)
  partition o c := match o.1.1 with
    | .inl _ => 0
    | .inr a => ψ (invoiceCopyGroup «D» a) c ∘ inv
  shiftFirst _ _ _ := 0
  baseFirst o c := match o.1.1 with
    | .inl _ => 0
    | .inr a => fderiv ℝ (invoicePrivate «D» G a c 0 ∘ inv)
  stepFirst o c := match o.1.1 with
    | .inl _ => 0
    | .inr a => fderiv ℝ (invoicePrivate «D» G a c 1 ∘ inv)

/-- Complete the receiver restriction into the actual single sum over
pairs and receivers. The pair plan retains all its original labels and
copies. -/
def attachFundedReceivers {L : Type*}
    (pairs : CopyPlan (MainPacket.PairEvent L) (Fin «D».beforePulse) (Fin 2) n)
    (recvs : CopyPlan (MainPacket.ReceiverEvent L N) (Fin «D».beforePulse) (Fin 2) n) :
    CopyPlan (MainPacket.Event L N) (Fin «D».beforePulse) (Fin 2) n where
  scheme := Sum.elim pairs.scheme recvs.scheme
  partition := Sum.elim pairs.partition recvs.partition
  shiftFirst := Sum.elim pairs.shiftFirst recvs.shiftFirst
  baseFirst := Sum.elim pairs.baseFirst recvs.baseFirst
  stepFirst := Sum.elim pairs.stepFirst recvs.stepFirst

def registeredPrivate (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ) (inv : Src → M)
    (a : Fin 2) (j : Triples n) (x : Src) : StrongDual ℝ Src :=
  fderiv ℝ (CoupledQuint.bankPotential G a (DirectedMasterFunding.donor j) ∘ inv) x

private def splitPair {A : Type*} (old : MainPacket.PairEvent ↥four.residual → A)
    (master : MasterEntry four → Fin 2 → MasterEntry four → Fin 2 → Fin 4 → A) (cross : A) :
    MainPacket.PairEvent (Label four) → A
  | (((.inl r,h),(.inl s,k)),ch) => old (((r,h),(s,k)),ch)
  | (((.inr a,h),(.inr b,k)),ch) => master a h b k ch
  | _ => cross

/-- Replace just the physical master/mixed part of the pair plan.
Old residual payments continue to use their own actual pair labels.
Master copies and private shifts are read at their funded bank. -/
def registeredMasterPairs (choices : MasterChoices n)
    (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ) (inv : Src → M)
    (ψ : Fin 2 → PairIndex (count n) → Fin 2 → M → ℝ)
    (old : CopyPlan (MainPacket.PairEvent ↥four.residual) (Fin «D».beforePulse) (Fin 2) n) :
    CopyPlan (MainPacket.PairEvent (Label four)) (Fin «D».beforePulse) (Fin 2) n where
  scheme := splitPair (four:=four) «D» old.scheme (fun a h b k ch c =>
    primaryPairFunding «D» choices a.2.2.1.val.1 (invoicePrimary «D» a) (invoicePrimary «D» b)
      (leftHarmonic h) (rightHarmonic k ch) c) (fun _ => .unused)
  partition := splitPair (four:=four) «D» old.partition (fun a _ b _ _ c x =>
    primaryPairPartition a.2.2.1.val.1 (invoicePrimary «D» a) (invoicePrimary «D» b) c
      (fun bank j d => ψ bank j d (inv x))) (fun _ _ => 0)
  shiftFirst := splitPair (four:=four) «D» old.shiftFirst (fun a _ b _ _ c x =>
    primaryPairShift a.2.2.1.val.1 (invoicePrimary «D» a) (invoicePrimary «D» b) c
      (fun bank j => registeredPrivate «D» G inv bank j x)) (fun _ _ => 0)
  baseFirst := splitPair (four:=four) «D» old.baseFirst (fun _ _ _ _ _ _ _ => 0) (fun _ _ => 0)
  stepFirst := splitPair (four:=four) «D» old.stepFirst (fun _ _ _ _ _ _ _ => 0) (fun _ _ => 0)
variable {Nmin : Fin 2 → ℕ}

def residualScheme (z : NativeInteger n pos Nmin) (i j : OldLine n) (a b : OldHarmonic) :
    Funding (Fin «D».beforePulse) :=
  if eqn : i=j then .diagonal ((a.val:ℝ)+(b.val:ℝ))
  else
    let e : DistinctOldPair (OldLine n) := ⟨(i,j),eqn⟩
    .ordinary (a.val:ℝ) (b.val:ℝ) (z.actualShift (retainedPairLeft (oldRetainedLines n pos) e))
      (z.actualShift (retainedPairRight (oldRetainedLines n pos) e)) (oldPairNames «D» e)

def residualShift (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ) (inv : Src → M)
    (i j : OldLine n) (x : Src) : StrongDual ℝ Src :=
  if eqn : i=j then 0 else
    let e : DistinctOldPair (OldLine n) := ⟨(i,j),eqn⟩
    fderiv ℝ (G (.inl (.inr (.inl (retainedPairPoint (oldRetainedLines n pos) e)))) ∘ inv) x

def registeredResidualPairs (z : NativeInteger n pos Nmin)
    (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ) (inv : Src → M) (rows : Finset (OldLine n)) :
    CopyPlan (MainPacket.PairEvent ↥rows) (Fin «D».beforePulse) (Fin 2) n where
  scheme o _ := residualScheme «D» z o.1.1.1 o.1.2.1 (leftHarmonic o.1.1.2) (rightHarmonic o.1.2.2 o.2)
  partition _ copy _ := if copy=0 then 1 else 0
  shiftFirst o _ := residualShift «D» G inv o.1.1.1 o.1.2.1
  baseFirst _ _ _ := 0
  stepFirst _ _ _ := 0

abbrev nativeInvoicePlan {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (inv : Eu n → M) (ε : ℝ) (ψ : BankGroup → Fin 2 → M → ℝ)
    (data : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site (Eu n)) :=
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
  let old := registeredResidualPairs «D» z G inv data.residual
  let pairs : CopyPlan (MainPacket.PairEvent (Label data)) (Fin «D».beforePulse) (Fin 2) n := registeredMasterPairs (four:=data) «D» m G inv (fun bank j => ψ (bank,.inr j)) old
  attachFundedReceivers (L:=Label data) (N:=N) «D» pairs (fundedReceiverPlan (N:=N) (four:=data) «D» G inv ε ψ)
end ConcretePlans

section PhysicalMaterials

variable {n d N : ℕ} {Reg Lab Donor Copy M : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]

/-- The four first rows of an invoice are actual first derivatives of
their material phases. This construction keeps a diagonal's left row
and both private rows of a measuring copy. The angular derivative
belongs to the same global event phase. -/
def terminalScalarMaterials
    (scheme : MainPacket.Event Lab d → Copy → Funding Donor)
    (part : MainPacket.Event Lab d → Copy → M → ℝ)
    (amp angle left right : MainPacket.Event Lab d → M → ℝ)
    (shift step : MainPacket.Event Lab d → Copy → M → ℝ) (col : Donor → M → Eu N) :
    TerminalReceiverMaterials Lab Donor Copy M n d N where
  scheme := scheme
  partition := part
  amplitude := amp
  phase := angle
  leftFirst o x := mvfderiv (IM n) (left o) x
  rightFirst o x := mvfderiv (IM n) (right o) x
  shiftFirst o g x := mvfderiv (IM n) (shift o g) x
  stepFirst o g x := mvfderiv (IM n) (step o g) x
  column := col

private theorem terminal_scalar_first_chart (f : M → ℝ) (h : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ f)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) {z : Eu n} (hz : z∈e.target) :
    fderiv ℝ (f ∘ (e.symm : Eu n → M)) z = (mvfderiv (IM n) f (e.symm z)).comp (inverseChartDifferential e z) := by
  ext v
  exact (chartPhase_apply f h e he z hz v).symm

/-- Convert the native firsts of the four original scalar slots into
the global tangent fibers used by the same physical receiver material.
The remaining identifications are scalar values and true named columns. -/
theorem terminal_scalar_material_reads
    (scheme : MainPacket.Event Lab d → Copy → Funding Donor)
    (part : MainPacket.Event Lab d → Copy → M → ℝ)
    (amp angle left right : MainPacket.Event Lab d → M → ℝ)
    (shift step : MainPacket.Event Lab d → Copy → M → ℝ) (col : Donor → M → Eu N)
    (hl : ∀ o, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (left o)) (hr : ∀ o, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (right o))
    (hs : ∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (shift o g)) (ht : ∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (step o g))
    (w : Window Reg Lab Donor Copy n d N) (e : OpenPartialHomeomorph M (Eu n))
    (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) (U : Set (Eu n)) (inside : U⊆e.target)
    (sc : w.plan.scheme=scheme)
    (partition : ∀ o g z, z∈U → w.plan.partition o g z=part o g (e.symm z))
    (amplitude : ∀ o z, z∈U → w.main.amplitude w.receiverSize o z=amp o (e.symm z))
    (ph : ∀ o, EqOn (w.main.eventPhase o) (angle o ∘ (e.symm : Eu n → M)) U)
    (l : ∀ o, EqOn (w.main.firstLeft w.receiverFirst o) (fderiv ℝ (left o ∘ (e.symm : Eu n → M))) U)
    (r : ∀ o, EqOn (w.main.firstRight w.receiverFirst o) (fderiv ℝ (right o ∘ (e.symm : Eu n → M))) U)
    (sh : ∀ o g, EqOn (w.plan.shiftFirst o g) (fderiv ℝ (shift o g ∘ (e.symm : Eu n → M))) U)
    (st : ∀ o g, EqOn (w.plan.stepFirst o g) (fderiv ℝ (step o g ∘ (e.symm : Eu n → M))) U)
    (columns : ∀ j y, y∈w.domain → w.donorColumn j y=col j (e.symm (w.point y))) :
    (terminalScalarMaterials scheme part amp angle left right shift step col).Reads w e U := by
  exact ⟨sc,partition,amplitude,ph,
    fun o z hz => (l o hz).trans (terminal_scalar_first_chart _ (hl o) e he (inside hz)),
    fun o z hz => (r o hz).trans (terminal_scalar_first_chart _ (hr o) e he (inside hz)),
    fun o g z hz => (sh o g hz).trans (terminal_scalar_first_chart _ (hs o g) e he (inside hz)),
    fun o g z hz => (st o g hz).trans (terminal_scalar_first_chart _ (ht o g) e he (inside hz)),columns⟩

/-- Pair events use the sum or difference of the two harmonic rows.
Receiver events use just their original harmonic row. -/
theorem funded_event_phase_regular (p : MainPacket Reg Lab n d N) (U : Set (Eu n))
    (phase : ∀ i, ContDiffOn ℝ ∞ (p.phase i) U) : ∀ o, ContDiffOn ℝ ∞ (p.eventPhase o) U := by
  have atom (i : MainPacket.Atom Lab) : ContDiffOn ℝ ∞ (fun y => p.slow y (p.atomRow i)) U := by
    apply ((phase i.1).const_smul (TerminalFourierData.harmonicOrder i.2 : ℝ)).congr
    intro y _
    unfold MainPacket.atomRow
    rw [map_zsmul]
    simp only [Pi.smul_apply, MainPacket.phase, zsmul_eq_mul, smul_eq_mul]
  rintro (⟨⟨i,j⟩,ch⟩ | ⟨i,tag⟩)
  · have sub : ContDiffOn ℝ ∞ (fun y => p.slow y (p.atomRow i - p.atomRow j)) U := by
      apply ((atom i).sub (atom j)).congr
      intro y _
      exact map_sub (p.slow y) _ _
    have add : ContDiffOn ℝ ∞ (fun y => p.slow y (p.atomRow i + p.atomRow j)) U := by
      apply ((atom i).add (atom j)).congr
      intro y _
      exact map_add (p.slow y) _ _
    fin_cases ch
    · exact sub
    · exact add
    · exact sub
    · exact add
  · exact atom i

/-- Each remainder is a fixed linear combination of the actual first
rows. The measuring branch retains its full inverse coupling and its
two distinct shifts. The diagonal branch has an independent bill. -/
theorem funded_remainder_smooth (s : Funding Donor) (a b k shift step : Eu n → StrongDual ℝ (Eu n))
    (U : Set (Eu n)) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hk : ContDiffOn ℝ ∞ k U) (hs : ContDiffOn ℝ ∞ shift U) (ht : ContDiffOn ℝ ∞ step U) :
    ContDiffOn ℝ ∞ (fun x => s.remainder (a x) (b x) (k x) (shift x) (step x)) U := by
  cases s with
  | unused => exact contDiffOn_const
  | diagonal t => exact ha.const_smul t⁻¹
  | ordinary l j v w name => exact (((ha.const_smul w).add (hb.const_smul v)).sub (hs.const_smul (2*v*w))).const_smul (l*v+j*w)⁻¹
  | measuring t name => exact (((ht.const_smul (2:ℝ)).add (ha.const_smul (20*t))).add (hk.const_smul (65:ℝ))).const_smul (-((t^2)⁻¹))

/-- Smoothness of an unlifted physical funding copy in its material
chart. Each derivative comes from its actual scalar field. No inverse
Gram estimate or bound for an already assembled tangential position
is used in this step. -/
theorem funded_scalar_remainder_smooth
    (fund : Funding Donor) (part amp left right angle shift step : M → ℝ)
    (hp : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ part) (ha : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ amp)
    (hl : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ left) (hr : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ right)
    (hw : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ angle) (hs : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ shift)
    (ht : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ step)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) :
    ContDiffOn ℝ ∞ (fun z =>
      let x := e.symm z
      let Iₓ := inverseChartDifferential e z
      (part x*amp x) • fund.remainder ((mvfderiv (IM n) left x).comp Iₓ)
        ((mvfderiv (IM n) right x).comp Iₓ) ((mvfderiv (IM n) angle x).comp Iₓ)
        ((mvfderiv (IM n) shift x).comp Iₓ) ((mvfderiv (IM n) step x).comp Iₓ)) e.target := by
  let inv := (e.symm : Eu n → M)
  let der := fun (f : M → ℝ) => fderiv ℝ (f ∘ inv)
  have reg (f : M → ℝ) (hf : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ f) :
      ContDiffOn ℝ ∞ (f ∘ inv) e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have df (f : M → ℝ) (hf : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ f) :
      ContDiffOn ℝ ∞ (der f) e.target :=
        ((contDiffOn_infty_iff_fderiv_of_isOpen e.open_target).mp (reg f hf)).2
  have remainder := funded_remainder_smooth fund (der left) (der right) (der angle) (der shift) (der step)
    e.target (df left hl) (df right hr) (df angle hw) (df shift hs) (df step ht)
  apply (((reg part hp).mul (reg amp ha)).smul remainder).congr
  intro z hz
  change _ = (part (e.symm z)*amp (e.symm z)) •
    fund.remainder (der left z) (der right z) (der angle z) (der shift z) (der step z)
  dsimp only [der, inv]
  rw [terminal_scalar_first_chart left hl e he hz,
    terminal_scalar_first_chart right hr e he hz,terminal_scalar_first_chart angle hw e he hz,
    terminal_scalar_first_chart shift hs e he hz,terminal_scalar_first_chart step ht e he hz]

end PhysicalMaterials

section PhysicalPacket

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site Donor Copy M : Type*} [Fintype Reg]
  [Fintype Donor] [Fintype Copy] [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

abbrev physicalTerminalLabels («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) :=
  ↥«D».residual ⊕ (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)

/-- Pointwise restriction of the original split and all four parts of
the same debit. This includes its fixed integer rows. -/
def terminalCarriedChart (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (pull : Eu n → M) : MainPacket Reg (physicalTerminalLabels «D») n N N :=
  fundedCarriedMainPacket (terminalFourierChartData T pull) (terminalDebitChartData «D» pull)
    (fun z => L (pull z)) receive

private theorem invoice_rows_same (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (pull pin : Eu n → M) (o : MainPacket.Event (physicalTerminalLabels «D») N) :
    (terminalCarriedChart T «D» L receive pull).eventRow o =
      (terminalCarriedChart T «D» L receive pin).eventRow o := by
  have same (i : physicalTerminalLabels «D») :
      (terminalCarriedChart T «D» L receive pull).row i =
        (terminalCarriedChart T «D» L receive pin).row i := by cases i <;> rfl
  cases o <;> simp only [MainPacket.eventRow,MainPacket.atomRow,same]

/-- The actual global scalar amplitude of an event. It uses only
point evaluations of the split, the four debit components and the
receiver's strength. The constant map is used only for evaluating
these zeroth-order slots. All firsts are taken in actual charts. -/
def terminalEventAmount (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (strength : Ax → M → ℝ) (o : MainPacket.Event (physicalTerminalLabels «D») N) (x : M) : ℝ :=
  let pin := fun _ : Eu n => x
  let size := receivingScale (terminalDebitChartData «D» pin)
    (fun i z => fundedTerminalNamedAxis (L (pin z)) (receive i)) (fun i z => strength i (pin z))
  (terminalCarriedChart T «D» L receive pin).amplitude size o 0

/-- Restriction to every actual chart commutes with the full event
invoice, both for signed pairs and for receivers. There is no new
choice of a common amplitude on chart overlaps. -/
theorem terminalEventAmount_chart (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (strength : Ax → M → ℝ) (pull : Eu n → M) (o : MainPacket.Event (physicalTerminalLabels «D») N) (z : Eu n) :
    let size := receivingScale (terminalDebitChartData «D» pull)
      (fun i y => fundedTerminalNamedAxis (L (pull y)) (receive i)) (fun i y => strength i (pull y))
    (terminalCarriedChart T «D» L receive pull).amplitude size o z=
      terminalEventAmount (n:=n) T «D» L receive strength o (pull z) := by
  intro size
  let pin := fun _ : Eu n => pull z
  let p := terminalCarriedChart T «D» L receive pull
  let q := terminalCarriedChart T «D» L receive pin
  let other := receivingScale (terminalDebitChartData «D» pin)
    (fun i y => fundedTerminalNamedAxis (L (pin y)) (receive i)) (fun i y => strength i (pin y))
  have mask (i : physicalTerminalLabels «D») : p.mask i z=q.mask i 0 := by cases i <;> rfl
  have transport (i : physicalTerminalLabels «D») : p.transport i z=q.transport i 0 := by cases i <;> rfl
  have coef (i : physicalTerminalLabels «D») : p.accel i z=q.accel i 0 := by cases i <;> rfl
  have receiver (i : physicalTerminalLabels «D» × Fin N) : size i z=other i 0 := by
    rcases i with ⟨i,k⟩; cases i <;> rfl
  change p.amplitude size o z=q.amplitude other o 0
  cases o with
  | inl e =>
    have rows : p.eventRow (.inl e)=q.eventRow (.inl e) :=
      invoice_rows_same T «D» L receive pull pin (.inl e)
    simp only [MainPacket.amplitude,rows,MainPacket.quadCoeff,MainPacket.atomCos,MainPacket.atomSin,
      mask,transport,coef]
  | inr e =>
    simp only [MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,mask,coef,receiver]

def terminalEventAngle (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (o : MainPacket.Event (physicalTerminalLabels «D») N) (x : M) : ℝ :=
  (terminalCarriedChart T «D» L receive (fun _ : Eu n => x)).eventPhase o 0

theorem terminalEventAngle_chart (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (pull : Eu n → M) (o : MainPacket.Event (physicalTerminalLabels «D») N) :
    (terminalCarriedChart T «D» L receive pull).eventPhase o=
      terminalEventAngle (n:=n) T «D» L receive o ∘ pull := by
  funext z
  let pin := fun _ : Eu n => pull z
  let p := terminalCarriedChart T «D» L receive pull
  let q := terminalCarriedChart T «D» L receive pin
  change p.slow z (p.eventRow o) = q.slow 0 (q.eventRow o)
  have rows : p.eventRow o = q.eventRow o := invoice_rows_same T «D» L receive pull pin o
  rw [rows]
  rfl

end PhysicalPacket

section OriginalWindow

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site Donor Copy M : Type*} [Fintype Reg]
  [Fintype Donor] [Fintype Copy] [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private theorem registeredReadSmooth (T : TerminalFourierData Reg Res Mode M W)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow) (row : Reg → ℤ) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (T.read row) := by
  change ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun x => ∑ i : Reg, (row i : ℝ) * T.slow x i)
  apply ContMDiff.sum
  intro i _
  exact (show ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (row i : ℝ)) from contMDiff_const).mul
    ((contMDiff_pi_module_iff.mp slow) i)

def terminalLabelAngle (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) (i : physicalTerminalLabels «D») : M → ℝ :=
  T.read (match i with | .inl j => T.residualRow j | .inr j => T.masterRow (j.2.2.1,j.2.2.2))

theorem terminalLabelAngle_chart (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (pull : Eu n → M) (i : physicalTerminalLabels «D») :
    (terminalCarriedChart T «D» L receive pull).phase i=terminalLabelAngle T «D» i ∘ pull := by
  funext z
  cases i with
  | inl j => exact div_one _
  | inr j => exact div_one _

/-- Choose the left or right first using its true pair entry. A
receiver reads the phase of its ordinary (or last pulse) axis, with
the zero covector on residual receivers. -/
def terminalInvoiceSide (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) (receive : Ax → Fin (m+1))
    (phase : Fin (m+1) → M → ℝ) (right : Bool) :
    MainPacket.Event (physicalTerminalLabels «D») N → M → ℝ
  | .inl p => terminalLabelAngle T «D» (if right then p.1.2.1 else p.1.1.1)
  | .inr p => match p.1.1 with | .inl _ => fun _ => 0 | .inr a => phase (receive a.1)

theorem terminalInvoiceSide_smooth (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) (receive : Ax → Fin (m+1))
    (phase : Fin (m+1) → M → ℝ) (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (hp : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (phase i)) (right : Bool)
    (o : MainPacket.Event (physicalTerminalLabels «D») N) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (terminalInvoiceSide T «D» receive phase right o) := by
  cases o with
  | inl p => exact registeredReadSmooth T slow _
  | inr p =>
    rcases p with ⟨⟨i,h⟩,tag⟩
    cases i with
    | inl j => exact contMDiff_const
    | inr j => exact hp _

def terminalCarriedMaterials (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (phase strength : Fin (m+1) → M → ℝ)
    (scheme : MainPacket.Event (physicalTerminalLabels «D») N → Copy → Funding Donor)
    (part shift step : MainPacket.Event (physicalTerminalLabels «D») N → Copy → M → ℝ) :
    TerminalReceiverMaterials (physicalTerminalLabels «D») Donor Copy M n N N :=
  terminalScalarMaterials scheme part (terminalEventAmount (n:=n) T «D» L receive (fun i => strength (receive i)))
    (terminalEventAngle (n:=n) T «D» L receive) (terminalInvoiceSide T «D» receive phase false)
    (terminalInvoiceSide T «D» receive phase true) shift step (fun j x => fundedTerminalNamedAxis (L x) (pay j).castSucc)

/-- The same lifted, installed and funded window reads the global
material table. Only the plan's raw copy functions remain as inputs.
Its old map, paying column, event amplitude, angle and left/right
firsts are read from the original installation constructors. -/
theorem terminal_carried_material_reads (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (phase strength : Fin (m+1) → M → ℝ)
    (scheme : MainPacket.Event (physicalTerminalLabels «D») N → Copy → Funding Donor)
    (part shift step : MainPacket.Event (physicalTerminalLabels «D») N → Copy → M → ℝ)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow) (ph : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (phase i))
    (hs : ∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (shift o g)) (ht : ∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (step o g))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) (U : Set (Eu n)) (inside : U⊆e.target)
    (F : M → Eu N) (start : Window Reg (physicalTerminalLabels «D») Donor Copy n N N) :
    let pull := (e.symm : Eu n → M)
    let w := jetWithNativeTangentLift (receiptCarriedWindow (terminalFourierChartData T pull) (terminalDebitChartData «D» pull)
      (fun z => L (pull z)) receive pay (fun i => phase i ∘ pull) (fun i => strength i ∘ pull) (F ∘ pull) start)
    start.plan.scheme=scheme →
    (∀ o g z, z∈U → start.plan.partition o g z=part o g (pull z)) →
    (∀ o g, EqOn (start.plan.shiftFirst o g) (fderiv ℝ (shift o g ∘ pull)) U) →
    (∀ o g, EqOn (start.plan.stepFirst o g) (fderiv ℝ (step o g ∘ pull)) U) →
    (terminalCarriedMaterials (n:=n) T «D» L receive pay phase strength scheme part shift step).Reads w e U := by
  intro pull w sc partRead sh st
  apply terminal_scalar_material_reads scheme part _ _ _ _ shift step _
    (terminalInvoiceSide_smooth T «D» receive phase slow ph false)
    (terminalInvoiceSide_smooth T «D» receive phase slow ph true) hs ht w e he U inside sc partRead
    (fun o z _ => terminalEventAmount_chart T «D» L receive (fun i => strength (receive i)) pull o z)
    (fun o z _ => congrFun (terminalEventAngle_chart T «D» L receive pull o) z)
  · intro o z _
    cases o with
    | inl p => exact congrArg (fun f => fderiv ℝ f z) (terminalLabelAngle_chart T «D» L receive pull p.1.1.1)
    | inr p =>
      rcases p with ⟨⟨i,h⟩,b⟩
      cases i with
      | inl j =>
        change 0=fderiv ℝ (fun _ : Eu n => (0:ℝ)) z
        simp
      | inr j => rfl
  · intro o z _
    cases o with
    | inl p => exact congrArg (fun f => fderiv ℝ f z) (terminalLabelAngle_chart T «D» L receive pull p.1.2.1)
    | inr p =>
      rcases p with ⟨⟨i,h⟩,b⟩
      cases i with
      | inl j =>
        change 0=fderiv ℝ (fun _ : Eu n => (0:ℝ)) z
        simp
      | inr j => rfl
  · exact sh
  · exact st
  · intro j y _
    rfl

/-- The amplitude on the manifold is computed by the chart formula
on every chart target. Only the product of cutoff and strength is used. -/
theorem funded_event_amount_smooth (T : TerminalFourierData Reg Res Mode M W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (strength : Fin (m+1) → M → ℝ)
    (cosine : ∀ j∈H.residual, ∀ h : Fin 2, ContMDiff (IM n) (IM N) ∞
      (fun x => H.residualMask j x • fundedTerminalWeakReader (L x) (T.cosAccel j x h)))
    (sine : ∀ j∈H.residual, ∀ h : Fin 2, ContMDiff (IM n) (IM N) ∞
      (fun x => H.residualMask j x • fundedTerminalWeakReader (L x) (T.sinAccel j x h)))
    (columns : ∀ i : Fin (m+1), ContMDiff (IM n) (IM N) ∞ (fun x => fundedTerminalNamedAxis (L x) i))
    (cut : ∀ i∈H.axes, ∀ σ∈H.sites i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (H.cutoff σ))
    (cutStrength : ∀ i∈H.axes, ∀ σ∈H.sites i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞
      (fun x => H.cutoff σ x*strength (receive i) x)) :
    ∀ o, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (terminalEventAmount (n:=n) T H L receive (fun i => strength (receive i)) o) := by
  intro o x
  let e := chartAt (Eu n) x
  have he : e∈IsManifold.maximalAtlas (IM n) ∞ M := IsManifold.chart_mem_maximalAtlas (I:=IM n) _
  have hx : x∈e.source := mem_chart_source _ _
  let pull := (e.symm : Eu n → M)
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  have smooth := chartInvoiceAmount_smooth (terminalFourierChartData T pull) (terminalDebitChartData H pull)
    (fun z => L (pull z)) receive (fun i z => strength (receive i) (pull z)) e.target
    (fun i hi h => ((cosine i hi h).comp_contMDiffOn hs).contDiffOn)
    (fun i hi h => ((sine i hi h).comp_contMDiffOn hs).contDiffOn)
    (fun j => ((columns j).comp_contMDiffOn hs).contDiffOn)
    (fun i hi σ hσ => ((cut i hi σ hσ).comp_contMDiffOn hs).contDiffOn)
    (fun i hi σ hσ => ((cutStrength i hi σ hσ).comp_contMDiffOn hs).contDiffOn) o
  have charted : ContDiffOn ℝ ∞
      (terminalEventAmount (n:=n) T H L receive (fun i => strength (receive i)) o ∘ pull) e.target := by
    apply smooth.congr
    intro z _
    exact (terminalEventAmount_chart T H L receive (fun i => strength (receive i)) pull o z).symm
  apply (((charted.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).contMDiffAt).comp x
    (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,pull,e.left_inv hy]

theorem funded_event_angle_smooth (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow) (o : MainPacket.Event (physicalTerminalLabels «D») N) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (terminalEventAngle (n:=n) T «D» L receive o) := by
  intro x
  let pin := fun _ : Eu n => x
  let p := terminalCarriedChart T «D» L receive pin
  let row := p.eventRow o
  have f : terminalEventAngle (n:=n) T «D» L receive o=T.read row := by
    funext y
    let q := terminalCarriedChart T «D» L receive (fun _ : Eu n => y)
    have eq : q.eventRow o=p.eventRow o :=
      invoice_rows_same T «D» L receive (fun _ : Eu n => y) pin o
    change q.slow 0 (q.eventRow o) = T.read row y
    rw [eq]
    exact div_one (T.read row y)
  rw [f]
  exact registeredReadSmooth T slow row x

/-- Smoothness and the exact displacement of the installed map on the
original manifold. The complete copy remainder is computed before
applying the tangent lift at the preterminal immersion. -/
theorem funded_terminal_installation_smooth (T : TerminalFourierData Reg Res Mode M W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m) (phase strength : Fin (m+1) → M → ℝ)
    (scheme : MainPacket.Event (physicalTerminalLabels H) N → Copy → Funding Donor)
    (part shift step : MainPacket.Event (physicalTerminalLabels H) N → Copy → M → ℝ)
    (Fpre : M → Eu N) (s : {r : ℝ // 0<r}) (μ C : ℝ)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (phaseReg : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (phase i))
    (partReg : ∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (part o g))
    (shiftReg : ∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (shift o g))
    (stepReg : ∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (step o g))
    (Freg : ContMDiff (IM n) (IM N) ∞ Fpre) (Finj : ∀ x, Injective (mfderiv (IM n) (IM N) Fpre x))
    (cosReg : ∀ j∈H.residual, ∀ h : Fin 2, ContMDiff (IM n) (IM N) ∞
      (fun x => H.residualMask j x • fundedTerminalWeakReader (L x) (T.cosAccel j x h)))
    (sinReg : ∀ j∈H.residual, ∀ h : Fin 2, ContMDiff (IM n) (IM N) ∞
      (fun x => H.residualMask j x • fundedTerminalWeakReader (L x) (T.sinAccel j x h)))
    (columns : ∀ i : Fin (m+1), ContMDiff (IM n) (IM N) ∞ (fun x => fundedTerminalNamedAxis (L x) i))
    (cut : ∀ i∈H.axes, ∀ σ∈H.sites i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (H.cutoff σ))
    (cutStrength : ∀ i∈H.axes, ∀ σ∈H.sites i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞
      (fun x => H.cutoff σ x*strength (receive i) x)) :
    let ref := fun x => fundedTerminalWeakReader (L x)
    let axis := fun i x => fundedTerminalNamedAxis (L x) (receive i)
    let mat := terminalCarriedMaterials (n:=n) T H L receive pay phase strength scheme part shift step
    let main := terminalMainPhysical T H ref axis s μ
    let strong := terminalStrongPosition mat s μ C
    let tangent := terminalTangentPosition mat Fpre s μ
    let Fnew := terminalInstalledMap T H ref axis mat Fpre s μ C
    ContMDiff (IM n) (IM N) ∞ main ∧ ContMDiff (IM n) (IM N) ∞ strong ∧
    ContMDiff (IM n) (IM N) ∞ tangent ∧ ContMDiff (IM n) (IM N) ∞ Fnew ∧
    Fnew-Fpre=main+strong+tangent := by
  intro ref axis mat main strong tangent Fnew
  have ampReg := funded_event_amount_smooth T H L receive strength cosReg sinReg columns cut cutStrength
  have angReg := funded_event_angle_smooth T H L receive slow
  have leftReg := terminalInvoiceSide_smooth (N:=N) T H receive phase slow phaseReg false
  have rightReg := terminalInvoiceSide_smooth (N:=N) T H receive phase slow phaseReg true
  have master (i : Ax) (hi : i∈H.axes) (σ : Site) (hσ : σ∈H.sites i) :
      ContMDiff (IM n) (IM N) ∞ (fun x => H.cutoff σ x • axis i x) :=
    (cut i hi σ hσ).smul (columns (receive i))
  have charge (o) (g) (i : Fin (scheme o g).count) :
      ContMDiff (IM n) (IM N) ∞ (fun x => ((mat.partition o g x*mat.amplitude o x)*(mat.scheme o g).weight i) •
        mat.column ((mat.scheme o g).name i) x) :=
    (((partReg o g).mul (ampReg o)).mul contMDiff_const).smul (columns (pay ((scheme o g).name i)).castSucc)
  have copies (x : M) : ∃ a : OpenPartialHomeomorph M (Eu n), a∈IsManifold.maximalAtlas (IM n) ∞ M ∧
      x∈a.source ∧ ∀ o g, ContDiffAt ℝ ∞ (fun z =>
        let y := a.symm z
        let v := inverseChartDifferential a z
        (mat.partition o g y*mat.amplitude o y) • (mat.scheme o g).remainder ((mat.leftFirst o y).comp v)
          ((mat.rightFirst o y).comp v) ((mvfderiv (IM n) (mat.phase o) y).comp v)
          ((mat.shiftFirst o g y).comp v) ((mat.stepFirst o g y).comp v)) (a x) := by
    let a := chartAt (Eu n) x
    have ha : a∈IsManifold.maximalAtlas (IM n) ∞ M := IsManifold.chart_mem_maximalAtlas (I:=IM n) _
    have loc : x∈a.source := mem_chart_source _ _
    refine ⟨a,ha,loc,?_⟩
    intro o g
    exact (funded_scalar_remainder_smooth (scheme o g) _ _ _ _ _ _ _
      (partReg o g) (ampReg o) (leftReg o) (rightReg o) (angReg o) (shiftReg o g) (stepReg o g)
      a ha).contDiffAt (a.open_target.mem_nhds (a.map_source loc))
  obtain ⟨hStrong,hTangent⟩ := terminalReceiverPositions_contMDiff mat Fpre s μ C Freg Finj angReg charge copies
  have hMain := terminalMainPhysical_contMDiff T H ref axis s μ slow cosReg sinReg master
  refine ⟨hMain,hStrong,hTangent,Freg.add ((hMain.add hStrong).add hTangent),?_⟩
  change Fpre + (main + strong + tangent) - Fpre = main + strong + tangent
  exact add_sub_cancel_left _ _

end OriginalWindow

section RegisteredCopies

open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation.ElectedHarmonics Stress
open scoped AtlasParameterInstances

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold (IM n) ∞ M] [CompactSpace M] {pos : 0<n} («D» : NativeInventory (IM n) M n pos)
  {Ord : Type*} {Nmin : Fin 2 → ℕ}
local notation "PayAxis" => Fin («D».beforePulse+1)
local notation "PaySite" => RetainedSite n («D».beforePulse+1)
local notation "PayGroup" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- In the original two-copy registration the same global private
potentials work in *all* charts. The nontrivial choices are the
directed old pair, the unordered primary triple, and the receiver's
private step. Changing the chart or center never reelects these fields. -/
theorem native_registered_copy_potentials (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (H : SlowDebit.FourPartData Ord (OldLabel n) PayAxis (PublicMode n) PaySite (Eu n))
    (ε : ℝ) (pieces : PayGroup → Fin 2 → M → ℝ) :
    ∀ (o : MainPacket.Event (Label H) N) (c : Fin 2), ∃ step₀ step₁ : M → ℝ,
      ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ step₀ ∧ ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ step₁ ∧
      ∀ (pull : Eu n → M) (x : Eu n),
        let plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces H
        plan.shiftFirst o c x=fderiv ℝ (step₀ ∘ pull) x ∧ plan.stepFirst o c x=fderiv ℝ (step₁ ∘ pull) x := by
  classical
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
  have hg (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => smooth (.inl j))
  let nul := fun _ : M => (0:ℝ)
  have zn : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ nul := contMDiff_const
  have dz (pull : Eu n → M) (x : Eu n) : 0=fderiv ℝ (nul ∘ pull) x := by
    change 0=fderiv ℝ (fun _ : Eu n => (0:ℝ)) x
    simp
  intro o c
  cases o with
  | inr o =>
    rcases o with ⟨⟨a,h⟩,tag⟩
    cases a with
    | inl i => exact ⟨nul,nul,zn,zn,fun pull x => ⟨dz pull x,dz pull x⟩⟩
    | inr a => exact ⟨nul,invoicePrivate «D» G a c 1,zn,
        linearMaterialPotential_smooth _ _ (fun j => hg (.inr ((invoiceCopyGroup «D» a).1,j))),
        fun pull x => ⟨dz pull x,rfl⟩⟩
  | inl o =>
    rcases o with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,tag⟩
    cases a with
    | inl a =>
      cases b with
      | inr b => exact ⟨nul,nul,zn,zn,fun pull x => ⟨dz pull x,dz pull x⟩⟩
      | inl b =>
        by_cases eqn : a.val=b.val
        · refine ⟨nul,nul,zn,zn,fun pull x => ⟨?_,dz pull x⟩⟩
          change residualShift «D» G pull a.val b.val x=_
          simpa only [residualShift,dif_pos eqn] using dz pull x
        · let pair : DistinctOldPair (OldLine n) := ⟨(a.val,b.val),eqn⟩
          let id := retainedPairPoint (oldRetainedLines n pos) pair
          refine ⟨G (.inl (.inr (.inl id))),nul,hg _,zn,fun pull x => ⟨?_,dz pull x⟩⟩
          change residualShift «D» G pull a.val b.val x=_
          simp only [residualShift,dif_neg eqn,id,pair]
    | inr a =>
      cases b with
      | inl b => exact ⟨nul,nul,zn,zn,fun pull x => ⟨dz pull x,dz pull x⟩⟩
      | inr b =>
        let bank := a.2.2.1.val.1
        let i := invoicePrimary «D» a
        let j := invoicePrimary «D» b
        let priv (t : Triples n) := CoupledQuint.bankPotential G bank (DirectedMasterFunding.donor t)
        have reg (t : Triples n) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (priv t) :=
          linearMaterialPotential_smooth _ _ (fun s => hg (.inr (bank,s)))
        by_cases lt : i < j
        · refine ⟨priv (⟨(i,j),lt⟩,c),nul,reg _,zn,fun pull x => ⟨?_,dz pull x⟩⟩
          change primaryPairShift bank i j c (fun b t => registeredPrivate «D» G pull b t x)=_
          simp only [primaryPairShift,dif_pos lt,registeredPrivate,priv]
        by_cases gt : j < i
        · refine ⟨priv (⟨(j,i),gt⟩,c),nul,reg _,zn,fun pull x => ⟨?_,dz pull x⟩⟩
          change primaryPairShift bank i j c (fun b t => registeredPrivate «D» G pull b t x)=_
          simp only [primaryPairShift,dif_neg lt,dif_pos gt,registeredPrivate,priv]
        · refine ⟨nul,nul,zn,zn,fun pull x => ⟨?_,dz pull x⟩⟩
          change primaryPairShift bank i j c (fun b t => registeredPrivate «D» G pull b t x)=_
          simpa only [primaryPairShift,dif_neg lt,dif_neg gt] using dz pull x

end RegisteredCopies

end InvoicePrimitives

open InvoicePrimitives

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [IsManifold (IM n) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos) {Ord : Type*} {Nmin : Fin 2 → ℕ}

local notation "Axis" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "Debit" => SlowDebit.FourPartData Ord (OldLabel n) Axis (PublicMode n) Site M

/-- The funding recipe of the literal installed plan, before choosing a
material chart.  A diagonal keeps its tangent contribution and has no
paid occurrences; a mixed old/master pair uses the unused recipe. -/
def nativeFundedScheme (H : Debit) (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (ε : ℝ) : MainPacket.Event (physicalTerminalLabels H) N → Fin 2 → Funding (Fin «D».beforePulse)
  | .inl (((.inl a,h),(.inl b,k)),ch), _ =>
      residualScheme «D» z a.val b.val (leftHarmonic h) (rightHarmonic k ch)
  | .inl (((.inr a,h),(.inr b,k)),ch), c =>
      primaryPairFunding «D» choices a.2.2.1.val.1
        (primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2))
        (primaryEquiv (count n) (b.2.2.1.val.2,b.2.2.2))
        (leftHarmonic h) (rightHarmonic k ch) c
  | .inl _, _ => .unused
  | .inr ((.inl _,_),_), _ => .unused
  | .inr ((.inr a,_),_), c =>
      .measuring ε (receiverFiveNames «D» a.2.1.val
        (primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2)) c)

/-- Each event retains the two pieces of its original paid group.  The
old pair and the diagonal use their designated sole copy. -/
def nativeFundedPartition (H : Debit) (pieces : Group → Fin 2 → M → ℝ) :
    MainPacket.Event (physicalTerminalLabels H) N → Fin 2 → M → ℝ
  | .inl (((.inl _,_),(.inl _,_)),_), c => fun _ => if c=0 then 1 else 0
  | .inl (((.inr a,_),(.inr b,_)),_), c => fun x =>
      primaryPairPartition a.2.2.1.val.1
        (primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2))
        (primaryEquiv (count n) (b.2.2.1.val.2,b.2.2.2)) c
        (fun bank j copy => pieces (bank,.inr j) copy x)
  | .inl _, _ => fun _ => 0
  | .inr ((.inl _,_),_), _ => fun _ => 0
  | .inr ((.inr a,_),_), c =>
      pieces (fundedReceiver «D».name (retainedTerminalTarget «D» a.2.1.val),
        .inl (primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2),paidSiteColor a.2.1.val)) c

/-- Equality is with the actual charted invoice.  Both the funding
recipe and its partition are independent of the chosen pullback. -/
theorem native_invoice_global_entries (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) (pull : Eu n → M) :
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
    plan.scheme=nativeFundedScheme (N:=N) «D» H z choices ε ∧
      ∀ o c, plan.partition o c=nativeFundedPartition (N:=N) «D» H pieces o c ∘ pull := by
  intro plan
  constructor
  · funext o c
    cases o with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
      cases a <;> cases b <;> rfl
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> rfl
  · intro o c
    funext x
    cases o with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
      cases a <;> cases b <;> rfl
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> rfl

/-- Smoothness of every original copy follows from smoothness of the
fixed two-copy partition.  No condition on an event being active is
needed, so this also covers support transitions and diagonal copies. -/
theorem native_funded_partition_regular (H : Debit) (pieces : Group → Fin 2 → M → ℝ)
    (smooth : ∀ g c, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (pieces g c))
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (nativeFundedPartition (N:=N) «D» H pieces o c) := by
  cases o with
  | inr p =>
    rcases p with ⟨⟨a,h⟩,tag⟩
    cases a with
    | inl a => exact contMDiff_const
    | inr a => exact smooth _ _
  | inl p =>
    rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
    cases a with
    | inl a =>
      cases b <;> exact contMDiff_const
    | inr a =>
      cases b with
      | inl b => exact contMDiff_const
      | inr b =>
        let i := primaryEquiv (count n) (a.2.2.1.val.2,a.2.2.2)
        let j := primaryEquiv (count n) (b.2.2.1.val.2,b.2.2.2)
        change ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun x =>
          primaryPairPartition a.2.2.1.val.1 i j c (fun bank t copy => pieces (bank,.inr t) copy x))
        by_cases lt : i < j
        · simp only [primaryPairPartition, dif_pos lt]
          exact smooth (a.2.2.1.val.1, .inr ⟨(i,j),lt⟩) c
        by_cases gt : j < i
        · simp only [primaryPairPartition, dif_neg lt, dif_pos gt]
          exact smooth (a.2.2.1.val.1, .inr ⟨(j,i),gt⟩) c
        · simp only [primaryPairPartition, dif_neg lt, dif_neg gt]
          exact contMDiff_const

/-- Direct consumer of the protected partitions selected before the
later coefficient fields.  The covered sets may be empty. -/
theorem native_funded_partition_smooth (H : Debit) (U : Group → Set M)
    (pieces : ∀ g, SmoothPartitionOfUnity (Fin 2) (IM n) M (U g))
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞
      (nativeFundedPartition (N:=N) «D» H (fun g d x => pieces g d x) o c) :=
  native_funded_partition_regular «D» H _ (fun g d => (pieces g d).contMDiff) o c

/-- Select the original private scalar potentials once for all charts.
Only the finite labels of the debit enter the existing registered-copy
construction.  The empty case is handled without choosing a base point. -/
theorem native_global_copy_potentials (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) :
    ∀ (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2),
      ∃ shift step : M → ℝ,
        ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ shift ∧ ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ step ∧
        ∀ (pull : Eu n → M) (x : Eu n),
          let plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
          plan.shiftFirst o c x=fderiv ℝ (shift ∘ pull) x ∧
            plan.stepFirst o c x=fderiv ℝ (step ∘ pull) x := by
  classical
  by_cases inhabited : Nonempty M
  · let fixed : Eu n → M := fun _ => Classical.choice inhabited
    intro o c
    obtain ⟨shift,step,h₀,h₁,read⟩ :=
      native_registered_copy_potentials (N:=N) «D» z choices raw smooth
        (terminalDebitChartData H fixed) ε pieces o c
    refine ⟨shift,step,h₀,h₁,?_⟩
    intro pull x
    have here := read pull x
    cases o with
    | inl p =>
      rcases p with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,tag⟩
      cases a <;> cases b <;> exact here
    | inr p =>
      rcases p with ⟨⟨a,h⟩,tag⟩
      cases a <;> exact here
  · intro o c
    refine ⟨fun _ => 0,fun _ => 0,contMDiff_const,contMDiff_const,?_⟩
    intro pull x
    exact (inhabited ⟨pull x⟩).elim

/-- First private potential of the original funded invoice.  The choice
is shared by every local material chart. -/
def nativeFundedShift (H : Debit) (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε : ℝ) (pieces : Group → Fin 2 → M → ℝ)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) : M → ℝ :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose

/-- Private step of the same event and copy, paired with its previously
selected shift potential. -/
def nativeFundedStep (H : Debit) (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε : ℝ) (pieces : Group → Fin 2 → M → ℝ)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) : M → ℝ :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose_spec.choose

theorem native_funded_shift_smooth (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (nativeFundedShift (N:=N) «D» H z choices raw smooth ε pieces o c) :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose_spec.choose_spec.1

theorem native_funded_step_smooth (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (nativeFundedStep (N:=N) «D» H z choices raw smooth ε pieces o c) :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose_spec.choose_spec.2.1

/-- Both private rows are the chart derivatives of the same selected
global potentials, including in inactive and zero-length entries. -/
theorem native_funded_private_read (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) (pull : Eu n → M)
    (o : MainPacket.Event (physicalTerminalLabels H) N) (c : Fin 2) (x : Eu n) :
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
    plan.shiftFirst o c x=fderiv ℝ (nativeFundedShift (N:=N) «D» H z choices raw smooth ε pieces o c ∘ pull) x ∧
      plan.stepFirst o c x=fderiv ℝ (nativeFundedStep (N:=N) «D» H z choices raw smooth ε pieces o c ∘ pull) x :=
  (native_global_copy_potentials (N:=N) «D» H z choices raw smooth ε pieces o c).choose_spec.choose_spec.2.2 pull x

/-- Both first rows are smooth on the full chart target. Their values
come from the same two copy potentials as the global material table. -/
theorem native_funded_firsts_regular (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) (e : OpenPartialHomeomorph M (Eu n))
    (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) :
    let pull := (e.symm : Eu n → M)
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
    ∀ o c, ContDiffOn ℝ ∞ (plan.shiftFirst o c) e.target ∧ ContDiffOn ℝ ∞ (plan.stepFirst o c) e.target := by
  intro pull plan o c
  have der (f : M → ℝ) (hf : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ f) :
      ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ pull)) e.target :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen e.open_target).mp
      (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).2
  have read := native_funded_private_read (N:=N) «D» H z choices raw smooth ε pieces pull o c
  exact ⟨(der _ (native_funded_shift_smooth (N:=N) «D» H z choices raw smooth ε pieces o c)).congr
    (fun x _ => (read x).1),
    (der _ (native_funded_step_smooth (N:=N) «D» H z choices raw smooth ε pieces o c)).congr
      (fun x _ => (read x).2)⟩

variable {W : M → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The global table used by the final installed map: actual event
amplitudes and angles, true donor columns, and the globally selected
private potentials of the original native plan. -/
def nativeFundedMaterials (H : Debit) (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε : ℝ) (pieces : Group → Fin 2 → M → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M W)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (phase strength : Axis → M → ℝ) :
    TerminalReceiverMaterials (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) M n N N :=
  terminalCarriedMaterials T H L id id phase strength
    (nativeFundedScheme (N:=N) «D» H z choices ε) (nativeFundedPartition (N:=N) «D» H pieces)
    (nativeFundedShift (N:=N) «D» H z choices raw smooth ε pieces)
    (nativeFundedStep (N:=N) «D» H z choices raw smooth ε pieces)

/-- Register the original invoice in an existing window.  The dependent
occurrence prices are supplied for exactly this plan and no other one. -/
def withRegisteredNativeInvoice (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ) (pull : Eu n → M)
    (start : Window (Register n) (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) n N N)
    (payScale : (nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)).Entry → ℝ)
    (payWidth : (nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)).Entry → Installation.TerminalMetricBudget.Scale) :
    Window (Register n) (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) n N N :=
  { start with
    plan := nativeInvoicePlan (N:=N) «D» z choices raw pull ε pieces (terminalDebitChartData H pull)
    amplitudePrice := payScale
    amplitudeWidth := payWidth }

/-- The global funded table reads the literal carried window in the
chosen chart.  Its old map and receiver columns are installed once;
the funding, partition, event rows and private firsts all agree. -/
theorem native_funded_materials_read (H : Debit) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ε : ℝ)
    (pieces : Group → Fin 2 → M → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M W)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (phase strength : Axis → M → ℝ)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Register n → ℝ) ∞ T.slow)
    (ph : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (phase i))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (inside : U⊆e.target) (F : M → Eu N)
    (start : Window (Register n) (physicalTerminalLabels H) (Fin «D».beforePulse) (Fin 2) n N N)
    (payScale : (nativeInvoicePlan (N:=N) «D» z choices raw (e.symm : Eu n → M) ε pieces
      (terminalDebitChartData H (e.symm : Eu n → M))).Entry → ℝ)
    (payWidth : (nativeInvoicePlan (N:=N) «D» z choices raw (e.symm : Eu n → M) ε pieces
      (terminalDebitChartData H (e.symm : Eu n → M))).Entry → Installation.TerminalMetricBudget.Scale) :
    let pull := (e.symm : Eu n → M)
    let registered := withRegisteredNativeInvoice (N:=N) «D» H z choices raw ε pieces pull start payScale payWidth
    let w := jetWithNativeTangentLift (receiptCarriedWindow (terminalFourierChartData T pull)
      (terminalDebitChartData H pull) (fun x => L (pull x)) id id
      (fun i => phase i ∘ pull) (fun i => strength i ∘ pull) (F ∘ pull) registered)
    (nativeFundedMaterials (N:=N) «D» H z choices raw smooth ε pieces T L phase strength).Reads w e U := by
  intro pull registered w
  apply terminal_carried_material_reads T H L id id phase strength
    (nativeFundedScheme (N:=N) «D» H z choices ε) (nativeFundedPartition (N:=N) «D» H pieces)
    (nativeFundedShift (N:=N) «D» H z choices raw smooth ε pieces)
    (nativeFundedStep (N:=N) «D» H z choices raw smooth ε pieces) slow ph
    (native_funded_shift_smooth «D» H z choices raw smooth ε pieces)
    (native_funded_step_smooth «D» H z choices raw smooth ε pieces) e he U inside F registered
  · exact (native_invoice_global_entries (N:=N) «D» H z choices raw ε pieces pull).1
  · intro o c x hx
    exact congrFun ((native_invoice_global_entries (N:=N) «D» H z choices raw ε pieces pull).2 o c) x
  · intro o c x hx
    exact (native_funded_private_read (N:=N) «D» H z choices raw smooth ε pieces pull o c x).1
  · intro o c x hx
    exact (native_funded_private_read (N:=N) «D» H z choices raw smooth ε pieces pull o c x).2

#print axioms native_invoice_global_entries
#print axioms native_funded_partition_smooth
#print axioms native_global_copy_potentials
#print axioms native_funded_materials_read

end CriticalEmbedding.Endpoint
