import CriticalEmbedding.Endpoint.FundedWindowFirsts
import CriticalEmbedding.Stress.ReferenceNormalSprayPacketColumns

/-!
# Directed pair invoices of the carried physical primitive

A master velocity lives on its own named axis and only on its first
harmonic. Hence a nonzero pair of master velocities identifies one
physical receiving row and one integer bank. The two primary numbers
on that bank identify which original triple and which direction to pay.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Bundle Set Function Filter Manifold Matrix GlobalEmbedding.Paper
open Coefficients Coefficients.Continuation Coefficients.FlagStarRows Coefficients.DenseRewrittenFunding
open Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.SharpBaseline
open Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.PhysicalRegister
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open Installation.TerminalShapeBudget Installation.FiniteInstallationFamily Installation.ElectedHarmonics
open Convergence Convergence.Smoothing
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
attribute [local instance] Coefficients.FlagStarRows.rewrittenPlaneFintype
  Coefficients.FlagStarRows.rewrittenFlagFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

section Events

variable {n N d : ℕ} {Reg Lab : Type*}

def leftHarmonic (h : Fin 2) : OldHarmonic :=
  ⟨TerminalFourierData.harmonicOrder h,by fin_cases h <;> decide⟩

def rightHarmonic (h : Fin 2) (ch : Fin 4) : OldHarmonic :=
  ⟨rightChannelSign ch * TerminalFourierData.harmonicOrder h,by fin_cases h <;> fin_cases ch <;> decide⟩

private theorem weight_zero (p : MainPacket Reg Lab n d N) (i j : MainPacket.Atom Lab)
    (ch : Fin 4) (x : Eu n)
    (cc : inner ℝ (p.atomCos i x) (p.atomCos j x) = 0)
    (ss : inner ℝ (p.atomSin i x) (p.atomSin j x) = 0)
    (cs : inner ℝ (p.atomCos i x) (p.atomSin j x) = 0)
    (sc : inner ℝ (p.atomSin i x) (p.atomCos j x) = 0) :
    p.quadCoeff ((i,j),ch) x = 0 := by
  change ![(inner ℝ (p.atomCos i x) (p.atomCos j x)+inner ℝ (p.atomSin i x) (p.atomSin j x))/2,
    (inner ℝ (p.atomCos i x) (p.atomCos j x)-inner ℝ (p.atomSin i x) (p.atomSin j x))/2,
    (inner ℝ (p.atomSin i x) (p.atomCos j x)-inner ℝ (p.atomCos i x) (p.atomSin j x))/2,
    (inner ℝ (p.atomSin i x) (p.atomCos j x)+inner ℝ (p.atomCos i x) (p.atomSin j x))/2] ch = 0
  rw [cc,ss,cs,sc]
  fin_cases ch <;> norm_num

theorem pair_invoice_data (p : MainPacket Reg Lab n d N)
    (size : Lab × Fin d → Eu n → ℝ) (i j : MainPacket.Atom Lab) (ch : Fin 4) (x : Eu n)
    (active : p.amplitude size (.inl ((i,j),ch)) x ≠ 0) :
    p.eventRow (.inl ((i,j),ch)) ≠ 0 ∧ p.quadCoeff ((i,j),ch) x ≠ 0 := by
  classical
  have row : p.eventRow (.inl ((i,j),ch))≠0 := by
    intro hz
    exact active (by simp [MainPacket.amplitude,hz])
  exact ⟨row,by simpa only [MainPacket.amplitude,if_neg row] using active⟩

private theorem nontrivial_mask_pair (p : MainPacket Reg Lab n d N)
    (i j : MainPacket.Atom Lab) (ch : Fin 4) (x : Eu n) (nz : p.quadCoeff ((i,j),ch) x ≠ 0) :
    p.mask i.1 x ≠ 0 ∧ p.mask j.1 x ≠ 0 := by
  constructor
  · intro hz
    apply nz
    apply weight_zero <;> simp [MainPacket.atomCos,MainPacket.atomSin,hz]
  · intro hz
    apply nz
    apply weight_zero <;> simp [MainPacket.atomCos,MainPacket.atomSin,hz]

/-- If the two atoms use the same integer row and their signed orders
sum to zero, this event belongs to the mean, not to a charged pair. -/
theorem active_diagonal_sum (p : MainPacket Reg Lab n d N) (i j : Lab) (h k : Fin 2) (ch : Fin 4)
    (row : p.row i = p.row j) (nz : p.eventRow (.inl (((i,h),(j,k)),ch)) ≠ 0) :
    ((leftHarmonic h).val : ℝ) + ((rightHarmonic k ch).val : ℝ) ≠ 0 := by
  have same := row
  intro cancel
  apply nz
  funext t
  change (![TerminalFourierData.harmonicOrder h • p.row i - TerminalFourierData.harmonicOrder k • p.row j,
    TerminalFourierData.harmonicOrder h • p.row i + TerminalFourierData.harmonicOrder k • p.row j,
    TerminalFourierData.harmonicOrder h • p.row i - TerminalFourierData.harmonicOrder k • p.row j,
    TerminalFourierData.harmonicOrder h • p.row i + TerminalFourierData.harmonicOrder k • p.row j] ch) t = 0
  rw [same]
  fin_cases h <;> fin_cases k <;> fin_cases ch <;>
    norm_num [leftHarmonic,rightHarmonic,rightChannelSign,TerminalFourierData.harmonicOrder] at cancel <;>
    norm_num [TerminalFourierData.harmonicOrder]

end Events

section PhysicalSupport

variable {n N m : ℕ} {Reg Res Ord Ax Mode Site : Type*} [Fintype Reg]
    {W : EuclideanSpace ℝ (Fin n) → Type*} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private theorem master_columns
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (a : MasterEntry data) (h : Fin 2) (x : Eu n) :
    let p := carriedMainPacket T data L receive
    let U := terminalNamedAxis (L x) (receive a.1)
    let c := data.cutoff a.2.1 x * (-(data.masterAmplitude * data.code a.1 a.2.2.1))
    p.atomCos (.inr a,h) x=0 ∧ p.atomSin (.inr a,h) x = (if h=0 then c • U else 0) := by
  intro p U c
  have cols := ((Stress.installedPacket_master_phase_and_columns T data (fun x => terminalWeakReader (L x))
    (fun i x => terminalNamedAxis (L x) (receive i)) a).2 x h)
  refine ⟨cols.2.2.1,?_⟩
  have sine := cols.2.2.2
  simp only [terminalNamedAxis_norm,one_pow,mul_one,smul_smul] at sine
  exact sine

/-- Crossed transported weak and master velocities have zero signed
invoice, for both orders, at every point and for arbitrary weak
accelerations. This uses the actual two orthogonal summands of L. -/
theorem mixed_pair_invoices_zero
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (r : ↥data.residual) (a : MasterEntry data) (h k : Fin 2) (ch : Fin 4) (x : Eu n) :
    let p := carriedMainPacket T data L receive
    p.quadCoeff (((.inl r,h),(.inr a,k)),ch) x = 0 ∧
    p.quadCoeff (((.inr a,k),(.inl r,h)),ch) x = 0 := by
  intro p
  let U := terminalNamedAxis (L x) (receive a.1)
  let Q := terminalWeakReader (L x)
  have weak (v : Eu N) : inner ℝ (p.transport (.inl r) x v) U = 0 := by
    change inner ℝ (Q (Q.toContinuousLinearMap.adjoint v)) U=0
    exact terminalWeak_named (L x) _ _
  have c : inner ℝ (p.atomCos (.inl r,h) x) U = 0 := by
    change inner ℝ (_ • p.transport (.inl r) x _) U = 0
    rw [real_inner_smul_left,weak,mul_zero]
  have s : inner ℝ (p.atomSin (.inl r,h) x) U = 0 := by
    change inner ℝ (_ • p.transport (.inl r) x _) U = 0
    rw [real_inner_smul_left,weak,mul_zero]
  have cols := master_columns T data L receive a k x
  have ac : p.atomCos (.inr a,k) x=0 := cols.1
  have as := cols.2
  have wc : inner ℝ (p.atomCos (.inl r,h) x) (p.atomSin (.inr a,k) x)=0 := by
    rw [as]
    split_ifs <;> simp [real_inner_smul_right,show inner ℝ (p.atomCos (.inl r,h) x) (terminalNamedAxis (L x) (receive a.1))=0 from c]
  have ws : inner ℝ (p.atomSin (.inl r,h) x) (p.atomSin (.inr a,k) x)=0 := by
    rw [as]
    split_ifs <;> simp [real_inner_smul_right,show inner ℝ (p.atomSin (.inl r,h) x) (terminalNamedAxis (L x) (receive a.1))=0 from s]
  constructor
  · apply weight_zero <;> simp [ac,wc,ws]
  · apply weight_zero
    · simp [ac]
    · exact (real_inner_comm _ _).trans ws
    · simp [ac]
    · exact (real_inner_comm _ _).trans wc

/-- An active pair of masters identifies both material sites and a
single physical axis. In particular the two site masks and both code
entries are individually nonzero, even when the same site is repeated. -/
theorem active_master_pair
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (a b : MasterEntry data) (h k : Fin 2) (ch : Fin 4) (x : Eu n)
    (nz : (carriedMainPacket T data L receive).quadCoeff (((.inr a,h),(.inr b,k)),ch) x ≠ 0) :
    h=0 ∧ k=0 ∧ receive a.1=receive b.1 ∧
      data.cutoff a.2.1 x≠0 ∧ data.cutoff b.2.1 x≠0 ∧
      data.code a.1 a.2.2.1≠0 ∧ data.code b.1 b.2.2.1≠0 := by
  classical
  let p := carriedMainPacket T data L receive
  have ca := master_columns T data L receive a h x
  have cb := master_columns T data L receive b k x
  have ss : inner ℝ (p.atomSin (.inr a,h) x) (p.atomSin (.inr b,k) x) ≠ 0 := by
    intro hz
    apply nz
    apply weight_zero
    · rw [ca.1,inner_zero_left]
    · exact hz
    · rw [ca.1,inner_zero_left]
    · rw [cb.1,inner_zero_right]
  have h0 : h=0 := by
    by_contra hh
    exact ss (by rw [ca.2,if_neg hh]; simp)
  have k0 : k=0 := by
    by_contra hk
    exact ss (by rw [cb.2,if_neg hk]; simp)
  rw [ca.2,cb.2,if_pos h0,if_pos k0,real_inner_smul_left,real_inner_smul_right,terminalNamedAxis_inner] at ss
  have axis : receive a.1=receive b.1 := by
    by_contra diff
    exact ss (by simp [diff])
  refine ⟨h0,k0,axis,?_,?_,?_,?_⟩ <;>
    intro zero <;> exact ss (by simp [zero])

end PhysicalSupport

section Directed

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)

def reversedPayers {κ : Type*} (names : Fin 3 → κ) (j : Fin 3) : κ :=
  names (![0,2,1] j)

/-- Reverse an actual triple payment, including its three named
payers and the order of the two directed shifts. The donor stays in
position zero. -/
theorem reverse_pair_firsts {κ : Type*} (a b c d : ℝ) (names : Fin 3 → κ)
    (read : κ → StrongDual ℝ (Eu n)) (u v k E : StrongDual ℝ (Eu n))
    (h : (Funding.ordinary b a d c names).Firsts read v u k E 0 0) :
    (Funding.ordinary a b c d (reversedPayers names)).Firsts read u v k E 0 0 := by
  obtain ⟨nz,angle,rows⟩ := h
  refine ⟨by simpa only [add_comm] using nz,by simpa only [add_comm] using angle,?_⟩
  intro t x y
  fin_cases t
  · exact rows 0 x y
  · exact rows 2 x y
  · exact rows 1 x y

/-- The ordinary pair's intrinsic order is the order of the already
enumerated primaries. This resolves opposite orientations and leaves
each of the two original private copies in its original group. -/
def primaryPairFunding (choices : MasterChoices n) (bank : Fin 2)
    (u v : Primary (count n)) (h k : OldHarmonic) (copy : Fin 2) : Funding (Fin «D».beforePulse) :=
  if lt : u<v then
    let j : Triples n := (⟨(u,v),lt⟩,copy)
    .ordinary (h.val:ℝ) (k.val:ℝ) (choices.val.1 bank j) (choices.val.2 bank j) (pairThreeNames «D» bank j)
  else if gt : v<u then
    let j : Triples n := (⟨(v,u),gt⟩,copy)
    .ordinary (h.val:ℝ) (k.val:ℝ) (choices.val.2 bank j) (choices.val.1 bank j) (reversedPayers (pairThreeNames «D» bank j))
  else .diagonal ((h.val:ℝ)+(k.val:ℝ))

/-- Differential of the real private donor used by this event.
A repeated primary issues no private row. -/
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

theorem primaryPairPartition_comm (bank : Fin 2) (u v : Primary (count n)) (copy : Fin 2)
    (piece : Fin 2 → PairIndex (count n) → Fin 2 → ℝ) :
    primaryPairPartition bank u v copy piece = primaryPairPartition bank v u copy piece := by
  rcases lt_trichotomy u v with lt|rfl|gt
  · simp [primaryPairPartition,lt,not_lt_of_ge lt.le]
  · rfl
  · simp [primaryPairPartition,gt,not_lt_of_ge gt.le]

/-- Use the original material tests on the sorted private rows for all
three alternatives, including the case in which the two public
characters agree and no nonzero payable mean survives. -/
theorem primaryPairFunding_firsts
    (choices : MasterChoices n) (bank : Fin 2) (u v : Primary (count n)) (h k : OldHarmonic) (copy : Fin 2)
    (read : Fin «D».beforePulse → StrongDual ℝ (Eu n))
    (pubFirst : Primary (count n) → StrongDual ℝ (Eu n))
    (shift : Fin 2 → Triples n → StrongDual ℝ (Eu n))
    (angular : StrongDual ℝ (Eu n))
    (jet : angular = (h.val:ℝ) • pubFirst u + (k.val:ℝ) • pubFirst v)
    (nonmean : u=v → (h.val:ℝ)+(k.val:ℝ)≠0)
    (mat : ∀ (j : Triples n) (l r : OldHarmonic),
      (Funding.ordinary (l.val:ℝ) (r.val:ℝ) (choices.val.1 bank j) (choices.val.2 bank j)
        (pairThreeNames «D» bank j)).Firsts read (pubFirst j.1.val.1) (pubFirst j.1.val.2)
        ((l.val:ℝ) • pubFirst j.1.val.1 + (r.val:ℝ) • pubFirst j.1.val.2) (shift bank j) 0 0) :
    (primaryPairFunding «D» choices bank u v h k copy).Firsts read (pubFirst u) (pubFirst v) angular
      (primaryPairShift bank u v copy shift) 0 0 := by
  rcases lt_trichotomy u v with lt|rfl|gt
  · let j : Triples n := (⟨(u,v),lt⟩,copy)
    rw [primaryPairFunding,dif_pos lt,primaryPairShift,dif_pos lt,jet]
    exact mat j h k
  · simp only [primaryPairFunding,primaryPairShift,lt_irrefl,dif_neg,Funding.Firsts]
    exact ⟨nonmean rfl,True.intro,by rw [add_smul,jet]⟩
  · let j : Triples n := (⟨(v,u),gt⟩,copy)
    have nlt := not_lt_of_ge gt.le
    rw [primaryPairFunding,dif_neg nlt,dif_pos gt,primaryPairShift,dif_neg nlt,dif_pos gt]
    apply reverse_pair_firsts
    rw [jet,add_comm ((h.val:ℝ) • pubFirst u) ((k.val:ℝ) • pubFirst v)]
    exact mat j k h

end Directed

section MasterInstallation

variable {n N : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
variable {O : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Src" => Eu n
variable {four : SlowDebit.FourPartData O (OldLabel n) (Fin («D».beforePulse+1))
  (PublicMode n) (RetainedSite n («D».beforePulse+1)) (EuclideanSpace ℝ (Fin n))}

private theorem public_equation (p : Fin (count n) × Fin 3) :
    (DirectedMasterFunding.publicFirst p : Bank n → ℝ) = CoupledQuint.publicCoefficient p := by
  funext j
  cases j <;> rfl

private theorem same_master_mode (a b : MasterEntry four)
    (bank : a.2.2.1.val.1 = b.2.2.1.val.1) (index : invoicePrimary «D» a=invoicePrimary «D» b) :
    (a.2.2.1.val,a.2.2.2)=(b.2.2.1.val,b.2.2.2) := by
  have ii : (a.2.2.1.val.2,a.2.2.2)=(b.2.2.1.val.2,b.2.2.2) := (primaryEquiv (count n)).injective index
  have mode (p q : PublicMode n) (h : p.1 = q.1) (k : p.2 = q.2) : p = q := by
    rcases p with ⟨i,j⟩
    rcases q with ⟨i',j'⟩
    change i = i' at h
    change j = j' at k
    subst i'
    subst j'
    rfl
  refine Prod.ext ?_ ?_
  · exact mode _ _ bank (congrArg Prod.fst ii)
  · have last := congrArg Prod.snd ii
    exact last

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

/-- Derive the actual paid triple of an active two-master invoice from
the native code, the carried acceleration slots and the installed site
cutoff. The two atoms are allowed to originate from different sites;
their common physical row and bank are consequences of nonzero charge. -/
theorem registeredMasterPair_firsts {Nmin : Fin 2 → ℕ}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Src W) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (base : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site Src)
    (cut : Site → M → ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : Ax → Fin (colors n) → ℝ)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength : Ax → Src → ℝ) (Φ : M → Ax → ℝ) (inv : Src → M) (x : Src)
    (θ : Fin 2 → M → ℝ) (zero : ∀ s u, u∈tsupport (cut s) → θ (fundedReceiver «D».name (retainedTerminalTarget «D» s)) u=0)
    (ψ : Fin 2 → PairIndex (count n) → Fin 2 → M → ℝ) :
    let data := nativeSiteMenu «D» base cut inv C V
    let F := registeredTerminalFourier «D» T z raw inv
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    let p := carriedMainPacket F data L id
    let read (f : M → ℝ) := fderiv ℝ (f ∘ inv) x
    let donor (j : Fin «D».beforePulse) := read (fun y => Φ y j.castSucc)
    let bp := CoupledQuint.bankPotential G
    let size := receivingScale data (fun i y => terminalNamedAxis (L y) i) strength
    let first := receivingFirst data (fun i => fderiv ℝ ((fun y => Φ y i) ∘ inv))
    (∀ bank q, DifferentiableAt ℝ (bp bank (publicFirst q) ∘ inv) x) →
    (∀ bank j (l r : OldHarmonic), θ bank (inv x)=0 →
      let u := read (bp bank (publicFirst ((layout choices bank).left j)))
      let v := read (bp bank (publicFirst ((layout choices bank).right j)))
      (Funding.ordinary (l.val:ℝ) (r.val:ℝ) (choices.val.1 bank j) (choices.val.2 bank j)
        (pairThreeNames «D» bank j)).Firsts donor u v ((l.val:ℝ) • u + (r.val:ℝ) • v)
          (read (bp bank (DirectedMasterFunding.donor j))) 0 0) →
    ∀ (old : CopyPlan (MainPacket.PairEvent ↥data.residual) (Fin «D».beforePulse) (Fin 2) n)
      (a b : MasterEntry data) (h k : Fin 2) (ch : Fin 4) (copy : Fin 2),
      let o : MainPacket.PairEvent (Label data) := (((.inr a,h),(.inr b,k)),ch)
      let plan := registeredMasterPairs (four:=data) «D» choices G inv ψ old
      plan.partition o copy x * p.amplitude size (.inl o) x ≠ 0 →
      (plan.scheme o copy).Firsts donor (p.firstLeft first (.inl o) x) (p.firstRight first (.inl o) x)
        (p.angularFirst (.inl o) x) (plan.shiftFirst o copy x) (plan.baseFirst o copy x) (plan.stepFirst o copy x) := by
  intro data F G p read donor bp size first reg paid old a b h k ch copy o plan charged
  obtain ⟨rnz,qnz⟩ := pair_invoice_data p size (.inr a,h) (.inr b,k) ch x
    (fun hz => charged (by rw [hz,mul_zero]))
  obtain ⟨_,_,sameAxis,cut₁,_,code₁,code₂⟩ := active_master_pair F data L id a b h k ch x qnz
  change a.1.val=b.1.val at sameAxis
  have owner (j : MasterEntry data) (nonzero : data.code j.1 j.2.2.1≠0) :
      fundedReceiver «D».name j.1.val=j.2.2.1.val.1 := by
    by_contra neq
    exact nonzero (by simp [data,nativeSiteMenu,SiteCodeMenu.fromCode,SiteCodeMenu.bind,neq])
  let bank := a.2.2.1.val.1
  have common : bank=b.2.2.1.val.1 := (owner a code₁).symm.trans
    ((congrArg (fundedReceiver «D».name) sameAxis).trans (owner b code₂))
  have site := (retained_site_of_fromCode «D» base (fun j => cut j ∘ inv) C V _ _).mp a.2.1.property
  have enabled := zero a.2.1.val (inv x) (subset_tsupport _ cut₁)
  rw [site,owner a code₁] at enabled
  let field (q : Primary (count n)) := bp bank (publicFirst ((primaryEquiv (count n)).symm q))
  let u := invoicePrimary «D» a
  let v := invoicePrimary «D» b
  have phaseA : p.phase (.inr a)=field u ∘ inv := by
    rw [invoice_public_phase «D» T z raw inv L a]
    simp only [field,public_equation] <;> rfl
  have phaseB : p.phase (.inr b)=field v ∘ inv := by
    rw [invoice_public_phase «D» T z raw inv L b]
    simp only [field,public_equation,common] <;> rfl
  have leftDeriv : p.firstLeft first (.inl o) x = read (field u) := congrArg (fun f => fderiv ℝ f x) phaseA
  have rightDeriv : p.firstRight first (.inl o) x = read (field v) := congrArg (fun f => fderiv ℝ f x) phaseB
  have ang := fundedPair_angularFirst p (.inr a) (.inr b) h k ch x
    (by rw [phaseA]; exact reg bank _) (by rw [phaseB]; exact reg bank _)
  rw [phaseA,phaseB] at ang
  rw [leftDeriv,rightDeriv]
  apply primaryPairFunding_firsts «D» choices bank u v (leftHarmonic h) (rightHarmonic k ch) copy donor
    (fun i => read (field i)) (fun s j => registeredPrivate «D» G inv s j x) (p.angularFirst (.inl o) x) ang
  · intro eqn
    have r : p.row (.inr a)=p.row (.inr b) := congrArg F.masterRow (same_master_mode (four:=data) «D» a b common eqn)
    exact active_diagonal_sum p (.inr a) (.inr b) h k ch r rnz
  · intro j l r
    exact paid bank j l r enabled

end MasterInstallation

section Residual

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)

def nativeOptionalMask (sf : OldLine n → M → ℝ) (η : Site → M → ℝ) (i : OldLine n) : M → ℝ :=
  let ren := «D».name.trans expandName
  let tag (s : Site) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel η) i

/-- Install the optional mask of the elected physical coefficient
window on the actual residual acceleration labels. The tensor rows and
the terminal primitive keep their physical labels. -/
def withNativeResidualMasks {O : Type*}
    (base : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (sf : OldLine n → M → ℝ) (η : Site → M → ℝ) (inv : Eu n → M) :=
  {base with residualMask := fun i => nativeOptionalMask «D» sf η i ∘ inv}

theorem nativeOptionalMask_enabled [T2Space M] [CompactSpace M] [IsManifold IM ∞ M]
    (raw : «D».Inputs → M → ℝ) (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (K O : Site → Set M)
    (cut η : Site → M → ℝ) (floor : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw w ρ sf θ sw K O cut η floor)
    (i : OldLine n) (x : M) (active : nativeOptionalMask «D» sf η i x≠0) : ρ i x=0 := by
  by_contra hz
  have inside := sites.layout.flag_selector_plateau i (subset_tsupport _ hz)
  have plateau := interior_subset inside
  exact active (oldOptionalMask_zero_at_flag _ _ sf _ i x plateau)

/-- The rectangular integer old row and the old line's material
potential are evaluated on the very same full raw register. This also
accounts for the remaining torus block after the two public blocks. -/
theorem registeredTerminalFourier_old {Nmin : Fin 2 → ℕ} {W : EuclideanSpace ℝ (Fin n) → Type*}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W) (z : NativeInteger n pos Nmin)
    (raw : «D».Inputs → M → ℝ) (inv : Eu n → M) (i : OldLine n) :
    let F := registeredTerminalFourier «D» T z raw inv
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    F.read (F.residualRow i) = G (.inl (.inl i)) ∘ inv := by
  intro F G
  funext x
  let axis := fundedTorusAxis n
  let v (j : Register n) := (z.oldRows i j:ℝ)*masterSlowMap axis raw (inv x) j
  change (∑ j, v j) = _
  rw [← axis.sum_comp v]
  simp [v,axis,characterPhysicalFields,numericalScalar,linearMaterialPotential,characterReadingMatrix,
    registerCoefficientMatrix,channel,SparseIntegerCharacters.integerRead,packCharacterNumbers,
    masterSlowMap,Fintype.sum_sum_type,G]

def oldPairNames (j : DistinctOldPair (OldLine n)) : Fin 3 → Fin «D».beforePulse :=
  ![pointPayer «D» (retainedPairPoint (oldRetainedLines n pos) j),
    flagPayer «D» (retainedPairLeft (oldRetainedLines n pos) j),
    flagPayer «D» (retainedPairRight (oldRetainedLines n pos) j)]

private theorem oldPairNames_cast (j : DistinctOldPair (OldLine n)) (t : Fin 3) :
    «D».name (oldPairNames «D» j t).castSucc =
      ![.inl (.inl (retainedPairPoint (oldRetainedLines n pos) j)),
        .inl (.inr (.inl (retainedPairLeft (oldRetainedLines n pos) j))),
        .inl (.inr (.inl (retainedPairRight (oldRetainedLines n pos) j)))] t := by
  fin_cases t <;> simp [oldPairNames]

theorem oldPairNames_separate (j : DistinctOldPair (OldLine n)) : Injective (oldPairNames «D» j) := by
  intro i k eqn
  have en := congrArg (fun t : Fin «D».beforePulse => «D».name t.castSucc) eqn
  rw [oldPairNames_cast,oldPairNames_cast] at en
  have ne := (retainedPairFlags (P:=RetainedPlanePoint n) (oldRetainedLines n pos) j).2.2.2
  fin_cases i <;> fin_cases k <;> simp_all

variable [T2Space M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

private theorem pullFirst (e : OpenPartialHomeomorph M (Eu n)) (chart : e∈IsManifold.maximalAtlas IM ∞ M)
    (x : Eu n) (inside : x∈e.target) (f : M → ℝ) (reg : MDifferentiableAt IM 𝓘(ℝ,ℝ) f (e.symm x)) :
    fderiv ℝ (f ∘ (e.symm : Eu n → M)) x =
      (mvfderiv IM f (e.symm x)).comp (inverseChartTangent e x) := by
  ext v
  have h := mvfderiv_comp_apply x reg
    ((contMDiffAt_symm_of_mem_maximalAtlas chart inside).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm v)
  rw [mvfderiv_eq_fderiv] at h
  exact h

private theorem smooth_chart_at (e : OpenPartialHomeomorph M (Eu n))
    (chart : e∈IsManifold.maximalAtlas IM ∞ M) {x : Eu n} (inside : x∈e.target)
    (f : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ f) :
    DifferentiableAt ℝ (f ∘ (e.symm : Eu n → M)) x :=
  mdifferentiableAt_iff_differentiableAt.mp ((reg.mdifferentiableAt (by simp)).comp x
    ((contMDiffAt_symm_of_mem_maximalAtlas chart inside).mdifferentiableAt (by simp)))

/-- The solved point row is the original point. Each solved flag is
the globally rewritten flag with its actual old supply. On the
eligible line its nonnegative cutoff has zero value and derivative,
which recovers the signed, unaltered first of that particular flag. -/
theorem solved_old_pair_firsts {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (G : PhysicalVertices n (Fin «D».ordinaryCount) → M → ℝ) (ρ : OldLine n → M → ℝ)
    (sup : Edge (oldIncidence pos) → M → ℝ) (θ : Fin 2 → M → ℝ)
    (bank : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (hG : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G i)) (hρ : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ρ i))
    (hnn : ∀ i u, 0≤ρ i u) (hs : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sup i))
    (η : Site → M → ℝ) (ε : ℝ) (Φ : M → Ax → ℝ)
    (smooth : ContMDiff IM 𝓘(ℝ,Ax → ℝ) ∞ Φ)
    (solve : ∀ u, couplingOperator ((nativeMeasuring «D»).operator η) (ε,u) (Φ u) =
      CoupledQuint.baseFields pos «D».name (layout choices) z.actualShift G ρ sup θ bank u)
    (j : DistinctOldPair (OldLine n)) (h k : OldHarmonic)
    (e : OpenPartialHomeomorph M (Eu n)) (chart : e∈IsManifold.maximalAtlas IM ∞ M)
    (x : Eu n) (inside : x∈e.target) (left : ρ j.val.1 (e.symm x)=0) (right : ρ j.val.2 (e.symm x)=0) :
    let pt := retainedPairPoint (oldRetainedLines n pos) j
    let l := retainedPairLeft (oldRetainedLines n pos) j
    let r := retainedPairRight (oldRetainedLines n pos) j
    let read (f : M → ℝ) := fderiv ℝ (f ∘ (e.symm : Eu n → M)) x
    let u := read (G (.inl (.inl j.val.1)))
    let v := read (G (.inl (.inl j.val.2)))
    let E := read (G (.inl (.inr (.inl pt))))
    let names := oldPairNames «D» j
    let c := z.actualShift l
    let d := z.actualShift r
    (∀ t : Fin 3, read (fun y => Φ y (names t).castSucc) = ![E,u-c • E,v-d • E] t) ∧
    (Funding.ordinary (h.val:ℝ) (k.val:ℝ) c d names).Firsts
      (fun i : Fin «D».beforePulse => read (fun y => Φ y i.castSucc)) u v ((h.val:ℝ) • u + (k.val:ℝ) • v) E 0 0 := by
  intro pt l r read u v E names c d
  let A := nativeMeasuring «D»
  let base := CoupledQuint.baseFields pos «D».name (layout choices) z.actualShift G ρ sup θ bank
  have oldRow (old : Name (oldIncidence pos) (Fin «D».ordinaryCount)) :
      (fun y => Φ y («D».name.symm (.inl old))) =
      FlagStarRows.scalar (layout choices) z.actualShift G ρ sup θ bank (.inl old) := by
    let j := «D».name.symm (.inl old)
    have rawname : «D».name j = .inl old := «D».name.apply_symm_apply _
    have unset : A.slot j=none := by simp [A,nativeMeasuring,CoupledQuint.measuring,rawname,j]
    funext y
    rw [A.solved_unassigned_row η (base y) (Φ y) ε y (solve y) j unset]
    change FlagStarRows.scalar _ _ _ _ _ _ _ («D».name j) y=_
    rw [rawname]
  have point (a : RetainedPlanePoint n) :
      (fun y => Φ y (pointPayer «D» a).castSucc) = G (.inl (.inr (.inl a))) := by
    rw [pointPayer_cast,oldRow]
    rfl
  have edge (a : Edge (oldIncidence pos)) (disabled : ρ a.val.1 (e.symm x)=0) :
      read (fun y => Φ y (flagPayer «D» a).castSucc) =
      read (G (.inl (.inl a.val.1))) - z.actualShift a • read (G (.inl (.inr (.inl a.val.2)))) := by
    let plain := G (.inl (.inl a.val.1)) - z.actualShift a • G (.inl (.inr (.inl a.val.2)))
    let changed := plain + ρ a.val.1 * sup a
    have hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ plain := (hG _).sub (contMDiff_const.mul (hG _))
    have hc := hp.add ((hρ a.val.1).mul (hs a))
    have eqn : (fun y => Φ y (flagPayer «D» a).castSucc) = changed := by
      rw [flagPayer_cast,oldRow]
      rfl
    have dm := (cutoff_rewrite_first_jet_at_zero (hp.mdifferentiableAt (by simp)) ((hρ _).mdifferentiableAt (by simp))
      ((hs a).mdifferentiableAt (by simp)) (hnn _) disabled).2
    have hfirst : read changed = read plain := by
      change fderiv ℝ (changed ∘ (e.symm : Eu n → M)) x=fderiv ℝ (plain ∘ (e.symm : Eu n → M)) x
      rw [pullFirst e chart x inside changed (hc.mdifferentiableAt (by simp)),
        pullFirst e chart x inside plain (hp.mdifferentiableAt (by simp)),dm]
    rw [eqn,hfirst]
    exact ((smooth_chart_at e chart inside _ (hG _)).hasFDerivAt.sub
      ((smooth_chart_at e chart inside _ (hG _)).hasFDerivAt.const_smul _)).fderiv
  have rows (t : Fin 3) : read (fun y => Φ y (names t).castSucc) = ![E,u-c • E,v-d • E] t := by
    fin_cases t
    · exact congrArg read (point pt)
    · exact edge l left
    · exact edge r right
  refine ⟨rows,z.paidDenominator j h k,rfl,?_⟩
  intro i q v
  exact congrArg (fun L : Eu n →L[ℝ] ℝ => L q * L v) (rows i)

end Residual

section ResidualPlan

variable {n N : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Src" => Eu n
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

variable {O : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- A nonzero old-old invoice forces both old optional masks to be
active. The flag alterations on those particular lines are therefore
off. The original projective incidence gives the three payer names
and the integer election supplies their directed nonresonance. -/
theorem registeredResidualPair_firsts
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Src W) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (base : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site Src)
    (ρ sf : OldLine n → M → ℝ) (cut η : Site → M → ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : Ax → Fin (colors n) → ℝ)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength : Ax → Src → ℝ) (Φ : M → Ax → ℝ) (inv : Src → M) (x : Src)
    (eligible : ∀ i u, nativeOptionalMask «D» sf η i u≠0 → ρ i u=0)
    (ψ : Fin 2 → PairIndex (count n) → Fin 2 → M → ℝ) :
    let data := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf η inv) cut inv C V
    let F := registeredTerminalFourier «D» T z raw inv
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    let p := carriedMainPacket F data L id
    let read (f : M → ℝ) := fderiv ℝ (f ∘ inv) x
    let donor (j : Fin «D».beforePulse) := read (fun y => Φ y j.castSucc)
    let old := registeredResidualPairs «D» z G inv data.residual
    let plan := registeredMasterPairs (four:=data) «D» choices G inv ψ old
    let size := receivingScale data (fun i y => terminalNamedAxis (L y) i) strength
    let first := receivingFirst data (fun i => fderiv ℝ ((fun y => Φ y i) ∘ inv))
    (∀ i, DifferentiableAt ℝ (G (.inl (.inl i)) ∘ inv) x) →
    (∀ (j : DistinctOldPair (OldLine n)) (h k : OldHarmonic), ρ j.val.1 (inv x)=0 → ρ j.val.2 (inv x)=0 →
      let pt := retainedPairPoint (oldRetainedLines n pos) j
      let u := read (G (.inl (.inl j.val.1)))
      let v := read (G (.inl (.inl j.val.2)))
      (Funding.ordinary (h.val:ℝ) (k.val:ℝ) (z.actualShift (retainedPairLeft (oldRetainedLines n pos) j))
        (z.actualShift (retainedPairRight (oldRetainedLines n pos) j)) (oldPairNames «D» j)).Firsts donor u v
        ((h.val:ℝ) • u + (k.val:ℝ) • v) (read (G (.inl (.inr (.inl pt))))) 0 0) →
    ∀ (i j : ↥data.residual) (h k : Fin 2) (ch : Fin 4) (copy : Fin 2),
      let o : MainPacket.PairEvent (Label data) := (((.inl i,h),(.inl j,k)),ch)
      plan.partition o copy x * p.amplitude size (.inl o) x ≠ 0 →
      (plan.scheme o copy).Firsts donor (p.firstLeft first (.inl o) x) (p.firstRight first (.inl o) x)
        (p.angularFirst (.inl o) x) (plan.shiftFirst o copy x) (plan.baseFirst o copy x) (plan.stepFirst o copy x) := by
  classical
  intro data F G p read donor old plan size first reg paid i j h k ch copy o charged
  obtain ⟨nz,qnz⟩ := pair_invoice_data p size (.inl i,h) (.inl j,k) ch x
    (fun hz => charged (by rw [hz,mul_zero]))
  have phase (l : ↥data.residual) : p.phase (.inl l)=G (.inl (.inl l.val)) ∘ inv := by
    funext y
    change F.read (F.residualRow l) y/1 = _
    rw [div_one]
    exact congrFun (registeredTerminalFourier_old «D» T z raw inv l.val) y
  have ang := fundedPair_angularFirst p (.inl i) (.inl j) h k ch x
    (by rw [phase]; exact reg _) (by rw [phase]; exact reg _)
  have firstI : p.firstLeft first (.inl o) x=read (G (.inl (.inl i.val))) := congrArg (fun f => fderiv ℝ f x) (phase i)
  have firstJ : p.firstRight first (.inl o) x=read (G (.inl (.inl j.val))) := congrArg (fun f => fderiv ℝ f x) (phase j)
  rw [phase i,phase j] at ang
  rw [firstI,firstJ]
  change (residualScheme «D» z i.val j.val (leftHarmonic h) (rightHarmonic k ch)).Firsts donor _ _ _
    (residualShift «D» G inv i.val j.val x) 0 0
  by_cases eqn : i.val=j.val
  · have rn : p.row (.inl i)=p.row (.inl j) := congrArg F.residualRow eqn
    have nonzero := active_diagonal_sum p (.inl i) (.inl j) h k ch rn nz
    rw [residualScheme,dif_pos eqn]
    refine ⟨nonzero,by rw [eqn],?_⟩
    rw [eqn] at ang ⊢
    rw [add_smul]
    exact ang
  · let e : DistinctOldPair (OldLine n) := ⟨(i.val,j.val),eqn⟩
    have mask := nontrivial_mask_pair p (.inl i,h) (.inl j,k) ch x qnz
    have rows := paid e (leftHarmonic h) (rightHarmonic k ch) (eligible i.val _ mask.1) (eligible j.val _ mask.2)
    rw [residualScheme,dif_neg eqn,residualShift,dif_neg eqn]
    rw [ang]
    exact rows

end ResidualPlan

section AllInvoices

open Incidence.ActualCopies Incidence.DetectorElection

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
variable («D» : NativeInventory 𝓘(ℝ,Eu n) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Src" => Eu n
local notation "Groups" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- The funded terminal plan, fully specified by the elected material
coordinates and original copies. Its statement is the complete
`Window.Valid.measured` field at points in the given physical chart.
All accelerations, carried columns, old position, pulse strengths and
chart may be supplied after the positive coupling is chosen. -/
def WholePaymentFirsts {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (sf : OldLine n → M → ℝ) (cut η : Site → M → ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ψ : Groups → Fin 2 → M → ℝ) (ε : ℝ) (Φ : M → Ax → ℝ) : Prop :=
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
  let V := restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)
  ∀ {N : ℕ} {Ord : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*}
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Src W)
    (base : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site Src)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength : Ax → Src → ℝ) (e : OpenPartialHomeomorph M Src), e∈IsManifold.maximalAtlas IM ∞ M →
    let inv := (e.symm : Src → M)
    let data := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf η inv) cut inv C V
    let F := registeredTerminalFourier «D» T z raw inv
    let old := registeredResidualPairs «D» z G inv data.residual
    let pairs := registeredMasterPairs (four:=data) «D» choices G inv (fun a j => ψ (a,.inr j)) old
    let recvs := fundedReceiverPlan (N:=N) (four:=data) «D» G inv ε ψ
    ∀ (physical : Src → Eu N) (initial : Window (Register n) (Label data) (Fin «D».beforePulse) (Fin 2) n N N)
      (price : (attachFundedReceivers «D» pairs recvs).Entry → ℝ)
      (width : (attachFundedReceivers «D» pairs recvs).Entry → Installation.TerminalMetricBudget.Scale),
      let v := carriedTerminalWindow F data L id id (fun i => (fun u => Φ u i) ∘ inv) strength physical
        {initial with plan:=attachFundedReceivers «D» pairs recvs,amplitudePrice:=price,amplitudeWidth:=width}
      ∀ y ∈ v.domain, v.point y ∈ e.target → ∀ evt c,
        v.plan.partition evt c (v.point y) * v.main.amplitude v.receiverSize evt (v.point y)≠0 →
        (v.plan.scheme evt c).Firsts (fun i => v.donorFirst i (v.point y))
          (v.main.firstLeft v.receiverFirst evt (v.point y)) (v.main.firstRight v.receiverFirst evt (v.point y))
          (v.main.angularFirst evt (v.point y)) (v.plan.shiftFirst evt c (v.point y))
          (v.plan.baseFirst evt c (v.point y)) (v.plan.stepFirst evt c (v.point y))

/-- A single signed-coupling interval and a single original copy
partition pay both parts of the same physical event sum. The minimum
synchronizes the positive measuring interval and the signed physical
window without altering any donor or reelecting any rows. -/
theorem elected_all_terminal_payments {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (Cdrop : ℕ) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ Src) (g : ContMDiffRiemannianMetric IM ∞ Src (TangentSpace IM : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : Site → Set M) (cut η : Site → M → ℝ)
    (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (floor lo hi δ : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) w ρ sf θ sw K O cut η floor)
    (tubes : NestedBankTubes (intrinsicBankLoss (I:=IM) pos (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)))
      (fun _ => univ) θ sw)
    (hθ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (cand : NativeFourierCandidate «D» Cdrop f₀ t b g ρ sf θ sw cut η lo hi C code z choices)
    (copies : ClosedCopyPrograms «D».name K cut η) :
    let R := typeSites (fun s => tsupport (η s)) upperSiteLabel (fundedReceiver «D».name)
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let base (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x
    ∃ ψ : (j : Groups) → SmoothPartitionOfUnity (Fin 2) IM M (R j.1),
      (∀ j, (ψ j).IsSubordinate (goodCopy (fun s => tsupport (η s)) upperSiteLabel «D».name j)) ∧
      ∃ a > (0:ℝ), ∀ ε ∈ Ioc 0 a,
        WholePaymentFirsts «D» z choices raw sf cut η C code (fun j c u => ψ j c u) ε
          (solvedScalarFamily (nativeMeasuring «D») η base ε) := by
  classical
  intro R raw base
  obtain ⟨ψ,sub,_,_⟩ := paidCopies_strength «D» K cut η copies
  obtain ⟨a,ha,rows⟩ := elected_funded_firsts «D» z choices Cdrop f₀ hf t b g ρ sf θ sw K O cut η w floor lo hi δ
    sites tubes hθ code C cand
  have win := cand.2.2.2.2.1 δ
  obtain ⟨bnd,hb,equations⟩ := nativePaid_scalar_interval «D» z choices raw ρ sf θ cut η b g lo hi δ C _ win
  refine ⟨ψ,sub,min a bnd,lt_min ha hb,?_⟩
  intro ε interval
  let Φ := solvedScalarFamily (nativeMeasuring «D») η base ε
  have ok₁ : ε∈Ioc 0 a := ⟨interval.1,interval.2.trans (min_le_left _ _)⟩
  have ok₂ : ε∈Ioc 0 bnd := ⟨interval.1,interval.2.trans (min_le_right _ _)⟩
  obtain ⟨five,three⟩ := rows ε ok₁
  obtain ⟨smooth,solve,_⟩ := equations ε ok₂
  delta WholePaymentFirsts
  intro G V N Ord W nw iw cw T debit L strength e chart inv data F old pairs recvs physical initial price width v y _ target
  let x := v.point y
  have hs (j : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j) :=
    (hf j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  have hg (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => hs (.inl j))
  let sup (j : Edge (oldIncidence pos)) (u : M) := oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * raw (.inr (.inl j)) u
  let ex (a : Fin 2) (j : PaidName (Quints n) (Triples n)) (u : M) := (z.masterScale a:ℝ)*raw (.inr (.inr (a,j))) u
  have zero := installed_receiver_zero pos «D».name raw w ρ sf θ sw K O cut η floor sites tubes
  have eligible := nativeOptionalMask_enabled «D» raw w ρ sf θ sw K O cut η floor sites
  let paidPair := fun a j c u => ψ (a,.inr j) c u
  let base' := withNativeResidualMasks «D» debit sf η inv
  intro evt copy
  cases evt with
  | inr o =>
    exact receiverPlan_firsts_of_elected «D» T z choices raw base' cut C V L strength ε Φ inv
      (fun g c u => ψ g c u) x (fun s p c active => five s p c e chart x target active) o copy
  | inl o =>
    rcases o with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,ch⟩
    cases i with
    | inl r =>
      cases j with
      | inl s =>
        apply registeredResidualPair_firsts «D» T z choices raw debit ρ sf cut η C V L strength Φ inv x eligible paidPair
        · intro l
          exact smooth_chart_at e chart target _ (hg _)
        · intro ij l r on₁ on₂
          exact (solved_old_pair_firsts «D» z choices G ρ sup θ ex hg sites.layout.flag_smooth
            (fun i u => ((sites.layout.flag_range i) (mem_range_self u)).1) (fun j => contMDiff_const.mul (hs _))
            η ε Φ smooth solve ij l r e chart x target on₁ on₂).2
      | inr s =>
        intro charged
        have nz := (pair_invoice_data v.main v.receiverSize (.inl r,h) (.inr s,k) ch x
          (fun hz => charged (by rw [hz,mul_zero]))).2
        exact (nz (mixed_pair_invoices_zero F data L id r s h k ch x).1).elim
    | inr r =>
      cases j with
      | inl s =>
        intro charged
        have nz := (pair_invoice_data v.main v.receiverSize (.inr r,h) (.inl s,k) ch x
          (fun hz => charged (by rw [hz,mul_zero]))).2
        exact (nz (mixed_pair_invoices_zero F data L id s r k h ch x).2).elim
      | inr s =>
        refine registeredMasterPair_firsts «D» T z choices raw base' cut C V L strength Φ inv x θ zero paidPair
          ?_ ?_ old r s h k ch copy
        · intro a q
          exact smooth_chart_at e chart target _ (linearMaterialPotential_smooth _ _ (fun j => hg (.inr (a,j))))
        · intro a j l r activeAt
          exact three a j l r e chart x target activeAt

end AllInvoices

end CriticalEmbedding.Endpoint
