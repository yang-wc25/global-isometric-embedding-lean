import CriticalEmbedding.Endpoint.NativeInstalledRowErrors
import CriticalEmbedding.Endpoint.StrongInstallationAssembly

/-!
# Physical displacement of the last installed map

The last update has three native profiles with different physical
multipliers. A single derivative of each profile suffices for the
embedding estimate. Their prices use the fixed phase charts, the
ordinary and tangent packet slot prices, the original event value
bounds and the preterminal column price. Each charged copy retains
its own old width. In particular refining the terminal observations
or shrinking the last width does not increase these constants.
-/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Endpoint

open Set Filter Function Bundle Manifold GlobalEmbedding.Paper
open Installation Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget.InstalledPacket Installation.DonorGramJets
open Installation.NativeAccelerationJets Installation.NativeCircleJets
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram (packetPosition)
open scoped Classical ContDiff BigOperators InnerProductSpace Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
private abbrev FinalScale := {r : ℝ // 0<r}

private theorem finalOrderOne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n J : ℕ} {r : FinalScale} {O S : Set (Eu n)} {f : Eu n → V} {B : ℝ}
    (pay : JetBudget (J+1) r O S f B) : JetBudget 1 r O S f B :=
  ⟨pay.1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le J)),
    pay.2.1, fun i hi => pay.2.2 i (by omega)⟩

section Profiles

variable {n d N J : ℕ} {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- Multiply only the three slow prices of a label. The radii and the
positions are selected later. This quantity also makes sense for an
empty packet or before any window realizes the specified bounds. -/
def terminalSlotBill (H : Lab → ℝ) (pr : PacketPrices Lab) : ℝ :=
  ∑ i, |H i * pr.mask i * pr.transport i * pr.accel i|

/-- A common first-order price for any center and width in the fixed
phase chart. The bounds may come from arbitrary higher finite grades.
No smoothness of the unrestricted weak Fourier columns is needed. -/
theorem terminal_profile_slot_bill (φ : Lab → Eu n → ℝ) (K U : Set (Eu n))
    (compact : IsCompact K) (opened : IsOpen U) (inside : K ⊆ U)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (φ i) U) :
    ∃ H : Lab → ℝ, (∀ i, 0<H i) ∧
      ∀ (p : MainPacket Reg Lab n d N) (pr : PacketPrices Lab) (c : Eu n)
        (s : FinalScale) (t : ℝ) (O S : Set (Eu n)) (J : ℕ),
        p.phase=φ → IsOpen O → S⊆O →
        MapsTo (fun y => c+(s:ℝ) • y) O U → MapsTo (fun y => c+(s:ℝ) • y) S K →
        (s:ℝ)≤1 → t≤1 → pr.Valid p J U S c s t →
        JetBudget 1 nativeScale O S (p.position c s) (terminalSlotBill H pr) := by
  classical
  choose H pos buy using fun i => exists_masked_fourModePrimitive_finite_position_budget
    (d:=d) (N:=N) 0 (φ i) K U compact opened inside (smooth i)
  refine ⟨H,pos,?_⟩
  intro p pr c s t O S grade phases domain seen mat obs short fast valid
  have width (r : FinalScale) (bound : (s:ℝ)/(r:ℝ)≤t) : (s:ℝ)≤r := by
    simpa only [one_mul] using (div_le_iff₀ r.property).mp (bound.trans fast)
  let term (i : Lab) (y : Eu n) :=
    let z := c+(s:ℝ) • y
    p.mask i z • p.transport i z (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (p.accel i z).1 (p.accel i z).2 (nativePhase (p.phase i) c s y))
  have each (i : Lab) : JetBudget 1 nativeScale O S (term i)
      |H i*pr.mask i*pr.transport i*pr.accel i| := by
    have paid := buy i (pr.mask i) (pr.transport i) (pr.accel i) c s (pr.rMask i) (pr.rTransport i)
      (pr.rAccel i) short (width _ (valid.widths i).1) (width _ (valid.widths i).2.1)
      (width _ (valid.widths i).2.2) O S (p.mask i) (p.transport i) (p.accel i) domain seen mat obs
      (finalOrderOne (valid.masks i)) (finalOrderOne (valid.transports i))
      (finalOrderOne (valid.accelerations i)) 0
    apply JetBudget.le _ (le_abs_self _)
    simpa only [term,phases,zero_add,TerminalFourierData.harmonicOrder] using! paid
  exact nativeJetBudget_finset_sum domain seen Finset.univ term _ (fun i _ => each i)

/-- The contribution of one signed occurrence, priced before its
amplitude width, its derivative bound or its realized payment plan.
The singleton application is important since the window pays the
reciprocal of each individual amplitude price. -/
private theorem chargedAngles (ψ : MainPacket.Event Lab d → Eu n → ℝ)
    (v : MainPacket.Event Lab d → ℝ) (K U : Set (Eu n)) (compact : IsCompact K)
    (opened : IsOpen U) (inside : K⊆U) (regular : ∀ o, ContDiffOn ℝ ∞ (ψ o) U) :
    ∃ H : MainPacket.Event Lab d → ℝ, (∀ o, 0<H o) ∧
      ∀ (w : Window Reg Lab Donor Copy n d N) (J : ℕ),
        w.main.eventPhase=ψ → w.Valid J K U v → ∀ a : w.plan.Entry,
        JetBudget 1 nativeScale w.domain w.observations
          (fun y => w.plan.slowCharge (w.main.amplitude w.receiverSize) a (w.point y) *
            w.main.carrier a.1 w.center w.scale y) (H a.1) := by
  classical
  choose H hH price using fun o => ThirdBatch07.strong_coefficient_budget_consumer 0 ({()} : Finset Unit)
    (fun _ => ψ o) K U compact opened inside (fun _ _ => regular o) (fun _ => |v o|)
      (fun _ _ => abs_nonneg _)
  refine ⟨H,hH,?_⟩
  intro w grade phases h a
  let q := w.plan.slowCharge (w.main.amplitude w.receiverSize) a
  let A := w.amplitudePrice a
  obtain ⟨δ,_,eqδ,_,use⟩ := price a.1 (fun _ => A) (fun _ _ => h.positiveAmplitudePrice a)
  have δeq : δ=(1+A)⁻¹ := by simpa using eqδ
  let tag := MainPacket.eventSine a.1
  let off : ℝ := if tag then -(Real.pi/2) else 0
  have bill := use w.center w.scale (fun _ => w.amplitudeWidth a) h.scale_le
    (fun _ _ => by simpa only [δeq] using h.amplitudeRatio a) w.domain w.observations (fun _ => q) (fun _ => off)
    h.openDomain h.observed h.material h.compactMaterial
    (fun _ _ => (h.regularAmplitude a).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le grade)))
    (fun _ _ x hx => (h.boundedAmplitude a x hx).trans (le_abs_self _))
    (fun _ _ j h1 hj x hx => h.slowAmplitude a j h1 (by omega) x hx)
  change JetBudget 1 _ _ _ (fun y => q (w.point y) *
    (if tag then Real.sin (nativePhase (w.main.eventPhase a.1) w.center w.scale y)
     else Real.cos (nativePhase (w.main.eventPhase a.1) w.center w.scale y))) _
  rw [phases]
  cases ht : tag <;> simpa [off, ht, add_comm (-(Real.pi/2)), ← sub_eq_add_neg,
    Real.cos_sub_pi_div_two] using! bill

/-- Each actual funding recipe writes at most five charged occurrences
per group. The same estimate covers the zero-length diagonal, whose
separate tangent contribution remains in the tangent packet. -/
theorem charged_entry_price_le {Ev : Type*} [Fintype Ev] (plan : CopyPlan Ev Donor Copy n)
    (price : Ev → ℝ) (hp : ∀ o, 0≤price o) :
    (∑ a : plan.Entry, price a.1) ≤ ∑ o : Ev, ∑ _g : Copy, (5:ℝ)*price o := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro o _
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro g _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have count : (plan.scheme o g).count≤5 := by cases plan.scheme o g <;> simp [Funding.count]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (hp o)

/-- Return the preterminal strong sum to its original payer index.
The equality is pointwise, including overlaps of copies that pay the
same donor with opposite signs. -/
theorem terminal_strong_position_occurrences (w : Window Reg Lab Donor Copy n d N) :
    packetPosition Finset.univ w.b w.donorColumn = fun y =>
      ∑ a : w.plan.Entry, (w.plan.slowCharge (w.main.amplitude w.receiverSize) a (w.point y) *
        w.main.carrier a.1 w.center w.scale y) • w.donorColumn (w.plan.payName a) y := by
  classical
  funext y
  let val (a : w.plan.Entry) := w.plan.slowCharge (w.main.amplitude w.receiverSize) a (w.point y) *
    w.main.carrier a.1 w.center w.scale y
  change (∑ j : Donor, (∑ a : w.plan.Entry, if w.plan.payName a=j then val a else 0) • w.donorColumn j y) = _
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ j : Donor, (if w.plan.payName a=j then val a else 0) • w.donorColumn j y) =
        ∑ j : Donor, if w.plan.payName a=j then val a • w.donorColumn j y else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> simp
    _ = val a • w.donorColumn (w.plan.payName a) y := by simp

def terminalStrongBill (H : MainPacket.Event Lab d → ℝ) (C : ℝ) (G : Type*) [Fintype G] : ℝ :=
  ∑ o : MainPacket.Event Lab d, ∑ _g : G, (5:ℝ)*(2*|H o| *(1+|C|))

/-- Use the actual column's unit height and positive jets. The strong
price now precedes every width and is shared by all admissible plans,
including a change in the number of active payer entries. -/
theorem terminal_profile_strong_bill (ψ : MainPacket.Event Lab d → Eu n → ℝ)
    (initial : MainPacket.Event Lab d → ℝ) (K U : Set (Eu n)) (compact : IsCompact K)
    (opened : IsOpen U) (inside : K⊆U) (smooth : ∀ o, ContDiffOn ℝ ∞ (ψ o) U) :
    ∃ H : MainPacket.Event Lab d → ℝ, (∀ o, 0<H o) ∧
      ∀ (C : ℝ) (w : Window Reg Lab Donor Copy n d N) (J : ℕ),
        w.main.eventPhase=ψ → w.Valid J K U initial → (∀ j, w.columnPrice j≤C) →
        JetBudget 1 nativeScale w.domain w.observations (packetPosition Finset.univ w.b w.donorColumn)
          (terminalStrongBill H C Copy) := by
  classical
  obtain ⟨H,hH,buy⟩ := chargedAngles (d:=d) (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (N:=N)
    ψ initial K U compact opened inside smooth
  refine ⟨H,hH,?_⟩
  intro C w grade phase h prices
  have col (j : Donor) : JetBudget 1 nativeScale w.domain w.observations (w.donorColumn j) (1+|C|) := by
    refine ⟨(h.regularDonor j).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le grade)),by positivity,?_⟩
    intro k hk y hy
    have casesK : k=0 ∨ k=1 := by omega
    rcases casesK with rfl|rfl
    · simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact (h.donorUnit j y hy).trans (le_add_of_nonneg_right (abs_nonneg C))
    · simp only [nativeScale,one_pow,one_mul]
      have pos := (h.slowColumn j).2 0 (Nat.zero_le grade) y hy
      exact pos.trans ((mul_le_of_le_one_left (h.nonnegColumn j) h.t_le).trans
        ((prices j).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))))
  let f (a : w.plan.Entry) (y : Eu n) :=
    (w.plan.slowCharge (w.main.amplitude w.receiverSize) a (w.point y) *
      w.main.carrier a.1 w.center w.scale y) • w.donorColumn (w.plan.payName a) y
  let price (o : MainPacket.Event Lab d) := 2*|H o| *(1+|C|)
  have each (a : w.plan.Entry) : JetBudget 1 nativeScale w.domain w.observations (f a) (price a.1) := by
    have both := JetBudget.smul h.openDomain h.observed (buy w grade phase h a) (col (w.plan.payName a))
    simpa only [f,price,pow_one,abs_of_pos (hH a.1)] using both
  rw [terminal_strong_position_occurrences]
  exact JetBudget.le (nativeJetBudget_finset_sum h.openDomain h.observed Finset.univ f
    (fun a => price a.1) (fun a _ => each a)) (charged_entry_price_le w.plan price (fun o => by dsimp [price]; positivity))

end Profiles

section FiniteAtlas

variable {n d N : ℕ} {Patch Reg Lab Donor Copy : Type*}
  [Fintype Patch] [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- The widths of a packet may change along the finite schedule.
Only these three actual scalar arrays are used to fix its bill. -/
def sameTerminalSlotPrices (p q : PacketPrices Lab) : Prop :=
  p.mask=q.mask ∧ p.transport=q.transport ∧ p.accel=q.accel

private theorem slotBill_eq (H : Lab → ℝ) {p q : PacketPrices Lab} (read : sameTerminalSlotPrices p q) :
    terminalSlotBill H p=terminalSlotBill H q := by
  simp only [terminalSlotBill,read.1,read.2.1,read.2.2]

/-- The two tables installed by the full window constructor have
identical slow scalar costs at every old and terminal radius. This
includes all horizontal acceleration slots and the signed tangent
remainder of every diagonal. -/
theorem native_invoice_prices_change_width
    {Ord Res Ax Mode Site : Type*} («D» : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (r r' : FinalScale) (mask : Label «D» → ℝ) (slots : ↥«D».residual → Bool × Fin 2 → ℝ)
    (C proj : ℝ) (J m : ℕ) (cov : MainPacket.Event (Label «D») N → ℝ) (inversePrice : ℝ) :
    sameTerminalSlotPrices (nativeMainPrices «D» r mask slots C proj J N m)
      (nativeMainPrices «D» r' mask slots C proj J N m) ∧
    sameTerminalSlotPrices (nativeTangentPrices (n:=n) r cov inversePrice)
      (nativeTangentPrices (n:=n) r' cov inversePrice) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

/-- Uniform prices are chosen on the finite material atlas before any
of the native windows. The center, the radius, the post-pulse chart
representative, and even the valid grade may vary after this choice.
All rows of each realized packet are still evaluated at its own center.
The function returned here applies to every center of every atlas chart. -/
theorem terminal_atlas_profile_prices
    (φ : Patch → Lab → Eu n → ℝ) (ψ : Patch → MainPacket.Event Lab d → Eu n → ℝ)
    (v : Patch → MainPacket.Event Lab d → ℝ) (K U : Patch → Set (Eu n))
    (compact : ∀ l, IsCompact (K l)) (opened : ∀ l, IsOpen (U l)) (inside : ∀ l, K l⊆U l)
    (mainPhase : ∀ l i, ContDiffOn ℝ ∞ (φ l i) (U l))
    (eventPhase : ∀ l o, ContDiffOn ℝ ∞ (ψ l o) (U l))
    (p : Patch → PacketPrices Lab) (q : Patch → PacketPrices (MainPacket.Event Lab d)) (C : Patch → ℝ) :
    ∃ m s t : ℝ, 0≤m ∧ 0≤s ∧ 0≤t ∧
      ∀ (l : Patch) (w : Window Reg Lab Donor Copy n d N) (J : ℕ),
        w.main.phase=φ l → w.main.eventPhase=ψ l →
        sameTerminalSlotPrices w.mainPrices (p l) → sameTerminalSlotPrices w.tangentPrices (q l) →
        (∀ j, w.columnPrice j≤C l) → w.Valid J (K l) (U l) (v l) →
        JetBudget 1 nativeScale w.domain w.observations (w.main.position w.center w.scale) m ∧
        JetBudget 1 nativeScale w.domain w.observations (packetPosition Finset.univ w.b w.donorColumn) s ∧
        JetBudget 1 nativeScale w.domain w.observations (w.tangent.position w.center w.scale) t := by
  classical
  choose H hH buyMain using fun l => terminal_profile_slot_bill (Reg:=Reg) (d:=d) (N:=N)
    (φ l) (K l) (U l) (compact l) (opened l) (inside l) (mainPhase l)
  choose P hP buyStrong using fun l => terminal_profile_strong_bill (d:=d) (Reg:=Reg) (N:=N) (Donor:=Donor)
    (Copy:=Copy) (ψ l) (v l) (K l) (U l) (compact l) (opened l) (inside l) (eventPhase l)
  choose T hT buyTangent using fun l => terminal_profile_slot_bill (Reg:=Reg) (d:=n) (N:=N)
    (ψ l) (K l) (U l) (compact l) (opened l) (inside l) (eventPhase l)
  let x (l : Patch) := terminalSlotBill (H l) (p l)
  let y (l : Patch) := terminalStrongBill (P l) (C l) Copy
  let z (l : Patch) := terminalSlotBill (T l) (q l)
  have xn (l : Patch) : 0≤x l := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have yn (l : Patch) : 0≤y l := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have zn (l : Patch) : 0≤z l := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ l,x l,∑ l,y l,∑ l,z l,Finset.sum_nonneg (fun l _ => xn l),
    Finset.sum_nonneg (fun l _ => yn l),Finset.sum_nonneg (fun l _ => zn l),?_⟩
  intro l w J pha evt mp tp cols h
  have mrow := buyMain l w.main w.mainPrices w.center w.scale w.t w.domain w.observations J
    pha h.openDomain h.observed h.material h.compactMaterial h.scale_le h.t_le h.regularMain
  have srow := buyStrong l (C l) w J evt h cols
  have trow := buyTangent l w.tangent w.tangentPrices w.center w.scale w.t w.domain w.observations J
    (show w.tangent.phase=ψ l from evt) h.openDomain h.observed h.material h.compactMaterial h.scale_le h.t_le h.regularTangent
  rw [slotBill_eq (H l) mp] at mrow
  rw [slotBill_eq (T l) tp] at trow
  exact ⟨JetBudget.le mrow (Finset.single_le_sum (fun i _ => xn i) (Finset.mem_univ l)),
    JetBudget.le srow (Finset.single_le_sum (fun i _ => yn i) (Finset.mem_univ l)),
    JetBudget.le trow (Finset.single_le_sum (fun i _ => zn i) (Finset.mem_univ l))⟩

end FiniteAtlas

section PhysicalMaterials

variable {n d N : ℕ} {Reg Lab Donor Copy M : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]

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

/-- Smoothness of an unlifted physical funding copy in its material
chart. Each derivative comes from its actual scalar field. No inverse
Gram estimate or bound for an already assembled tangential position
is used in this step. -/
theorem terminal_scalar_remainder_smooth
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
  let «D» := fun (f : M → ℝ) => fderiv ℝ (f ∘ inv)
  have reg (f : M → ℝ) (hf : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ f) :
      ContDiffOn ℝ ∞ (f ∘ inv) e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have df (f : M → ℝ) (hf : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ f) :
      ContDiffOn ℝ ∞ («D» f) e.target := (reg f hf).fderiv_of_isOpen (m:=∞) e.open_target (by simp)
  have remainder := packet_funding_remainder_smooth fund («D» left) («D» right) («D» angle) («D» shift) («D» step)
    e.target (df left hl) (df right hr) (df angle hw) (df shift hs) (df step ht)
  apply (((reg part hp).mul (reg amp ha)).smul remainder).congr
  intro z hz
  change _ = (part (e.symm z)*amp (e.symm z)) •
    fund.remain«D» («D» left z) («D» right z) («D» angle z) («D» shift z) («D» step z)
  dsimp only [der, inv]
  rw [terminal_scalar_first_chart left hl e he hz,
    terminal_scalar_first_chart right hr e he hz,terminal_scalar_first_chart angle hw e he hz,
    terminal_scalar_first_chart shift hs e he hz,terminal_scalar_first_chart step ht e he hz]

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

end PhysicalMaterials

section PhysicalPacket

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site Donor Copy M : Type*} [Fintype Reg]
  [Fintype Donor] [Fintype Copy] [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

abbrev physicalTerminalLabels («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) :=
  ↥«D».residual ⊕ (Σ i : ↥«D».axes, ↥(«D».sites i.1) × ↥«D».modes × Fin 3)

/-- Pointwise restriction of the original split and all four parts of
the same debit. This includes its fixed integer rows. -/
def terminalCarriedChart (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (pull : Eu n → M) : MainPacket Reg (physicalTerminalLabels «D») n N N :=
  carriedMainPacket (terminalFourierChartData T pull) (terminalDebitChartData «D» pull)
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
    (fun i z => terminalNamedAxis (L (pin z)) (receive i)) (fun i z => strength i (pin z))
  (terminalCarriedChart T «D» L receive pin).amplitude size o 0

/-- Restriction to every actual chart commutes with the full event
invoice, both for signed pairs and for receivers. There is no new
choice of a common amplitude on chart overlaps. -/
theorem terminalEventAmount_chart (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (strength : Ax → M → ℝ) (pull : Eu n → M) (o : MainPacket.Event (physicalTerminalLabels «D») N) (z : Eu n) :
    let size := receivingScale (terminalDebitChartData «D» pull)
      (fun i y => terminalNamedAxis (L (pull y)) (receive i)) (fun i y => strength i (pull y))
    (terminalCarriedChart T «D» L receive pull).amplitude size o z=
      terminalEventAmount (n:=n) T «D» L receive strength o (pull z) := by
  intro size
  let pin := fun _ : Eu n => pull z
  let p := terminalCarriedChart T «D» L receive pull
  let q := terminalCarriedChart T «D» L receive pin
  let other := receivingScale (terminalDebitChartData «D» pin)
    (fun i y => terminalNamedAxis (L (pin y)) (receive i)) (fun i y => strength i (pin y))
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

/-- The carried global event amplitude is smooth from the horizontal
invoice atoms, the actual site cutoffs and the masked receiving
strength. The split itself can change with the pulse history. In
particular, no global smoothness of that history-dependent operator
or of the individual unmasked weak columns is needed here. -/
theorem terminalEventAmount_smooth {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : TerminalFourierData Reg Res Mode M W) («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (ref : ∀ x, W x →ₗᵢ[ℝ] Y) (strength : Ax → M → ℝ)
    (material : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Eu n), ∃ U : Set (Eu n),
      e∈IsManifold.maximalAtlas (IM n) ∞ M ∧ x∈e.source ∧ IsOpen U ∧ e x∈U ∧
      let pull := (e.symm : Eu n → M)
      let H := terminalDebitChartData «D» pull
      (∀ i h tag, ContDiffOn ℝ ∞ (weakInvoiceAtom (terminalFourierChartData T pull) H
        (fun z => ref (pull z)) i h tag) U) ∧
      (∀ i : MasterEntry H, ContDiffOn ℝ ∞ (H.cutoff i.2.1) U) ∧
      (∀ i : MasterEntry H, ContDiffOn ℝ ∞ (fun z => H.cutoff i.2.1 z*strength i.1 (pull z)) U)) :
    ∀ o, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (terminalEventAmount (n:=n) T «D» L receive strength o) := by
  intro o x
  obtain ⟨e,U,he,hx,openU,seen,weak,cut,held⟩ := material x
  let pull := (e.symm : Eu n → M)
  let H := terminalDebitChartData «D» pull
  let size := receivingScale H (fun i z => terminalNamedAxis (L (pull z)) (receive i)) (fun i z => strength i (pull z))
  let localAmt := (terminalCarriedChart T «D» L receive pull).amplitude size o
  have smooth : ContDiffOn ℝ ∞ localAmt U := amplitude_smooth_from_material
    (terminalFourierChartData T pull) H (fun z => L (pull z)) receive (fun z => ref (pull z))
    (fun i z => strength i (pull z)) U weak cut held o
  have charted : ContDiffOn ℝ ∞ (terminalEventAmount (n:=n) T «D» L receive strength o ∘ pull) U := by
    apply smooth.congr
    intro z _
    exact (terminalEventAmount_chart T «D» L receive strength pull o z).symm
  apply (((charted.contDiffAt (openU.mem_nhds seen)).contMDiffAt).comp x
    (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,pull,e.left_inv hy]

/-- The time and phase of a physical occurrence use the original
registered scalar rows. The constant-point evaluation agrees with
every coordinate presentation even at a zero phase or an empty mask. -/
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
  [Fintype Donor] [Fintype Copy] [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private theorem registeredReadSmooth (T : TerminalFourierData Reg Res Mode M W)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow) (row : Reg → ℤ) :
    ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (T.read row) := by
  apply ContMDiff.sum
  intro i _
  exact contMDiff_const.mul ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Reg => ℝ) i).contDiff.comp_contMDiff slow)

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

theorem terminalEventAngle_smooth (T : TerminalFourierData Reg Res Mode M W)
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
    (terminalInvoiceSide T «D» receive phase true) shift step (fun j x => terminalNamedAxis (L x) (pay j).castSucc)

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
    let w := withNativeTangentLift (carriedTerminalWindow (terminalFourierChartData T pull) (terminalDebitChartData «D» pull)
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

end OriginalWindow

section FinalInstallation

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site Donor Copy M Patch : Type*} [Fintype Reg]
  [Fintype Donor] [Fintype Copy] [Fintype Patch] [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] {W : M → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private def physicalAngleRow (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) (o : MainPacket.Event (physicalTerminalLabels «D») N) : Reg → ℤ :=
  let base : physicalTerminalLabels «D» → Reg → ℤ :=
    fun i => match i with | .inl j => T.residualRow j | .inr j => T.masterRow (j.2.2.1,j.2.2.2)
  let atom (i : MainPacket.Atom (physicalTerminalLabels «D»)) := TerminalFourierData.harmonicOrder i.2 • base i.1
  match o with
  | .inr r => atom r.1
  | .inl r =>
    let a := atom r.1.1
    let b := atom r.1.2
    ![a-b,a+b,a-b,a+b] r.2

private theorem terminalEventRead_data (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (pull : Eu n → M) (o : MainPacket.Event (physicalTerminalLabels «D») N) :
    (terminalCarriedChart T «D» L receive pull).eventPhase o=T.read (physicalAngleRow T «D» o) ∘ pull := by
  funext z
  let p := terminalCarriedChart T «D» L receive pull
  let base : physicalTerminalLabels «D» → Reg → ℤ :=
    fun i => match i with | .inl j => T.residualRow j | .inr j => T.masterRow (j.2.2.1,j.2.2.2)
  have rows (i : physicalTerminalLabels «D») : p.row i = base i := by cases i <;> rfl
  have fixed : p.eventRow o = physicalAngleRow T «D» o := by
    cases o <;> simp only [MainPacket.eventRow, MainPacket.atomRow, rows] <;> rfl
  change p.slow z (p.eventRow o) = T.read (physicalAngleRow T «D» o) (pull z)
  rw [fixed]
  exact div_one (T.read (physicalAngleRow T «D» o) (pull z))

private theorem terminal_payment_event_smooth (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (strength : Fin (m+1) → M → ℝ)
    (cosine : ∀ j∈«D».residual, ∀ h : Fin 2, ContMDiff (IM n) (IM N) ∞
      (fun x => «D».residualMask j x • terminalWeakReader (L x) (T.cosAccel j x h)))
    (sine : ∀ j∈«D».residual, ∀ h : Fin 2, ContMDiff (IM n) (IM N) ∞
      (fun x => «D».residualMask j x • terminalWeakReader (L x) (T.sinAccel j x h)))
    (cut : ∀ i∈«D».axes, ∀ σ∈«D».sites i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ («D».cutoff σ))
    (cutStrength : ∀ i∈«D».axes, ∀ σ∈«D».sites i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞
      (fun x => «D».cutoff σ x*strength (receive i) x)) :
    ∀ o, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (terminalEventAmount (n:=n) T «D» L receive (fun i => strength (receive i)) o) := by
  apply terminalEventAmount_smooth T «D» L receive (fun x => terminalWeakReader (L x))
  intro x
  let e := chartAt (Eu n) x
  have he : e∈IsManifold.maximalAtlas (IM n) ∞ M := IsManifold.chart_mem_maximalAtlas (I:=IM n) _
  have hx : x∈e.source := mem_chart_source _ _
  refine ⟨e,e.target,he,hx,e.open_target,e.map_source hx,?_,?_,?_⟩
  · intro i k tag
    let pull := (e.symm : Eu n → M)
    let freq := (TerminalFourierData.harmonicOrder k : ℝ)⁻¹
    have c := ((cosine i i.property k).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    have s := ((sine i i.property k).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    cases tag
    · change ContDiffOn ℝ ∞ (fun z => «D».residualMask i (pull z) •
        ((-freq) • terminalWeakReader (L (pull z)) (T.sinAccel i (pull z) k))) e.target
      apply (s.const_smul (-freq)).congr
      intro z _
      exact smul_comm _ _ _
    · change ContDiffOn ℝ ∞ (fun z => «D».residualMask i (pull z) •
        (freq • terminalWeakReader (L (pull z)) (T.cosAccel i (pull z) k))) e.target
      apply (c.const_smul freq).congr
      intro z _
      exact smul_comm _ _ _
  · intro i
    exact ((cut i.1 i.1.property i.2.1 i.2.1.property).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  · intro i
    exact ((cutStrength i.1 i.1.property i.2.1 i.2.1.property).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn

/-- The final displacement price is fixed before the particular history,
the terminal width, the affine native centers and the placement. The
three globally smooth constituent maps, their actual sum and the
physical derivative at the original chart point are outputs. A late
cover can use any number of windows in each of the fixed charts. -/
theorem terminal_installed_map_on_priced_atlas (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (e : Patch → OpenPartialHomeomorph M (Eu n)) (he : ∀ l, e l∈IsManifold.maximalAtlas (IM n) ∞ M)
    (K U : Patch → Set (Eu n)) (compact : ∀ l, IsCompact (K l)) (opened : ∀ l, IsOpen (U l))
    (seen : ∀ l, K l⊆U l) (target : ∀ l, U l⊆(e l).target)
    (initial : Patch → MainPacket.Event (physicalTerminalLabels «D») N → ℝ)
    (p : Patch → PacketPrices (physicalTerminalLabels «D»))
    (q : Patch → PacketPrices (MainPacket.Event (physicalTerminalLabels «D») N)) (columnPrice : Patch → ℝ)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow) :
    ∃ Kterm≥(0:ℝ), ∀ (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
      (receive : Ax → Fin (m+1)) (pay : Donor → Fin m) (phase strength : Fin (m+1) → M → ℝ)
      (scheme : MainPacket.Event (physicalTerminalLabels «D») N → Copy → Funding Donor)
      (part shift step : MainPacket.Event (physicalTerminalLabels «D») N → Copy → M → ℝ)
      (Fpre : M → Eu N) (s : FinalScale) (μ C : ℝ),
      (∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (phase i)) →
      (∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (part o g)) →
      (∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (shift o g)) →
      (∀ o g, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (step o g)) →
      ContMDiff (IM n) (IM N) ∞ Fpre → (∀ x, Injective (mfderiv (IM n) (IM N) Fpre x)) →
      (∀ j∈«D».residual, ∀ h : Fin 2, ContMDiff (IM n) (IM N) ∞
        (fun x => «D».residualMask j x • terminalWeakReader (L x) (T.cosAccel j x h))) →
      (∀ j∈«D».residual, ∀ h : Fin 2, ContMDiff (IM n) (IM N) ∞
        (fun x => «D».residualMask j x • terminalWeakReader (L x) (T.sinAccel j x h))) →
      (∀ i : Fin (m+1), ContMDiff (IM n) (IM N) ∞ (fun x => terminalNamedAxis (L x) i)) →
      (∀ i∈«D».axes, ∀ σ∈«D».sites i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ («D».cutoff σ)) →
      (∀ i∈«D».axes, ∀ σ∈«D».sites i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun x => «D».cutoff σ x*strength (receive i) x)) →
      0≤μ → μ≤1 →
      let ref := fun x => terminalWeakReader (L x)
      let axis := fun i x => terminalNamedAxis (L x) (receive i)
      let mat := terminalCarriedMaterials (n:=n) T «D» L receive pay phase strength scheme part shift step
      let main := terminalMainPhysical T «D» ref axis s μ
      let strong := terminalStrongPosition mat s μ C
      let tangent := terminalTangentPosition mat Fpre s μ
      let Fnew := terminalInstalledMap T «D» ref axis mat Fpre s μ C
      ContMDiff (IM n) (IM N) ∞ main ∧ ContMDiff (IM n) (IM N) ∞ strong ∧
      ContMDiff (IM n) (IM N) ∞ tangent ∧ ContMDiff (IM n) (IM N) ∞ Fnew ∧
      Fnew-Fpre=main+strong+tangent ∧
      ∀ (Idx : Type*) (patch : Idx → Patch)
        (start : Idx → Window Reg (physicalTerminalLabels «D») Donor Copy n N N) (grade : Idx → ℕ),
        let inv := fun a => ((e (patch a)).symm : Eu n → M)
        let w := fun a => withNativeTangentLift (carriedTerminalWindow (terminalFourierChartData T (inv a))
          (terminalDebitChartData «D» (inv a)) (fun z => L (inv a z)) receive pay
          (fun i => phase i ∘ inv a) (fun i => strength i ∘ inv a) (Fpre ∘ inv a) (start a))
        (∀ a, (w a).Valid (grade a) (K (patch a)) (U (patch a)) (initial (patch a))) →
        (∀ a, (start a).scale=s ∧ (start a).μ=μ ∧ (start a).C=C) →
        (∀ a, sameTerminalSlotPrices (start a).mainPrices (p (patch a)) ∧
          sameTerminalSlotPrices (start a).tangentPrices (q (patch a)) ∧ ∀ j, (start a).columnPrice j≤columnPrice (patch a)) →
        (∀ a, (start a).plan.scheme=scheme) →
        (∀ a o g z, z∈U (patch a) → (start a).plan.partition o g z=part o g (inv a z)) →
        (∀ a o g, EqOn ((start a).plan.shiftFirst o g) (fderiv ℝ (shift o g ∘ inv a)) (U (patch a))) →
        (∀ a o g, EqOn ((start a).plan.stepFirst o g) (fderiv ℝ (step o g ∘ inv a)) (U (patch a))) →
        (∀ x : M, ∃ a y, y∈(w a).observations ∧ inv a ((w a).point y)=x) →
        (∀ a y, y∈(w a).domain → (Fnew-Fpre) (inv a ((w a).point y))=((w a).scale:ℝ) • (w a).Z y) ∧
        (∀ x, ‖(Fnew-Fpre) x‖≤(s:ℝ)*μ*Kterm) ∧
        ∀ a y, y∈(w a).observations → ‖fderiv ℝ ((Fnew-Fpre) ∘ inv a) ((w a).point y)‖≤μ*Kterm := by
  classical
  let form := fun l (i : physicalTerminalLabels «D») => terminalLabelAngle T «D» i ∘ ((e l).symm : Eu n → M)
  let event := fun l (i : MainPacket.Event (physicalTerminalLabels «D») N) => T.read (physicalAngleRow T «D» i) ∘ ((e l).symm : Eu n → M)
  have phi (l : Patch) (i : physicalTerminalLabels «D») : ContDiffOn ℝ ∞ (form l i) (U l) :=
    ((registeredReadSmooth T slow _).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (target l)
  have psi (l : Patch) (i : MainPacket.Event (physicalTerminalLabels «D») N) : ContDiffOn ℝ ∞ (event l i) (U l) :=
    ((registeredReadSmooth T slow _).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (target l)
  obtain ⟨M₁,M₂,M₃,h₁,h₂,h₃,buy⟩ := terminal_atlas_profile_prices (d:=N) (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (N:=N)
    form event initial K U compact opened seen phi psi p q columnPrice
  refine ⟨M₁+M₂+M₃,by positivity,?_⟩
  intro L receive pay phase strength scheme part shift step Fpre s μ C phaseReg partReg shiftReg stepReg
    Freg Finj cosReg sinReg columns cut cutStrength μnn μshort ref axis mat main strong tangent Fnew
  have ampReg := terminal_payment_event_smooth T «D» L receive strength cosReg sinReg cut cutStrength
  have angReg := terminalEventAngle_smooth T «D» L receive slow
  have leftReg := terminalInvoiceSide_smooth (N:=N) T «D» receive phase slow phaseReg false
  have rightReg := terminalInvoiceSide_smooth (N:=N) T «D» receive phase slow phaseReg true
  have master (i : Ax) (hi : i∈«D».axes) (σ : Site) (hσ : σ∈«D».sites i) :
      ContMDiff (IM n) (IM N) ∞ (fun x => «D».cutoff σ x • axis i x) :=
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
    exact (terminal_scalar_remainder_smooth (scheme o g) _ _ _ _ _ _ _
      (partReg o g) (ampReg o) (leftReg o) (rightReg o) (angReg o) (shiftReg o g) (stepReg o g)
      a ha).contDiffAt (a.open_target.mem_nhds (a.map_source loc))
  obtain ⟨hU,hNew,eqU,read⟩ := terminal_installation_of_physical_materials T «D» ref axis mat Fpre s μ C Freg Finj
    slow cosReg sinReg master angReg charge copies
  obtain ⟨hStrong,hTangent⟩ := terminalReceiverPositions_contMDiff mat Fpre s μ C Freg Finj angReg charge copies
  refine ⟨terminalMainPhysical_contMDiff T «D» ref axis s μ slow cosReg sinReg master,hStrong,hTangent,hNew,eqU,?_⟩
  intro Idx patch start grade inv w valid scales oldBills plans partition sh st cover
  have localRead (a : Idx) : ∀ y∈(w a).domain,
      (Fnew-Fpre) (inv a ((w a).point y))=((w a).scale:ℝ) • (w a).Z y := by
    rw [eqU]
    exact (read (w a) (e (patch a)) (U (patch a)) (he _) (opened _) (target _)
      (valid a).openDomain (valid a).material (scales a).1 (scales a).2.1 (scales a).2.2 rfl
      (fun _ _ i _ => terminalNamedAxis_norm _ _) (fun _ _ => rfl) (valid a).actualLift
      (terminal_carried_material_reads T «D» L receive pay phase strength scheme part shift step slow phaseReg
        shiftReg stepReg (e (patch a)) (he _) (U (patch a)) (target _) Fpre (start a)
        (plans a) (partition a) (sh a) (st a))).1
  have profiles (a : Idx) := buy (patch a) (w a) (grade a)
    (funext (terminalLabelAngle_chart T «D» L receive (inv a)))
    (funext (terminalEventRead_data T «D» L receive (inv a)))
    (oldBills a).1 (oldBills a).2.1 (oldBills a).2.2 (valid a)
  have estimates := terminalDisplacement_low_order_on_cover M₁ M₂ M₃ (Fnew-Fpre) s μ μnn μshort w
    (fun a => e (patch a)) (fun a => (scales a).1) (fun a => (scales a).2.1)
    (fun a => (valid a).C_ge) (fun a => (valid a).openDomain) (fun a => (valid a).observed)
    (fun a => (profiles a).1) (fun a => (profiles a).2.1) (fun a => (profiles a).2.2) localRead cover
  exact ⟨localRead,fun x => by simpa only [mul_assoc] using estimates.1 x,estimates.2⟩

end FinalInstallation


section RegisteredCopies

open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation.ElectedHarmonics Stress
open scoped AtlasParameterInstances

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n} («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos)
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

section Height

variable {n m k : ℕ} {Reg Res Ord Ax Mode Site Donor Copy M : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- Apply the height margin to the literal installed map. Physical
patches in this consumer are the images of the native observations
under their own affine material maps. Thus the two low-order outputs
of the preceding theorem need no enlargement to a whole chart.
The preterminal estimates still concern the full ordinary and pulse
history of the same original graph. -/
theorem terminal_installed_map_height (hn : 7≤n) (g : Reference.Draft.Metric n M)
    (b : M → Eu (2*n+1)) (hb : ContMDiff (IM n) (IM (2*n+1)) ∞ b) (hinj : Injective b)
    (hder : ∀ x, Injective (mfderiv (IM n) (IM (2*n+1)) b x)) (δ : ℝ) (hδ : 0<δ) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distG := fun x y : M => (riemannianEDist (IM n) x y).toReal
    ∃ cb>0, ∃ db>0, ∀ a Kpre Kterm : ℝ, 0<a → 0≤Kpre → 0≤Kterm →
    ∃ AEmb>0, ∀ {Idx : Type*} (e : Idx → OpenPartialHomeomorph M (Eu n))
      (T : TerminalFourierData Reg Res Mode M W) («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M)
      (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu (criticalDim n)) (receive : Ax → Fin (m+1))
      (mat : TerminalReceiverMaterials (physicalTerminalLabels «D») Donor Copy M n (criticalDim n) (criticalDim n))
      (w : Idx → Window Reg (physicalTerminalLabels «D») Donor Copy n (criticalDim n) (criticalDim n))
      (u : M → Eu (2*n-1)) (data : Recipe M m k) (cols : InitialColumns M (criticalDim n) m k)
      (r : Fin m → FinalScale) (slope : Fin m → ℝ) (rp : FinalScale) (up A C : ℝ)
      (r₀ s : FinalScale) (μ : ℝ), 0<A → A<AEmb → (r₀:ℝ)≤1 → (s:ℝ)≤r₀ → 0≤μ → μ≤A →
      let F₀ := initialCriticalGraph hn δ u b
      let Fpre := (realize (n:=n) data cols F₀ r slope rp up (m+1)).F
      let Fnew := terminalInstalledMap T «D» (fun x => terminalWeakReader (L x))
        (fun i x => terminalNamedAxis (L x) (receive i)) mat Fpre s μ C
      (∀ l, e l∈IsManifold.maximalAtlas (IM n) ∞ M) →
      (∀ l, MapsTo (w l).point (w l).observations (e l).target) →
      (∀ x : M, ∃ l y, y∈(w l).observations ∧ (e l).symm ((w l).point y)=x) →
      ContMDiff (IM n) (IM (criticalDim n)) ∞ F₀ → ContMDiff (IM n) (IM (criticalDim n)) ∞ Fpre →
      ContMDiff (IM n) (IM (criticalDim n)) ∞ Fnew →
      (∀ x v, |originalResidual g F₀ x v v|≤(1/2:ℝ)*g.inner x v v) →
      (∀ l y, y∈(w l).observations → ∀ v : Eu n,
        a*‖v‖≤‖fderiv ℝ (F₀ ∘ ((e l).symm : Eu n → M)) ((w l).point y) v‖) →
      (∀ x, ‖Fpre x-F₀ x‖≤Kpre*A*(r₀:ℝ)) →
      (∀ l y, y∈(w l).observations → ‖fderiv ℝ (Fpre ∘ ((e l).symm : Eu n → M)) ((w l).point y) -
        fderiv ℝ (F₀ ∘ ((e l).symm : Eu n → M)) ((w l).point y)‖≤Kpre*A) →
      (∀ x, ‖(Fnew-Fpre) x‖≤(s:ℝ)*μ*Kterm) →
      (∀ l y, y∈(w l).observations →
        ‖fderiv ℝ ((Fnew-Fpre) ∘ ((e l).symm : Eu n → M)) ((w l).point y)‖≤μ*Kterm) →
      (∀ x, ‖Fnew x-F₀ x‖≤(Kpre+Kterm)*A*(r₀:ℝ)) ∧
      (∀ x, ‖mfderiv (IM n) (IM (criticalDim n)) (Fnew-F₀) x‖≤(2/a)*(Kpre+Kterm)*A) ∧
      Reference.Draft.heightMargins Fnew distG (cb/2) (db/2) ∧ Topology.IsClosedEmbedding Fnew := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distG
  obtain ⟨cb,hcb,db,hdb,pay⟩ := exists_uniform_global_terminal_embedding (m:=m) (k:=k) hn g b hb hinj hder δ hδ
  refine ⟨cb,hcb,db,hdb,?_⟩
  intro a Kpre Kterm ha hpre hterm
  obtain ⟨AEmb,hAEmb,accept⟩ := pay a Kpre Kterm ha hpre hterm
  refine ⟨AEmb,hAEmb,?_⟩
  intro Idx e T «D» L receive mat w u data cols r slope rp up A C r₀ s μ hA low R S hnμ hμ
    F₀ Fpre Fnew charts targets cover hF₀ hFpre hFnew half lower preV preD termV termD
  let patch := fun l => (w l).point '' (w l).observations
  have inside (l : Idx) : patch l⊆(e l).target := by
    rintro _ ⟨y,hy,rfl⟩
    exact targets l hy
  have allP (x : M) : ∃ l, ∃ z∈patch l, (e l).symm z=x := by
    obtain ⟨l,y,hy,eq⟩ := cover x
    exact ⟨l,_,⟨y,hy,rfl⟩,eq⟩
  have result := accept e patch charts inside allP u data cols r slope rp up (Fnew-Fpre) A r₀ s μ
    hA low R S hnμ hμ hF₀ hFpre (hFnew.sub hFpre) half
    (fun l z hz => by rcases hz with ⟨y,hy,rfl⟩; exact lower l y hy)
    preV (fun l z hz => by rcases hz with ⟨y,hy,rfl⟩; exact preD l y hy) termV
    (fun l z hz => by rcases hz with ⟨y,hy,rfl⟩; exact termD l y hy)
  have same : Fpre+(Fnew-Fpre)=Fnew := by abel
  change (∀ x, ‖(Fpre+(Fnew-Fpre)) x-F₀ x‖≤_) ∧
    (∀ x, ‖mfderiv (IM n) (IM (criticalDim n)) ((Fpre+(Fnew-Fpre))-F₀) x‖≤_) ∧
    Reference.Draft.heightMargins (Fpre+(Fnew-Fpre)) distG _ _ ∧ Topology.IsClosedEmbedding (Fpre+(Fnew-Fpre)) at result
  simpa only [same] using result

end Height
end CriticalEmbedding.Endpoint
