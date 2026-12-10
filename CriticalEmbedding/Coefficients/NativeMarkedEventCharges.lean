import CriticalEmbedding.Coefficients.NativeInvoiceEventBounds
import CriticalEmbedding.Endpoint.NativePacketPrices

/-! Weighted derivative estimates for the signed events of a carried
terminal packet. Only its actual marked reference slots, master scalars
and occupied receiving strengths enter the estimate. The material
factor of the tangent covector is independent of the accelerations. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Manifold GlobalEmbedding.Paper Endpoint
open Installation Installation.NativeAccelerationJets Installation.TerminalMetricBudget
  Installation.TerminalMetricBudget.InstalledPacket
open scoped Classical BigOperators ContDiff InnerProductSpace

variable {n N m J : ℕ} {Reg Ord Res Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Out" => EuclideanSpace ℝ (Fin N)
local notation "Cov" => StrongDual ℝ X
variable {W : (EuclideanSpace ℝ (Fin n)) → Type*} [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {r : {r : ℝ // 0<r}} {U K : Set (EuclideanSpace ℝ (Fin n))}

private theorem zero_jet (J : ℕ) (r : {r : ℝ // 0<r}) (U K : Set X) :
    JetBudget J r U K (fun _ : X => (0:ℝ)) 0 := by
  refine ⟨contDiffOn_const,le_rfl,?_⟩
  intro j _ y _
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]

private theorem half_sum_price (opened : IsOpen U) (seen : K⊆U) {a b : X → ℝ} {R : ℝ}
    (ha : JetBudget J r U K a R) (hb : JetBudget J r U K b R) :
    JetBudget J r U K (fun x => (a x+b x)/2) R ∧
      JetBudget J r U K (fun x => (a x-b x)/2) R := by
  have neg := JetBudget.const_smul opened seen (-1:ℝ) hb
  have nb : JetBudget J r U K (-b) R := by simpa using neg
  have half {v : X → ℝ} (hv : JetBudget J r U K v (R+R)) :
      JetBudget J r U K (fun x => v x/2) R := by
    have w := JetBudget.const_smul opened seen (1/2 : ℝ) hv
    have bill : |(1/2:ℝ)| * (R+R)=R := by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring
    rw [bill] at w
    have name : (1/2 : ℝ) • v = fun x => v x/2 := by funext x; change (1/2:ℝ)*v x=v x/2; ring
    rwa [name] at w
  refine ⟨half (JetBudget.add opened seen ha hb),?_⟩
  simpa only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using half (JetBudget.add opened seen ha nb)

/-- Each signed Fourier channel preserves the common jet price, including
the reversed order in the third slot. -/
theorem funded_pair_channels (opened : IsOpen U) (seen : K⊆U) {a b c d : X → ℝ} {R : ℝ}
    (ha : JetBudget J r U K a R) (hb : JetBudget J r U K b R)
    (hc : JetBudget J r U K c R) (hd : JetBudget J r U K d R) (tag : Fin 4) :
    JetBudget J r U K (fun x => ![(a x+b x)/2,(a x-b x)/2,(d x-c x)/2,(d x+c x)/2] tag) R := by
  fin_cases tag
  · exact (half_sum_price opened seen ha hb).1
  · exact (half_sum_price opened seen ha hb).2
  · exact (half_sum_price opened seen hd hc).2
  · exact (half_sum_price opened seen hd hc).1

/-- The four quadratures of the two reference modes share a single
Leibniz factor, independently of the ambient isometric placement. -/
theorem funded_reference_pair_channels (opened : IsOpen U) (seen : K⊆U)
    {a b c d : X → Y} {P : ℝ}
    (ha : JetBudget J r U K a P) (hb : JetBudget J r U K b P)
    (hc : JetBudget J r U K c P) (hd : JetBudget J r U K d P) (tag : Fin 4) :
    JetBudget J r U K (fun x =>
      ![(inner ℝ (a x) (c x)+inner ℝ (b x) (d x))/2,
        (inner ℝ (a x) (c x)-inner ℝ (b x) (d x))/2,
        (inner ℝ (b x) (c x)-inner ℝ (a x) (d x))/2,
        (inner ℝ (b x) (c x)+inner ℝ (a x) (d x))/2] tag) ((2:ℝ)^J*P*P) := by
  have cross {f g : X → Y} (hf : JetBudget J r U K f P) (hg : JetBudget J r U K g P) :
      JetBudget J r U K (fun x => inner ℝ (f x) (g x)) ((2:ℝ)^J*P*P) :=
    JetBudget.bilinear opened seen (innerSL ℝ) (norm_innerSL_le ℝ) hf hg
  exact funded_pair_channels opened seen (cross ha hc) (cross hb hd) (cross ha hd) (cross hb hc) tag

private theorem signed_gram_price (opened : IsOpen U) (seen : K⊆U) {a b c d : X → ℝ} {R : ℝ}
    (ha : JetBudget J r U K a R) (hb : JetBudget J r U K b R)
    (hc : JetBudget J r U K c R) (hd : JetBudget J r U K d R) (tag : Fin 4) :
    JetBudget J r U K (fun x => signedInvoiceGram (a x) (b x) (c x) (d x) tag) R :=
  funded_pair_channels opened seen ha hb hc hd tag

/-- A price for the complete material jet of the signed event.
An absent or canceled row and either mixed ordering use the zero
field. A receiver uses only the scalar on its own occupied axis. -/
theorem carried_invoice_event_jets
    (T : TerminalFourierData Reg Res Mode X W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site X)
    (L : ∀ x,WithLp 2 (EuclideanSpace ℝ (Fin (m+1)) × W x) →ₗᵢ[ℝ] Out)
    (ref : ∀ x,W x →ₗᵢ[ℝ] Y) (size : Fin (m+1) → X → ℝ) (o : IsOpen U) (seen : K⊆U)
    (P V : ℝ) (hP : 0≤P) (hV : 0≤V)
    (weak : ∀ i h tag, JetBudget J r U K (weakInvoiceAtom T H ref i h tag) P)
    (scalar : ∀ i h,JetBudget J r U K (masterInvoiceScalar H i h) P)
    (recv : ∀ i : MasterEntry H,JetBudget J r U K
      (fun x => (-2*H.masterAmplitude*H.code i.1 i.2.2.1)*(H.cutoff i.2.1 x*size i.1 x)) V) :
    let p := carriedMainPacket T H L id
    let amounts := receivingScale H (fun a y => terminalNamedAxis (L y) a) size
    ∀ e,JetBudget J r U K (p.amplitude amounts e) (max ((2:ℝ)^J*P*P) V) := by
  classical
  intro p amounts e
  let R := (2:ℝ)^J*P*P
  have nn : 0≤R := mul_nonneg (mul_nonneg (by positivity) hP) hP
  have zero := (zero_jet J r U K).le nn
  cases e with
  | inr rcv =>
    rcases rcv with ⟨⟨j,h⟩,side⟩
    cases j with
    | inl j =>
      have cancel : p.amplitude amounts (.inr ((.inl j,h),side))=(fun _ => 0) := by
        funext x
        simp [p,amounts,MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,receivingScale]
      rw [cancel]
      exact zero.le (le_max_left _ _)
    | inr j =>
      have name : p.amplitude amounts (.inr ((.inr j,h),side))=fun x =>
          if h=0 ∧ side=false then
            (-2*H.masterAmplitude*H.code j.1 j.2.2.1)*(H.cutoff j.2.1 x*size j.1 x) else 0 := by
        funext x
        rw [MainPacket.amplitude,receiver_signed_scalar]
        split_ifs <;> ring
      rw [name]
      by_cases receiverActive : h=0 ∧ side=false
      · simpa only [if_pos receiverActive] using (recv j).le (le_max_right R V)
      · simpa only [if_neg receiverActive] using zero.le (le_max_left R V)
  | inl pair =>
    change JetBudget J r U K (fun x => if p.eventRow (.inl pair)=0 then 0 else p.quadCoeff pair x) _
    by_cases canceled : p.eventRow (.inl pair)=0
    · simpa only [if_pos canceled] using zero.le (le_max_left R V)
    simp only [if_neg canceled]
    apply JetBudget.le _ (le_max_left R V)
    rcases pair with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,ch⟩
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp_rw [show p=carriedMainPacket T H L id from rfl,residual_pair_signed_gram T H L id ref]
        exact funded_reference_pair_channels o seen (weak i h false) (weak i h true)
          (weak j k false) (weak j k true) ch
      | inr j =>
        have eqn : p.quadCoeff (((.inl i,h),(.inr j,k)),ch)=(fun _ => 0) :=
          funext fun x => (mixed_pair_invoices_zero T H L id i j h k ch x).1
        rwa [eqn]
    | inr i =>
      cases j with
      | inl j =>
        have eqn : p.quadCoeff (((.inr i,h),(.inl j,k)),ch)=(fun _ => 0) :=
          funext fun x => (mixed_pair_invoices_zero T H L id j i k h ch x).2
        rwa [eqn]
      | inr j =>
        have both : JetBudget J r U K (fun x => if (i.1 : Fin (m+1)) = (j.1 : Fin (m+1)) then
            masterInvoiceScalar H i h x*masterInvoiceScalar H j k x else 0) R := by
          split_ifs
          · exact JetBudget.smul o seen (scalar i h) (scalar j k)
          · exact zero
        simp_rw [show p=carriedMainPacket T H L id from rfl,master_pair_signed_gram]
        exact signed_gram_price o seen zero both zero zero ch

/-- One copy factor, one signed amplitude and the prescribed constant
weight are the entire individual occurrence. The same bound controls
its value and every normalized derivative. -/
theorem funded_occurrence_jet_price {Ev : Type*} [Fintype Ev] (plan : CopyPlan Ev Donor Copy n)
    (a : Ev → (EuclideanSpace ℝ (Fin n)) → ℝ) (part event : ℝ) (opened : IsOpen U) (seen : K⊆U)
    (partition : ∀ e j,JetBudget J r U K (plan.partition e j) part)
    (amplitude : ∀ e,JetBudget J r U K (a e) event) (i : plan.Entry) :
    let fee := |(plan.scheme i.1 i.2.1).weight i.2.2| * ((2:ℝ)^J*part*event)
    JetBudget J r U K (plan.slowCharge a i) fee ∧ ∀ x∈K, |plan.slowCharge a i x|≤fee := by
  intro fee
  let c := (plan.scheme i.1 i.2.1).weight i.2.2
  let h := JetBudget.smul opened seen (partition i.1 i.2.1) (amplitude i.1)
  have value := JetBudget.const_smul opened seen c h
  have same : (c • (fun x => plan.partition i.1 i.2.1 x • a i.1 x))=plan.slowCharge a i := by
    funext x
    change c*(plan.partition i.1 i.2.1 x*a i.1 x)=(plan.partition i.1 i.2.1 x*a i.1 x)*c
    exact mul_comm _ _
  rw [same] at value
  refine ⟨value,fun x hx => ?_⟩
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using value.2.2 0 (Nat.zero_le _) x hx

/-- The tangent part factors through the very same signed amplitude.
Its remaining one-form contains all copies and their original
ordinary, measuring, diagonal or unused funding program. -/
def paidRemainder {Lab : Type*} [Fintype Lab] (p : MainPacket Reg Lab n N N)
    (plan : CopyPlan (MainPacket.Event Lab N) Donor Copy n) (v : Lab → (EuclideanSpace ℝ (Fin n)) → (StrongDual ℝ (EuclideanSpace ℝ (Fin n))))
    (e : MainPacket.Event Lab N) (x : (EuclideanSpace ℝ (Fin n))) : (StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :=
  ∑ c : Copy, plan.partition e c x • (plan.scheme e c).remainder
    (p.firstLeft v e x) (p.firstRight v e x) (p.angularFirst e x)
    (plan.shiftFirst e c x) (plan.stepFirst e c x)

theorem paidCovector_factor {Lab : Type*} [Fintype Lab] (p : MainPacket Reg Lab n N N)
    (plan : CopyPlan (MainPacket.Event Lab N) Donor Copy n) (v : Lab → (EuclideanSpace ℝ (Fin n)) → (StrongDual ℝ (EuclideanSpace ℝ (Fin n))))
    (size : Lab × Fin N → (EuclideanSpace ℝ (Fin n)) → ℝ) (e : MainPacket.Event Lab N) :
    p.paidCovector plan size v e=fun x => p.amplitude size e x • paidRemainder p plan v e x := by
  funext x
  change (∑ c : Copy, (plan.partition e c x * p.amplitude size e x) • _) = _ • ∑ c : Copy, _ • _
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun c _ => by rw [smul_smul,mul_comm])

theorem paidCovector_jet_price {Lab : Type*} [Fintype Lab] (p : MainPacket Reg Lab n N N)
    (plan : CopyPlan (MainPacket.Event Lab N) Donor Copy n) (v : Lab → (EuclideanSpace ℝ (Fin n)) → (StrongDual ℝ (EuclideanSpace ℝ (Fin n))))
    (size : Lab × Fin N → (EuclideanSpace ℝ (Fin n)) → ℝ) (e : MainPacket.Event Lab N) (R cost : ℝ)
    (opened : IsOpen U) (seen : K⊆U) (amp : JetBudget J r U K (p.amplitude size e) R)
    (rem : JetBudget J r U K (paidRemainder p plan v e) cost) :
    JetBudget J r U K (p.paidCovector plan size v e) ((2:ℝ)^J*R*cost) := by
  rw [paidCovector_factor]
  exact JetBudget.smul opened seen amp rem

#print axioms carried_invoice_event_jets
#print axioms funded_occurrence_jet_price
#print axioms paidCovector_jet_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
