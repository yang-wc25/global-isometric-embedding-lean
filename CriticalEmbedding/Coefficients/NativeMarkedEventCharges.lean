import CriticalEmbedding.Coefficients.NativeInvoiceEventBounds

/-! Weighted derivative estimates for the signed events of a carried
terminal packet. Only its actual marked reference slots, master scalars
and occupied receiving strengths enter the estimate. The material
factor of the tangent covector is independent of the accelerations. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Manifold GlobalEmbedding.Paper CriticalEmbedding.NewBatch09
open Installation Installation.NativeAccelerationJets Installation.TerminalMetricBudget
  Installation.TerminalMetricBudget.InstalledPacket
open scoped Classical BigOperators ContDiff InnerProductSpace

section CharacteristicPairs
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n N m : ℕ} {Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]
  {W : Eu n → Type*} [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)]
  [∀ x,CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private def chargedSignedGram (cc ss cs sc : ℝ) (ch : Fin 4) : ℝ :=
  ![(cc+ss)/2,(cc-ss)/2,(sc-cs)/2,(sc+cs)/2] ch

private theorem fundedWeakInvoiceAtom_inner {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (place : ∀ x, W x →ₗᵢ[ℝ] Y) (other : ∀ x, W x →ₗᵢ[ℝ] Z)
    (i j : ↥data.residual) (h k : Fin 2) (left right : Bool) (x : Eu n) :
    inner ℝ (fundedWeakInvoiceAtom T data place i h left x) (fundedWeakInvoiceAtom T data place j k right x) =
      inner ℝ (fundedWeakInvoiceAtom T data other i h left x) (fundedWeakInvoiceAtom T data other j k right x) := by
  cases left <;> cases right <;> simp only [fundedWeakInvoiceAtom,Bool.false_eq_true,if_false,if_true,
    real_inner_smul_left,real_inner_smul_right,LinearIsometry.inner_map_map]

private theorem charged_residual_pair_signed_gram
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (ref : ∀ x, W x →ₗᵢ[ℝ] Y) (i j : ↥data.residual) (h k : Fin 2) (ch : Fin 4) (x : Eu n) :
    let weak := fundedWeakInvoiceAtom T data ref
    (fundedCarriedMainPacket T data L receive).quadCoeff (((.inl i,h),(.inl j,k)),ch) x =
      chargedSignedGram (inner ℝ (weak i h false x) (weak j k false x))
        (inner ℝ (weak i h true x) (weak j k true x)) (inner ℝ (weak i h false x) (weak j k true x))
        (inner ℝ (weak i h true x) (weak j k false x)) ch := by
  intro weak
  let p := fundedCarriedMainPacket T data L receive
  let Q := fun y => fundedTerminalWeakReader (L y)
  obtain ⟨ci,si⟩ := funded_actual_weak_invoice_atoms T data L receive i h x
  obtain ⟨cj,sj⟩ := funded_actual_weak_invoice_atoms T data L receive j k x
  change chargedSignedGram (inner ℝ (p.atomCos (.inl i,h) x) (p.atomCos (.inl j,k) x))
    (inner ℝ (p.atomSin (.inl i,h) x) (p.atomSin (.inl j,k) x))
    (inner ℝ (p.atomCos (.inl i,h) x) (p.atomSin (.inl j,k) x))
    (inner ℝ (p.atomSin (.inl i,h) x) (p.atomCos (.inl j,k) x)) ch=_
  rw [ci,si,cj,sj]
  simp only [weak, Q, fundedWeakInvoiceAtom_inner T data (fun y => fundedTerminalWeakReader (L y)) ref]

private def chargedMasterScalar (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (i : MasterEntry data) (h : Fin 2) (x : Eu n) : ℝ :=
  if h=0 then data.cutoff i.2.1 x * (-(data.masterAmplitude*data.code i.1 i.2.2.1)) else 0

private theorem charged_master_columns
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (a : MasterEntry data) (h : Fin 2) (x : Eu n) :
    let p := fundedCarriedMainPacket T data L receive
    let U := fundedTerminalNamedAxis (L x) (receive a.1)
    let c := data.cutoff a.2.1 x * (-(data.masterAmplitude * data.code a.1 a.2.2.1))
    p.atomCos (.inr a,h) x=0 ∧ p.atomSin (.inr a,h) x = (if h=0 then c • U else 0) := by
  intro p U c
  let op := p.transport (.inr a) x
  have fixes : op U = U := by
    change inner ℝ U U • U = _
    rw [real_inner_self_eq_norm_sq,show ‖U‖=1 from fundedTerminalNamedAxis_norm _ _,one_pow,one_smul]
  constructor
  · change data.cutoff a.2.1 x • op (-(TerminalFourierData.harmonicOrder h : ℝ)⁻¹ • (0:Eu N)) = 0
    rw [smul_zero,map_zero,smul_zero]
  · change data.cutoff a.2.1 x • op ((TerminalFourierData.harmonicOrder h : ℝ)⁻¹ •
      (if h=0 then -(data.masterAmplitude * data.code a.1 a.2.2.1) • U else (0 : Eu N))) = _
    by_cases hz : h=0
    · subst h
      rw [if_pos rfl,map_smul,map_smul,fixes,if_pos rfl]
      norm_num [TerminalFourierData.harmonicOrder,c,smul_smul]
    · simp [hz]

private theorem charged_master_pair_signed_gram (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (i j : MasterEntry data) (h k : Fin 2) (ch : Fin 4) (x : Eu n) :
    (fundedCarriedMainPacket T data L receive).quadCoeff (((.inr i,h),(.inr j,k)),ch) x =
      chargedSignedGram 0 (if receive i.1=receive j.1 then chargedMasterScalar data i h x *
        chargedMasterScalar data j k x else 0) 0 0 ch := by
  classical
  let p := fundedCarriedMainPacket T data L receive
  let U (i : MasterEntry data) := fundedTerminalNamedAxis (L x) (receive i.1)
  have cols (a : MasterEntry data) (t : Fin 2) :
      p.atomCos (.inr a,t) x=0 ∧ p.atomSin (.inr a,t) x=chargedMasterScalar data a t x • U a := by
    have read := charged_master_columns T data L receive a t x
    refine ⟨read.1,?_⟩
    by_cases ht : t=0 <;> simpa [U,chargedMasterScalar,ht] using read.2
  obtain ⟨ci,si⟩ := cols i h
  obtain ⟨cj,sj⟩ := cols j k
  change chargedSignedGram (inner ℝ (p.atomCos (.inr i,h) x) (p.atomCos (.inr j,k) x))
    (inner ℝ (p.atomSin (.inr i,h) x) (p.atomSin (.inr j,k) x))
    (inner ℝ (p.atomCos (.inr i,h) x) (p.atomSin (.inr j,k) x))
    (inner ℝ (p.atomSin (.inr i,h) x) (p.atomCos (.inr j,k) x)) ch=_
  by_cases same : receive i.1=receive j.1 <;>
    simp only [ci,si,cj,sj,inner_zero_left,inner_zero_right,real_inner_smul_left,real_inner_smul_right,U,
      fundedTerminalNamedAxis_inner,same,if_true,if_false,mul_one,mul_zero]
  rw [mul_comm (chargedMasterScalar data j k x) (chargedMasterScalar data i h x)]

private theorem charged_weight_zero {Lab : Type*} [Fintype Lab] {d : ℕ} (p : MainPacket Reg Lab n d N) (i j : MainPacket.Atom Lab)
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

/-- Crossed transported weak and master velocities have zero signed
invoice, for both orders, at every point and for arbitrary weak
accelerations. This uses the actual two orthogonal summands of L. -/
private theorem charged_mixed_pair_zero
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (r : ↥data.residual) (a : MasterEntry data) (h k : Fin 2) (ch : Fin 4) (x : Eu n) :
    let p := fundedCarriedMainPacket T data L receive
    p.quadCoeff (((.inl r,h),(.inr a,k)),ch) x = 0 ∧
    p.quadCoeff (((.inr a,k),(.inl r,h)),ch) x = 0 := by
  intro p
  let U := fundedTerminalNamedAxis (L x) (receive a.1)
  let Q := fundedTerminalWeakReader (L x)
  have weak (v : Eu N) : inner ℝ (p.transport (.inl r) x v) U = 0 := by
    change inner ℝ (Q (Q.toContinuousLinearMap.adjoint v)) U=0
    exact funded_terminal_weak_named (L x) _ _
  have c : inner ℝ (p.atomCos (.inl r,h) x) U = 0 := by
    change inner ℝ (_ • p.transport (.inl r) x _) U = 0
    rw [real_inner_smul_left,weak,mul_zero]
  have s : inner ℝ (p.atomSin (.inl r,h) x) U = 0 := by
    change inner ℝ (_ • p.transport (.inl r) x _) U = 0
    rw [real_inner_smul_left,weak,mul_zero]
  have cols := charged_master_columns T data L receive a k x
  have ac : p.atomCos (.inr a,k) x=0 := cols.1
  have axisEq := cols.2
  have wc : inner ℝ (p.atomCos (.inl r,h) x) (p.atomSin (.inr a,k) x)=0 := by
    rw [axisEq]
    split_ifs <;> simp [real_inner_smul_right,show inner ℝ (p.atomCos (.inl r,h) x) (fundedTerminalNamedAxis (L x) (receive a.1))=0 from c]
  have ws : inner ℝ (p.atomSin (.inl r,h) x) (p.atomSin (.inr a,k) x)=0 := by
    rw [axisEq]
    split_ifs <;> simp [real_inner_smul_right,show inner ℝ (p.atomSin (.inl r,h) x) (fundedTerminalNamedAxis (L x) (receive a.1))=0 from s]
  constructor
  · apply charged_weight_zero <;> simp [ac,wc,ws]
  · apply charged_weight_zero
    · simp [ac]
    · exact (real_inner_comm _ _).trans ws
    · simp [ac]
    · exact (real_inner_comm _ _).trans wc

end CharacteristicPairs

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
    JetBudget J r U K (fun x => chargedSignedGram (a x) (b x) (c x) (d x) tag) R :=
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
    (weak : ∀ i h tag, JetBudget J r U K (fundedWeakInvoiceAtom T H ref i h tag) P)
    (scalar : ∀ i h,JetBudget J r U K (chargedMasterScalar H i h) P)
    (recv : ∀ i : MasterEntry H,JetBudget J r U K
      (fun x => (-2*H.masterAmplitude*H.code i.1 i.2.2.1)*(H.cutoff i.2.1 x*size i.1 x)) V) :
    let p := fundedCarriedMainPacket T H L id
    let amounts := receivingScale H (fun a y => fundedTerminalNamedAxis (L y) a) size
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
        have read := funded_receiver_signed_scalar T H L id size j h side x
        dsimp only [id_eq] at read
        rw [MainPacket.amplitude]
        change (fundedCarriedMainPacket T H L id).receiverCoeff
          (receivingScale H (fun a y => fundedTerminalNamedAxis (L y) a) size) ((.inr j,h),side) x=_
        rw [read]
        split_ifs <;> ring
      rw [name]
      by_cases receiverActive : h=0 ∧ side=false
      · simpa only [if_pos receiverActive] using (recv j).le (le_max_right R V)
      · simpa only [if_neg receiverActive] using zero.le (le_max_left R V)
  | inl pair =>
    by_cases canceled : p.eventRow (.inl pair)=0
    · have off : p.amplitude amounts (.inl pair) = fun _ => 0 := by
        funext x
        rw [MainPacket.amplitude, if_pos canceled]
      rw [off]
      exact zero.le (le_max_left R V)
    have active : p.amplitude amounts (.inl pair) = fun x => p.quadCoeff pair x := by
      funext x
      rw [MainPacket.amplitude, if_neg canceled]
    rw [active]
    apply JetBudget.le _ (le_max_left R V)
    rcases pair with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,ch⟩
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [p, charged_residual_pair_signed_gram T H L id ref]
        exact funded_reference_pair_channels o seen (weak i h false) (weak i h true)
          (weak j k false) (weak j k true) ch
      | inr j =>
        have eqn : p.quadCoeff (((.inl i,h),(.inr j,k)),ch)=(fun _ => 0) :=
          funext fun x => (charged_mixed_pair_zero T H L id i j h k ch x).1
        rwa [eqn]
    | inr i =>
      cases j with
      | inl j =>
        have eqn : p.quadCoeff (((.inr i,h),(.inl j,k)),ch)=(fun _ => 0) :=
          funext fun x => (charged_mixed_pair_zero T H L id j i k h ch x).2
        rwa [eqn]
      | inr j =>
        have both : JetBudget J r U K (fun x => if (i.1 : Fin (m+1)) = (j.1 : Fin (m+1)) then
            chargedMasterScalar H i h x*chargedMasterScalar H j k x else 0) R := by
          split_ifs
          · exact JetBudget.smul o seen (scalar i h) (scalar j k)
          · exact zero
        simp only [p,charged_master_pair_signed_gram T H L id,id_eq]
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
