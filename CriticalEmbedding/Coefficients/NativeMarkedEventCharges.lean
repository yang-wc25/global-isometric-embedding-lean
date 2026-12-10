import CriticalEmbedding.Endpoint.NativeInvoiceCoefficients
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

section Bounds

private theorem signed_gram_bound {R cc ss cs sc : ℝ}
    (h₁ : |cc|≤R) (h₂ : |ss|≤R) (h₃ : |cs|≤R) (h₄ : |sc|≤R) (k : Fin 4) :
    |signedInvoiceGram cc ss cs sc k|≤R := by
  obtain ⟨lo₁,up₁⟩ := abs_le.mp h₁
  obtain ⟨lo₂,up₂⟩ := abs_le.mp h₂
  obtain ⟨lo₃,up₃⟩ := abs_le.mp h₃
  obtain ⟨lo₄,up₄⟩ := abs_le.mp h₄
  fin_cases k <;> apply abs_le.mpr <;> constructor <;>
    simp [signedInvoiceGram] <;> linarith

variable {n N m : ℕ} {Reg Ord Res Mode Site : Type*} [Fintype Reg]
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Out" => EuclideanSpace ℝ (Fin N)
variable {W : X → Type*} [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)]
  [∀ x,CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem weak_invoice_atom_bound (T : TerminalFourierData Reg Res Mode X W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site X) (ref : ∀ x,W x →ₗᵢ[ℝ] Y)
    (i : ↥H.residual) (x : X) (mask : ℝ) (hmask : |H.residualMask i x|≤mask)
    (energy : (1/2 : ℝ)*∑ j : Fin 2,(‖T.cosAccel i x j‖^2+‖T.sinAccel i x j‖^2)/
      (TerminalFourierData.harmonicOrder j : ℝ)^2=1) (k : Fin 2) (tag : Bool) :
    ‖weakInvoiceAtom T H ref i k tag x‖≤mask*4 := by
  have coeff := four_invoice_column_bounds (T.cosAccel i x) (T.sinAccel i x) energy k
  have freq : |((TerminalFourierData.harmonicOrder k : ℝ)⁻¹)|≤1 := by
    fin_cases k <;> norm_num [TerminalFourierData.harmonicOrder]
  have scaled (v : W x) (hv : ‖v‖≤4) : |((TerminalFourierData.harmonicOrder k : ℝ)⁻¹)|*‖v‖≤4 :=
    (mul_le_mul freq hv (norm_nonneg v) zero_le_one).trans_eq (one_mul _)
  cases tag
  · simp only [weakInvoiceAtom,Bool.false_eq_true,if_false,norm_smul,Real.norm_eq_abs,abs_neg,
      LinearIsometry.norm_map]
    exact mul_le_mul hmask (scaled _ coeff.2) (by positivity) ((abs_nonneg _).trans hmask)
  · simp only [weakInvoiceAtom,if_true,norm_smul,Real.norm_eq_abs,LinearIsometry.norm_map]
    exact mul_le_mul hmask (scaled _ coeff.1) (by positivity) ((abs_nonneg _).trans hmask)

/-- One constant bounds all signed events after transport by any actual
isometry. The input bounds are on the untransported atoms and the single
masked receiver coefficient of a master. -/
theorem carried_invoice_event_bound (T : TerminalFourierData Reg Res Mode X W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site X)
    (L : ∀ x,WithLp 2 (EuclideanSpace ℝ (Fin (m+1)) × W x) →ₗᵢ[ℝ] Out)
    (ref : ∀ x,W x →ₗᵢ[ℝ] Y) (size : Fin (m+1) → X → ℝ) (x : X) (P V : ℝ)
    (hp : 0≤P) (hv : 0≤V)
    (weak : ∀ i h tag,‖weakInvoiceAtom T H ref i h tag x‖≤P)
    (master : ∀ a : MasterEntry H,|H.cutoff a.2.1 x * (H.masterAmplitude*H.code a.1 a.2.2.1)|≤P)
    (receiver : ∀ a : MasterEntry H,
      |(-2*H.masterAmplitude*H.code a.1 a.2.2.1) * (H.cutoff a.2.1 x*size a.1 x)|≤V) :
    let p := carriedMainPacket T H L id
    let amounts := receivingScale H (fun a y => terminalNamedAxis (L y) a) size
    ∀ e,|p.amplitude amounts e x|≤max (P*P) V := by
  intro p amounts e
  have pp : 0≤P*P := mul_nonneg hp hp
  have nonneg : 0≤max (P*P) V := le_trans pp (le_max_left _ _)
  have pairing (i j : ↥H.residual) (h k : Fin 2) (a b : Bool) :
      |inner ℝ (weakInvoiceAtom T H ref i h a x) (weakInvoiceAtom T H ref j k b x)|≤P*P :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (weak i h a) (weak j k b) (norm_nonneg _) hp)
  have masterBound (i : MasterEntry H) (h : Fin 2) : |masterInvoiceScalar H i h x|≤P := by
    by_cases zero : h=0
    · simpa only [masterInvoiceScalar,if_pos zero,mul_neg,abs_neg] using master i
    · simpa only [masterInvoiceScalar,if_neg zero,abs_zero] using hp
  cases e with
  | inl e =>
    change |if p.eventRow (.inl e)=0 then 0 else p.quadCoeff e x|≤_
    split_ifs with canceled
    · simpa only [abs_zero] using nonneg
    · refine le_trans ?_ (le_max_left _ V)
      rcases e with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,ch⟩
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          rw [show p=carriedMainPacket T H L id by rfl,residual_pair_signed_gram T H L id ref]
          exact signed_gram_bound (pairing i j h k false false) (pairing i j h k true true)
            (pairing i j h k false true) (pairing i j h k true false) ch
        | inr j =>
          rw [(mixed_pair_invoices_zero T H L id i j h k ch x).1,abs_zero]
          exact pp
      | inr i =>
        cases j with
        | inl j =>
          rw [(mixed_pair_invoices_zero T H L id j i k h ch x).2,abs_zero]
          exact pp
        | inr j =>
          rw [show p=carriedMainPacket T H L id by rfl,master_pair_signed_gram]
          have product : |masterInvoiceScalar H i h x*masterInvoiceScalar H j k x|≤P*P := by
            rw [abs_mul]
            exact mul_le_mul (masterBound i h) (masterBound j k) (abs_nonneg _) hp
          apply signed_gram_bound (by simpa only [abs_zero] using pp) _ (by simpa only [abs_zero] using pp)
            (by simpa only [abs_zero] using pp) ch
          split_ifs
          · exact product
          · simpa only [abs_zero] using pp
  | inr e =>
    rcases e with ⟨⟨i,h⟩,tag⟩
    cases i with
    | inl i =>
      simpa [p,amounts,MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,receivingScale] using nonneg
    | inr i =>
      change |(carriedMainPacket T H L id).receiverCoeff
        (receivingScale H (fun a y => terminalNamedAxis (L y) a) size) ((.inr i,h),tag) x|≤_
      rw [receiver_signed_scalar]
      split_ifs
      · exact ((by simpa only [mul_assoc] using receiver i) :
          |-(2:ℝ)*H.masterAmplitude*H.code i.1 i.2.2.1*H.cutoff i.2.1 x*size i.1 x|≤V).trans (le_max_right _ _)
      · simpa only [abs_zero] using nonneg

end Bounds

variable {n N m J : ℕ} {Reg Ord Res Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Out" => EuclideanSpace ℝ (Fin N)
local notation "Cov" => StrongDual ℝ X
variable {W : X → Type*} [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {r : {r : ℝ // 0<r}} {U K : Set X}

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
    have bill : |(1/2:ℝ)|*(R+R)=R := by rw [abs_of_pos (by norm_num)]; ring
    rw [bill] at w
    have name : (1/2 : ℝ) • v = fun x => v x/2 := by funext x; change (1/2:ℝ)*v x=v x/2; ring
    rwa [name] at w
  refine ⟨half (JetBudget.add opened seen ha hb),?_⟩
  simpa only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using half (JetBudget.add opened seen ha nb)

private theorem signed_gram_price (opened : IsOpen U) (seen : K⊆U) {a b c d : X → ℝ} {R : ℝ}
    (ha : JetBudget J r U K a R) (hb : JetBudget J r U K b R)
    (hc : JetBudget J r U K c R) (hd : JetBudget J r U K d R) (tag : Fin 4) :
    JetBudget J r U K (fun x => signedInvoiceGram (a x) (b x) (c x) (d x) tag) R := by
  fin_cases tag
  · exact (half_sum_price opened seen ha hb).1
  · exact (half_sum_price opened seen ha hb).2
  · exact (half_sum_price opened seen hd hc).2
  · exact (half_sum_price opened seen hd hc).1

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
  have boundInner (i j : ↥H.residual) (h k : Fin 2) (a b : Bool) :
      JetBudget J r U K (fun x => inner ℝ (weakInvoiceAtom T H ref i h a x) (weakInvoiceAtom T H ref j k b x)) R :=
    JetBudget.bilinear o seen (innerSL ℝ) (norm_innerSL_le ℝ) (weak i h a) (weak j k b)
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
        exact signed_gram_price o seen (boundInner i j h k false false) (boundInner i j h k true true)
          (boundInner i j h k false true) (boundInner i j h k true false) ch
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

#print axioms carried_invoice_event_jets
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
