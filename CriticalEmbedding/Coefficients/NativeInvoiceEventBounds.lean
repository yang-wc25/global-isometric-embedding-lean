import CriticalEmbedding.Endpoint.NativeInvoiceCoefficients

/-! Pointwise bounds for the actual signed pair and receiver material
charges. The Fourier energy bounds both coefficients at each harmonic.
The only receiver value that enters is the cutoff times that receiver's
strength. -/

noncomputable section

open Function Set Manifold GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace ContDiff Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
  Endpoint

section Bounds

/-- The two allowed harmonics retain their actual denominators. Each
acceleration norm has an absolute upper bound when the total weighted
energy radius is one. -/
theorem four_invoice_column_bounds {W : Type*} [NormedAddCommGroup W] (a b : Fin 2 → W)
    (unit : (1/2 : ℝ)*∑ h : Fin 2,(‖a h‖^2+‖b h‖^2)/(TerminalFourierData.harmonicOrder h : ℝ)^2=1) :
    ∀ h,‖a h‖≤4 ∧ ‖b h‖≤4 := by
  have eqn : ‖a 0‖^2+‖b 0‖^2+(‖a 1‖^2+‖b 1‖^2)/4=2 := by
    norm_num [Fin.sum_univ_two,TerminalFourierData.harmonicOrder] at unit
    linarith only [unit]
  intro h
  have two : h = 0 ∨ h = 1 := by omega
  rcases two with rfl | rfl <;> constructor <;> apply nonneg_le_nonneg_of_sq_le_sq (by norm_num : 0≤(4:ℝ)) <;>
    nlinarith only [eqn,sq_nonneg ‖a 0‖,sq_nonneg ‖b 0‖,sq_nonneg ‖a 1‖,sq_nonneg ‖b 1‖]

/-- The harmonic mask and a fiberwise isometry act on the original sine
and cosine accelerations with opposite signs and the true reciprocal frequency. -/
theorem funded_masked_harmonic_bound {W Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (a b : Fin 2 → W) (L : W →ₗᵢ[ℝ] Y)
    (w mask : ℝ) (hmask : |w| ≤ mask)
    (energy : (1/2 : ℝ)*∑ h : Fin 2,(‖a h‖^2+‖b h‖^2)/(TerminalFourierData.harmonicOrder h : ℝ)^2=1)
    (k : Fin 2) (tag : Bool) :
    let freq := (TerminalFourierData.harmonicOrder k : ℝ)⁻¹
    ‖if tag then w • (freq • L (a k)) else w • ((-freq) • L (b k))‖ ≤ mask*4 := by
  dsimp only
  have coeff := four_invoice_column_bounds a b energy k
  have freq : |((TerminalFourierData.harmonicOrder k : ℝ)⁻¹)|≤1 := by
    have two : k = 0 ∨ k = 1 := by omega
    rcases two with rfl | rfl <;> norm_num [TerminalFourierData.harmonicOrder]
  have scaled (v : W) (hv : ‖v‖≤4) : |((TerminalFourierData.harmonicOrder k : ℝ)⁻¹)| * ‖v‖≤4 :=
    (mul_le_mul freq hv (norm_nonneg v) zero_le_one).trans_eq (one_mul _)
  cases tag
  · simp only [Bool.false_eq_true,if_false,norm_smul,Real.norm_eq_abs,abs_neg,
      LinearIsometry.norm_map]
    exact mul_le_mul hmask (scaled _ coeff.2) (by positivity) ((abs_nonneg _).trans hmask)
  · simp only [if_true,norm_smul,Real.norm_eq_abs,LinearIsometry.norm_map]
    exact mul_le_mul hmask (scaled _ coeff.1) (by positivity) ((abs_nonneg _).trans hmask)

theorem funded_signed_pair_bound {R cc ss cs sc : ℝ}
    (h₁ : |cc|≤R) (h₂ : |ss|≤R) (h₃ : |cs|≤R) (h₄ : |sc|≤R) (k : Fin 4) :
    | ![(cc+ss)/2,(cc-ss)/2,(sc-cs)/2,(sc+cs)/2] k|≤R := by
  obtain ⟨lo₁,up₁⟩ := abs_le.mp h₁
  obtain ⟨lo₂,up₂⟩ := abs_le.mp h₂
  obtain ⟨lo₃,up₃⟩ := abs_le.mp h₃
  obtain ⟨lo₄,up₄⟩ := abs_le.mp h₄
  have four : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases four with rfl | rfl | rfl | rfl
  · change |(cc+ss)/2| ≤ R
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |(cc-ss)/2| ≤ R
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |(sc-cs)/2| ≤ R
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |(sc+cs)/2| ≤ R
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem signed_gram_bound {R cc ss cs sc : ℝ}
    (h₁ : |cc|≤R) (h₂ : |ss|≤R) (h₃ : |cs|≤R) (h₄ : |sc|≤R) (k : Fin 4) :
    |signedInvoiceGram cc ss cs sc k|≤R :=
  funded_signed_pair_bound h₁ h₂ h₃ h₄ k

variable {n N m : ℕ} {Reg Ord Res Mode Site : Type*} [Fintype Reg]
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Out" => EuclideanSpace ℝ (Fin N)
variable {W : (EuclideanSpace ℝ (Fin n)) → Type*} [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)]
  [∀ x,CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem weak_invoice_atom_bound (T : TerminalFourierData Reg Res Mode X W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site X) (ref : ∀ x,W x →ₗᵢ[ℝ] Y)
    (i : ↥H.residual) (x : X) (mask : ℝ) (hmask : |H.residualMask i x|≤mask)
    (energy : (1/2 : ℝ)*∑ j : Fin 2,(‖T.cosAccel i x j‖^2+‖T.sinAccel i x j‖^2)/
      (TerminalFourierData.harmonicOrder j : ℝ)^2=1) (k : Fin 2) (tag : Bool) :
    ‖weakInvoiceAtom T H ref i k tag x‖≤mask*4 := by
  exact funded_masked_harmonic_bound (T.cosAccel i x) (T.sinAccel i x) (ref x)
    (H.residualMask i x) mask hmask energy k tag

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
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
