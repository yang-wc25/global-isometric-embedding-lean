import CriticalEmbedding.Installation.TerminalMetricBudget

/-! Pointwise bounds for the actual signed pair and receiver material
charges. The Fourier energy bounds both coefficients at each harmonic.
The only receiver value that enters is the cutoff times that receiver's
strength. -/

noncomputable section

open Function Set Manifold GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace ContDiff Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.TerminalMetricBudget Installation.NativeAccelerationJets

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

end Bounds

variable {n N m J : ℕ} {Reg Ord Res Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : (EuclideanSpace ℝ (Fin n)) → Type*} [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {r : {r : ℝ // 0<r}} {U K : Set (EuclideanSpace ℝ (Fin n))}

local notation "X" => EuclideanSpace ℝ (Fin n)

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

#print axioms funded_occurrence_jet_price
#print axioms paidCovector_jet_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
