import CriticalEmbedding.Installation.TerminalMetricBudget

/-! Pointwise bounds for the actual signed pair and receiver material
charges. The Fourier energy bounds both coefficients at each harmonic.
The only receiver value that enters is the cutoff times that receiver's
strength. -/

noncomputable section

open Function Set Manifold GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace ContDiff Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
  CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

section PhysicalReaders

variable {q N : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private def fundedTerminalWeakInclusion : W →ₗᵢ[ℝ] WithLp 2 (Eu q × W) :=
  let L := ((WithLp.linearEquiv 2 ℝ (Eu q × W)).symm.toLinearMap).comp (LinearMap.inr ℝ (Eu q) W)
  L.isometryOfInner (by
    intro v w
    change inner ℝ (WithLp.toLp 2 ((0:Eu q),v)) (WithLp.toLp 2 ((0:Eu q),w)) = _
    rw [WithLp.prod_inner_apply]
    simp)

def fundedTerminalWeakReader (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) : W →ₗᵢ[ℝ] Eu N :=
  L.comp fundedTerminalWeakInclusion

def fundedTerminalNamedAxis (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i : Fin q) : Eu N :=
  L (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin q) ℝ) i,(0:W)))

theorem fundedTerminalNamedAxis_inner (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i j : Fin q) :
    inner ℝ (fundedTerminalNamedAxis L i) (fundedTerminalNamedAxis L j) = if i=j then 1 else 0 := by
  rw [fundedTerminalNamedAxis,fundedTerminalNamedAxis,L.inner_map_map,WithLp.prod_inner_apply]
  simpa using orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal i j

theorem fundedTerminalNamedAxis_norm (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i : Fin q) :
    ‖fundedTerminalNamedAxis L i‖ = 1 := by
  have h := fundedTerminalNamedAxis_inner L i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  nlinarith [norm_nonneg (fundedTerminalNamedAxis L i)]

theorem funded_terminal_weak_named (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (v : W) (i : Fin q) :
    inner ℝ (fundedTerminalWeakReader L v) (fundedTerminalNamedAxis L i) = 0 := by
  change inner ℝ (L (WithLp.toLp 2 ((0:Eu q),v)))
    (L (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin q) ℝ) i,(0:W)))) = 0
  rw [L.inner_map_map,WithLp.prod_inner_apply]
  simp

end PhysicalReaders

section PaidAtoms

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]
  {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x,CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
local notation "Src" => Eu n
local notation "Dst" => Eu N

def fundedCarriedMainPacket (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1)) :
    MainPacket Reg (Label data) n N N :=
  packet T data (fun x => fundedTerminalWeakReader (L x)) (fun i x => fundedTerminalNamedAxis (L x) (receive i))

/-- Unsliced reference-ambient weak velocity atoms. The sine
acceleration gives the negative cosine velocity and the cosine
acceleration gives the positive sine velocity. -/
def fundedWeakInvoiceAtom (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (place : ∀ x, W x →ₗᵢ[ℝ] Y) (j : ↥data.residual) (h : Fin 2) (sin : Bool) (x : Eu n) : Y :=
  let freq := (TerminalFourierData.harmonicOrder h : ℝ)⁻¹
  if sin then data.residualMask j x • (freq • place x (T.cosAccel j x h))
  else data.residualMask j x • ((-freq) • place x (T.sinAccel j x h))

theorem funded_actual_weak_invoice_atoms
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (i : ↥data.residual) (h : Fin 2) (x : Eu n) :
    let p := fundedCarriedMainPacket T data L receive
    let Q := fun x => fundedTerminalWeakReader (L x)
    p.atomCos (.inl i,h) x=fundedWeakInvoiceAtom T data Q i h false x ∧
      p.atomSin (.inl i,h) x=fundedWeakInvoiceAtom T data Q i h true x := by
  intro p Q
  have fix (z : W x) : (Q x).toContinuousLinearMap.adjoint (Q x z)=z :=
    congrArg (fun A : W x →L[ℝ] W x => A z) (Q x).adjoint_comp_self
  constructor <;> change _ • Q x ((Q x).toContinuousLinearMap.adjoint (_ • Q x _))=_ <;>
    simp only [map_smul,fix,fundedWeakInvoiceAtom,Bool.false_eq_true,if_false,if_true] <;> rfl

theorem funded_receiver_signed_scalar (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (strength : Ax → Eu n → ℝ) (i : MasterEntry data) (h : Fin 2) (sine : Bool) (x : Eu n) :
    let axis (a : Ax) (y : Eu n) := fundedTerminalNamedAxis (L y) (receive a)
    (fundedCarriedMainPacket T data L receive).receiverCoeff (receivingScale data axis strength) ((.inr i,h),sine) x =
      if h=0 ∧ sine=false then -2*data.masterAmplitude*data.code i.1 i.2.2.1*data.cutoff i.2.1 x*strength i.1 x else 0 := by
  intro axis
  let U := axis i.1 x
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let A := data.masterAmplitude*data.code i.1 i.2.2.1
  have normU : ‖U‖=1 := fundedTerminalNamedAxis_norm _ _
  cases sine
  · by_cases hz : h=0
    · subst h
      calc
        _ = (2*data.cutoff i.2.1 x)*∑ j : Fin N, inner ℝ (e j) ((-A) • U) *
            (inner ℝ U (e j)*strength i.1 x) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              change 2*data.cutoff i.2.1 x * (((TerminalFourierData.harmonicOrder 0:ℝ)⁻¹)^2) *
                inner ℝ (e j) ((if (0:Fin 2)=0 then (-A) • U else 0)) *
                (inner ℝ U (e j)*strength i.1 x) = _
              norm_num [TerminalFourierData.harmonicOrder] <;> ring
        _ = (2*data.cutoff i.2.1 x)*(strength i.1 x*inner ℝ U ((-A) • U)) := by
              congr 1
              rw [← e.sum_inner_mul_inner U ((-A) • U),Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = _ := by simp [real_inner_smul_right,real_inner_self_eq_norm_sq,normU,A] <;> ring
    · simp [MainPacket.receiverCoeff,MainPacket.receiverPart,fundedCarriedMainPacket,packet,hz]
  · simp [MainPacket.receiverCoeff,MainPacket.receiverPart,fundedCarriedMainPacket,packet]

end PaidAtoms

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
    |(![(cc+ss)/2,(cc-ss)/2,(sc-cs)/2,(sc+cs)/2] k)|≤R := by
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
    ‖fundedWeakInvoiceAtom T H ref i k tag x‖≤mask*4 := by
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
    (weak : ∀ i h tag,‖fundedWeakInvoiceAtom T H ref i h tag x‖≤P)
    (master : ∀ a : MasterEntry H,|H.cutoff a.2.1 x * (H.masterAmplitude*H.code a.1 a.2.2.1)|≤P)
    (receiver : ∀ a : MasterEntry H,
      |(-2*H.masterAmplitude*H.code a.1 a.2.2.1) * (H.cutoff a.2.1 x*size a.1 x)|≤V) :
    let p := fundedCarriedMainPacket T H L id
    let amounts := receivingScale H (fun a y => fundedTerminalNamedAxis (L y) a) size
    ∀ e,|p.amplitude amounts e x|≤max (P*P) V := by
  intro p amounts e
  have pp : 0≤P*P := mul_nonneg hp hp
  have nonneg : 0≤max (P*P) V := le_trans pp (le_max_left _ _)
  let Q := fun y => fundedTerminalWeakReader (L y)
  have unplaced (i : ↥H.residual) (h : Fin 2) (tag : Bool) :
      ‖fundedWeakInvoiceAtom T H Q i h tag x‖ ≤ P := by
    have h₁ := weak i h tag
    cases tag <;>
      simpa only [fundedWeakInvoiceAtom, Bool.false_eq_true, if_false, if_true,
        norm_smul, LinearIsometry.norm_map] using h₁
  have atoms (a : MainPacket.Atom (Label H)) :
      ‖p.atomCos a x‖ ≤ P ∧ ‖p.atomSin a x‖ ≤ P := by
    rcases a with ⟨i,h⟩
    cases i with
    | inl i =>
      obtain ⟨hc,hs⟩ := funded_actual_weak_invoice_atoms T H L id i h x
      exact ⟨(congrArg norm hc).trans_le (unplaced i h false), (congrArg norm hs).trans_le (unplaced i h true)⟩
    | inr i =>
      let U := fundedTerminalNamedAxis (L x) i.1
      let op := p.transport (.inr i) x
      let c := H.masterAmplitude * H.code i.1 i.2.2.1
      have unit : ‖U‖ = 1 := fundedTerminalNamedAxis_norm _ _
      have fixes : op U = U := by
        change inner ℝ U U • U = _
        rw [real_inner_self_eq_norm_sq,unit,one_pow,one_smul]
      constructor
      · change ‖H.cutoff i.2.1 x • op (-(TerminalFourierData.harmonicOrder h : ℝ)⁻¹ • (0 : Out))‖ ≤ P
        simpa only [smul_zero,map_zero,norm_zero] using hp
      · change ‖H.cutoff i.2.1 x • op ((TerminalFourierData.harmonicOrder h : ℝ)⁻¹ •
            (if h=0 then (-c) • U else (0 : Out)))‖ ≤ P
        by_cases hz : h=0
        · subst h
          rw [if_pos rfl,map_smul,map_smul,fixes]
          simpa [TerminalFourierData.harmonicOrder,norm_smul,Real.norm_eq_abs,unit,c,abs_mul] using master i
        · simpa only [if_neg hz,smul_zero,map_zero,norm_zero] using hp
  have pairing (v w : Out) (hv : ‖v‖≤P) (hw : ‖w‖≤P) : |inner ℝ v w| ≤ P*P :=
    (abs_real_inner_le_norm v w).trans (mul_le_mul hv hw (norm_nonneg _) hp)
  cases e with
  | inl e =>
    rw [MainPacket.amplitude]
    split_ifs with canceled
    · simpa only [abs_zero] using nonneg
    · refine le_trans ?_ (le_max_left _ V)
      rcases e with ⟨⟨i,j⟩,ch⟩
      obtain ⟨ci,si⟩ := atoms i
      obtain ⟨cj,sj⟩ := atoms j
      exact funded_signed_pair_bound (pairing _ _ ci cj) (pairing _ _ si sj)
        (pairing _ _ ci sj) (pairing _ _ si cj) ch
  | inr e =>
    rcases e with ⟨⟨i,h⟩,tag⟩
    cases i with
    | inl i =>
      simpa [p,amounts,MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,receivingScale] using nonneg
    | inr i =>
      change |(fundedCarriedMainPacket T H L id).receiverCoeff
        (receivingScale H (fun a y => fundedTerminalNamedAxis (L y) a) size) ((.inr i,h),tag) x|≤_
      have read := funded_receiver_signed_scalar T H L id size i h tag x
      dsimp only [id_eq] at read
      rw [read]
      split_ifs
      · exact ((by simpa only [mul_assoc] using receiver i) :
          |-(2:ℝ)*H.masterAmplitude*H.code i.1 i.2.2.1*H.cutoff i.2.1 x*size i.1 x|≤V).trans (le_max_right _ _)
      · simpa only [abs_zero] using nonneg

end Bounds
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
