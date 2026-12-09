import CriticalEmbedding.Installation.TerminalMetricBudget
import CriticalEmbedding.Installation.NativePhysicalRadialJets
import CriticalEmbedding.Installation.NativeTangentialLeakageJets
import CriticalEmbedding.Installation.NativeShapeTransform
import CriticalEmbedding.Installation.NativeShapePhysicalization
import CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition
import CriticalEmbedding.ThirdBatch07.StrongDonorHessian
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponseAmplitude

/-! # The normalized terminal shape in the transported normal frame

The old physical graph, the terminal Hessian and the polar transport share the
same chart, scale and complete displacement. The estimate retains the four
acceleration slots of each installed packet. -/
noncomputable section
open Filter Set GlobalEmbedding.Paper
open scoped Topology BigOperators ContDiff InnerProductSpace NNReal
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram

namespace CriticalEmbedding.Installation.TerminalShapeBudget
open TerminalMetricBudget
variable {n d N q : ℕ} {Reg ι κ G : Type*}
local notation "D" => E n
local notation "V" => E N
local notation "Rng" => E q
local notation "HessV" => D →L[ℝ] D →L[ℝ] V
local notation "HessR" => D →L[ℝ] D →L[ℝ] Rng

private local instance firstNorm {k : ℕ} : NormedAddCommGroup (D →L[ℝ] E k) := inferInstance
private local instance firstSpace {k : ℕ} : NormedSpace ℝ (D →L[ℝ] E k) := inferInstance
private local instance secondNorm {k : ℕ} : NormedAddCommGroup (D →L[ℝ] D →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance secondSpace {k : ℕ} : NormedSpace ℝ (D →L[ℝ] D →L[ℝ] E k) := inferInstance

def readTensor (L : V →L[ℝ] Rng) (H : HessV) : HessR :=
  (ContinuousLinearMap.compL ℝ D V Rng L).comp H

private theorem read_price {J : ℕ} {O S : Set D} (hO : IsOpen O) (hS : S ⊆ O)
    {L : D → V →L[ℝ] Rng} {F : D → HessV} {A B : ℝ}
    (hL : JetBudget J nativeScale O S L A) (hF : JetBudget J nativeScale O S F B) :
    JetBudget J nativeScale O S (fun x => readTensor (L x) (F x)) ((2:ℝ)^J*A*B) := by
  have reg : ContDiffOn ℝ J (fun x => readTensor (L x) (F x)) O :=
    ((ContinuousLinearMap.compL ℝ D V Rng).contDiff.comp_contDiffOn hL.1).clm_comp hF.1
  refine ⟨reg, NativeRadialTensorJets.vector_tensor_jet_bound J O S hO hS _ reg _
    (mul_nonneg (mul_nonneg (by positivity) hL.2.1) hF.2.1) ?_⟩
  intro v w hv hw
  let ev : HessV →L[ℝ] V := (ContinuousLinearMap.apply ℝ V w).comp
    (ContinuousLinearMap.apply ℝ (D →L[ℝ] V) v)
  have hn : ‖ev‖ ≤ 1 := by
    apply ev.opNorm_le_bound zero_le_one
    intro T
    change ‖T v w‖ ≤ 1*‖T‖
    rw [one_mul]
    exact ((T v).le_opNorm w).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
        ((T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)))
  have slot : JetBudget J nativeScale O S (ev ∘ F) B := by
    refine ⟨ev.contDiff.comp_contDiffOn hF.1,hF.2.1,?_⟩
    intro j hj x hx
    have hj' : (j:ℕ∞ω) ≤ J := by exact_mod_cast hj
    have bd := ev.norm_iteratedFDeriv_comp_left (hF.1.contDiffAt (hO.mem_nhds (hS hx))) hj'
    exact (mul_le_mul_of_nonneg_left (bd.trans (mul_le_of_le_one_left (norm_nonneg _) hn))
      (pow_nonneg nativeScale.property.le _)).trans (hF.2.2 j hj x hx)
  have hid : ‖ContinuousLinearMap.id ℝ (V →L[ℝ] Rng)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
  exact (JetBudget.bilinear hO hS (ContinuousLinearMap.id ℝ (V →L[ℝ] Rng)) hid hL slot).2

private theorem budget_eqOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J : ℕ} {O S : Set D} (hO : IsOpen O) (hS : S ⊆ O) {f g : D → X} {B : ℝ}
    (h : Set.EqOn f g O) (hg : JetBudget J nativeScale O S g B) :
    JetBudget J nativeScale O S f B := by
  refine ⟨hg.1.congr (fun _ hx => h hx),hg.2.1,?_⟩
  intro j hj x hx
  rw [((h.eventuallyEq_of_mem (hO.mem_nhds (hS hx))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.2.2 j hj x hx

private theorem hessian_add_on {O : Set D} (hO : IsOpen O) {f g : D → V}
    (hf : ContDiffOn ℝ 2 f O) (hg : ContDiffOn ℝ 2 g O) {x : D} (hx : x ∈ O) :
    fderiv ℝ (fderiv ℝ (f+g)) x = fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have eq : fderiv ℝ (f+g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hO.mem_nhds hx] with y hy
    apply fderiv_add
    · exact (hf.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
    · exact (hg.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
  rw [eq.fderiv_eq]
  apply fderiv_add
  · exact ((hf.contDiffAt (hO.mem_nhds hx)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  · exact ((hg.contDiffAt (hO.mem_nhds hx)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)

/-- The tags refer to the old transported normal frame. The pulse weight is
its actual profile length. A spare coordinate has zero old model. -/
inductive RowKind | ordinary | pulse | spare

structure OldFrame (n N q : ℕ) where
  frame : E n → E q →ₗᵢ[ℝ] E N
  kind : Fin q → RowKind
  cutoff : Fin q → E n → ℝ
  pulseAmplitude : Fin q → E n → ℝ
  pulseAcceleration : Fin q → E n → E N
  phase : Fin q → E n → ℝ

namespace OldFrame
variable (f : OldFrame n N q)

def gain (C : ℝ) (i : Fin q) (y : D) : ℝ :=
  match f.kind i with
  | .ordinary => 1 - f.cutoff i y + f.cutoff i y/C
  | _ => 1

def limitingGain (i : Fin q) (y : D) : ℝ :=
  match f.kind i with
  | .ordinary => 1 - f.cutoff i y
  | _ => 1

def modelWeight (C : ℝ) (i : Fin q) (y : D) : ℝ :=
  match f.kind i with
  | .ordinary => (f.gain C i y)⁻¹
  | .pulse => f.pulseAmplitude i y * ‖f.pulseAcceleration i y‖
  | .spare => 0

def rowReader (C : ℝ) (i : Fin q) (y : D) : V →L[ℝ] Rng :=
  let e := EuclideanSpace.basisFun (Fin q) ℝ i
  (innerSL ℝ (f.frame y e)).smulRight (f.gain C i y • e)

def reader (C : ℝ) (y : D) : V →L[ℝ] Rng := ∑ i, f.rowReader C i y

def rowModel (C : ℝ) (i : Fin q) (point : D → D) (y : D) : HessR :=
  let ξ := fderiv ℝ (f.phase i) (point y)
  let e := EuclideanSpace.basisFun (Fin q) ℝ i
  ξ.smulRight (ξ.smulRight ((f.gain C i y * f.modelWeight C i y) • e))

def model (C : ℝ) (point : D → D) (y : D) : HessR := ∑ i, f.rowModel C i point y

/-- The held diagonal differs from the limiting multiplier only on its
ordinary coordinates. The statement concerns the multiplier itself. -/
private theorem gain_sub_limit (C : ℝ) (i : Fin q) (y : D) :
    f.gain C i y - f.limitingGain i y =
      match f.kind i with
      | .ordinary => f.cutoff i y/C
      | _ => 0 := by
  cases h : f.kind i <;> simp [gain,limitingGain,h]

/-- The held ordinary multiplier has a lower bound fixed before the terminal slope. -/
theorem gain_lower {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : E n) (i : Fin q)
    (cut : f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) :
    C⁻¹ ≤ f.gain C i y := by
  have pos : 0 < C := zero_lt_one.trans_le hC
  cases kind : f.kind i with
  | ordinary =>
    rw [OldFrame.gain,kind,inv_eq_one_div]
    apply (div_le_iff₀ pos).mpr
    have nonneg := mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr (cut kind).2)
    have cancel : (f.cutoff i y / C) * C = f.cutoff i y := div_mul_cancel₀ _ pos.ne'
    nlinarith only [nonneg,cancel]
  | pulse =>
    rw [OldFrame.gain,kind,inv_eq_one_div]
    exact (div_le_one pos).mpr hC
  | spare =>
    rw [OldFrame.gain,kind,inv_eq_one_div]
    exact (div_le_one pos).mpr hC

/-- The reciprocal uses the same finite ordinary gains as the performed reader. -/
def reciprocalReader {p : ℕ} (f : OldFrame n p q) (C : ℝ) (y : E n) : E q →L[ℝ] E q :=
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  ∑ i, (innerSL ℝ (e i)).smulRight ((f.gain C i y)⁻¹ • e i)

theorem reciprocalReader_basis {p : ℕ} (f : OldFrame n p q) (C : ℝ)
    (y : E n) (i : Fin q) :
    reciprocalReader f C y (EuclideanSpace.basisFun (Fin q) ℝ i) =
      (f.gain C i y)⁻¹ • EuclideanSpace.basisFun (Fin q) ℝ i := by
  classical
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  unfold reciprocalReader
  rw [ContinuousLinearMap.sum_apply,Finset.sum_eq_single i]
  · change inner ℝ (e i) (e i) • ((f.gain C i y)⁻¹ • e i) = _
    rw [real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,one_smul]
  · intro j _ hji
    change inner ℝ (e j) (e i) • ((f.gain C j y)⁻¹ • e j) = (0 : E q)
    rw [e.orthonormal.inner_eq_zero hji,zero_smul]
  · simp

/-- A bound for the true reciprocal reader depending only on the held C and
the original number of normal coordinates. -/
theorem reciprocalReader_norm {p : ℕ} (f : OldFrame n p q) (C : ℝ) (hC : 1 ≤ C)
    (y : E n) (cut : ∀ i, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) :
    ‖reciprocalReader f C y‖ ≤ (q : ℝ) * C := by
  classical
  have pc : 0 < C := zero_lt_one.trans_le hC
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have gainPos (i : Fin q) : 0 < f.gain C i y :=
    (inv_pos.mpr pc).trans_le (gain_lower f C hC y i (cut i))
  have reciprocal (i : Fin q) : (f.gain C i y)⁻¹ ≤ C := by
    have lower : 1 / C ≤ f.gain C i y := by
      simpa only [one_div] using gain_lower f C hC y i (cut i)
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (gainPos i)).mpr (((div_le_iff₀ pc).mp lower).trans_eq (mul_comm _ _))
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg q) pc.le)
  intro v
  change ‖(∑ i : Fin q, (innerSL ℝ (e i)).smulRight ((f.gain C i y)⁻¹ • e i)) v‖ ≤ _
  rw [ContinuousLinearMap.sum_apply]
  calc
    _ ≤ ∑ i : Fin q, ‖(innerSL ℝ (e i)).smulRight ((f.gain C i y)⁻¹ • e i) v‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin q, ‖v‖ * C := by
      apply Finset.sum_le_sum
      intro i _
      change ‖inner ℝ (e i) v • ((f.gain C i y)⁻¹ • e i)‖ ≤ _
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,e.norm_eq_one,mul_one,
        abs_of_pos (inv_pos.mpr (gainPos i))]
      have pair : |inner ℝ (e i) v| ≤ ‖v‖ := by
        simpa only [e.norm_eq_one,one_mul] using abs_real_inner_le_norm (e i) v
      exact mul_le_mul pair (reciprocal i) (inv_nonneg.mpr (gainPos i).le) (norm_nonneg v)
    _ = ((q : ℝ) * C) * ‖v‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

/-- The compact interval belongs to the held coefficient before any terminal
waveform is selected.  The same price applies to every admissible gain field. -/
theorem exists_gain_inverse_jet_price (J : ℕ) (C B : ℝ) (large : 1 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (O S : Set (E n)) (g : E n → ℝ), IsOpen O → S ⊆ O →
      (∀ y ∈ O, C⁻¹ ≤ g y) → JetBudget J nativeScale O S g B →
      JetBudget J nativeScale O S (fun y => (g y)⁻¹) R := by
  classical
  let interval := Set.Icc C⁻¹ B
  let U := Set.Ioi (0:ℝ)
  have hc : 0 < C⁻¹ := inv_pos.mpr (zero_lt_one.trans_le large)
  have smooth (x : ℝ) (hx : x ∈ interval) : ContDiffAt ℝ ∞ (fun v : ℝ => v⁻¹) x :=
    contDiffAt_inv ℝ (hc.trans_le hx.1).ne'
  have orderPrice (k : ℕ) : ∃ T : ℝ, ∀ x ∈ interval,
      ‖iteratedFDeriv ℝ k (fun v : ℝ => v⁻¹) x‖ ≤ T :=
    (show IsCompact interval from isCompact_Icc).exists_bound_of_continuousOn
      (f := iteratedFDeriv ℝ k (fun v : ℝ => v⁻¹))
      (fun x hx => ((smooth x hx).continuousAt_iteratedFDeriv (k:=k) (by simp)).continuousWithinAt)
  let P := ∑ k ∈ Finset.range (J+1), max 0 (orderPrice k).choose
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have price (k : ℕ) (hk : k ≤ J) (x : ℝ) (hx : x ∈ interval) :
      ‖iteratedFDeriv ℝ k (fun v : ℝ => v⁻¹) x‖ ≤ P :=
    ((orderPrice k).choose_spec x hx).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (s:=Finset.range (J+1)) (f:=fun i => max 0 (orderPrice i).choose)
        (fun i _ => le_max_left _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))
  let growth := max (1:ℝ) B
  have oneD : 1 ≤ growth := le_max_left _ _
  have nnD := zero_le_one.trans oneD
  refine ⟨(J.factorial:ℝ)*P*growth^J,by positivity,?_⟩
  intro O S g opened subset lower jets
  have positive (y : E n) (hy : y ∈ O) := hc.trans_le (lower y hy)
  have mapped : MapsTo g O U := fun y hy => positive y hy
  have invSmooth : ContDiffOn ℝ (J:ℕ∞ω) (fun v : ℝ => v⁻¹) U :=
    fun x hx => (contDiffAt_inv ℝ (show 0 < x from hx).ne').contDiffWithinAt
  refine ⟨jets.1.inv (fun y hy => (positive y hy).ne'),by positivity,?_⟩
  intro k hk y hy
  have place : g y ∈ interval := by
    refine ⟨lower y (subset hy),?_⟩
    have top : ‖g y‖ ≤ B := by
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul,norm_iteratedFDeriv_zero] using
        (jets.2.2 0 (Nat.zero_le _) y hy)
    simpa only [Real.norm_eq_abs,abs_of_pos (positive y (subset hy))] using top
  have outer (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i (fun v : ℝ => v⁻¹) U (g y)‖ ≤ P := by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (mapped (subset hy))]
    exact price i (hi.trans hk) (g y) place
  have inner (i : ℕ) (one : 1 ≤ i) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i g O y‖ ≤ growth^i := by
    rw [iteratedFDerivWithin_of_isOpen i opened (subset hy)]
    have b : ‖iteratedFDeriv ℝ i g y‖ ≤ B := by
      simpa only [DonorGramJets.nativeScale,one_pow,one_mul] using
        (jets.2.2 i (hi.trans hk) y hy)
    exact ((b.trans (le_max_right _ _)).trans_eq (pow_one growth).symm).trans (pow_le_pow_right₀ oneD one)
  have bound := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ) (N:=(J:ℕ∞ω)) (n:=k) (s:=O) (t:=U)
    (x:=y) (g:=fun v : ℝ => v⁻¹) (f:=g) (C:=P) («D»:=growth) invSmooth jets.1 (by exact_mod_cast hk)
    isOpen_Ioi.uniqueDiffOn opened.uniqueDiffOn mapped (subset hy) outer inner
  rw [iteratedFDerivWithin_of_isOpen k opened (subset hy)] at bound
  simp only [DonorGramJets.nativeScale,one_pow,one_mul]
  have fac : (k.factorial:ℝ) ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hk
  exact bound.trans (mul_le_mul (mul_le_mul_of_nonneg_right fac hP) (pow_le_pow_right₀ oneD hk)
    (pow_nonneg nnD _) (mul_nonneg (Nat.cast_nonneg _) hP))

/-- The synthesis bill is fixed by the order, the held strength and the two
material ceilings. Its formula contains no realized window or label type. -/
noncomputable def synthesisJetPrice (n k q J : ℕ) (C cut read : ℝ) (large : 1 ≤ C) : ℝ :=
  let R := (exists_gain_inverse_jet_price (n:=n) J C (1+cut) large).choose
  ∑ i : Fin q, ‖ContinuousLinearMap.smulRightL ℝ (E q) (E k) (EuclideanSpace.proj i)‖ *
    ((2:ℝ)^J*R*((2:ℝ)^J*R*read))

end OldFrame

#print axioms OldFrame.gain_lower
#print axioms OldFrame.reciprocalReader_basis
#print axioms OldFrame.reciprocalReader_norm
#print axioms OldFrame.exists_gain_inverse_jet_price

section PacketHessian

open CriticalEmbedding.Reference
open TerminalMetricBudget NativeCircleStage NativeCircleAcceleration NativeRadialTensorJets
open NativePhysicalRadialJets NativeAccelerationJets

variable {pN pD pF : ℕ} {pReg pIdx : Type*}
local notation "Xₘ" => E pN
local notation "Vₘ" => E pD
local notation "Fₘ" => E pF
local notation "Zₘ" => Xₘ →L[ℝ] Xₘ →L[ℝ] Vₘ

private def physicalMode (h : Fin 2) : ℝ := (TerminalFourierData.harmonicOrder h : ℝ)

private theorem physicalMode_ne (h : Fin 2) : physicalMode h ≠ 0 := by
  fin_cases h <;> norm_num [physicalMode, TerminalFourierData.harmonicOrder]

private def physicalSlot (h : Fin 2) (cosine : Bool) :
    ((Fin 2 → Fₘ) × (Fin 2 → Fₘ)) →L[ℝ] Fₘ :=
  if cosine then (ContinuousLinearMap.proj h).comp (ContinuousLinearMap.fst ℝ _ _)
  else (ContinuousLinearMap.proj h).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem slot_price {g : ℕ} {r : Scale} {Ω S : Set Xₘ} (hΩ : IsOpen Ω)
    (hS : S ⊆ Ω) (h : Fin 2) (b : Bool) {u : Xₘ → (Fin 2 → Fₘ) × (Fin 2 → Fₘ)}
    {R : ℝ} (hu : JetBudget g r Ω S u R) :
    JetBudget g r Ω S (fun x => physicalSlot h b (u x)) R := by
  let L := physicalSlot (pF := pF) h b
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro q
    rw [one_mul]
    cases b
    · exact (norm_le_pi_norm q.2 h).trans (norm_snd_le q)
    · exact (norm_le_pi_norm q.1 h).trans (norm_fst_le q)
  change JetBudget g r Ω S (L ∘ u) R
  refine ⟨L.contDiff.comp_contDiffOn hu.1, hu.2.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ g := by exact_mod_cast hj
  have hcomp := L.norm_iteratedFDeriv_comp_left (hu.1.contDiffAt (hΩ.mem_nhds (hS hx))) hj'
  exact (mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) hL))
    (pow_nonneg r.property.le _)).trans (hu.2.2 j hj x hx)

private theorem narrow_price {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℕ} {r r' : Scale} {O S : Set Xₘ} {f : Xₘ → G} {A : ℝ}
    (hr : (r':ℝ) ≤ r) (hf : JetBudget g r O S f A) : JetBudget g r' O S f A := by
  refine ⟨hf.1, hf.2.1, ?_⟩
  intro j hj x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r'.property.le hr _) (norm_nonneg _)).trans
    (hf.2.2 j hj x hx)

private theorem shape_sum_price {α G : Type*} [Fintype α] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℕ} {O S : Set Xₘ} (hO : IsOpen O) (hS : S ⊆ O) (f : α → Xₘ → G)
    (A : α → ℝ) (hf : ∀ i, JetBudget g nativeScale O S (f i) (A i)) :
    JetBudget g nativeScale O S (fun x => ∑ i, f i x) (∑ i, A i) := by
  classical
  refine ⟨ContDiffOn.sum (fun i _ => (hf i).1), Finset.sum_nonneg (fun i _ => (hf i).2.1), ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ g := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hf i).1.contDiffAt (hO.mem_nhds (hS hx))).of_le hj')]
  simp only [one_pow, one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa only [nativeScale, one_pow, one_mul] using (hf i).2.2 j hj x hx)

private theorem shape_sum_hessian {α : Type*} [Fintype α] {O : Set Xₘ} (hO : IsOpen O)
    (f : α → Xₘ → Vₘ) (hf : ∀ i, ContDiffOn ℝ 2 (f i) O) {x : Xₘ} (hx : x ∈ O) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ i, f i y)) x = ∑ i, fderiv ℝ (fderiv ℝ (f i)) x := by
  classical
  have eq : fderiv ℝ (fun y => ∑ i, f i y) =ᶠ[𝓝 x] fun y => ∑ i, fderiv ℝ (f i) y := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact fderiv_fun_sum (fun i _ => ((hf i).contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num))
  rw [eq.fderiv_eq]
  exact fderiv_fun_sum fun i _ =>
    (((hf i).contDiffAt (hO.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private def shapeModePosition [Fintype pIdx] (p : MainPacket pReg pIdx pN pF pD)
    (c : Xₘ) (s : Scale) (a : pIdx × Fin 2) : Xₘ → Vₘ :=
  let pt := fun y : Xₘ => c+(s:ℝ) • y
  let k := physicalMode a.2
  let χ := k • p.phase a.1
  circlePosition (p.mask a.1 ∘ pt) (nativePhase χ c s)
    (fun y => p.transport a.1 (pt y) ((p.accel a.1 (pt y)).1 a.2))
    (fun y => p.transport a.1 (pt y) ((p.accel a.1 (pt y)).2 a.2)) (k⁻¹^2)

private def shapeModeAcceleration [Fintype pIdx] (p : MainPacket pReg pIdx pN pF pD)
    (c : Xₘ) (s : Scale) (a : pIdx × Fin 2) (y : Xₘ) : Zₘ :=
  let x := c+(s:ℝ) • y
  let ξ := fderiv ℝ (p.phase a.1) x
  let θ := physicalMode a.2 * nativePhase (p.phase a.1) c s y
  let E := p.transport a.1 x ((p.accel a.1 x).1 a.2)
  let F := p.transport a.1 x ((p.accel a.1 x).2 a.2)
  ξ.smulRight (ξ.smulRight (p.mask a.1 x • primitiveCircle θ E F))

/-- Full two-slot leading acceleration of the installed packet. Each signed
cosine/sine acceleration slot uses its own integer frequency and the two
physical material covectors are evaluated at the same point. -/
def packetAcceleration [Fintype pIdx] (p : MainPacket pReg pIdx pN pF pD)
    (c : Xₘ) (s : Scale) (y : Xₘ) : Zₘ :=
  ∑ a : pIdx × Fin 2, shapeModeAcceleration p c s a y

private theorem native_multiple (f : Xₘ → ℝ) (k : ℝ) (c : Xₘ) (s : Scale) (y : Xₘ) :
    nativePhase (k • f) c s y = k * nativePhase f c s y := by
  change (s:ℝ)⁻¹ * (k*f (c+(s:ℝ) • y)) = k*((s:ℝ)⁻¹*f (c+(s:ℝ) • y))
  ring

private theorem position_eq_modes [Fintype pIdx] (p : MainPacket pReg pIdx pN pF pD) (c : Xₘ) (s : Scale) :
    p.position c s = fun y => ∑ a : pIdx × Fin 2, shapeModePosition p c s a y := by
  classical
  funext y
  rw [Fintype.sum_prod_type]
  let x : Xₘ := c + (s:ℝ) • y
  change (∑ i : pIdx, p.mask i x • p.transport i x
    (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (p.accel i x).1 (p.accel i x).2 (nativePhase (p.phase i) c s y))) = _
  dsimp only [x]
  apply Finset.sum_congr rfl
  intro i _
  simp only [harmonicPrimitive, trigWave, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [shapeModePosition, circlePosition, primitiveCircle, native_multiple, physicalMode,
    Function.comp_apply, map_add, map_smul, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

private theorem one_mode_shape_price [Fintype pIdx] (J : ℕ) (φ : pIdx → Xₘ → ℝ)
    (K Ω : Set Xₘ) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (M P R : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (a : pIdx × Fin 2) :
    ∃ H > (0:ℝ), ∀ (p : MainPacket pReg pIdx pN pF pD) (pr : PacketPrices pIdx)
      (c : Xₘ) (s : Scale) (O S : Set Xₘ) (t : ℝ), p.phase = φ →
      IsOpen O → S ⊆ O → MapsTo (fun y : Xₘ => c+(s:ℝ) • y) O Ω →
      MapsTo (fun y : Xₘ => c+(s:ℝ) • y) S K → (s:ℝ) ≤ t → 0 ≤ t → t ≤ 1 →
      pr.Valid p (J+1) Ω S c s t →
      (∀ i, pr.mask i ≤ M ∧ pr.transport i ≤ P ∧ pr.accel i ≤ R) →
      JetBudget J nativeScale O S
        (fun y => fderiv ℝ (fderiv ℝ (shapeModePosition p c s a)) y - shapeModeAcceleration p c s a y)
        (H*t) ∧ ContDiffOn ℝ (J+2 : ℕ) (shapeModePosition p c s a) O := by
  classical
  let k := physicalMode a.2
  let χ := k • φ a.1
  have hχ : ContDiffOn ℝ ∞ χ Ω := (hφ a.1).const_smul k
  obtain ⟨L,hL,hKL,hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨phaseBound,hD,phys⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    hK hΩ hKΩ χ hχ
  let U := M + (2:ℝ)^(J+2)*P*R + ∑ j ∈ Finset.range (J+3), phaseBound j
  have hsum : 0 ≤ ∑ j ∈ Finset.range (J+3), phaseBound j := Finset.sum_nonneg fun j _ => hD j
  have prod0 : 0 ≤ (2:ℝ)^(J+2)*P*R := by positivity
  have hMU : M ≤ U := by dsimp [U]; linarith
  have hPU : (2:ℝ)^(J+2)*P*R ≤ U := by dsimp [U]; linarith
  obtain ⟨A,hA,paid⟩ := NativePhysicalRadialJets.exists_physical_radial_tensor_bound
    (N := pD) J χ hL hΩ hLΩ hχ U (hM.trans hMU)
  refine ⟨1+abs (k⁻¹^2) * A, by positivity, ?_⟩
  intro p pr c s O S t phase hO hS hmap hobs hs ht ht₁ data cap
  subst φ
  let pt := fun y : Xₘ => c+(s:ℝ) • y
  let rm := pr.rMask a.1
  let rT := pr.rTransport a.1
  let ru := pr.rAccel a.1
  let r : Scale := ⟨min 1 (min (rm:ℝ) (min (rT:ℝ) (ru:ℝ))),
    lt_min zero_lt_one (lt_min rm.property (lt_min rT.property ru.property))⟩
  have hr₁ : (r:ℝ) ≤ 1 := min_le_left _ _
  have hrm : (r:ℝ) ≤ rm := (min_le_right _ _).trans (min_le_left _ _)
  have hrT : (r:ℝ) ≤ rT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hru : (r:ℝ) ≤ ru := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ratios := data.widths a.1
  have hratio : (s:ℝ)/(r:ℝ) ≤ t := by
    dsimp only [r]
    simp only [min_def]
    split_ifs <;> first | simpa using hs | exact ratios.1 | exact ratios.2.1 | exact ratios.2.2
  have hsr : (s:ℝ) ≤ r := (div_le_one r.property).mp (hratio.trans ht₁)
  have aff : ContDiff ℝ (J+2 : ℕ) pt := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have hptS : pt '' S ⊆ Ω := by rintro _ ⟨y,hy,rfl⟩; exact hmap (hS hy)
  let a₀ := p.mask a.1
  let u := p.accel a.1
  let T := p.transport a.1
  let E₀ := fun x => T x ((u x).1 a.2)
  let F₀ := fun x => T x ((u x).2 a.2)
  have hm : JetBudget (J+2) r Ω (pt '' S) a₀ U :=
    (narrow_price hrm (data.masks a.1)).le ((cap a.1).1.trans hMU)
  have htr : JetBudget (J+2) r Ω (pt '' S) T P :=
    (narrow_price hrT (data.transports a.1)).le (cap a.1).2.1
  have hacc : JetBudget (J+2) r Ω (pt '' S) u R :=
    (narrow_price hru (data.accelerations a.1)).le (cap a.1).2.2
  have slot (b : Bool) := (JetBudget.bilinear hΩ hptS (ContinuousLinearMap.id ℝ (Fₘ →L[ℝ] Vₘ))
    ContinuousLinearMap.norm_id_le htr (slot_price hΩ hptS a.2 b hacc)).le hPU
  have hE : JetBudget (J+2) r Ω (pt '' S) E₀ U := slot true
  have hF : JetBudget (J+2) r Ω (pt '' S) F₀ U := slot false
  have hθ : ContDiffOn ℝ (J+2 : ℕ) (nativePhase χ c s) O :=
    (((hχ.of_le (by simp)).comp aff.contDiffOn hmap).const_smul ((s:ℝ)⁻¹))
  have haO := hm.1.comp aff.contDiffOn hmap
  have heO := hE.1.comp aff.contDiffOn hmap
  have hpO := hF.1.comp aff.contDiffOn hmap
  let O' := O ∩ pt ⁻¹' interior L
  have ho' : IsOpen O' := hO.inter (isOpen_interior.preimage aff.continuous)
  have hs' : S ⊆ O' := fun y hy => ⟨hS hy,hKL (hobs hy)⟩
  have source := paid (k⁻¹^2) c s r (hs.trans ht₁) hsr O' S ho' hs' a₀ E₀ F₀
    (fun _ hy => interior_subset hy.2) hm.1 hE.1 hF.1 hm.2 hE.2 hF.2 (by
      intro j hj y hy
      have hD' := Finset.single_le_sum (s := Finset.range (J+3)) (f := phaseBound)
        (fun i _ => hD i) (Finset.mem_range.mpr (by omega : j+1 < J+3))
      apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r.property.le hr₁)).trans
      exact (phys (j+1) (pt y) (hobs hy)).trans (by dsimp only [U]; linarith))
  let err := radialError (a₀ ∘ pt) (nativePhase χ c s) (E₀ ∘ pt) (F₀ ∘ pt) (k⁻¹^2)
  have hreg : ContDiffOn ℝ J err O :=
    radialError_contDiffOn J O hO _ _ _ _ _ haO hθ heO hpO
  have same : EqOn (fun y => fderiv ℝ (fderiv ℝ (shapeModePosition p c s a)) y -
      shapeModeAcceleration p c s a y) err O := by
    intro y hy
    have hfφ := ((hφ a.1).contDiffAt (hΩ.mem_nhds (hmap hy))).differentiableAt (by simp)
    have hχy := (hχ.contDiffAt (hΩ.mem_nhds (hmap hy))).differentiableAt (by simp)
    have der : fderiv ℝ (nativePhase χ c s) y = k • fderiv ℝ (p.phase a.1) (pt y) := by
      rw [fderiv_nativePhase _ _ _ _ hχy]
      exact fderiv_const_smul hfφ k
    let v₀ := primitiveCircle (k * nativePhase (p.phase a.1) c s y) (E₀ (pt y)) (F₀ (pt y))
    let ξ := fderiv ℝ (p.phase a.1) (pt y)
    have hb : shapeModeAcceleration p c s a y =
        (fderiv ℝ (nativePhase χ c s) y).smulRight
          ((fderiv ℝ (nativePhase χ c s) y).smulRight
            ((k⁻¹^2 * a₀ (pt y)) • primitiveCircle (nativePhase χ c s y) (E₀ (pt y)) (F₀ (pt y)))) := by
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      rw [der, show nativePhase χ c s y = k * nativePhase (p.phase a.1) c s y from native_multiple _ _ _ _ _]
      change ξ v • (ξ w • (a₀ (pt y) • v₀)) =
        (k * ξ v) • ((k * ξ w) • ((k⁻¹^2 * a₀ (pt y)) • v₀))
      simp only [smul_smul]
      apply congrArg (fun z : ℝ => z • v₀)
      field_simp [show k ≠ 0 from physicalMode_ne a.2] <;> ring
    have pos : shapeModePosition p c s a =
        circlePosition (a₀ ∘ pt) (nativePhase χ c s) (E₀ ∘ pt) (F₀ ∘ pt) (k⁻¹^2) := by
      funext z
      dsimp only [shapeModePosition,a₀,pt,E₀,F₀,T,u,k,χ,Function.comp_apply] <;> rfl
    change _ - shapeModeAcceleration p c s a y = _ - _
    rw [pos,hb] <;> rfl
  have hsmall : JetBudget J nativeScale O S err ((1+abs (k⁻¹^2) * A)*t) := by
    refine JetBudget.le (show JetBudget J nativeScale O S err (abs (k⁻¹^2) * A*((s:ℝ)/r)) from
      ⟨hreg,source.2⟩) ?_
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) ht)
  constructor
  · refine ⟨hsmall.1.congr (fun _ hy => same hy), hsmall.2.1, ?_⟩
    intro j hj y hy
    rw [((same.eventuallyEq_of_mem (hO.mem_nhds (hS hy))).iteratedFDeriv ℝ j).eq_of_nhds]
    exact hsmall.2.2 j hj y hy
  · change ContDiffOn ℝ (J+2 : ℕ) (circlePosition (a₀ ∘ pt) (nativePhase χ c s)
      (E₀ ∘ pt) (F₀ ∘ pt) (k⁻¹^2)) O
    exact (contDiffOn_const.mul haO).smul ((hθ.cos.smul heO).add (hθ.sin.smul hpO))

private theorem packet_hessian_and_position_prices [Fintype pIdx] (J : ℕ) (φ : pIdx → Xₘ → ℝ)
    (K Ω : Set Xₘ) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (M P R : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P) (hR : 0 ≤ R) :
    ∃ B > (0:ℝ), ∀ (p : MainPacket pReg pIdx pN pF pD) (pr : PacketPrices pIdx)
      (c : Xₘ) (s : Scale) (O S : Set Xₘ) (t : ℝ), p.phase = φ → IsOpen O → S ⊆ O →
      MapsTo (fun y : Xₘ => c+(s:ℝ) • y) O Ω → MapsTo (fun y : Xₘ => c+(s:ℝ) • y) S K →
      (s:ℝ) ≤ t → 0 ≤ t → t ≤ 1 → pr.Valid p (J+1) Ω S c s t →
      (∀ i, pr.mask i ≤ M ∧ pr.transport i ≤ P ∧ pr.accel i ≤ R) →
      JetBudget J nativeScale O S
        (fun y => fderiv ℝ (fderiv ℝ (p.position c s)) y - packetAcceleration p c s y) (B*t) ∧
      JetBudget J nativeScale O S (fun y => fderiv ℝ (fderiv ℝ (p.position c s)) y) B ∧
      ContDiffOn ℝ (J+2 : ℕ) (p.position c s) O ∧
      JetBudget (J+2) nativeScale O S (p.position c s) B := by
  classical
  have mode (a : pIdx × Fin 2) := one_mode_shape_price
    (pReg := pReg) (pD := pD) (pF := pF) J φ K Ω hK hΩ hKΩ hφ M P R hM hP hR a
  choose modeCap hm useMode using mode
  have pos (i : pIdx) :=
    ThirdBatch07.MaskedFourModeFinitePosition.exists_masked_fourModePrimitive_finite_position_budget
      (d := pF) (N := pD) (J+1) (φ i) K Ω hK hΩ hKΩ (hφ i)
  choose posCap hp usePos using pos
  let A := ∑ a : pIdx × Fin 2, modeCap a
  let L := ∑ i : pIdx, posCap i * M * P * R
  have hA : 0 ≤ A := Finset.sum_nonneg fun a _ => (hm a).le
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hp i).le hM) hP) hR
  refine ⟨1+A+L, by linarith, ?_⟩
  intro p pr c s O S t phase hO hSO hmat hobs hs ht ht₁ valid caps
  have bought (a : pIdx × Fin 2) := useMode a p pr c s O S t phase hO hSO hmat hobs hs ht ht₁ valid caps
  let row := shapeModePosition p c s
  let err (a : pIdx × Fin 2) (y : Xₘ) := fderiv ℝ (fderiv ℝ (row a)) y - shapeModeAcceleration p c s a y
  have reg (a : pIdx × Fin 2) : ContDiffOn ℝ 2 (row a) O :=
    (bought a).2.of_le (by exact_mod_cast (show 2 ≤ J+2 by omega))
  have hj := shape_sum_price hO hSO err (fun a => modeCap a*t) (fun a => (bought a).1)
  have eq : EqOn (fun y => fderiv ℝ (fderiv ℝ (p.position c s)) y - packetAcceleration p c s y)
      (fun y => ∑ a, err a y) O := by
    intro y hy
    change fderiv ℝ (fderiv ℝ (p.position c s)) y - packetAcceleration p c s y = ∑ a, err a y
    rw [position_eq_modes]
    change fderiv ℝ (fderiv ℝ (fun z => ∑ a : pIdx × Fin 2, row a z)) y -
      (∑ a : pIdx × Fin 2, shapeModeAcceleration p c s a y) =
      ∑ a : pIdx × Fin 2, (fderiv ℝ (fderiv ℝ (row a)) y - shapeModeAcceleration p c s a y)
    rw [shape_sum_hessian hO row reg hy, Finset.sum_sub_distrib]
  have main : JetBudget J nativeScale O S
      (fun y => fderiv ℝ (fderiv ℝ (p.position c s)) y - packetAcceleration p c s y) (A*t) := by
    rw [show A*t = ∑ a, modeCap a*t from Finset.sum_mul _ _ _]
    refine ⟨hj.1.congr (fun _ hy => eq hy), hj.2.1, ?_⟩
    intro j hj' y hy
    rw [((eq.eventuallyEq_of_mem (hO.mem_nhds (hSO hy))).iteratedFDeriv ℝ j).eq_of_nhds]
    exact hj.2.2 j hj' y hy
  refine ⟨main.le (mul_le_mul_of_nonneg_right (by linarith) ht), ?_⟩
  subst φ
  let pt := fun y : Xₘ => c+(s:ℝ) • y
  let term (i : pIdx) (y : Xₘ) := p.mask i (pt y) • p.transport i (pt y)
    (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (p.accel i (pt y)).1 (p.accel i (pt y)).2 (nativePhase (p.phase i) c s y))
  have width (r : Scale) (h : (s:ℝ)/(r:ℝ) ≤ t) : (s:ℝ) ≤ r := (div_le_one r.property).mp (h.trans ht₁)
  have each (i : pIdx) : JetBudget (J+2) nativeScale O S (term i) (posCap i * M * P * R) := by
    have h := usePos i M P R c s (pr.rMask i) (pr.rTransport i) (pr.rAccel i) (hs.trans ht₁)
      (width _ (valid.widths i).1) (width _ (valid.widths i).2.1) (width _ (valid.widths i).2.2)
      O S (p.mask i) (p.transport i) (p.accel i) hO hSO hmat hobs
      ((valid.masks i).le (caps i).1) ((valid.transports i).le (caps i).2.1)
      ((valid.accelerations i).le (caps i).2.2) 0
    have sameOrder : (fun h : Fin 2 => (h.val : ℤ) + 1) = TerminalFourierData.harmonicOrder := rfl
    dsimp only at h
    simp only [zero_add] at h
    rw [sameOrder] at h
    exact h
  have posJB : JetBudget (J+2) nativeScale O S (p.position c s) L :=
    shape_sum_price hO hSO term (fun i => posCap i * M * P * R) each
  have dreg : ContDiffOn ℝ (J+1 : ℕ) (fderiv ℝ (p.position c s)) O :=
    posJB.1.fderiv_of_isOpen hO (by norm_num [Nat.cast_add,add_assoc])
  refine ⟨JetBudget.le (b := 1+A+L) (a := L) ?_ (by linarith), posJB.1, posJB.le (by linarith)⟩
  refine ⟨dreg.fderiv_of_isOpen hO (by simp), hL, ?_⟩
  intro j hj' y hy
  simp only [one_pow,one_mul,norm_iteratedFDeriv_fderiv]
  simpa only [one_pow,one_mul] using posJB.2.2 (j+2) (by omega) y hy

theorem exists_packet_hessian_prices [Fintype pIdx] (J : ℕ) (φ : pIdx → Xₘ → ℝ)
    (K Ω : Set Xₘ) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (M P R : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P) (hR : 0 ≤ R) :
    ∃ B > (0:ℝ), ∀ (p : MainPacket pReg pIdx pN pF pD) (pr : PacketPrices pIdx)
      (c : Xₘ) (s : Scale) (O S : Set Xₘ) (t : ℝ), p.phase = φ → IsOpen O → S ⊆ O →
      MapsTo (fun y : Xₘ => c+(s:ℝ) • y) O Ω → MapsTo (fun y : Xₘ => c+(s:ℝ) • y) S K →
      (s:ℝ) ≤ t → 0 ≤ t → t ≤ 1 → pr.Valid p (J+1) Ω S c s t →
      (∀ i, pr.mask i ≤ M ∧ pr.transport i ≤ P ∧ pr.accel i ≤ R) →
      JetBudget J nativeScale O S
        (fun y => fderiv ℝ (fderiv ℝ (p.position c s)) y - packetAcceleration p c s y) (B*t) ∧
      JetBudget J nativeScale O S (fun y => fderiv ℝ (fderiv ℝ (p.position c s)) y) B ∧
      ContDiffOn ℝ (J+2 : ℕ) (p.position c s) O := by
  obtain ⟨B,hB,use⟩ := packet_hessian_and_position_prices (pD:=pD) (pF:=pF) (pReg:=pReg)
    J φ K Ω hK hΩ hKΩ hφ M P R hM hP hR
  refine ⟨B,hB,?_⟩
  intro p pr c s O S t ph hO hSO hmat hobs hs ht ht₁ valid caps
  obtain ⟨rem,hess,reg,_⟩ := use p pr c s O S t ph hO hSO hmat hobs hs ht ht₁ valid caps
  exact ⟨rem,hess,reg⟩

end PacketHessian

section InstalledAcceleration

open CriticalEmbedding.Reference
open TerminalMetricBudget

variable {sN sD : ℕ} {sReg sOrd sRes sAx sMode sSite : Type*}
variable [Fintype sReg]
local notation "Xₐ" => E sN
local notation "Vₐ" => E sD
variable {sW : EuclideanSpace ℝ (Fin sN) → Type*} [∀ x, NormedAddCommGroup (sW x)]
  [∀ x, InnerProductSpace ℝ (sW x)] [∀ x, CompleteSpace (sW x)]

/-- The two material derivatives multiply the true acceleration. The weak
sum retains both sine and cosine slots of both harmonics in their common
physical fibre; each master site retains all three signed material rows. -/
def installedAcceleration (T : TerminalFourierData sReg sRes sMode Xₐ sW)
    (data : SlowDebit.FourPartData sOrd sRes sAx sMode sSite Xₐ)
    (Q : (x : Xₐ) → sW x →ₗᵢ[ℝ] Vₐ) (axis : sAx → Xₐ → Vₐ)
    (c : Xₐ) (s : Scale) (y v w : Xₐ) : Vₐ :=
  let x := c+(s:ℝ) • y
  (∑ j : ↥data.residual,
    let φ := T.read (T.residualRow j)
    let ξ := fderiv ℝ φ x
    (ξ v * ξ w * data.residualMask j x) • Q x
      (trigWave Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel j x) (T.sinAccel j x)
        (fun k => (k : ℝ) * (φ x / (s:ℝ))))) +
   ∑ m : InstalledPacket.MasterEntry data,
    let φ := T.read (T.masterRow (m.2.2.1,m.2.2.2))
    let ξ := fderiv ℝ φ x
    (ξ v * ξ w * data.cutoff m.2.1 x * Real.cos (φ x / (s:ℝ)) *
      (-(data.masterAmplitude * data.code m.1 m.2.2.1))) • axis m.1 x

private theorem packetAcceleration_installed_apply (T : TerminalFourierData sReg sRes sMode Xₐ sW)
    (data : SlowDebit.FourPartData sOrd sRes sAx sMode sSite Xₐ)
    (Q : (x : Xₐ) → sW x →ₗᵢ[ℝ] Vₐ) (axis : sAx → Xₐ → Vₐ)
    (c : Xₐ) (s : Scale) (y v w : Xₐ)
    (haxis : ∀ i : ↥data.axes, ‖axis i (c+(s:ℝ) • y)‖ = 1) :
    packetAcceleration (InstalledPacket.packet T data Q axis) c s y v w =
      installedAcceleration T data Q axis c s y v w := by
  classical
  let x := c+(s:ℝ) • y
  let p := InstalledPacket.packet T data Q axis
  have base (φ : Xₐ → ℝ) : nativePhase φ c s y = φ x / (s:ℝ) := by
    change (s:ℝ)⁻¹ * φ x = φ x / (s:ℝ)
    rw [div_eq_mul_inv, mul_comm]
  have weakPhase (j : ↥data.residual) : p.phase (.inl j) = T.read (T.residualRow j) := by
    funext z
    change T.read (T.residualRow j) z / 1 = _
    rw [div_one]
  have mainPhase (m : InstalledPacket.MasterEntry data) :
      p.phase (.inr m) = T.read (T.masterRow (m.2.2.1,m.2.2.2)) := by
    funext z
    change T.read (T.masterRow (m.2.2.1,m.2.2.2)) z / 1 = _
    rw [div_one]
  have weakFix (j : ↥data.residual) (z : sW x) : p.transport (.inl j) x (Q x z) = Q x z := by
    have hz := congrArg (fun L : sW x →L[ℝ] sW x => L z) (Q x).adjoint_comp_self
    change (Q x).toContinuousLinearMap.adjoint (Q x z) = z at hz
    change Q x ((Q x).toContinuousLinearMap.adjoint (Q x z)) = Q x z
    rw [hz]
  have mainFix (m : InstalledPacket.MasterEntry data) :
      p.transport (.inr m) x (axis m.1 x) = axis m.1 x := by
    have read : p.transport (.inr m) x = (innerSL ℝ (axis m.1 x)).smulRight (axis m.1 x) := by
      dsimp only [p, InstalledPacket.packet] <;> rfl
    rw [read]
    change inner ℝ (axis m.1 x) (axis m.1 x) • axis m.1 x = axis m.1 x
    rw [real_inner_self_eq_norm_sq, haxis m.1]
    norm_num
  have weakSlot (j : ↥data.residual) (h : Fin 2) :
      shapeModeAcceleration p c s (.inl j,h) y v w =
        let φ := T.read (T.residualRow j)
        let ξ := fderiv ℝ φ x
        (ξ v*ξ w*data.residualMask j x) • Q x
          (Real.cos (physicalMode h * (φ x / (s:ℝ))) • T.cosAccel j x h +
           Real.sin (physicalMode h * (φ x / (s:ℝ))) • T.sinAccel j x h) := by
    change fderiv ℝ (p.phase (.inl j)) x v • (fderiv ℝ (p.phase (.inl j)) x w •
      (data.residualMask j x • primitiveCircle (physicalMode h * nativePhase (p.phase (.inl j)) c s y)
        (p.transport (.inl j) x (Q x (T.cosAccel j x h)))
        (p.transport (.inl j) x (Q x (T.sinAccel j x h))))) = _
    simp only [weakPhase, base, weakFix, primitiveCircle, map_add, map_smul, smul_smul, mul_assoc]
  have masterSlots (m : InstalledPacket.MasterEntry data) :
      (∑ h : Fin 2, shapeModeAcceleration p c s (.inr m,h) y v w) =
        let φ := T.read (T.masterRow (m.2.2.1,m.2.2.2))
        let ξ := fderiv ℝ φ x
        (ξ v*ξ w*data.cutoff m.2.1 x*Real.cos (φ x / (s:ℝ)) *
          (-(data.masterAmplitude*data.code m.1 m.2.2.1))) • axis m.1 x := by
    let U := axis m.1 x
    let g := data.masterAmplitude*data.code m.1 m.2.2.1
    let φ := T.read (T.masterRow (m.2.2.1,m.2.2.2))
    let ξ := fderiv ℝ φ x
    let χ := data.cutoff m.2.1 x
    have slot (h : Fin 2) :
        shapeModeAcceleration p c s (.inr m,h) y v w =
          ξ v • (ξ w • (χ • primitiveCircle (physicalMode h * (φ x / (s:ℝ)))
            (p.transport (.inr m) x (if h=0 then -g • U else 0))
            (p.transport (.inr m) x 0))) := by
      have mask : p.mask (.inr m) x = χ := by
        change (InstalledPacket.packet T data Q axis).mask (.inr m) x = data.cutoff m.2.1 x
        rcases m with ⟨j,site,mode,b⟩
        dsimp only [InstalledPacket.packet] <;> rfl
      have cosSlot : (p.accel (.inr m) x).1 h = (if h = 0 then -g • U else 0) := by
        change ((InstalledPacket.packet T data Q axis).accel (.inr m) x).1 h =
          (if h = 0 then -(data.masterAmplitude * data.code m.1 m.2.2.1) • axis m.1 x else 0)
        rcases m with ⟨j,site,mode,b⟩
        dsimp only [InstalledPacket.packet] <;> rfl
      have sinSlot : (p.accel (.inr m) x).2 h = 0 := by
        change ((InstalledPacket.packet T data Q axis).accel (.inr m) x).2 h = 0
        rcases m with ⟨j,site,mode,b⟩
        dsimp only [InstalledPacket.packet] <;> rfl
      simp only [shapeModeAcceleration, ContinuousLinearMap.smulRight_apply]
      change fderiv ℝ (p.phase (.inr m)) x v • (fderiv ℝ (p.phase (.inr m)) x w •
        (p.mask (.inr m) x • primitiveCircle (physicalMode h * nativePhase (p.phase (.inr m)) c s y)
          (p.transport (.inr m) x ((p.accel (.inr m) x).1 h))
          (p.transport (.inr m) x ((p.accel (.inr m) x).2 h)))) = _
      rw [mask, cosSlot, sinSlot, mainPhase, base]
    rw [Fin.sum_univ_two,slot,slot]
    norm_num [physicalMode, TerminalFourierData.harmonicOrder, primitiveCircle, U, mainFix,
      map_smul, smul_smul, mul_assoc, χ, φ, ξ, g]
  change (∑ a : InstalledPacket.Label data × Fin 2, shapeModeAcceleration p c s a y) v w = _
  simp only [ContinuousLinearMap.sum_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  unfold installedAcceleration
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [trigWave,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro h _
    exact weakSlot j h
  · exact Finset.sum_congr rfl (fun m _ => masterSlots m)

end InstalledAcceleration

/- In CriticalEmbedding.Installation.TerminalShapeBudget, with D, V, Rng the
Euclidean source, ambient and coefficient spaces. Imports WeightedPolarResponse,
NativeTangentialLeakageJets and NativeShapeTransform. -/
open Set NativeAccelerationJets DonorGramJets
open scoped Topology ContDiff

/-- Read the actual new graph through the transported old normal frame. -/
def terminalReader (f u : D → V) (μ : ℝ) (L₀ : D → V →L[ℝ] Rng) (x : D) : V →L[ℝ] Rng :=
  (L₀ x).comp (ContinuousLinearMap.adjoint
    (GlobalEmbedding.NormalPolar.actualPolarOperator
      (PolarGap.firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection
      (PolarGap.firstJetNormal (fderiv ℝ f x)).starProjection))

/-- The old and new subspaces in the read are those of the two actual graphs. -/
private theorem reader_absorbs_new (f u : D → V) (μ : ℝ) (L₀ : D → V →L[ℝ] Rng) (x : D)
    (hclose : ‖(PolarGap.firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection -
      (PolarGap.firstJetNormal (fderiv ℝ f x)).starProjection‖ < 1) :
    (terminalReader f u μ L₀ x).comp
      (PolarGap.firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection =
      terminalReader f u μ L₀ x := by
  let K := PolarGap.firstJetNormal (fderiv ℝ f x)
  let N' := PolarGap.firstJetNormal (fderiv ℝ (f + μ • u) x)
  let T := GlobalEmbedding.NormalPolar.actualPolarOperator N'.starProjection K.starProjection
  have hmem (z : V) : T z ∈ N' := by
    dsimp only [T]
    rw [← GlobalEmbedding.NormalPolar.actualNormalPolarEquiv_operator N' K hclose]
    exact ((GlobalEmbedding.NormalPolar.actualNormalPolarEquiv N' K hclose)
      (K.orthogonalProjectionOnto z)).property
  have hrange : N'.starProjection.comp T = T :=
    ContinuousLinearMap.ext (fun z => Submodule.starProjection_eq_self_iff.mpr (hmem z))
  have hself : ContinuousLinearMap.adjoint N'.starProjection = N'.starProjection :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection N')
  have hpull : (ContinuousLinearMap.adjoint T).comp N'.starProjection =
      ContinuousLinearMap.adjoint T := by
    calc
      _ = ContinuousLinearMap.adjoint (N'.starProjection.comp T) := by
        rw [ContinuousLinearMap.adjoint_comp, hself]
      _ = _ := by rw [hrange]
  apply ContinuousLinearMap.ext
  intro z
  exact congrArg (L₀ x) (congrArg (fun B : V →L[ℝ] V => B z) hpull)

/-- The small parameter is chosen before the actual update. Its rescaling
in the response theorem leaves the two first jets, hence the polar, unchanged. -/
theorem exists_reader_price (J : ℕ) (a M A : ℝ)
    (ha : 0 < a) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ η > (0:ℝ), ∃ D_C > (0:ℝ), ∀ μ : ℝ, 0 < μ → μ ≤ η →
    ∀ (O S : Set D), IsOpen O → S ⊆ O →
    ∀ (f u : D → V) (L₀ : D → V →L[ℝ] Rng),
    ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O →
    (∀ x ∈ O, ∀ v : D, a * ‖v‖ ≤ ‖fderiv ℝ f x v‖) →
    WeightedJetBound (J+1) nativeScale O (fderiv ℝ f) M →
    WeightedJetBound (J+1) nativeScale O (fderiv ℝ u) M →
    JetBudget J nativeScale O S L₀ A →
    (∀ x ∈ O, (L₀ x).comp (PolarGap.firstJetNormal (fderiv ℝ f x)).starProjection = L₀ x) →
    let L₁ := terminalReader f u μ L₀
    JetBudget J nativeScale O S (fun x => μ⁻¹ • (L₁ x - L₀ x)) D_C ∧
    JetBudget J nativeScale O S L₁ (A+D_C) ∧
    ∀ x ∈ O, (L₁ x).comp (PolarGap.firstJetNormal (fderiv ℝ (f+μ • u) x)).starProjection = L₁ x := by
  classical
  obtain ⟨K,hK,uniform⟩ :=
    CriticalEmbedding.ThirdBatch09.exists_weighted_frameResponse_jets
      (n := n) (N := N) J a M ha hM
  let η := min (1:ℝ) (a/(12*(M+1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos ha (by positivity))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηsmall : η*M ≤ a/12 := by
    have h := (le_div_iff₀ (show 0 < 12*(M+1) by positivity)).mp
      (show η ≤ a/(12*(M+1)) from min_le_right _ _)
    nlinarith
  let P := (2:ℝ)^J*A*(η⁻¹*K)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let D_C := 1+P
  have hD_C : 0 < D_C := by dsimp [D_C]; linarith
  refine ⟨η,hη,D_C,hD_C,?_⟩
  intro μ hμ hμη O S hO hSO f u L₀ hf hu hel hdf hdu hL₀ hn L₁
  let F := fderiv ℝ f
  let H := fderiv ℝ u
  let Hhat := η • H
  have hF : ContDiffOn ℝ ∞ F O := hf.fderiv_of_isOpen hO (by simp)
  have hH : ContDiffOn ℝ ∞ H O := hu.fderiv_of_isOpen hO (by simp)
  have hHhat : ContDiffOn ℝ ∞ Hhat O := hH.const_smul η
  have raw (x : D) (hx : x ∈ O) : ‖H x‖ ≤ M := by
    simpa only [one_pow, one_mul, norm_iteratedFDeriv_zero] using hdu.2 0 (Nat.zero_le _) x hx
  have small (x : D) (hx : x ∈ O) : ‖Hhat x‖ ≤ a/12 := by
    change ‖η • H x‖ ≤ a/12
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (raw x hx) hη.le).trans hηsmall
  have hhat : WeightedJetBound (J+1) nativeScale O Hhat M := by
    have scaled := JetBudget.const_smul hO Set.Subset.rfl η
      (show JetBudget (J+1) nativeScale O O H M from ⟨hH.of_le (by simp),hdu⟩)
    rw [abs_of_pos hη] at scaled
    exact (scaled.le ((mul_le_mul_of_nonneg_right hη₁ hM).trans_eq (one_mul M))).2
  let B := NormalResponse.frameResponse F H μ
  have bB : JetBudget J nativeScale O O B (η⁻¹*K) := by
    have use := uniform nativeScale (μ/η) (div_pos hμ hη)
      ((div_le_one₀ hη).mpr hμη) O hO F Hhat hF hHhat hel small hdf hhat
    have harg (x : D) : (μ/η) • Hhat x = μ • H x := by
      change (μ/η) • (η • H x) = μ • H x
      rw [smul_smul, div_mul_cancel₀ _ hη.ne']
    have hmult : η⁻¹*(μ/η)⁻¹ = μ⁻¹ := by field_simp [hμ.ne',hη.ne'] <;> ring
    have hid : B = η⁻¹ • NormalResponse.frameResponse F Hhat (μ/η) := by
      funext x
      change μ⁻¹ • UniformPolar.transportRemainder (F x, μ • H x) =
        η⁻¹ • ((μ/η)⁻¹ • UniformPolar.transportRemainder (F x,(μ/η) • Hhat x))
      rw [harg x, smul_smul, hmult]
    rw [hid]
    simpa only [abs_of_pos (inv_pos.mpr hη)] using JetBudget.const_smul hO Set.Subset.rfl η⁻¹ use
  let Ad : (V →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.adjoint
  have bAd : JetBudget J nativeScale O S (fun x => Ad (B x)) (η⁻¹*K) := by
    refine ⟨Ad.contDiff.comp_contDiffOn bB.1,bB.2.1,?_⟩
    intro j hj x hx
    change (nativeScale:ℝ)^j * ‖iteratedFDeriv ℝ j (Ad ∘ B) x‖ ≤ _
    rw [Ad.norm_iteratedFDeriv_comp_left B x j]
    exact bB.2.2 j hj x (hSO hx)
  let delta := fun x => μ⁻¹ • (L₁ x-L₀ x)
  have bdelta : JetBudget J nativeScale O S delta D_C := by
    have hproduct := JetBudget.bilinear hO hSO (ContinuousLinearMap.compL ℝ V V Rng)
      (ContinuousLinearMap.norm_compL_le ℝ V V Rng) hL₀ bAd
    apply JetBudget.le (b := D_C) (a := P) _ (by dsimp [D_C]; linarith)
    refine budget_eqOn hO hSO ?_ hproduct
    intro x hx
    let R := (PolarGap.firstJetNormal (F x)).starProjection
    let T := GlobalEmbedding.NormalPolar.actualPolarOperator
      (PolarGap.firstJetNormal (fderiv ℝ (f+μ • u) x)).starProjection R
    have self : Ad R = R := ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (isSelfAdjoint_starProjection (PolarGap.firstJetNormal (F x)))
    have hactual : B x = μ⁻¹ • (T-R) :=
      (NormalResponse.actualNormalResponse_eventuallyEq f u μ O hO x hx
        (hf.of_le (by simp)) (hu.of_le (by simp))).eq_of_nhds.symm
    have fix : (L₀ x).comp R = L₀ x := hn x hx
    change μ⁻¹ • ((L₀ x).comp (Ad T)-L₀ x) = (L₀ x).comp (Ad (B x))
    rw [hactual, map_smul, map_sub, self]
    apply ContinuousLinearMap.ext
    intro z
    have hfix := congrArg (fun L : V →L[ℝ] Rng => L z) fix
    change L₀ x (R z) = L₀ x z at hfix
    change μ⁻¹ • (L₀ x (Ad T z)-L₀ x z) = L₀ x (μ⁻¹ • (Ad T z-R z))
    rw [map_smul,map_sub,hfix]
  refine ⟨bdelta,?_,?_⟩
  · have scaled := JetBudget.const_smul hO hSO μ bdelta
    rw [abs_of_pos hμ] at scaled
    have bsum := JetBudget.add hO hSO hL₀ scaled
    have priced : JetBudget J nativeScale O S L₁ (A+μ*D_C) :=
      budget_eqOn hO hSO (g := L₀ + μ • delta) (by
        intro x _
        change L₁ x = L₀ x + μ • (μ⁻¹ • (L₁ x-L₀ x))
        rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
        abel) bsum
    have hcost : μ*D_C ≤ D_C := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hμη.trans hη₁) hD_C.le
    exact priced.le (by linarith only [hcost])
  · intro x hx
    apply reader_absorbs_new
    have fd : DifferentiableAt ℝ f x := (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have ud : DifferentiableAt ℝ u x := (hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_add fd (ud.const_smul μ), fderiv_const_smul ud]
    have hs : μ * ‖H x‖ ≤ a/12 := (mul_le_mul hμη (raw x hx) (norm_nonneg _) hη.le).trans hηsmall
    have hg := PolarGap.normal_projection_gap (F x) (H x) a μ ha hμ.le (hel x hx)
      (show μ * ‖H x‖ ≤ a/2 by linarith)
    have hmul : (a/12)*(3/a) = 1/4 := by field_simp [ha.ne'] <;> ring
    exact (hg.trans (mul_le_mul_of_nonneg_right hs (by positivity))).trans_lt (by rw [hmul]; norm_num)

/-- Read the complete old Hessian on the chosen terminal window. The bound
uses the old physical width for its inputs and the actual terminal width
in the exact rescaling of the position. -/
private theorem old_hessian_budget (J : ℕ) (O S Ω : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (hΩ : IsOpen Ω)
    (F f : D → V) (c : D) (s r : {z : ℝ // 0 < z}) (t M : ℝ)
    (hsr : (s:ℝ) ≤ r) (hrt : (s:ℝ)/(r:ℝ) ≤ t) (hM : 0 ≤ M)
    (hF : ContDiffOn ℝ ∞ F Ω) (hpoint : ∀ y ∈ O, c+(s:ℝ) • y ∈ Ω)
    (hj : ∀ j ≤ J+1, ∀ y ∈ O, (r:ℝ)^j *
      ‖iteratedFDeriv ℝ (j+1) F (c+(s:ℝ) • y)‖ ≤ M)
    (heq : Set.EqOn f (nativePosition F c s) O) :
    JetBudget J nativeScale O S (fderiv ℝ (fderiv ℝ f)) (M*t) := by
  let pt := fun y : D => c+(s:ℝ) • y
  let H := (r:ℝ) • (fderiv ℝ (fderiv ℝ F) ∘ pt)
  obtain ⟨_,hH,_,bH⟩ := NativeTangentialLeakageJets.old_physical_budgets
    J F c s r hsr O Ω hΩ M hM hF hpoint hj
  have b : JetBudget J nativeScale O S H M :=
    ⟨hH.of_le (by simp),bH.1, fun j h y hy => bH.2 j h y (hSO hy)⟩
  have scaled := JetBudget.const_smul hO hSO ((s:ℝ)/(r:ℝ)) b
  rw [abs_of_pos (div_pos s.property r.property)] at scaled
  have hid : Set.EqOn (fderiv ℝ (fderiv ℝ f)) (((s:ℝ)/(r:ℝ)) • H) O := by
    intro y hy
    have first : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ (nativePosition F c s) := by
      filter_upwards [hO.mem_nhds hy] with z hz
      exact (heq.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq
    rw [first.fderiv_eq]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [native_hessian_apply F c s y v w ((hF.contDiffAt
      (hΩ.mem_nhds (hpoint y hy))).of_le (by simp))]
    let value : V := fderiv ℝ (fderiv ℝ F) (c + (s:ℝ) • y) v w
    change (s:ℝ) • value = ((s:ℝ)/(r:ℝ)) • ((r:ℝ) • value)
    rw [smul_smul,div_mul_cancel₀ _ r.property.ne']
  apply (budget_eqOn hO hSO hid scaled).le
  exact (mul_le_mul_of_nonneg_right hrt hM).trans_eq (mul_comm t M)

/- In CriticalEmbedding.Installation.TerminalShapeBudget, after terminalReader.
Imports CriticalEmbedding.Installation.NativeShapePhysicalization. -/
open Filter Set Bundle Manifold GlobalEmbedding.Paper
open scoped Topology ContDiff

/-- Evaluate the two slots in the original chart of the very map produced by
the physical update. The native position of that map may have a different
centering constant. -/
def ReadsTrueShape (F f u : D → V) (c : D) (s : {t : ℝ // 0<t})
    (μ L : ℝ) (L₀ : D → V →L[ℝ] Rng) (O : Set D) : Prop :=
  ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M]
    (g : M → V) (hg : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ g)
    (e : OpenPartialHomeomorph M D), e ∈ IsManifold.maximalAtlas 𝓘(ℝ,D) ∞ M →
    ∀ (x : M), x ∈ e.source → ∀ (y : D), y ∈ O → c+(s:ℝ) • y = e x →
    g ∘ (e.symm : D → M) =ᶠ[𝓝 (e x)] NativeShapePhysicalization.physicalUpdate F u c s μ →
    ∀ v w : TangentSpace 𝓘(ℝ,D) x,
      μ⁻¹ • terminalReader f u μ L₀ y
        (fderiv ℝ (fderiv ℝ (f+μ • u)) y
          (mvfderiv 𝓘(ℝ,D) (e : M → D) x v) (mvfderiv 𝓘(ℝ,D) (e : M → D) x w)) =
      L⁻¹ • terminalReader f u μ L₀ y
        (trueSecondForm g hg x (symmetricSquareProduct (TangentSpace 𝓘(ℝ,D) x) v w) : V)

private theorem realizes_true_shape (F f u : D → V) (c : D) (s : {t : ℝ // 0<t})
    (μ L : ℝ) (L₀ : D → V →L[ℝ] Rng) (O : Set D) (hO : IsOpen O)
    (hL : 0<L) (hμ : μ=L*(s:ℝ)) (hold : Set.EqOn f (nativePosition F c s) O)
    (hnew : ∀ y ∈ O, (terminalReader f u μ L₀ y).comp
      (PolarGap.firstJetNormal (fderiv ℝ (f+μ • u) y)).starProjection =
        terminalReader f u μ L₀ y) :
    ReadsTrueShape F f u c s μ L L₀ O := by
  intro M _ _ _ _ g hg e he x hx y hy hxy hphysical v w
  let z := mvfderiv 𝓘(ℝ,D) (e : M → D) x v
  let z' := mvfderiv 𝓘(ℝ,D) (e : M → D) x w
  let Q := f+μ • u
  let B := fderiv ℝ (fderiv ℝ Q) y z z'
  let S := (trueSecondForm g hg x (symmetricSquareProduct (TangentSpace 𝓘(ℝ,D) x) v w) : V)
  let read := terminalReader f u μ L₀ y
  let pr := (PolarGap.firstJetNormal (fderiv ℝ Q y)).starProjection
  have old : (nativePosition F c s + μ • u) =ᶠ[𝓝 y] Q := by
    filter_upwards [hO.mem_nhds hy] with t ht
    change nativePosition F c s t + μ • u t = f t + μ • u t
    rw [hold ht]
  have jets := NativeShapePhysicalization.native_shape_germ
    (g ∘ (e.symm : D → M)) F u c s μ y (hxy ▸ hphysical)
  have first : fderiv ℝ (nativePosition (g ∘ (e.symm : D → M)) c s) y = fderiv ℝ Q y :=
    jets.1.trans old.fderiv_eq
  have second : fderiv ℝ (fderiv ℝ (nativePosition (g ∘ (e.symm : D → M)) c s)) y =
      fderiv ℝ (fderiv ℝ Q) y := jets.2.trans (old.fderiv (𝕜 := ℝ)).fderiv_eq
  have hphys := nativeProjectedHessian_chart_tangents g hg e he x hx c s y hxy v w
  have sameProjection : (PolarGap.firstJetNormal
      (fderiv ℝ (nativePosition (g ∘ (e.symm : D → M)) c s) y)).starProjection = pr :=
    congrArg (fun A : D →L[ℝ] V => (PolarGap.firstJetNormal A).starProjection) first
  unfold nativeProjectedHessian at hphys
  rw [sameProjection,second] at hphys
  change pr B = (s:ℝ) • S at hphys
  have hread : read (pr B) = read B :=
    congrArg (fun K : V →L[ℝ] Rng => K B) (hnew y hy)
  have value : read B = (s:ℝ) • read S :=
    hread.symm.trans ((congrArg read hphys).trans (map_smul read (s:ℝ) S))
  change μ⁻¹ • read B = L⁻¹ • read S
  rw [value, smul_smul, show μ⁻¹*(s:ℝ) = L⁻¹ from by
    rw [hμ]; field_simp [hL.ne',s.property.ne'] <;> ring]

/-- Buy an occurrence before its copy, its slow amplitude and its old width
are chosen. Both real quadratures use the same price. -/
private theorem buy_slots {Ev : Type*} (J : ℕ) (ψ : Ev → D → ℝ) (v : Ev → ℝ)
    (K Ω : Set D) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω) (hv : ∀ o, 0 ≤ v o) :
    ∃ p : Ev → ℝ, (∀ o, 0 < p o) ∧ ∀ (o : Ev) (a : D → ℝ) (sine : Bool)
      (Q : ℝ) (r : Scale) (c : D) (s : Scale) (O S : Set D),
      let pt := fun y : D => c+(s:ℝ) • y
      0 ≤ Q → (s:ℝ) ≤ 1 → (s:ℝ)/(r:ℝ) ≤ (1+Q)⁻¹ → IsOpen O → S ⊆ O →
      MapsTo pt O Ω → MapsTo pt S K → ContDiffOn ℝ (J+2 : ℕ) a Ω →
      (∀ x ∈ pt '' S, |a x| ≤ v o) →
      (∀ k : ℕ, 1 ≤ k → k ≤ J+2 → ∀ x ∈ pt '' S, (r:ℝ)^k*‖iteratedFDeriv ℝ k a x‖ ≤ Q) →
      JetBudget (J+2) nativeScale O S (fun y => a (pt y) *
        (if sine then Real.sin (nativePhase (ψ o) c s y)
         else Real.cos (nativePhase (ψ o) c s y))) (p o) := by
  classical
  have one (o : Ev) := ThirdBatch07.strong_coefficient_budget_consumer (n:=n) (J+1)
    ({()} : Finset Unit) (fun _ => ψ o) K Ω hK hΩ hKΩ (fun _ _ => hψ o)
    (fun _ => v o) (fun _ _ => hv o)
  choose p hp receipt using one
  refine ⟨p,hp,?_⟩
  intro o a sine Q r c s O S pt hQ hs hr hO hS hmap hobs ha hval hder
  obtain ⟨δ,_,hδ,_,use⟩ := receipt o (fun _ => Q) (fun _ _ => hQ)
  have hd : δ = (1+Q)⁻¹ := by simpa using hδ
  let angle : ℝ := if sine then -(Real.pi/2) else 0
  have row := use c s (fun _ => r) hs (fun _ _ => by simpa only [hd] using hr)
    O S (fun _ => a) (fun _ => angle) hO hS hmap hobs (fun _ _ => ha)
    (fun _ _ => hval) (fun _ _ => hder)
  cases sine <;> simpa [angle,pt,add_comm (-(Real.pi/2)),← sub_eq_add_neg,
    Real.cos_sub_pi_div_two] using row

private theorem budget_site {Ev : Type*} [Fintype Ev] [Fintype G] [Fintype κ]
    (plan : CopyPlan Ev κ G n) {J : ℕ} {O S : Set D} (hO : IsOpen O) (hS : S ⊆ O)
    (a car : Ev → D → ℝ) (pt : D → D) (price : Ev → ℝ) (j : κ)
    (hr : ∀ e : plan.Entry, JetBudget J nativeScale O S
      (fun y => plan.slowCharge a e (pt y)*car e.1 y) (price e.1)) :
    JetBudget J nativeScale O S (plan.donor a car pt j) (plan.donorPrice price j) := by
  classical
  let row (e : plan.Entry) (x : D) : ℝ := if plan.payName e=j then
    plan.slowCharge a e (pt x)*car e.1 x else 0
  let cost (e : plan.Entry) := if plan.payName e=j then price e.1 else 0
  have hrow (e : plan.Entry) : JetBudget J nativeScale O S (row e) (cost e) := by
    by_cases h : plan.payName e=j
    · simpa only [row,cost,if_pos h] using hr e
    · simp only [row,cost,if_neg h]
      exact ⟨contDiffOn_const,le_rfl,fun k _ x _ => by simp⟩
  exact shape_sum_price hO hS row cost hrow

private theorem budget_cap {Ev : Type*} [Fintype Ev] [Fintype G] [Fintype κ]
    (plan : CopyPlan Ev κ G n) (price : Ev → ℝ) (hp : ∀ o, 0 ≤ price o) :
    ∑ j : κ, plan.donorPrice price j ≤ ∑ o : Ev, ∑ _g : G, (5:ℝ)*price o := by
  classical
  have he : ∑ j : κ, plan.donorPrice price j = ∑ e : plan.Entry, price e.1 := by
    simp only [CopyPlan.donorPrice]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [he,Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro o _
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro g _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hc : (plan.scheme o g).count ≤ 5 := by cases plan.scheme o g <;> simp [Funding.count]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hp o)

structure ShapePrices where
  elliptic : ℝ
  elliptic_pos : 0 < elliptic
  firsts : ℝ≥0
  rawOld : ℝ≥0
  reader : ℝ≥0
  mainMask : ℝ≥0
  mainTransport : ℝ≥0
  mainAccel : ℝ≥0
  tangMask : ℝ≥0
  tangTransport : ℝ≥0
  tangAccel : ℝ≥0
  column : ℝ≥0
  oldRows : ℝ≥0

/-- These data are measured on one realized history. The physical old graph
may vary when the initial radius is varied. The H6 inputs are differences of
individual old row fields, before the terminal displacement is added. -/
structure ShapeInputs [Fintype ι] [Fintype κ] [Fintype G]
    (J : ℕ) (K Ω : Set D) (initial : MainPacket.Event ι d → ℝ) (p : ShapePrices)
    (w : Window Reg ι κ G n d N) (frame : OldFrame n N q) where
  valid : w.Valid (J+1) K Ω initial
  physicalOld : D → V
  previousWidth : Scale
  width_le_one : (previousWidth:ℝ) ≤ 1
  ratio : w.t = (w.scale:ℝ)/(previousWidth:ℝ)
  stageSlope : ℝ
  slope_eq : w.μ = stageSlope*(w.scale:ℝ)
  oldNative : Set.EqOn w.old (nativePosition physicalOld w.center w.scale) w.domain
  smoothOld : ContDiffOn ℝ ∞ physicalOld Ω
  physicalRows : ∀ j ≤ J+1, ∀ y ∈ w.domain,
    (previousWidth:ℝ)^j*‖iteratedFDeriv ℝ (j+1) physicalOld (w.point y)‖ ≤ p.rawOld
  nativeOldSmooth : ContDiffOn ℝ ∞ w.old w.domain
  displacementSmooth : ContDiffOn ℝ ∞ (w.μ⁻¹ • w.Z) w.domain
  lower : ∀ x ∈ w.domain, ∀ v : D, p.elliptic*‖v‖ ≤ ‖fderiv ℝ w.old x v‖
  firstOld : WeightedJetBound (J+1) nativeScale w.domain (fderiv ℝ w.old) p.firsts
  firstDisplacement : WeightedJetBound (J+1) nativeScale w.domain
    (fderiv ℝ (w.μ⁻¹ • w.Z)) p.firsts
  mainBound : ∀ i, w.mainPrices.mask i ≤ p.mainMask ∧
    w.mainPrices.transport i ≤ p.mainTransport ∧ w.mainPrices.accel i ≤ p.mainAccel
  tangentBound : ∀ i, w.tangentPrices.mask i ≤ p.tangMask ∧
    w.tangentPrices.transport i ≤ p.tangTransport ∧ w.tangentPrices.accel i ≤ p.tangAccel
  colBound : ∀ i, w.columnPrice i ≤ p.column
  frameImage : ∀ y ∈ w.domain, LinearMap.range (frame.frame y).toLinearMap =
    PolarGap.firstJetNormal (fderiv ℝ w.old y)
  cutoff_range : ∀ i y, y ∈ w.domain → frame.kind i = .ordinary →
    0 ≤ frame.cutoff i y ∧ frame.cutoff i y ≤ 1
  oldReading : JetBudget J nativeScale w.domain w.observations (frame.reader w.C) p.reader
  normalReading : ∀ y ∈ w.domain, ((frame.reader w.C y).comp
    (PolarGap.firstJetNormal (fderiv ℝ w.old y)).starProjection) = frame.reader w.C y
  payerIndex : κ → Fin q
  payerPlateau : ∀ j y, y ∈ w.domain ∩ tsupport (w.b j) →
    frame.kind (payerIndex j) = .ordinary ∧ frame.cutoff (payerIndex j) y = 1 ∧
      w.donorColumn j y = frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payerIndex j))
  payerFirst : ∀ j y, y ∈ w.domain ∩ tsupport (w.b j) →
    fderiv ℝ (frame.phase (payerIndex j)) (w.point y) = w.donorFirst j (w.point y)
  rowCost : Fin q → ℝ
  oldErrors : ∀ i, JetBudget J nativeScale w.domain w.observations
    (fun y => w.μ⁻¹ • readTensor (frame.rowReader w.C i y) (fderiv ℝ (fderiv ℝ w.old) y) -
      frame.rowModel w.C i w.point y) (w.eOld*rowCost i)
  rowCost_le : ∑ i, rowCost i ≤ p.oldRows

private theorem window_position_component_prices [Fintype ι] [Fintype κ] [Fintype G]
    (J : ℕ) (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : MainPacket.Event ι d → EuclideanSpace ℝ (Fin n) → ℝ)
    (initial : MainPacket.Event ι d → ℝ) (K Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω)
    (hi : ∀ o, 0 ≤ initial o) :
    ∃ cap ≥ (0:ℝ), ∀ (mainMask mainTransport mainAccel tangMask tangTransport tangAccel column : ℝ≥0),
    ∃ Hmain > (0:ℝ), ∃ Htan > (0:ℝ), ∀ w : Window Reg ι κ G n d N,
      w.main.phase = φ → w.main.eventPhase = ψ → (w.scale:ℝ) ≤ w.t → w.Valid (J+1) K Ω initial →
      (∀ i, w.mainPrices.mask i ≤ mainMask ∧ w.mainPrices.transport i ≤ mainTransport ∧
        w.mainPrices.accel i ≤ mainAccel) →
      (∀ i, w.tangentPrices.mask i ≤ tangMask ∧ w.tangentPrices.transport i ≤ tangTransport ∧
        w.tangentPrices.accel i ≤ tangAccel) →
      (∀ i, w.columnPrice i ≤ column) →
      ∀ k : ℕ, k ≤ J+2 →
      JetBudget k nativeScale w.domain w.observations (w.main.position w.center w.scale) Hmain ∧
      JetBudget k nativeScale w.domain w.observations (packetPosition Finset.univ w.b w.donorColumn)
        ((2:ℝ)^k*cap*(1+(column:ℝ))) ∧
      JetBudget k nativeScale w.domain w.observations (w.tangent.position w.center w.scale) Htan := by
  classical
  obtain ⟨price,hprice,buy⟩ := buy_slots J ψ initial K Ω hK hΩ hKΩ hψ hi
  let cap := ∑ o : MainPacket.Event ι d, ∑ _g : G, (5:ℝ)*price o
  have hcap : 0 ≤ cap := Finset.sum_nonneg fun o _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (hprice o).le
  refine ⟨cap,hcap,?_⟩
  intro mainMask mainTransport mainAccel tangMask tangTransport tangAccel column
  obtain ⟨Hm,hm,main⟩ := packet_hessian_and_position_prices (pD:=N) (pF:=d)
    (pReg:=Reg) J φ K Ω hK hΩ hKΩ hφ mainMask mainTransport mainAccel
    mainMask.coe_nonneg mainTransport.coe_nonneg mainAccel.coe_nonneg
  obtain ⟨Ht,ht,tan⟩ := packet_hessian_and_position_prices (pD:=N) (pF:=n)
    (pReg:=Reg) J ψ K Ω hK hΩ hKΩ hψ tangMask tangTransport tangAccel
    tangMask.coe_nonneg tangTransport.coe_nonneg tangAccel.coe_nonneg
  refine ⟨Hm,hm,Ht,ht,?_⟩
  intro w ph pe hs_t v mainBound tangBound colBound k hk
  let O := w.domain
  let S := w.observations
  let B := w.plan.donorPrice price
  let Wcol := 1+(column:ℝ)
  have hW : 0 ≤ Wcol := add_nonneg zero_le_one column.coe_nonneg
  have lower (Y : Type 0) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : EuclideanSpace ℝ (Fin n) → Y) (L : ℝ)
      (b : JetBudget (J+2) nativeScale w.domain w.observations f L) :
      JetBudget k nativeScale w.domain w.observations f L :=
    ⟨b.1.of_le (by exact_mod_cast (show k ≤ J+2 from hk)), b.2.1,
      fun j hj x hx => b.2.2 j (by omega) x hx⟩
  have mpos := main w.main w.mainPrices w.center w.scale O S w.t
    ph v.openDomain v.observed v.material v.compactMaterial hs_t v.t_nonneg v.t_le v.regularMain mainBound
  have tp : w.tangent.phase = ψ := pe
  have tpos := tan w.tangent w.tangentPrices w.center w.scale O S w.t
    tp v.openDomain v.observed v.material v.compactMaterial hs_t v.t_nonneg v.t_le v.regularTangent tangBound
  refine ⟨lower (EuclideanSpace ℝ (Fin N)) (w.main.position w.center w.scale) Hm mpos.2.2.2,
    ?_, lower (EuclideanSpace ℝ (Fin N)) (w.tangent.position w.center w.scale) Ht tpos.2.2.2⟩
  have donor (j : κ) : JetBudget (J+2) nativeScale O S (w.b j) (B j) := by
    apply budget_site w.plan v.openDomain v.observed (w.main.amplitude w.receiverSize)
      (fun o => w.main.carrier o w.center w.scale) w.point price j
    intro e
    have slot := buy e.1 (w.plan.slowCharge (w.main.amplitude w.receiverSize) e)
      (MainPacket.eventSine e.1) (w.amplitudePrice e) (w.amplitudeWidth e)
      w.center w.scale O S (v.positiveAmplitudePrice e) v.scale_le (v.amplitudeRatio e)
      v.openDomain v.observed v.material v.compactMaterial (v.regularAmplitude e)
      (v.boundedAmplitude e) (v.slowAmplitude e)
    rw [← pe] at slot
    exact slot
  have col (j : κ) : JetBudget k nativeScale O S (w.donorColumn j) Wcol := by
    refine ⟨(v.regularDonor j).of_le (by exact_mod_cast (show k ≤ J+1+1 by omega)),hW,?_⟩
    intro i hi x hx
    cases i with
    | zero =>
      simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact (v.donorUnit j x hx).trans (le_add_of_nonneg_right column.coe_nonneg)
    | succ i =>
      have bound := (v.slowColumn j).2 i (by omega) x hx
      have comp := mul_le_of_le_one_left (v.nonnegColumn j) v.t_le
      have cost : w.t*w.columnPrice j ≤ Wcol :=
        comp.trans ((colBound j).trans (le_add_of_nonneg_left zero_le_one))
      simpa only [nativeScale,one_pow,one_mul] using bound.trans cost
  have term (j : κ) := JetBudget.smul v.openDomain v.observed (lower ℝ (w.b j) (B j) (donor j)) (col j)
  have packet : JetBudget k nativeScale O S (packetPosition Finset.univ w.b w.donorColumn)
      (∑ j : κ, (2:ℝ)^k*B j*Wcol) :=
    shape_sum_price v.openDomain v.observed (fun j y => w.b j y • w.donorColumn j y)
      (fun j => (2:ℝ)^k*B j*Wcol) term
  apply packet.le
  calc
    (∑ j : κ, (2:ℝ)^k*B j*Wcol) = (∑ j : κ, B j)*((2:ℝ)^k*Wcol) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ cap*((2:ℝ)^k*Wcol) := mul_le_mul_of_nonneg_right
      (budget_cap w.plan price fun o => (hprice o).le) (mul_nonneg (pow_nonneg (by norm_num) k) hW)
    _ = (2:ℝ)^k*cap*(1+(column:ℝ)) := by dsimp only [Wcol]; ring


/-- A cap on the finite occurrence inventory precedes the choice of the
shape prices. Those history-wide prices then buy first jets of each of the
three actual terminal positions, before the choice of window and width. -/
theorem exists_window_low_order_position_prices [Fintype ι] [Fintype κ] [Fintype G]
    (J : ℕ) (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : MainPacket.Event ι d → EuclideanSpace ℝ (Fin n) → ℝ)
    (initial : MainPacket.Event ι d → ℝ) (K Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω)
    (hi : ∀ o, 0 ≤ initial o) :
    ∃ cap ≥ (0:ℝ), ∀ p : ShapePrices, ∃ Hmain > (0:ℝ), ∃ Htan > (0:ℝ),
    ∀ (w : Window Reg ι κ G n d N) (frame : OldFrame n N q),
      w.main.phase = φ → w.main.eventPhase = ψ → ShapeInputs J K Ω initial p w frame →
      JetBudget 1 nativeScale w.domain w.observations (w.main.position w.center w.scale) Hmain ∧
      JetBudget 1 nativeScale w.domain w.observations (packetPosition Finset.univ w.b w.donorColumn)
        (2*cap*(1+(p.column:ℝ))) ∧
      JetBudget 1 nativeScale w.domain w.observations (w.tangent.position w.center w.scale) Htan := by
  obtain ⟨cap,hcap,choosePrices⟩ := window_position_component_prices (Reg:=Reg) (κ:=κ) (G:=G)
    (N:=N) J φ ψ initial K Ω hK hΩ hKΩ hφ hψ hi
  refine ⟨cap,hcap,?_⟩
  intro p
  obtain ⟨Hm,hm,Ht,ht,pay⟩ := choosePrices p.mainMask p.mainTransport p.mainAccel
    p.tangMask p.tangTransport p.tangAccel p.column
  refine ⟨Hm,hm,Ht,ht,?_⟩
  intro w frame ph pe h
  have hs_t : (w.scale:ℝ) ≤ w.t := by
    rw [h.ratio]
    exact (le_div_iff₀ h.previousWidth.property).mpr
      (mul_le_of_le_one_right w.scale.property.le h.width_le_one)
  simpa only [pow_one] using pay w ph pe hs_t h.valid h.mainBound h.tangentBound h.colBound
    1 (by omega)

/-- The divided displacement and its first derivative use one price on the whole
open window. The enlarged observation set carries the same material and displacement. -/
theorem exists_window_divided_displacement_first_price [Fintype ι] [Fintype κ] [Fintype G]
    (J : ℕ) (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : MainPacket.Event ι d → EuclideanSpace ℝ (Fin n) → ℝ)
    (initial : MainPacket.Event ι d → ℝ) (K Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω)
    (hi : ∀ o, 0 ≤ initial o)
    (mainMask mainTransport mainAccel tangMask tangTransport tangAccel column : ℝ≥0) :
    ∃ H > (0:ℝ), ∀ w : Window Reg ι κ G n d N,
      let wAll : Window Reg ι κ G n d N := { w with observations := w.domain }
      w.main.phase = φ → w.main.eventPhase = ψ → (w.scale:ℝ) ≤ w.t →
      wAll.Valid (J+1) K Ω initial →
      (∀ i, w.mainPrices.mask i ≤ mainMask ∧ w.mainPrices.transport i ≤ mainTransport ∧
        w.mainPrices.accel i ≤ mainAccel) →
      (∀ i, w.tangentPrices.mask i ≤ tangMask ∧ w.tangentPrices.transport i ≤ tangTransport ∧
        w.tangentPrices.accel i ≤ tangAccel) →
      (∀ i, w.columnPrice i ≤ column) →
      JetBudget (J+2) nativeScale w.domain w.domain (w.μ⁻¹ • w.Z) H ∧
      WeightedJetBound (J+1) nativeScale w.domain (fderiv ℝ (w.μ⁻¹ • w.Z)) H := by
  obtain ⟨cap,hcap,choosePrices⟩ := window_position_component_prices (Reg:=Reg) (κ:=κ) (G:=G)
    (N:=N) J φ ψ initial K Ω hK hΩ hKΩ hφ hψ hi
  obtain ⟨Hm,hm,Ht,ht,pay⟩ := choosePrices mainMask mainTransport mainAccel
    tangMask tangTransport tangAccel column
  let Hd := (2:ℝ)^(J+2)*cap*(1+(column:ℝ))
  have hd : 0 ≤ Hd := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hcap)
    (add_nonneg zero_le_one column.coe_nonneg)
  refine ⟨Hm+Hd+Ht, add_pos (add_pos_of_pos_of_nonneg hm hd) ht, ?_⟩
  intro w wAll ph pe hs_t v mainBound tangBound colBound
  obtain ⟨main,donor,tan⟩ := pay wAll ph pe hs_t v mainBound tangBound colBound (J+2) le_rfl
  have sameZ : wAll.Z = w.Z := rfl
  have split : wAll.μ⁻¹ • wAll.Z = wAll.main.position wAll.center wAll.scale +
      (2*wAll.C)⁻¹ • packetPosition Finset.univ wAll.b wAll.donorColumn +
      wAll.μ • wAll.tangent.position wAll.center wAll.scale := by
    change wAll.μ⁻¹ • (wAll.μ • _ + (wAll.μ/(2*wAll.C)) • _ + wAll.μ^2 • _) = _
    rw [smul_add, smul_add, smul_smul, inv_mul_cancel₀ v.μ_pos.ne', one_smul,
      smul_smul, smul_smul, show wAll.μ⁻¹*(wAll.μ/(2*wAll.C)) = (2*wAll.C)⁻¹ by
        rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ v.μ_pos.ne', one_mul],
      show wAll.μ⁻¹*wAll.μ^2 = wAll.μ by field_simp [v.μ_pos.ne']]
  have complete : JetBudget (J+2) nativeScale wAll.domain wAll.observations
      (wAll.μ⁻¹ • wAll.Z) (Hm+Hd+Ht) := by
    rw [split]
    apply (JetBudget.add v.openDomain v.observed
      (JetBudget.add v.openDomain v.observed main
        (JetBudget.const_smul v.openDomain v.observed (2*wAll.C)⁻¹ donor))
      (JetBudget.const_smul v.openDomain v.observed wAll.μ tan)).le
    change Hm + |(2*wAll.C)⁻¹| * Hd + |wAll.μ| * Ht ≤ Hm+Hd+Ht
    have hc : 0 < 2*wAll.C := by linarith only [v.C_ge]
    have hinv : (2*wAll.C)⁻¹ ≤ 1 := (inv_le_one₀ hc).mpr (by linarith only [v.C_ge])
    rw [abs_of_nonneg (inv_nonneg.mpr hc.le), abs_of_pos v.μ_pos]
    exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left hd hinv))
      (mul_le_of_le_one_left ht.le v.μ_le)
  rw [sameZ] at complete
  have position : JetBudget (J+2) nativeScale w.domain w.domain (w.μ⁻¹ • w.Z) (Hm+Hd+Ht) :=
    complete
  refine ⟨position, position.2.1, ?_⟩
  intro i hi x hx
  simpa only [nativeScale, one_pow, one_mul, norm_iteratedFDeriv_fderiv] using
    position.2.2 (i+1) (by omega) x hx

private theorem reader_on_payer [Fintype ι] [Fintype κ] [Fintype G]
    {J : ℕ} {K Ω : Set D} {initial : MainPacket.Event ι d → ℝ} {p : ShapePrices}
    {w : Window Reg ι κ G n d N} {frame : OldFrame n N q}
    (h : ShapeInputs J K Ω initial p w frame) (j : κ) (y : D)
    (hy : y ∈ w.domain ∩ tsupport (w.b j)) :
    frame.reader w.C y (w.donorColumn j y) =
      w.C⁻¹ • EuclideanSpace.basisFun (Fin q) ℝ (h.payerIndex j) := by
  classical
  obtain ⟨kind,cutoff,row⟩ := h.payerPlateau j y hy
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  let k := h.payerIndex j
  have gain : frame.gain w.C k y = w.C⁻¹ := by
    simp [OldFrame.gain,k,kind,cutoff,one_div]
  rw [row]
  change (∑ i : Fin q, frame.rowReader w.C i y) (frame.frame y (e k)) = _
  rw [ContinuousLinearMap.sum_apply,Finset.sum_eq_single k]
  · change inner ℝ (frame.frame y (e k)) (frame.frame y (e k)) •
      (frame.gain w.C k y • e k) = _
    rw [(frame.frame y).inner_map_map, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow,one_smul,gain]
  · intro i _ hik
    change inner ℝ (frame.frame y (e i)) (frame.frame y (e k)) •
      (frame.gain w.C i y • e i) = (0 : Rng)
    rw [(frame.frame y).inner_map_map, e.orthonormal.inner_eq_zero hik,zero_smul]
  · simp

/-- The analytic price before replacing the individual terms by the
uniform constants of the old history. -/
private theorem assembled_shape [Fintype ι] [Fintype κ] [Fintype G]
    {J : ℕ} {K Ω : Set D} {initial : MainPacket.Event ι d → ℝ} {p : ShapePrices}
    (w : Window Reg ι κ G n d N) (frame : OldFrame n N q)
    (hist : ShapeInputs J K Ω initial p w frame)
    (L₁ : D → V →L[ℝ] Rng) (B : κ → ℝ) (E M Y Dcost : ℝ)
    (hΔ : JetBudget J nativeScale w.domain w.observations
      (fun y => w.μ⁻¹ • (L₁ y-frame.reader w.C y)) Dcost)
    (hL₁ : JetBudget J nativeScale w.domain w.observations L₁ (p.reader+Dcost))
    (hold : JetBudget J nativeScale w.domain w.observations (fderiv ℝ (fderiv ℝ w.old)) (p.rawOld*w.t))
    (hmain : JetBudget J nativeScale w.domain w.observations
      (fun y => fderiv ℝ (fderiv ℝ (w.main.position w.center w.scale)) y -
        packetAcceleration w.main w.center w.scale y) (E*w.t))
    (hmainBound : JetBudget J nativeScale w.domain w.observations
      (fderiv ℝ (fderiv ℝ (w.main.position w.center w.scale))) M)
    (hY : JetBudget J nativeScale w.domain w.observations
      (fderiv ℝ (fderiv ℝ (w.tangent.position w.center w.scale))) Y)
    (hmreg : ContDiffOn ℝ (J+2 : ℕ) (w.main.position w.center w.scale) w.domain)
    (hyreg : ContDiffOn ℝ (J+2 : ℕ) (w.tangent.position w.center w.scale) w.domain)
    (hb : ∀ j, JetBudget (J+2) nativeScale w.domain w.observations (w.b j) (B j)) :
    let H := (2:ℝ)^J
    let charge (j : κ) := B j/(2*w.C ^ 2) + 3*H^2*p.reader*B j*(w.t*p.column)/(2*w.C) +
      4*w.μ*H^2*Dcost*B j*max 1 (w.t*p.column)/(2*w.C)
    JetBudget J nativeScale w.domain w.observations
      (fun y => w.μ⁻¹ • readTensor (L₁ y) (fderiv ℝ (fderiv ℝ (w.old+w.Z)) y) -
        (frame.model w.C w.point y +
          readTensor (frame.reader w.C y) (packetAcceleration w.main w.center w.scale y)))
      (w.eOld*p.oldRows + H*Dcost*(p.rawOld*w.t) + H*p.reader*(E*w.t) +
        w.μ*(H*Dcost*M) + (∑ j, charge j) + w.μ*(H*(p.reader+Dcost)*Y)) := by
  classical
  intro H charge
  let O := w.domain
  let S := w.observations
  let P := w.old
  let Nrm := w.main.position w.center w.scale
  let Tan := w.tangent.position w.center w.scale
  let U := w.donorColumn
  let μ := w.μ
  let C := w.C
  let L₀ := frame.reader C
  let Δ := fun y => μ⁻¹ • (L₁ y - L₀ y)
  let rad := packetAcceleration w.main w.center w.scale
  let hp (f : D → V) := fderiv ℝ (fderiv ℝ f)
  let z := fun j : κ => DonorJets.position (U j) (w.b j) μ C
  let er (i : Fin q) (y : D) := μ⁻¹ • readTensor (frame.rowReader C i y) (hp P y) -
    frame.rowModel C i w.point y
  let h := hist.valid
  have hμ : 0 < μ := h.μ_pos
  have hC : 0 < C := zero_lt_one.trans_le h.C_ge
  have ho : IsOpen O := h.openDomain
  have hs : S ⊆ O := h.observed
  have oldRows := shape_sum_price ho hs er (fun i => w.eOld*hist.rowCost i) hist.oldErrors
  have so : Set.EqOn (fun y => μ⁻¹ • readTensor (L₀ y) (hp P y) - frame.model C w.point y)
      (fun y => ∑ i, er i y) O := by
    intro y _
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro x
    change μ⁻¹ • ((∑ i, frame.rowReader C i y) (hp P y v x)) -
      (∑ i, frame.rowModel C i w.point y) v x = (∑ i, er i y) v x
    simp only [ContinuousLinearMap.sum_apply, Finset.smul_sum, er,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, readTensor,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,Finset.sum_sub_distrib]
  have bo : JetBudget J nativeScale O S
      (fun y => μ⁻¹ • readTensor (L₀ y) (hp P y) - frame.model C w.point y) (w.eOld*p.oldRows) := by
    apply (budget_eqOn ho hs so oldRows).le
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hist.rowCost_le h.oldError_nonneg
  have leak := read_price ho hs hΔ hold
  have small := read_price ho hs hist.oldReading hmain
  have tilt := JetBudget.const_smul ho hs μ (read_price ho hs hΔ hmainBound)
  have tangent := JetBudget.const_smul ho hs μ (read_price ho hs hL₁ hY)
  rw [abs_of_pos hμ] at tilt tangent
  have bz (j : κ) : JetBudget J nativeScale O S
      (fun y => μ⁻¹ • readTensor (L₁ y) (hp (z j) y)) (charge j) := by
    let e := EuclideanSpace.basisFun (Fin q) ℝ
    have col := h.slowColumn j
    have less := mul_le_mul_of_nonneg_left (hist.colBound j) h.t_nonneg
    have paid : positiveJets (J+1) S (U j) (w.t*p.column) :=
      ⟨col.1.trans less,fun k hk y hy => (col.2 k hk y hy).trans less⟩
    have got := ThirdBatch07.strong_donor_hessian_terminal_jets J O S ho hs μ C w.t p.reader
      (B j) p.column 1 Dcost hμ hC (w.b j) (U j) L₀ L₁ (e (hist.payerIndex j))
      (hb j) (h.regularDonor j) paid hist.oldReading (reader_on_payer hist j)
      (h.donorUnit j) hΔ
    dsimp only [charge,H,z,hp,readTensor,O,S,C,μ] at got ⊢
    simp only [e.norm_eq_one,mul_one] at got
    exact got
  have strong := shape_sum_price ho hs
    (fun j y => μ⁻¹ • readTensor (L₁ y) (hp (z j) y)) charge bz
  have mix := JetBudget.add ho hs (JetBudget.add ho hs (JetBudget.add ho hs
    (JetBudget.add ho hs (JetBudget.add ho hs bo leak) small) tilt) strong) tangent
  apply budget_eqOn ho hs _ mix
  intro y hy
  have nreg : ContDiffOn ℝ 2 Nrm O := hmreg.of_le (by exact_mod_cast (by omega : 2 ≤ J+2))
  have treg : ContDiffOn ℝ 2 Tan O := hyreg.of_le (by exact_mod_cast (by omega : 2 ≤ J+2))
  have preg : ContDiffOn ℝ 2 P O := hist.nativeOldSmooth.of_le (by simp)
  have zreg (j : κ) : ContDiffOn ℝ 2 (z j) O :=
    (ContDiffOn.smul (contDiffOn_const.mul (hb j).1) (h.regularDonor j)).of_le
      (by exact_mod_cast (by omega : 2 ≤ J+2))
  let sumZ := fun x => ∑ j : κ, z j x
  have sumReg : ContDiffOn ℝ 2 sumZ O := ContDiffOn.sum (fun j _ => zreg j)
  have zs : P+w.Z = (P + μ • Nrm + sumZ) + μ^2 • Tan := by
    have eq : (μ/(2*C)) • packetPosition Finset.univ w.b U = sumZ := by
      funext x
      change (μ/(2*C)) • (∑ j, w.b j x • U j x) = ∑ j, ((μ/(2*C))*w.b j x) • U j x
      simp only [Finset.smul_sum,smul_smul]
    change P + (μ • Nrm + (μ/(2*C)) • packetPosition Finset.univ w.b U + μ^2 • Tan) = _
    rw [eq]
    abel
  have hscale (k : ℝ) (f : D → V) : hp (k • f) = k • hp f := by
    dsimp only [hp]
    rw [fderiv_const_smul_field, fderiv_const_smul_field]
  have dh : hp (P+w.Z) y = hp P y + μ • hp Nrm y + (∑ j, hp (z j) y) + μ^2 • hp Tan y := by
    rw [zs]
    change fderiv ℝ (fderiv ℝ ((P + μ • Nrm + sumZ) + μ^2 • Tan)) y = _
    rw [hessian_add_on (f:=P + μ • Nrm + sumZ) (g:=μ^2 • Tan) ho
          ((preg.add (nreg.const_smul μ)).add sumReg) (treg.const_smul (μ^2)) hy,
        hessian_add_on (f:=P + μ • Nrm) (g:=sumZ) ho (preg.add (nreg.const_smul μ)) sumReg hy,
        hessian_add_on (f:=P) (g:=μ • Nrm) ho preg (nreg.const_smul μ) hy]
    have sumH : fderiv ℝ (fderiv ℝ sumZ) y = ∑ j, hp (z j) y :=
      shape_sum_hessian ho (z : κ → D → V) zreg hy
    rw [sumH]
    change hp P y + hp (μ • Nrm) y + (∑ j, hp (z j) y) + hp (μ^2 • Tan) y = _
    simp only [hscale,Pi.smul_apply]
  have diff_apply (u : V) : Δ y u = μ⁻¹ • (L₁ y u - L₀ y u) := rfl
  have fac : μ⁻¹ * μ^2 = μ := by field_simp [hμ.ne'] <;> ring
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro x
  change μ⁻¹ • L₁ y (hp (P+w.Z) y v x) -
    (frame.model C w.point y v x + L₀ y (rad y v x)) =
    (μ⁻¹ • L₀ y (hp P y v x) - frame.model C w.point y v x) + Δ y (hp P y v x) +
    L₀ y ((hp Nrm y-rad y) v x) + μ • Δ y (hp Nrm y v x) +
    (∑ j, μ⁻¹ • readTensor (L₁ y) (hp (z j) y)) v x + μ • L₁ y (hp Tan y v x)
  rw [dh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply,readTensor,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    diff_apply,map_add,map_sub,map_smul,map_sum,smul_add,smul_sub,Finset.smul_sum,smul_smul,
    inv_mul_cancel₀ hμ.ne',mul_inv_cancel₀ hμ.ne',fac,one_smul]
  abel

private def slopeCost (p : ShapePrices) (J : ℕ) (C cap D_C M : ℝ) : ℝ :=
  let H := (2:ℝ)^J
  H*D_C*p.rawOld + H*p.reader*M + 3*H^2*p.reader*p.column*cap/(2*C)

private def amplitudeCost (p : ShapePrices) (J : ℕ) (C cap D_C M Y : ℝ) : ℝ :=
  let H := (2:ℝ)^J
  H*D_C*M + H*(p.reader+D_C)*Y + 4*H^2*D_C*max 1 (p.column:ℝ)*cap/(2*C)

private theorem price_le [Fintype κ] (J : ℕ) (p : ShapePrices) (C cap D_C M Y : ℝ)
    (hC : 0 < C) (hcap : 0 ≤ cap) (hD : 0 ≤ D_C) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (t μ e : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hμ : 0 ≤ μ) (he : 0 ≤ e)
    (B : κ → ℝ) (hB : ∀ j, 0 ≤ B j) (hSum : ∑ j, B j ≤ cap) :
    let H := (2:ℝ)^J
    let charge (j : κ) := B j/(2*C ^ 2) + 3*H^2*p.reader*B j*(t*p.column)/(2*C) +
      4*μ*H^2*D_C*B j*max 1 (t*p.column)/(2*C)
    e*p.oldRows + H*D_C*(p.rawOld*t) + H*p.reader*(M*t) + μ*(H*D_C*M) +
      (∑ j, charge j) + μ*(H*(p.reader+D_C)*Y) ≤
        (1+cap/2)/C ^ 2 +
        (1+p.oldRows+slopeCost p J C cap D_C M+amplitudeCost p J C cap D_C M Y)*(e+t+μ) := by
  classical
  intro H charge
  let u := 3*H^2*p.reader*(p.column:ℝ)/(2*C)
  let v := 4*H^2*D_C*max 1 (p.column:ℝ)/(2*C)
  let a := 1/(2*C ^ 2)+u*t+v*μ
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc (j : κ) : charge j ≤ B j*a := by
    have hmax : max 1 (t*p.column) ≤ max 1 (p.column:ℝ) :=
      max_le_max le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 p.column.coe_nonneg)
    calc
      charge j ≤ B j/(2*C ^ 2)+3*H^2*p.reader*B j*(t*p.column)/(2*C)+
          4*μ*H^2*D_C*B j*max 1 (p.column:ℝ)/(2*C) := by
        dsimp only [charge]
        apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hBj := hB j
        exact mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = B j*a := by dsimp only [a,u,v]; ring
  have hcs : ∑ j, charge j ≤ cap*a := (Finset.sum_le_sum (fun j _ => hc j)).trans
    (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hSum ha)
  let F := slopeCost p J C cap D_C M
  let G := amplitudeCost p J C cap D_C M Y
  let L := 1 + (p.oldRows:ℝ) + F + G
  have hF : 0 ≤ F := by dsimp [F,slopeCost]; positivity
  have hG : 0 ≤ G := by dsimp [G,amplitudeCost]; positivity
  have e_le : (p.oldRows:ℝ) ≤ L := by dsimp [L]; linarith
  have t_le : F ≤ L := by dsimp [L]; linarith [p.oldRows.coe_nonneg]
  have m_le : G ≤ L := by dsimp [L]; linarith [p.oldRows.coe_nonneg]
  calc
    _ ≤ e*p.oldRows + H*D_C*(p.rawOld*t) + H*p.reader*(M*t) + μ*(H*D_C*M) +
          cap*a + μ*(H*(p.reader+D_C)*Y) := by linarith only [hcs]
    _ = (cap/2)/C ^ 2 + p.oldRows*e + F*t + G*μ := by
        dsimp only [a,u,v,F,G,slopeCost,amplitudeCost,H]; ring
    _ ≤ (1+cap/2)/C ^ 2 + L*e + L*t + L*μ := by
        have h0 : (cap/2)/C ^ 2 ≤ (1+cap/2)/C ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        exact add_le_add (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_right e_le he))
          (mul_le_mul_of_nonneg_right t_le ht)) (mul_le_mul_of_nonneg_right m_le hμ)
    _ = _ := by dsimp only [L,F,G]; ring

/-- The field is the divided Hessian of the complete graph, read in its new
normal frame. The old row model and the instantaneous terminal accelerations
are both read in the reference frame. -/
def shapeResidual [Fintype ι] [Fintype κ] [Fintype G] (w : Window Reg ι κ G n d N)
    (f : OldFrame n N q) (y : D) : HessR :=
  let L₀ := f.reader w.C
  let L₁ := terminalReader w.old (w.μ⁻¹ • w.Z) w.μ L₀
  w.μ⁻¹ • readTensor (L₁ y) (fderiv ℝ (fderiv ℝ (w.old+w.Z)) y) -
    (f.model w.C w.point y + readTensor (L₀ y) (packetAcceleration w.main w.center w.scale y))

namespace InstalledPacket
open TerminalMetricBudget.InstalledPacket

variable {Ord Res Ax Mode Site : Type*} [Fintype Reg] [Fintype κ] [Fintype G]
variable {Fib : E n → Type*} [∀ x, NormedAddCommGroup (Fib x)]
  [∀ x, InnerProductSpace ℝ (Fib x)] [∀ x, CompleteSpace (Fib x)]

/-- The leading price is fixed before the held strength. The old history
then fixes the response radius and the remaining price for every compatible
terminal realization. The physical equality uses the same final width and
the same perturbation as the quantitative tensor bound. -/
theorem exists_four_part_terminal_shape_budget_with_reader
    (J : ℕ) (T : TerminalFourierData Reg Res Mode D Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (initial : MainPacket.Event (Label data) (criticalDim n) → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T data i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T data e) Ω) (hi : ∀ e, 0 ≤ initial e) :
    ∃ K₀ > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ history : ShapePrices, ∃ η > (0:ℝ), ∃ K_C > (0:ℝ), ∃ readerPrice > (0:ℝ),
    ∀ (w : Window Reg (Label data) κ G n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : D) → Fin 2 → Fib x) (Q : (x : D) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → D → E (criticalDim n)) (ρ : Ax → D → ℝ) (phase : Ax → D → ℝ),
    let Tact := {T with cosAccel := a, sinAccel := b}
    T.PreservesEnergy a b → w.main = packet Tact data Q axis →
    w.receiverSize = receivingScale data axis ρ →
    w.receiverFirst = receivingFirst data (fun i => fderiv ℝ (phase i)) →
    w.C = C → w.μ = A*data.terminalRatio → w.μ ≤ η →
    (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
    ∀ h : ShapeInputs J K Ω initial history w frame,
      JetBudget J nativeScale w.domain w.observations
        (terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader w.C)) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w frame)
        (K₀/C ^ 2 + K_C*(w.eOld+w.t+w.μ)) ∧
      (∀ y ∈ w.domain, ∀ v z : D, packetAcceleration w.main w.center w.scale y v z =
        installedAcceleration Tact data Q axis w.center w.scale y v z) ∧
      (∀ y ∈ w.domain, (terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y).comp
        (PolarGap.firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection =
          terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y) ∧
      (∀ (i : Fin q) (L : ℝ), JetBudget J nativeScale w.domain w.observations (frame.cutoff i) L →
        JetBudget J nativeScale w.domain w.observations
          (fun y => frame.gain C i y - frame.limitingGain i y) (L/C)) ∧
      ReadsTrueShape h.physicalOld w.old (w.μ⁻¹ • w.Z) w.center w.scale w.μ
        h.stageSlope (frame.reader C) w.domain := by
  classical
  obtain ⟨price,hprice,buy⟩ := buy_slots J (materialEventPhase T data) initial
    K Ω hK hΩ hKΩ hψ hi
  let cap := ∑ e : MainPacket.Event (Label data) (criticalDim n), ∑ _g : G, (5:ℝ)*price e
  have hcap : 0 ≤ cap := Finset.sum_nonneg fun e _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (hprice e).le
  refine ⟨1+cap/2, by positivity,?_⟩
  intro C hC p
  have hC₀ := zero_lt_one.trans_le hC
  obtain ⟨M,hM,main⟩ := exists_packet_hessian_prices (pD:=criticalDim n) (pF:=criticalDim n)
    (pReg:=Reg) J (materialPhase T data) K Ω hK hΩ hKΩ hφ
    p.mainMask p.mainTransport p.mainAccel p.mainMask.coe_nonneg p.mainTransport.coe_nonneg p.mainAccel.coe_nonneg
  obtain ⟨Y,hY,tan⟩ := exists_packet_hessian_prices (pD:=criticalDim n) (pF:=n)
    (pReg:=Reg) J (materialEventPhase T data) K Ω hK hΩ hKΩ hψ
    p.tangMask p.tangTransport p.tangAccel p.tangMask.coe_nonneg p.tangTransport.coe_nonneg p.tangAccel.coe_nonneg
  obtain ⟨η,hη,D_C,hD,read⟩ := exists_reader_price (n:=n) (N:=criticalDim n) (q:=q)
    J p.elliptic p.firsts p.reader p.elliptic_pos p.firsts.coe_nonneg p.reader.coe_nonneg
  let K_C := 1+(p.oldRows:ℝ)+slopeCost p J C cap D_C M+amplitudeCost p J C cap D_C M Y
  have hKC : 0 < K_C := by dsimp [K_C,slopeCost,amplitudeCost]; positivity
  refine ⟨η,hη,K_C,hKC,(p.reader:ℝ)+D_C,add_pos_of_nonneg_of_pos p.reader.coe_nonneg hD,?_⟩
  intro w frame A a b Q axis ρ phase Tact energy actual sizes first strength amplitude small unit h
  let v := h.valid
  let O := w.domain
  let S := w.observations
  let L₀ := frame.reader w.C
  let u := w.μ⁻¹ • w.Z
  let L₁ := terminalReader w.old u w.μ L₀
  have ph : w.main.phase = materialPhase T data := by
    rw [actual]; funext i x; cases i <;> rfl
  have pe : w.main.eventPhase = materialEventPhase T data := by
    rw [actual]; funext e x; cases e <;> rfl
  have ps : w.tangent.phase = materialEventPhase T data := pe
  have widths : (w.scale:ℝ) ≤ h.previousWidth :=
    (div_le_one h.previousWidth.property).mp (h.ratio ▸ v.t_le)
  have hs_t : (w.scale:ℝ) ≤ w.t := by
    rw [h.ratio]
    exact (le_div_iff₀ h.previousWidth.property).mpr
      (mul_le_of_le_one_right w.scale.property.le h.width_le_one)
  obtain ⟨hmain,mainBound,mreg⟩ := main w.main w.mainPrices w.center w.scale O S w.t
    ph v.openDomain v.observed v.material v.compactMaterial hs_t v.t_nonneg v.t_le v.regularMain h.mainBound
  obtain ⟨_,tanBound,treg⟩ := tan w.tangent w.tangentPrices w.center w.scale O S w.t
    ps v.openDomain v.observed v.material v.compactMaterial hs_t v.t_nonneg v.t_le v.regularTangent h.tangentBound
  have bOld := old_hessian_budget J O S Ω v.openDomain v.observed hΩ h.physicalOld w.old
    w.center w.scale h.previousWidth w.t p.rawOld widths (le_of_eq h.ratio.symm)
    p.rawOld.coe_nonneg h.smoothOld v.material h.physicalRows h.oldNative
  obtain ⟨delta,readNew,normal⟩ := read w.μ v.μ_pos small O S v.openDomain v.observed
    w.old u L₀ h.nativeOldSmooth h.displacementSmooth h.lower h.firstOld h.firstDisplacement h.oldReading h.normalReading
  let B := w.plan.donorPrice price
  have donor (j : κ) : JetBudget (J+2) nativeScale O S (w.b j) (B j) := by
    apply budget_site w.plan v.openDomain v.observed (w.main.amplitude w.receiverSize)
      (fun e => w.main.carrier e w.center w.scale) w.point price j
    intro e
    have slot := buy e.1 (w.plan.slowCharge (w.main.amplitude w.receiverSize) e)
      (MainPacket.eventSine e.1) (w.amplitudePrice e) (w.amplitudeWidth e)
      w.center w.scale O S (v.positiveAmplitudePrice e) v.scale_le (v.amplitudeRatio e)
      v.openDomain v.observed v.material v.compactMaterial (v.regularAmplitude e)
      (v.boundedAmplitude e) (v.slowAmplitude e)
    rw [← pe] at slot
    exact slot
  have raw := assembled_shape w frame h L₁ B M M Y D_C delta readNew bOld
    hmain mainBound tanBound mreg treg donor
  have ub := price_le J p w.C cap D_C M Y (zero_lt_one.trans_le v.C_ge) hcap hD.le hM.le hY.le
    w.t w.μ w.eOld v.t_nonneg v.t_le v.μ_pos.le v.oldError_nonneg B (fun j => (donor j).2.1)
    (budget_cap w.plan price fun e => (hprice e).le)
  have update : w.old+w.μ • u = w.old+w.Z := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ v.μ_pos.ne',one_smul]
  have hh : 0 < h.stageSlope := by
    by_contra! hneg
    have bad := mul_nonpos_of_nonpos_of_nonneg hneg w.scale.property.le
    linarith only [h.slope_eq,v.μ_pos,bad]
  refine ⟨readNew,?_,?_,?_,?_,?_⟩
  · apply raw.le
    simpa only [strength,K_C] using ub
  · intro y hy z v'
    rw [actual]
    exact packetAcceleration_installed_apply Tact data Q axis w.center w.scale y z v' (unit y hy)
  · intro y hy
    simpa only [← strength,← update] using normal y hy
  · intro i L hc
    cases kind : frame.kind i with
    | ordinary =>
      have paid := JetBudget.const_smul v.openDomain v.observed C⁻¹ hc
      have same : (fun y => frame.gain C i y - frame.limitingGain i y) = C⁻¹ • frame.cutoff i := by
        funext y; rw [OldFrame.gain_sub_limit]; simp [kind,div_eq_mul_inv,mul_comm]
      rw [same]
      simpa only [abs_of_pos (inv_pos.mpr hC₀),div_eq_inv_mul] using paid
    | pulse | spare =>
      have same : (fun y => frame.gain C i y - frame.limitingGain i y) = fun _ => (0:ℝ) := by
        funext y; simp [OldFrame.gain,OldFrame.limitingGain,kind]
      rw [same]
      refine ⟨contDiffOn_const,div_nonneg hc.2.1 hC₀.le,?_⟩
      intro j _ y _
      simpa using div_nonneg hc.2.1 hC₀.le
  · rw [← strength]
    exact realizes_true_shape h.physicalOld w.old u w.center w.scale w.μ h.stageSlope L₀
      O v.openDomain hh h.slope_eq h.oldNative normal

/-- The original four-part shape conclusion for the same purchase. -/
theorem exists_four_part_terminal_shape_budget
    (J : ℕ) (T : TerminalFourierData Reg Res Mode D Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (initial : MainPacket.Event (Label data) (criticalDim n) → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T data i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T data e) Ω) (hi : ∀ e, 0 ≤ initial e) :
    ∃ K₀ > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ history : ShapePrices, ∃ η > (0:ℝ), ∃ K_C > (0:ℝ),
    ∀ (w : Window Reg (Label data) κ G n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : D) → Fin 2 → Fib x) (Q : (x : D) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → D → E (criticalDim n)) (ρ : Ax → D → ℝ) (phase : Ax → D → ℝ),
    let Tact := {T with cosAccel := a, sinAccel := b}
    T.PreservesEnergy a b → w.main = packet Tact data Q axis →
    w.receiverSize = receivingScale data axis ρ →
    w.receiverFirst = receivingFirst data (fun i => fderiv ℝ (phase i)) →
    w.C = C → w.μ = A*data.terminalRatio → w.μ ≤ η →
    (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
    ∀ h : ShapeInputs J K Ω initial history w frame,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w frame)
        (K₀/C ^ 2 + K_C*(w.eOld+w.t+w.μ)) ∧
      (∀ y ∈ w.domain, ∀ v z : D, packetAcceleration w.main w.center w.scale y v z =
        installedAcceleration Tact data Q axis w.center w.scale y v z) ∧
      (∀ y ∈ w.domain, (terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y).comp
        (PolarGap.firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection =
          terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y) ∧
      (∀ (i : Fin q) (L : ℝ), JetBudget J nativeScale w.domain w.observations (frame.cutoff i) L →
        JetBudget J nativeScale w.domain w.observations
          (fun y => frame.gain C i y - frame.limitingGain i y) (L/C)) ∧
      ReadsTrueShape h.physicalOld w.old (w.μ⁻¹ • w.Z) w.center w.scale w.μ
        h.stageSlope (frame.reader C) w.domain := by
  obtain ⟨K₀,hK₀,price⟩ := exists_four_part_terminal_shape_budget_with_reader
    (κ:=κ) (G:=G) (q:=q) J T data initial K Ω hK hΩ hKΩ hφ hψ hi
  refine ⟨K₀,hK₀,?_⟩
  intro C hC history
  obtain ⟨η,hη,K_C,hK_C,_,_,applyShape⟩ := price C hC history
  refine ⟨η,hη,K_C,hK_C,?_⟩
  intro w frame A a b Q axis ρ phase Tact energy actual sizes first strength amplitude small unit h
  exact (applyShape w frame A a b Q axis ρ phase energy actual sizes first strength amplitude small unit h).2

/-- A common response radius and pair of shape prices for all later scale
ratios and slow background weights. The estimate is evaluated on the
actual window, including the physical stage slope in its shape reading. -/
theorem exists_four_part_terminal_shape_budget_uniform_ratios_with_reader
    (J : ℕ) (T : TerminalFourierData Reg Res Mode D Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (initial : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e) :
    ∃ K₀ > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ history : ShapePrices, ∃ η > (0:ℝ), ∃ K_C > (0:ℝ), ∃ readerPrice > (0:ℝ),
    ∀ (weight : Ord → D → ℝ) (pulseAmp pulseE : D → ℝ)
      (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
    let data : SlowDebit.FourPartData Ord Res Ax Mode Site D :=
      { base with
        ordinaryWeight := weight
        pulseAmplitude := pulseAmp
        pulseEnergy := pulseE
        ordinaryRatio := rOrd
        pulseRatio := rPulse
        terminalRatio := rTerm }
    ∀ (w : Window Reg (Label data) κ G n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : D) → Fin 2 → Fib x) (Q : (x : D) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → D → E (criticalDim n)) (ρ : Ax → D → ℝ) (phase : Ax → D → ℝ),
    let Tact := {T with cosAccel := a, sinAccel := b}
    T.PreservesEnergy a b → w.main = packet Tact data Q axis →
    w.receiverSize = receivingScale data axis ρ →
    w.receiverFirst = receivingFirst data (fun i => fderiv ℝ (phase i)) →
    w.C = C → w.μ = A*data.terminalRatio → w.μ ≤ η →
    (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
    ∀ h : ShapeInputs J K Ω initial history w frame,
      JetBudget J nativeScale w.domain w.observations
        (terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader w.C)) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w frame)
        (K₀/C ^ 2 + K_C*(w.eOld+w.t+w.μ)) ∧
      (∀ y ∈ w.domain, ∀ v z : D, packetAcceleration w.main w.center w.scale y v z =
        installedAcceleration Tact data Q axis w.center w.scale y v z) ∧
      (∀ y ∈ w.domain, (terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y).comp
        (PolarGap.firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection =
          terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y) ∧
      (∀ (i : Fin q) (L : ℝ), JetBudget J nativeScale w.domain w.observations (frame.cutoff i) L →
        JetBudget J nativeScale w.domain w.observations
          (fun y => frame.gain C i y - frame.limitingGain i y) (L/C)) ∧
      ReadsTrueShape h.physicalOld w.old (w.μ⁻¹ • w.Z) w.center w.scale w.μ
        h.stageSlope (frame.reader C) w.domain := by
  let seed : SlowDebit.FourPartData Ord Res Ax Mode Site D := {base with terminalRatio := 1}
  have hr : baseRow T seed = baseRow T base := by
    funext i; cases i <;> rfl
  have hph : materialPhase T seed = materialPhase T base := by
    funext i x; simp only [materialPhase, hr]
  have hev : materialEventPhase T seed = materialEventPhase T base := by
    funext e x; cases e <;> simp only [materialEventPhase, hr]
  obtain ⟨K₀,hK₀,price⟩ := exists_four_part_terminal_shape_budget_with_reader
    (κ:=κ) (G:=G) (q:=q) J T seed initial K Ω hK hΩ hKΩ
      (by rwa [hph]) (by rwa [hev]) hi
  refine ⟨K₀,hK₀,?_⟩
  intro C hC history
  obtain ⟨η,hη,K_C,hK_C,readerPrice,hRead,applyShape⟩ := price C hC history
  refine ⟨η,hη,K_C,hK_C,readerPrice,hRead,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w frame A a b Q axis ρ phase Tact
    energy actual size first strength amplitude small unit h
  have hpkt : packet Tact data Q axis = packet Tact seed Q axis := by
    unfold packet
    congr 1 <;> (funext l; cases l <;> rfl)
  have hrs : receivingScale data axis ρ = receivingScale seed axis ρ := by
    funext lk; rcases lk with ⟨l,k⟩; cases l <;> rfl
  have hrf : receivingFirst data (fun i => fderiv ℝ (phase i)) =
      receivingFirst seed (fun i => fderiv ℝ (phase i)) := by
    funext l; cases l <;> rfl
  have normalized : w.μ=w.μ*seed.terminalRatio := by
    change w.μ=w.μ*1
    rw [mul_one]
  obtain ⟨reader,budget,_,rest⟩ := applyShape w frame w.μ a b Q axis ρ phase energy
    (actual.trans hpkt) (size.trans hrs) (first.trans hrf) strength
    normalized small unit h
  refine ⟨reader,budget,?_,rest⟩
  intro y hy v z
  rw [actual]
  exact packetAcceleration_installed_apply Tact data Q axis w.center w.scale y v z (unit y hy)

/-- The original scale-ratio conclusion follows from the same reader and
shape purchase before any ratio or background field is chosen. -/
theorem exists_four_part_terminal_shape_budget_uniform_ratios
    (J : ℕ) (T : TerminalFourierData Reg Res Mode D Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site D)
    (initial : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e) :
    ∃ K₀ > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ history : ShapePrices, ∃ η > (0:ℝ), ∃ K_C > (0:ℝ),
    ∀ (weight : Ord → D → ℝ) (pulseAmp pulseE : D → ℝ)
      (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
    let data : SlowDebit.FourPartData Ord Res Ax Mode Site D :=
      { base with
        ordinaryWeight := weight
        pulseAmplitude := pulseAmp
        pulseEnergy := pulseE
        ordinaryRatio := rOrd
        pulseRatio := rPulse
        terminalRatio := rTerm }
    ∀ (w : Window Reg (Label data) κ G n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : D) → Fin 2 → Fib x) (Q : (x : D) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → D → E (criticalDim n)) (ρ : Ax → D → ℝ) (phase : Ax → D → ℝ),
    let Tact := {T with cosAccel := a, sinAccel := b}
    T.PreservesEnergy a b → w.main = packet Tact data Q axis →
    w.receiverSize = receivingScale data axis ρ →
    w.receiverFirst = receivingFirst data (fun i => fderiv ℝ (phase i)) →
    w.C = C → w.μ = A*data.terminalRatio → w.μ ≤ η →
    (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
    ∀ h : ShapeInputs J K Ω initial history w frame,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w frame)
        (K₀/C ^ 2 + K_C*(w.eOld+w.t+w.μ)) ∧
      (∀ y ∈ w.domain, ∀ v z : D, packetAcceleration w.main w.center w.scale y v z =
        installedAcceleration Tact data Q axis w.center w.scale y v z) ∧
      (∀ y ∈ w.domain, (terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y).comp
        (PolarGap.firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection =
          terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (frame.reader C) y) ∧
      (∀ (i : Fin q) (L : ℝ), JetBudget J nativeScale w.domain w.observations (frame.cutoff i) L →
        JetBudget J nativeScale w.domain w.observations
          (fun y => frame.gain C i y - frame.limitingGain i y) (L/C)) ∧
      ReadsTrueShape h.physicalOld w.old (w.μ⁻¹ • w.Z) w.center w.scale w.μ
        h.stageSlope (frame.reader C) w.domain := by
  obtain ⟨K₀,hK₀,price⟩ := exists_four_part_terminal_shape_budget_uniform_ratios_with_reader
    (κ:=κ) (G:=G) (q:=q) J T base initial K Ω hK hΩ hKΩ hφ hψ hi
  refine ⟨K₀,hK₀,?_⟩
  intro C hC history
  obtain ⟨η,hη,K_C,hK_C,_,_,applyShape⟩ := price C hC history
  refine ⟨η,hη,K_C,hK_C,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w frame A a b Q axis ρ phase Tact
    energy actual sizes first strength amplitude small unit h
  exact (applyShape weight pulseAmp pulseE rOrd rPulse rTerm w frame A a b Q axis ρ phase
    energy actual sizes first strength amplitude small unit h).2

#print axioms exists_four_part_terminal_shape_budget_with_reader
#print axioms exists_four_part_terminal_shape_budget_uniform_ratios_with_reader

end InstalledPacket
end CriticalEmbedding.Installation.TerminalShapeBudget
end

