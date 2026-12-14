import CriticalEmbedding.Feedback.GaussianDraw

/-! Bound the actual complementary covectors of the first Hermite
position at arbitrary offset, including the moving scalar mask. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade


open Endpoint.GaussianPrimary


section Product
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem measured_product_derivative {a : X → ℝ} {v : X → V} {x : X}
    (da : DifferentiableAt ℝ a x) (dv : DifferentiableAt ℝ v x) :
    ‖fderiv ℝ (fun z => a z • v z) x‖ ≤
      |a x| * ‖fderiv ℝ v x‖ + ‖fderiv ℝ a x‖ * ‖v x‖ := by
  rw [fderiv_fun_smul da dv]
  apply (norm_add_le _ _).trans_eq
  rw [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_smulRight_apply]

theorem offset_profile_product (d : Pos) (z x : X) (a : X → ℝ)
    (v : SchwartzMap X V) (K R : ℝ) (kn : 0 ≤ K) (rn : 0 ≤ R)
    (da : DifferentiableAt ℝ a x) (sa : |a x| ≤ 1)
    (fa : (d:ℝ)^2*‖fderiv ℝ a x‖ ≤ R) :
    let y := GaussianPrimary.offset z d
    let f := fun p => a p • v (y p)
    ‖v (y x)‖ ≤ (d:ℝ)^2*K → ‖fderiv ℝ v (y x)‖ ≤ (d:ℝ)^2*K →
    DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ (d:ℝ)^2*K ∧
      ‖fderiv ℝ f x‖ ≤ (d:ℝ)*K + R*K := by
  intro y f value slope
  have dp := d.property
  let L := (d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  have dy : HasFDerivAt y L x := ((hasFDerivAt_id x).sub_const z).const_smul ((d:ℝ)⁻¹)
  have smooth : DifferentiableAt ℝ (v : X → V) (y x) := v.smooth'.differentiable (by simp) (y x)
  have dv := smooth.hasFDerivAt.comp x dy
  refine ⟨da.smul dv.differentiableAt,?_,?_⟩
  · unfold f
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) sa).trans value
  have derivative : ‖fderiv ℝ (v ∘ y) x‖ ≤ (d:ℝ)*K := by
    rw [dv.fderiv]
    have price : ‖L‖ ≤ (d:ℝ)⁻¹ := by
      unfold L
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dp.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr dp.le) ContinuousLinearMap.norm_id_le
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul slope price (norm_nonneg _) (by positivity))).trans_eq ?_
    field_simp
  apply (measured_product_derivative da dv.differentiableAt).trans
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) sa).trans derivative) ?_
  calc
    _ ≤ ‖fderiv ℝ a x‖*((d:ℝ)^2*K) := mul_le_mul_of_nonneg_left value (norm_nonneg _)
    _ = ((d:ℝ)^2*‖fderiv ℝ a x‖)*K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right fa kn

theorem two_profile_products (d : Pos) (z x : X) (a b : X → ℝ)
    (v w : SchwartzMap X V) {K R : ℝ}
    (kn : 0 ≤ K) (rn : 0 ≤ R)
    (da : DifferentiableAt ℝ a x) (sa : |a x| ≤ 1)
    (fa : (d:ℝ)^2*‖fderiv ℝ a x‖ ≤ R)
    (db : DifferentiableAt ℝ b x) (sb : |b x| ≤ 1)
    (fb : (d:ℝ)^2*‖fderiv ℝ b x‖ ≤ R) :
    let y := GaussianPrimary.offset z d
    let f := fun p => a p • v (y p) + b p • w (y p)
    ‖v (y x)‖ ≤ (d:ℝ)^2*K → ‖fderiv ℝ v (y x)‖ ≤ (d:ℝ)^2*K →
    ‖w (y x)‖ ≤ (d:ℝ)^2*K → ‖fderiv ℝ w (y x)‖ ≤ (d:ℝ)^2*K →
    DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ 2*((d:ℝ)^2*K) ∧
      ‖fderiv ℝ f x‖ ≤ 2*((d:ℝ)*K + R*K) := by
  intro y f va dv vb dw
  obtain ⟨first,A,DA⟩ := offset_profile_product d z x a v K R kn rn da sa fa va dv
  obtain ⟨second,B,DB⟩ := offset_profile_product d z x b w K R kn rn db sb fb vb dw
  refine ⟨first.add second,((norm_add_le _ _).trans (add_le_add A B)).trans_eq (two_mul _).symm,?_⟩
  rw [show fderiv ℝ f x = _ from (first.hasFDerivAt.add second.hasFDerivAt).fderiv]
  exact ((norm_add_le _ _).trans (add_le_add DA DB)).trans_eq (two_mul _).symm

#print axioms measured_product_derivative
#print axioms offset_profile_product
#print axioms two_profile_products

end Product

def complementaryPrice (B : ℝ) : ℝ := 4*B^2*(3+2*B)

/-- Multiplication by the common spatial cutoff does not differentiate
the frequency twice. The differential of the scalar cutoff is charged
against the smaller position. -/
theorem masked_complement (d : Pos) (χ : X → ℝ)
    (p : X → StrongDual ℝ X) (x : X)
    {δ B γ : ℝ} (dp : 0 ≤ δ) (bn : 0 ≤ B) (gn : 0 ≤ γ) (gs : γ ≤ 1)
    (sq : (d:ℝ)^2 = 2*δ) (short : (d:ℝ) ≤ 1)
    (dχ : DifferentiableAt ℝ χ x) (mask : |χ x| ≤ B) (slope : ‖fderiv ℝ χ x‖ * δ ≤ B*γ)
    (sm : DifferentiableAt ℝ p x)
    (low : ‖p x‖ ≤ 2*((d:ℝ)^2*(B*γ)))
    (high : ‖fderiv ℝ p x‖ ≤ 2*((d:ℝ)*(B*γ) + (2*B)*(B*γ))) :
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    let diff := fun z => χ z • ((d:ℝ)^2 • sharp (p z))
    ‖diff x‖ ≤ complementaryPrice B * δ^2 ∧
    ‖fderiv ℝ diff x‖ ≤ complementaryPrice B * δ * γ := by
  intro sharp diff
  let L := sharp.toContinuousLinearEquiv.toContinuousLinearMap
  let A := fun z => (d:ℝ)^2 • L (p z)
  have ch : 8*B^2 ≤ complementaryPrice B := by
    unfold complementaryPrice
    nlinarith [sq_nonneg B,pow_nonneg bn 3]
  have size : ‖A x‖ ≤ 8*B*δ^2*γ := by
    unfold A
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _),show ‖L (p x)‖ = ‖p x‖ from sharp.norm_map _]
    exact (mul_le_mul_of_nonneg_left low (sq_nonneg _)).trans_eq (by rw [sq];ring)
  have doc : HasFDerivAt A (((d:ℝ)^2) • L.comp (fderiv ℝ p x)) x :=
    (L.hasFDerivAt.comp x sm.hasFDerivAt).const_smul ((d:ℝ)^2)
  have price : ‖fderiv ℝ A x‖ ≤ 4*δ*(B*γ + 2*B*(B*γ)) := by
    rw [doc.fderiv,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    have one : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      exact (sharp.norm_map v).trans_le (one_mul _).symm.le
    have smaller : (d:ℝ)*(B*γ) ≤ B*γ := mul_le_of_le_one_left (by positivity) short
    refine (mul_le_mul_of_nonneg_left
      (((L.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) one)).trans
        (high.trans (mul_le_mul_of_nonneg_left (add_le_add smaller le_rfl) (by norm_num))))
      (sq_nonneg _)).trans_eq ?_
    rw [sq]
    ring
  constructor
  · change ‖χ x • A x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ B*(8*B*δ^2*γ) := mul_le_mul mask size (norm_nonneg _) bn
      _ ≤ B*(8*B*δ^2) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) gs) bn
      _ = 8*B^2*δ^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ch (sq_nonneg _)
  · have edge : ‖fderiv ℝ χ x‖*‖A x‖ ≤ 8*B^2*δ*γ := by
      calc
        _ ≤ ‖fderiv ℝ χ x‖*(8*B*δ^2) := mul_le_mul_of_nonneg_left
          (size.trans (mul_le_of_le_one_right (by positivity) gs)) (norm_nonneg _)
        _ = (‖fderiv ℝ χ x‖*δ)*(8*B*δ) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right slope (by positivity : 0 ≤ 8*B*δ)).trans_eq (by ring)
    apply (measured_product_derivative dχ doc.differentiableAt).trans
    exact (add_le_add (mul_le_mul mask price (norm_nonneg _) bn) edge).trans_eq
      (by unfold complementaryPrice;ring)

#print axioms masked_complement

private abbrev complementMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev complementMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev complementMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] complementMapNorm complementMapSeminorm complementMapSpace

private abbrev complementMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev complementMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := complementMapNorm A B
  infer_instance

attribute [local instance 2300] complementMapOpNorm complementMapTopology

private abbrev complementDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] complementDualSeminorm

private abbrev complementFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev complementFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] complementFormNorm complementFormSeminorm

private abbrev complementFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] complementFormSpace


theorem complement_phase_prices (d : Pos) (z x : X)
    (ξ : StrongDual ℝ X) {B : ℝ} (freq : ‖ξ‖ ≤ B) :
    let φ := fun _ : Unit => fun v => ξ (v-z)
    let wave := fun _ : Unit => (d:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    let r := fun v => (carrier v).re
    let s := fun v => (carrier v).im
    DifferentiableAt ℝ r x ∧ |r x| ≤ 1 ∧ (d:ℝ)^2*‖fderiv ℝ r x‖ ≤ 2*B ∧
      DifferentiableAt ℝ s x ∧ |s x| ≤ 1 ∧ (d:ℝ)^2*‖fderiv ℝ s x‖ ≤ 2*B ∧
      (d:ℝ)^2*‖fderiv ℝ (-s) x‖ ≤ 2*B := by
  intro φ wave carrier
  let r := fun v => (carrier v).re
  let s := fun v => (carrier v).im
  let α : StrongDual ℝ X := (2/(d:ℝ)^2) • ξ
  have dp := d.property
  have dd := sq_pos_of_pos dp
  have paid : (d:ℝ)^2*‖α‖ ≤ 2*B := by
    unfold α
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2/(d:ℝ)^2),
      ← mul_assoc,mul_div_cancel₀ _ dd.ne']
    exact mul_le_mul_of_nonneg_left freq (by norm_num)
  have unit : ‖carrier x‖ = 1 := materialIntegerPhase_unit _ _ _ _
  have sr : |r x| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq unit
  have ss : |s x| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq unit
  have forw (t : ℝ) (len : |t| ≤ 1) :
      (d:ℝ)^2 * ‖t • α‖ ≤ 2*B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) len) dd.le).trans paid
  obtain ⟨dr,ds⟩ := registered_fine_slow_clock z d ξ x
  have rr : (d:ℝ)^2*‖fderiv ℝ r x‖ ≤ 2*B := by
    have eq : fderiv ℝ r x = (-s x) • α := dr.fderiv
    rw [eq]
    exact forw (-s x) (by rw [abs_neg];exact ss)
  have si : (d:ℝ)^2*‖fderiv ℝ s x‖ ≤ 2*B := by
    have eq : fderiv ℝ s x = (r x) • α := ds.fderiv
    rw [eq]
    exact forw _ sr
  have ns : (d:ℝ)^2*‖fderiv ℝ (-s) x‖ ≤ 2*B := by
    have nn := ds.differentiableAt.hasFDerivAt.neg.fderiv
    rw [nn,norm_neg]
    exact si
  exact ⟨dr.differentiableAt,sr,rr,ds.differentiableAt,ss,si,ns⟩

#print axioms complement_phase_prices

theorem complementary_pair_at (w : Pos) (χ : X → ℝ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (ξ : StrongDual ℝ X)
    (z x : X) {B γ : ℝ} (bn : 0 ≤ B) (gn : 0 ≤ γ) (gs : γ ≤ 1)
    (freq : ‖ξ‖ ≤ B) (dχ : DifferentiableAt ℝ χ x)
    (mask : |χ x| ≤ B) (slope : ‖fderiv ℝ χ x‖ * (w:ℝ)^2 ≤ B*γ) :
    let d := registeredPrimaryWidth w
    let δ := (w:ℝ)^2
    let φ := fun _ : Unit => fun v => ξ (v-z)
    let wave := fun _ : Unit => (d:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    let y := GaussianPrimary.offset z d
    let p := fun v => (carrier v).re • a (y v) - (carrier v).im • b (y v)
    let q := fun v => (carrier v).re • b (y v) + (carrier v).im • a (y v)
    let test := fun H : X → StrongDual ℝ X =>
      let E₁ := fun v => χ v • ((d:ℝ)^2 • sharp (H v))
      ‖E₁ x‖ ≤ complementaryPrice B * δ^2 ∧ ‖fderiv ℝ E₁ x‖ ≤ complementaryPrice B * δ * γ
    (d:ℝ) ≤ 1 →
    ‖a (y x)‖ ≤ (d:ℝ)^2*(B*γ) → ‖fderiv ℝ a (y x)‖ ≤ (d:ℝ)^2*(B*γ) →
    ‖b (y x)‖ ≤ (d:ℝ)^2*(B*γ) → ‖fderiv ℝ b (y x)‖ ≤ (d:ℝ)^2*(B*γ) →
    test p ∧ test q := by
  intro d δ φ wave carrier sharp y p q test short va da vb db
  let r := fun v => (carrier v).re
  let s := fun v => (carrier v).im
  obtain ⟨dr,sr,rr,ds,ss,si,ns⟩ := complement_phase_prices d z x ξ freq
  have run {H : X → StrongDual ℝ X}
      (h : DifferentiableAt ℝ H x ∧ ‖H x‖ ≤ 2*((d:ℝ)^2*(B*γ)) ∧
        ‖fderiv ℝ H x‖ ≤ 2*((d:ℝ)*(B*γ)+(2*B)*(B*γ))) : test H :=
    masked_complement d χ H x (sq_nonneg _) bn gn gs (registeredPrimaryWidth_sq w)
      short dχ mask slope h.1 h.2.1 h.2.2
  constructor
  · have eq : p = fun v => r v • a (y v) + (-s) v • b (y v) := by
      funext v
      change r v • a (y v) - s v • b (y v) = r v • a (y v) + (-s v) • b (y v)
      apply ContinuousLinearMap.ext
      intro u
      change r v * a (y v) u - s v * b (y v) u = r v * a (y v) u + (-s v)*b (y v) u
      ring
    apply run (H:=p)
    rw [eq]
    exact (two_profile_products d z x r (-s) a b (K:=B*γ) (R:=2*B) (mul_nonneg bn gn)
      (by positivity) dr sr rr ds.neg
      (by rw [Pi.neg_apply,abs_neg];exact ss) ns va da vb db)
  · exact run (H:=q) (two_profile_products d z x r s b a (K:=B*γ) (R:=2*B) (mul_nonneg bn gn)
      (by positivity) dr sr rr ds ss si vb db va da)

#print axioms complementary_pair_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
