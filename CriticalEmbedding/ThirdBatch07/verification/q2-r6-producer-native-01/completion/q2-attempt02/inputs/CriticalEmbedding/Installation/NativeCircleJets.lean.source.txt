import CriticalEmbedding.Installation.NativeCircleRowJets

/-! # All finite grades of one native normal circle

Only the amplitude, phase profiles, old normal columns, their actual
positive derivatives and prior unused Hessian rows are priced as inputs.
The estimates are for the full derivative norm of a fixed unit-slot metric
coefficient in the native variable.
-/

noncomputable section
open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Installation.NativeCircleRowJets
open CriticalEmbedding.Installation.DonorGramJets

namespace CriticalEmbedding.Installation.NativeCircleJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private abbrev Budget {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (O S : Set D) (f : D → G) (K : ℝ) : Prop :=
  ContDiffOn ℝ J f O ∧ WeightedJetBound J nativeScale S f K

variable {A B G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem weaken {J : ℕ} {O S : Set D} {f : D → G} {a b : ℝ} (h : Budget J O S f a) (hab : a ≤ b) :
    Budget J O S f b := ⟨h.1,h.2.1.trans hab,fun j hj x hx => (h.2.2 j hj x hx).trans hab⟩

private theorem bilinear {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (L : A →L[ℝ] B →L[ℝ] G) (hL : ‖L‖ ≤ 1) {f : D → A} {g : D → B} {a b : ℝ}
    (hf : Budget J O S f a) (hg : Budget J O S g b) :
    Budget J O S (fun y => L (f y) (g y)) (2^J*a*b) := by
  have ha := hf.2.1
  have hb := hg.2.1
  refine ⟨(L.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, by positivity, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf.1 hg.1
    hO.uniqueDiffOn (hSO hx) hj' hL
  simp_rw [iteratedFDerivWithin_of_isOpen _ hO (hSO hx)] at h
  simp only [one_pow, one_mul]
  apply h.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*a*b := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      have p : ‖iteratedFDeriv ℝ i f x‖ ≤ a := by simpa [nativeScale] using hf.2.2 i (hij.trans hj) x hx
      have q : ‖iteratedFDeriv ℝ (j-i) g x‖ ≤ b := by
        simpa [nativeScale] using hg.2.2 _ ((Nat.sub_le _ _).trans hj) x hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left p (by positivity)) q (norm_nonneg _) (by positivity)
    _ = 2^j*a*b := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) ha) hb

private theorem add {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O) {f g : D → G} {a b : ℝ}
    (hf : Budget J O S f a) (hg : Budget J O S g b) : Budget J O S (f+g) (a+b) := by
  refine ⟨hf.1.add hg.1, add_nonneg hf.2.1 hg.2.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hxN := hO.mem_nhds (hSO hx)
  rw [iteratedFDeriv_add_apply ((hf.1.contDiffAt hxN).of_le hj') ((hg.1.contDiffAt hxN).of_le hj')]
  simpa [nativeScale] using (norm_add_le (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j g x)).trans
    (add_le_add (show ‖iteratedFDeriv ℝ j f x‖ ≤ a by simpa [nativeScale] using hf.2.2 j hj x hx)
      (show ‖iteratedFDeriv ℝ j g x‖ ≤ b by simpa [nativeScale] using hg.2.2 j hj x hx))

private theorem constSmul {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O) (c : ℝ) {f : D → G} {a : ℝ}
    (hf : Budget J O S f a) : Budget J O S (c • f) (|c| *a) := by
  refine ⟨hf.1.const_smul c, mul_nonneg (abs_nonneg _) hf.2.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  simp only [one_pow, one_mul, iteratedFDeriv_const_smul_apply
    ((hf.1.contDiffAt (hO.mem_nhds (hSO hx))).of_le hj'), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by simpa [nativeScale] using hf.2.2 j hj x hx) (abs_nonneg _)

private theorem smul {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O) {f : D → ℝ} {g : D → G} {a b : ℝ}
    (hf : Budget J O S f a) (hg : Budget J O S g b) : Budget J O S (fun y => f y • g y) (2^J*a*b) :=
  bilinear hO hSO (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le hf hg

private theorem pair {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O) {f g : D → V} {a b : ℝ}
    (hf : Budget J O S f a) (hg : Budget J O S g b) :
    Budget J O S (fun y => inner ℝ (f y) (g y)) (2^J*a*b) :=
  bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) hf hg

/-- A native positive-order input pays all derivatives of a genuine
directional velocity, including its value. -/
def positiveJets (J : ℕ) (S : Set D) (f : D → G) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ j ≤ J, ∀ x ∈ S, ‖iteratedFDeriv ℝ (j+1) f x‖ ≤ K

/-- At every positive order the affine pullback gains one factor of the
native-to-previous width ratio. Only ordinary derivatives at the physical
point are measured. -/
theorem previous_width_positiveJets (J : ℕ) (S : Set D) (f : D → G)
    (c : D) (s r : {t : ℝ // 0 < t}) (hs : (s:ℝ) ≤ r) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ j ≤ J, ∀ y ∈ S, (r:ℝ)^(j+1)*‖iteratedFDeriv ℝ (j+1) f (c+(s:ℝ) • y)‖ ≤ R) :
    positiveJets J S (fun y => f (c+(s:ℝ) • y)) (((s:ℝ)/(r:ℝ))*R) := by
  let t := (s:ℝ)/(r:ℝ)
  have ht : 0 ≤ t := div_nonneg s.property.le r.property.le
  have ht1 : t ≤ 1 := (div_le_one r.property).2 hs
  have htr : t*(r:ℝ) = s := div_mul_cancel₀ _ r.property.ne'
  refine ⟨mul_nonneg ht hR, ?_⟩
  intro j hj y hy
  have hd := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero s.property.ne') (j+1) y
  simp only [inv_inv] at hd
  rw [hd, norm_smul, Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  calc
    _ = t^(j+1)*((r:ℝ)^(j+1)*‖iteratedFDeriv ℝ (j+1) f (c+(s:ℝ) • y)‖) := by
      rw [← mul_assoc, ← mul_pow, htr]
    _ ≤ t*R := mul_le_mul
      (by rw [pow_succ]; exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht1) ht).trans_eq (one_mul _))
      (h j hj y hy) (mul_nonneg (pow_nonneg r.property.le _) (norm_nonneg _)) ht

private theorem slot {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O) {f : D → G} {K : ℝ}
    (hf : ContDiffOn ℝ (J+1 : ℕ) f O) (h : positiveJets J S f K) (v : D) (hv : ‖v‖ ≤ 1) :
    Budget J O S (fun y => fderiv ℝ f y v) K := by
  have hd : ContDiffOn ℝ J (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
  refine ⟨hd.clm_apply contDiffOn_const, h.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have he := norm_iteratedFDeriv_clm_apply_const (c:=v) (hd.contDiffAt (hO.mem_nhds (hSO hx))) hj'
  rw [norm_iteratedFDeriv_fderiv] at he
  simp only [one_pow, one_mul]
  exact he.trans ((mul_le_mul hv (h.2 j hj x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem remainder_eq (a θ : D → ℝ) (e p : D → V) (x v : D) :
    remainder a θ e p x v = (fderiv ℝ a x v) • primitiveCircle (θ x) (e x) (p x) +
      a x • (Real.cos (θ x) • (fderiv ℝ e x v) + Real.sin (θ x) • (fderiv ℝ p x v)) := by
  have h {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : D → Y) :
      mvfderiv 𝓘(ℝ, D) f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = fderiv ℝ f x v := by
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [remainder, primitiveRemainder, h, one_mul]

/-- Bounds before multiplication by minus mu. The constant of the true slow
part carries one width ratio at every grade. -/
theorem velocity_jet_bounds (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (R t : ℝ) (a θ : D → ℝ) (e p : D → V)
    (ha : ContDiffOn ℝ (J+1 : ℕ) a O) (hθ : ContDiffOn ℝ (J+1 : ℕ) θ O)
    (he : ContDiffOn ℝ (J+1 : ℕ) e O) (hp : ContDiffOn ℝ (J+1 : ℕ) p O)
    (hA : WeightedJetBound J nativeScale S a R) (hE : WeightedJetBound J nativeScale S e R)
    (hQ : WeightedJetBound J nativeScale S p R)
    (hC : WeightedJetBound J nativeScale S (fun y => Real.cos (θ y)) R)
    (hS : WeightedJetBound J nativeScale S (fun y => Real.sin (θ y)) R)
    (hda : positiveJets J S a (t*R)) (hde : positiveJets J S e (t*R))
    (hdp : positiveJets J S p (t*R)) (hdθ : positiveJets J S θ R) (v : D) (hv : ‖v‖ ≤ 1) :
    let q := (2:ℝ)^J
    let b := 2*q*R^2
    let A := q*(q*R^2)*b
    let B := 2*q*R*b
    (ContDiffOn ℝ J (fun y => principal a θ e p y v) O ∧
      WeightedJetBound J nativeScale S (fun y => principal a θ e p y v) A) ∧
    (ContDiffOn ℝ J (fun y => remainder a θ e p y v) O ∧
      WeightedJetBound J nativeScale S (fun y => remainder a θ e p y v) (t*B)) := by
  intro q b A B
  have hJ : (J : ℕ∞ω) ≤ (J+1 : ℕ) := by simp
  have ba : Budget J O S a R := ⟨ha.of_le hJ,hA⟩
  have be : Budget J O S e R := ⟨he.of_le hJ,hE⟩
  have bp : Budget J O S p R := ⟨hp.of_le hJ,hQ⟩
  have bc : Budget J O S (fun y => Real.cos (θ y)) R := ⟨(hθ.of_le hJ).cos,hC⟩
  have bs : Budget J O S (fun y => Real.sin (θ y)) R := ⟨(hθ.of_le hJ).sin,hS⟩
  have bn : Budget J O S (fun y => -Real.sin (θ y)) R := by
    have eq : (fun y => -Real.sin (θ y)) = (-1:ℝ) • (fun y => Real.sin (θ y)) := by funext y; simp
    rw [eq]
    exact weaken (constSmul hO hSO (-1) bs) (by norm_num)
  have bC : Budget J O S (fun y => primitiveCircle (θ y) (e y) (p y)) b :=
    weaken (add hO hSO (smul hO hSO bc be) (smul hO hSO bs bp)) (by dsimp only [b,q]; exact le_of_eq (by ring))
  have bT : Budget J O S (fun y => primitiveTangent (θ y) (e y) (p y)) b :=
    weaken (add hO hSO (smul hO hSO bn be) (smul hO hSO bc bp)) (by dsimp only [b,q]; exact le_of_eq (by ring))
  have bda := slot hO hSO ha hda v hv
  have bde := slot hO hSO he hde v hv
  have bdp := slot hO hSO hp hdp v hv
  have bdt := slot hO hSO hθ hdθ v hv
  constructor
  · exact weaken (smul hO hSO (smul hO hSO ba bdt) bT) (by dsimp only [A,q]; exact le_of_eq (by ring))
  · have hb := add hO hSO (smul hO hSO bda bC) (smul hO hSO ba
      (add hO hSO (smul hO hSO bc bde) (smul hO hSO bs bdp)))
    have eq : (fun y => remainder a θ e p y v) = _ := funext (fun y => remainder_eq a θ e p y v)
    rw [eq]
    exact weaken hb (by dsimp only [B,b,q]; exact le_of_eq (by ring))

/-- The actual native metric discrepancy after buying the phase square. -/
def purchasedError (P : D → V) (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (v w x : D) : ℝ :=
  coordinateGram (P + circlePosition a θ e p μ) x v w - coordinateGram P x v w -
    μ^2*(a x)^2*fderiv ℝ θ x v*fderiv ℝ θ x w

/-- The common class constant depends exclusively on the grade and the given
raw budget. Both mixed velocity pairings, the slow self-pairing and the old
normal strain all enter the estimate for the actual purchased metric. -/
theorem exists_uniform_purchasedError_jet_bound (J : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K > 0, ∀ (μ t old : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ old →
    ∀ (O S : Set D), IsOpen O → S ⊆ O → ∀ (P : D → V) (a θ : D → ℝ) (e p : D → V),
    ContDiffOn ℝ (J+2 : ℕ) P O → ContDiffOn ℝ (J+1 : ℕ) a O →
    ContDiffOn ℝ (J+1 : ℕ) θ O → ContDiffOn ℝ (J+1 : ℕ) e O → ContDiffOn ℝ (J+1 : ℕ) p O →
    (∀ x ∈ O, e x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ ∧
      p x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ) →
    (∀ x ∈ O, inner ℝ (e x) (e x) = 1 ∧ inner ℝ (p x) (p x) = 1 ∧ inner ℝ (e x) (p x) = 0) →
    WeightedJetBound J nativeScale S a R → WeightedJetBound J nativeScale S e R →
    WeightedJetBound J nativeScale S p R →
    WeightedJetBound J nativeScale S (fun y => Real.cos (θ y)) R →
    WeightedJetBound J nativeScale S (fun y => Real.sin (θ y)) R →
    positiveJets J S a (t*R) → positiveJets J S e (t*R) → positiveJets J S p (t*R) →
    positiveJets J S θ R →
    ∀ v w : D, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
    WeightedJetBound J nativeScale S (pairedRow P e v w) (|μ| * old) →
    WeightedJetBound J nativeScale S (pairedRow P p v w) (|μ| * old) →
    ContDiffOn ℝ J (purchasedError P a θ e p μ v w) O ∧
    WeightedJetBound J nativeScale S (purchasedError P a θ e p μ v w) (μ^2*K*(old+t)) := by
  let q := (2:ℝ)^J
  let b := 2*q*R^2
  let A := q*(q*R^2)*b
  let B := 2*q*R*b
  let L := 4*q^2*R*R
  let Q := q*(2*A*B+B^2)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨1+L+Q,by positivity,?_⟩
  intro μ t old ht ht1 ho O S hO hSO P a θ e p hP ha hθ he hp hn hframe
    ba be bp bc bs bda bde bdp bdθ v w hv hw rowE rowP
  let A₁ := fun u (x:D) => principal a θ e p x u
  let S₁ := fun u (x:D) => remainder a θ e p x u
  have dirs (u : D) (hu : ‖u‖ ≤ 1) : Budget J O S (A₁ u) A ∧ Budget J O S (S₁ u) (t*B) :=
    velocity_jet_bounds J O S hO hSO R t a θ e p ha hθ he hp ba be bp bc bs bda bde bdp bdθ u hu
  have bv := dirs v hv
  have bw := dirs w hw
  let mix := fun x => (inner ℝ (A₁ v x) (S₁ w x) + inner ℝ (S₁ v x) (A₁ w x)) +
    inner ℝ (S₁ v x) (S₁ w x)
  have bm : Budget J O S mix (t*Q) := by
    apply weaken (add hO hSO (add hO hSO (pair hO hSO bv.1 bw.2) (pair hO hSO bv.2 bw.1))
      (pair hO hSO bv.2 bw.2))
    change q*A*(t*B)+q*(t*B)*A+q*(t*B)*(t*B) ≤ t*Q
    dsimp only [Q]
    nlinarith [mul_nonneg (mul_nonneg hq (sq_nonneg B)) (mul_nonneg ht (sub_nonneg.mpr ht1))]
  let oldF := oldStrain P a θ e p μ v w
  have hJ : (J : ℕ∞ω) ≤ (J+1 : ℕ) := by simp
  have h1 : ((J+1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have h2 : (2 : ℕ∞ω) ≤ (J+2 : ℕ) := by exact_mod_cast (show 2 ≤ J+2 by omega)
  have holdEq (x : D) (hx : x ∈ O) : oldF x = 2*μ*(a x *
      (Real.cos (θ x)*pairedRow P e v w x + Real.sin (θ x)*pairedRow P p v w x)) := by
    have hxN := hO.mem_nhds hx
    exact oldStrain_eq P a θ e p μ v w x ((hP.of_le h2).contDiffAt hxN)
      ((ha.differentiableOn h1).differentiableAt hxN) ((hθ.differentiableOn h1).differentiableAt hxN)
      ((he.differentiableOn h1).differentiableAt hxN) ((hp.differentiableOn h1).differentiableAt hxN)
      (Filter.eventually_of_mem hxN hn)
  have hoS : ContDiffOn ℝ J oldF O := by
    have se := pairedRow_contDiffOn J P e v w O hO hP (he.of_le hJ) (fun x hx => (hn x hx).1)
    have sp := pairedRow_contDiffOn J P p v w O hO hP (hp.of_le hJ) (fun x hx => (hn x hx).2)
    exact (contDiffOn_const.mul ((ha.of_le hJ).mul ((((hθ.of_le hJ).cos).mul se).add
      (((hθ.of_le hJ).sin).mul sp)))).congr holdEq
  have bold : Budget J O S oldF (μ^2*L*old) := ⟨hoS,
    oldStrain_weightedJets J nativeScale O S hO hSO P a θ e p μ R R old ho v w hP ha hθ he hp hn ba bc bs rowE rowP⟩
  have bmμ : Budget J O S (μ^2 • mix) (μ^2*(t*Q)) := by
    exact weaken (constSmul hO hSO (μ^2) bm) (le_of_eq (congrArg (fun z : ℝ => z*(t*Q)) (abs_of_nonneg (sq_nonneg μ))))
  have ball := add hO hSO bold bmμ
  have beq (x : D) (hx : x ∈ O) : purchasedError P a θ e p μ v w x = (oldF+μ^2 • mix) x := by
    let H := oldProjected P x v w
    have hxN := hO.mem_nhds hx
    have fr := hframe x hx
    have h := purchased_square_identity P a θ e p μ x v w ((hP.of_le h2).contDiffAt hxN)
      ((ha.differentiableOn h1).differentiableAt hxN) ((hθ.differentiableOn h1).differentiableAt hxN)
      ((he.differentiableOn h1).differentiableAt hxN) ((hp.differentiableOn h1).differentiableAt hxN)
      fr.1 fr.2.1 fr.2.2 (Filter.eventually_of_mem hxN hn)
    dsimp only at h
    change purchasedError P a θ e p μ v w x = _ at h
    rw [h, Pi.add_apply, holdEq x hx]
    simp only [mix, A₁, S₁, pairedRow, Pi.smul_apply, smul_eq_mul, inner_add_left, inner_add_right]
    ring
  have hprice : μ^2*L*old+μ^2*(t*Q) ≤ μ^2*(1+L+Q)*(old+t) := by
    calc
      _ = μ^2*(L*old+t*Q) := by ring
      _ ≤ μ^2*((1+L+Q)*(old+t)) := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg hL ht, mul_nonneg hQ ho]) (sq_nonneg μ)
      _ = _ := by ring
  refine ⟨ball.1.congr beq, ball.2.1.trans hprice, ?_⟩
  intro j hj x hx
  have hnear : purchasedError P a θ e p μ v w =ᶠ[𝓝 x] oldF+μ^2 • mix :=
    Filter.eventually_of_mem (hO.mem_nhds (hSO hx)) beq
  rw [(hnear.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (ball.2.2 j hj x hx).trans hprice

end CriticalEmbedding.Installation.NativeCircleJets
