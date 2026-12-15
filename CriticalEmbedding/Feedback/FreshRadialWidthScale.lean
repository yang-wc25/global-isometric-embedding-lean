import CriticalEmbedding.Feedback.FreshRadialPrepaidDual

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ


variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem freshRadial_scaled_positive_order {b h p P C : ℝ} {j : ℕ} (pos : 0 < j)
    (small : b ∈ Icc (0:ℝ) 1) (hnn : 0 ≤ h) (np : 0 ≤ p)
    (upper : h^j*p ≤ P) (paid : b*P ≤ C) : (b*h)^j*p ≤ C := by
  rw [mul_pow,mul_assoc]
  have decrease : b^j ≤ b := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left small.1 (pow_le_one₀ small.1 small.2)
  exact (mul_le_mul_of_nonneg_right decrease (mul_nonneg (pow_nonneg hnn _) np)).trans
    ((mul_le_mul_of_nonneg_left upper small.1).trans paid)

/-- The only undamped slots of a genuine segment are the first
carrier derivative and the values of directions. No late connection,
higher carrier derivative or mixed observer order is paid at order 0. -/
theorem freshRadial_segment_ratio (T : PrimaryStressArrays n κ) (h : ℝ) (hnn : 0 ≤ h) {J s : ℕ} {m d b P C : ℝ}
    {z Y₀ : X} (small : b ∈ Icc (0:ℝ) 1) (paid : b*P ≤ C)
    (first : T.Segment 0 0 m z Y₀ d 0 C) (later : T.Segment J s m z Y₀ d h P) :
    T.Segment J s m z Y₀ d (b*h) C := by
  refine ⟨?_,?_,?_⟩
  · intro j hj a i t ht q hq
    by_cases z₀ : j+q=0
    · have hj₀ : j = 0 := by omega
      have hq₀ : q = 0 := by omega
      subst j; subst q
      simpa only [Nat.add_zero,pow_zero] using first.1 0 le_rfl a i t ht 0 le_rfl
    · exact freshRadial_scaled_positive_order (Nat.pos_of_ne_zero z₀) small hnn (norm_nonneg _)
        (later.1 j hj a i t ht q hq) paid
  · intro j hj l a i t ht q hq
    by_cases z₀ : j+q=0
    · have hj₀ : j = 0 := by omega
      have hq₀ : q = 0 := by omega
      subst j; subst q
      simpa only [Nat.add_zero,pow_zero] using first.2.1 0 le_rfl l a i t ht 0 le_rfl
    · exact freshRadial_scaled_positive_order (Nat.pos_of_ne_zero z₀) small hnn (norm_nonneg _)
        (later.2.1 j hj l a i t ht q hq) paid
  · intro j hj a i t ht q hq
    exact freshRadial_scaled_positive_order (show 0 < max 1 j+q by omega) small hnn (norm_nonneg _)
      (later.2.2 j hj a i t ht q hq) paid

theorem freshRadial_segment_scale (T : PrimaryStressArrays n κ) {J s : ℕ} {m d b P C : ℝ}
    {z Y₀ : X} (small : b ∈ Icc (0:ℝ) 1) (paid : b*P ≤ C)
    (first : T.Segment 0 0 m z Y₀ d 0 C) (later : T.Segment J s m z Y₀ d 1 P) :
    T.Segment J s m z Y₀ d b C := by
  simpa only [mul_one] using freshRadial_segment_ratio T 1 zero_le_one small paid first later

private theorem freshRadial_column_split (vs : List Col) {b : ℝ} (small : b ∈ Icc (0:ℝ) 1)
    {f : Col} (mem : f ∈ normalizeHistory (b:ℂ) vs) :
    f ∈ normalizeHistory ((0:ℝ):ℂ) vs ∨
      ∃ g ∈ normalizeHistory ((1:ℝ):ℂ) vs, ∃ t ∈ Icc (0:ℝ) b, f = (t:ℂ) • g := by
  induction vs with
  | nil => simp [normalizeHistory] at mem
  | cons v tail ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst f
      by_cases ht : tail.length = 0
      · left
        simp [normalizeHistory,ht]
      right
      have keep : b^tail.length ≤ b := by
        have step : tail.length=tail.length-1+1 := by omega
        rw [step,pow_succ]
        exact mul_le_of_le_one_left small.1 (pow_le_one₀ small.1 small.2)
      exact ⟨v,by simp [normalizeHistory], b^tail.length,
        ⟨pow_nonneg small.1 _,keep⟩,by rw [Complex.ofReal_pow]⟩
    · rcases ih later with zero | ⟨g,hg,t,ht,eq⟩
      · left
        exact List.mem_cons_of_mem _ zero
      · exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,t,ht,eq⟩

open MvPolynomial in
private theorem freshRadial_scale_envelope (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) (t : ℝ) (f : MvPolynomial (Fin n) ℂ) :
    envelopeRow m H i ((t:ℂ) • f)=(t:ℂ) • envelopeRow m H i f := by
  simp only [envelopeRow,smul_eq_C_mul,pderiv_C_mul]
  ring

private theorem freshRadial_poly_jet {J : ℕ} {z : X} {P C t : ℝ}
    (ht : 0 ≤ t) (pay : t*P ≤ C) (f : MvPolynomial (Fin n) ℂ)
    (jet : SpatialObserverJet J z (fun x => MvPolynomial.eval (fun i => (x i:ℂ)) f) P) :
    SpatialObserverJet J z (fun x => MvPolynomial.eval (fun i => (x i:ℂ)) ((t:ℂ) • f)) C := by
  have same : (fun x : X => MvPolynomial.eval (fun i => (x i:ℂ)) ((t:ℂ) • f)) =
      t • (fun x : X => MvPolynomial.eval (fun i => (x i:ℂ)) f) := by
    funext x
    rw [MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,Pi.smul_apply,Complex.real_smul]
  rw [same]
  exact (jet.scale isOpen_univ (subset_univ _) t).increase (by rwa [abs_of_nonneg ht])

/-- Keep the original zero-width column at its true price. Every other
normalized Hermite coefficient, including its chirp, pays at least one
power of the width before evaluation and differentiation. -/
theorem freshRadial_column_scale {J : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {y : X} {vs : List Col} {m b P C : ℝ}
    (small : b ∈ Icc (0:ℝ) 1) (hP : 0 ≤ P) (paid : b*P ≤ C)
    (first : PrimaryColumnJets J m H y 0 vs C)
    (later : PrimaryColumnJets J m H y 1 vs P) :
    PrimaryColumnJets J m H y b vs C := by
  intro f h i
  rcases freshRadial_column_split vs small h with f₀ | ⟨g,hg,t,ht,rfl⟩
  · exact first f f₀ i
  have p := (mul_le_mul_of_nonneg_right ht.2 hP).trans paid
  have gJet := later g hg i
  simp only [Pi.smul_apply]
  refine ⟨freshRadial_poly_jet ht.1 p (g i) gJet.1,?_⟩
  intro l
  rw [freshRadial_scale_envelope]
  exact freshRadial_poly_jet ht.1 p _ (gJet.2 l)

private theorem freshRadial_ratio_product (b h : ℂ) (vs : List Col) :
    normalizeHistory b (normalizeHistory h vs) = normalizeHistory (b*h) vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    simp only [normalizeHistory,normalizeHistory_length,mul_pow,smul_smul,ih]

/-- Reuse the charged normalized history at the paid angular width h.
The true new sampling width is b*h, not b. -/
theorem freshRadial_column_ratio {J : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {y : X} {vs : List Col} {m b h P C : ℝ}
    (small : b ∈ Icc (0:ℝ) 1) (hP : 0 ≤ P) (paid : b*P ≤ C)
    (first : PrimaryColumnJets J m H y 0 vs C)
    (later : PrimaryColumnJets J m H y h vs P) :
    PrimaryColumnJets J m H y (b*h) vs C := by
  have zero : PrimaryColumnJets J m H y 0 (normalizeHistory (h:ℂ) vs) C := by
    unfold PrimaryColumnJets
    rw [freshRadial_ratio_product, Complex.ofReal_zero,zero_mul]
    simpa only [PrimaryColumnJets,Complex.ofReal_zero] using first
  have full : PrimaryColumnJets J m H y 1 (normalizeHistory (h:ℂ) vs) P := by
    unfold PrimaryColumnJets
    rw [freshRadial_ratio_product,Complex.ofReal_one,one_mul]
    exact later
  have price := freshRadial_column_scale small hP paid zero full
  unfold PrimaryColumnJets at price ⊢
  rw [freshRadial_ratio_product,←Complex.ofReal_mul] at price
  exact price

theorem freshRadial_jet_ratio {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : ℕ} {U : Set X} {x : X} {v h : Pos} {P C : ℝ}
    {f : X → H} (hj : ForcingJet J h U {x} f P) (hC : 0 ≤ C)
    (hv : (v:ℝ) ≤ (h:ℝ)) (hs : (v:ℝ)*P ≤ (h:ℝ)*C)
    (value : ‖f x‖ ≤ C) : ForcingJet J v U {x} f C := by
  refine ⟨hj.smooth,hj.budget.1,hC,?_⟩
  intro j hj' y hy
  have ey : y = x := mem_singleton_iff.mp hy
  subst y
  cases j with
  | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using value
  | succ j =>
    have ratio : (v:ℝ)/(h:ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨(div_pos v.property h.property).le,(div_le_one h.property).mpr hv⟩
    have money : ((v:ℝ)/(h:ℝ))*P ≤ C := by
      rw [div_mul_eq_mul_div,div_le_iff₀ h.property,mul_comm C]; exact hs
    rw [← div_mul_cancel₀ (v:ℝ) h.property.ne']
    exact freshRadial_scaled_positive_order (Nat.succ_pos j) ratio h.property.le
      (norm_nonneg _) (hj.budget.2.2 _ hj' x (mem_singleton x)) money

/-- Read only two unfunded, unweighted entries along an actual segment.
In particular the connection contributes exactly zero at this gate. -/
theorem freshRadial_segment_low (T : PrimaryStressArrays n κ) {m d C : ℝ}
    {z Y₀ : X} (nn : 0 ≤ C)
    (carrier : ∀ a i, ∀ t ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ (fun u => Complex.I * T.carrier u a i)
        (z+(t*d*(Real.sqrt (2*m))⁻¹) • Y₀)‖ ≤ C)
    (direction : ∀ l a i, ∀ t ∈ Icc (0:ℝ) 1,
      ‖T.direction l (z+(t*d*(Real.sqrt (2*m))⁻¹) • Y₀) a i‖ ≤ C) :
    T.Segment 0 0 m z Y₀ d 0 C := by
  refine ⟨?_,?_,?_⟩
  · intro j hj a i t ht q hq
    obtain rfl := Nat.eq_zero_of_le_zero hj
    obtain rfl := Nat.eq_zero_of_le_zero hq
    simp only [Nat.add_zero,zero_add,pow_zero,one_mul,norm_iteratedFDeriv_one]
    exact carrier a i t ht
  · intro j hj l a i t ht q hq
    obtain rfl := Nat.eq_zero_of_le_zero hj
    obtain rfl := Nat.eq_zero_of_le_zero hq
    simpa only [Nat.add_zero,pow_zero,one_mul,norm_iteratedFDeriv_zero] using direction l a i t ht
  · intro j hj a i t ht q hq
    rw [zero_pow (show max 1 j + q ≠ 0 by omega), zero_mul]
    exact nn

/-- Compactness is now charged only in the admissible width. The quoted
segment price itself is independent of the number of paid derivatives,
the Hermite grade, and any late bounds for connection derivatives. -/
theorem freshRadial_segment_preprice (T : PrimaryStressArrays n κ) (J s : ℕ)
    (O K : Set X) (op : IsOpen O) (compact : IsCompact K) (inside : K ⊆ O)
    (regular : T.Regular O) {C : ℝ} (nn : 0 < C) :
    ∃ cap > (0:ℝ), ∀ (m : ℝ) (z Y₀ : X) (d : ℝ) (b : Pos), (b:ℝ) ≤ cap →
    (∀ t∈Icc (0:ℝ) 1,z+(t*d*(Real.sqrt (2*m))⁻¹) • Y₀ ∈ K) →
    T.Segment 0 0 m z Y₀ d 0 C → T.Segment J s m z Y₀ d b C := by
  obtain ⟨P,hP,buy⟩ := T.exists_compact_segment_price J s O K op compact inside regular
  have pp : 0 < 1+P := by positivity
  refine ⟨min 1 (C/(1+P)),lt_min zero_lt_one (div_pos nn pp),?_⟩
  intro m z Y₀ d b small segment first
  have pay := (le_div_iff₀ pp).mp (small.trans (min_le_right _ _))
  have spent : (b:ℝ) * P ≤ C :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) b.property.le).trans pay
  exact freshRadial_segment_scale T ⟨b.property.le,small.trans (min_le_left _ _)⟩ spent first
    (buy m z Y₀ d ⟨1,one_pos⟩ le_rfl segment)

#print axioms freshRadial_segment_scale
#print axioms freshRadial_column_scale
#print axioms freshRadial_segment_low
#print axioms freshRadial_segment_preprice
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
