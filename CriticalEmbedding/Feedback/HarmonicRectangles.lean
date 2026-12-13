import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Feedback.ProjectionSeries

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Endpoint
open scoped BigOperators Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {S K I : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [Fintype I]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Evaluate the terminal kernel error on the truncated inverse. Only fixed basis
readings enter its price, while the order of the drift can be chosen separately. -/
theorem ForcingJet.registered_series_tests [FiniteDimensional ℝ K] {J : ℕ} {d : Pos} {U Z : Set X}
    (op : IsOpen U) (sub : Z ⊆ U) (A : X → S →L[ℝ] S) (B : S →L[ℝ] S)
    (idem : ∀ y ∈ U, ∀ v, A y (A y v) = A y v)
    (back : S →L[ℝ] K) (basis : Module.Basis I ℝ K) (rem : X → K →ₗ[ℝ] ℂ)
    (fee : I → ℝ) (C Δ : ℝ) (j : ℕ)
    (fixed : ∀ i, ForcingJet J d U Z (fun y ↦ rem y (basis i)) (fee i))
    (proj : ForcingJet J d U Z A C) (diff : ForcingJet J d U Z (fun y ↦ A y-B) Δ)
    (small : (2:ℝ)^J*Δ ≤ 1/2) :
    let read := fun i ↦ Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * 2)) * fee i
    let drift := (2:ℝ)^J*C*((2:ℝ)^J*Δ)^(j+1)
    0 ≤ price ∧ 0 ≤ drift ∧
    (∀ v, ForcingJet J d U Z
      (fun y ↦ rem y (back (registeredProjectionSeries (A y-B) v j))) (price*‖v‖)) ∧
    (∀ v, ForcingJet J d U Z (fun y ↦ -(A y ((⇑(A y-B))^[j+1] v))) (drift*‖v‖)) := by
  intro read price drift
  have series := ForcingJet.registered_projection_series op sub A B idem proj diff small
  refine ⟨?_,?_,?_,?_⟩
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (by norm_num)))) (fixed i).budget.2.1
  · have hc := proj.budget.2.1
    have hd := diff.budget.2.1
    dsimp only [drift]
    positivity
  · intro v
    have moving := ForcingJet.linear op sub back (series v j).1
    apply (ForcingJet.moving_complex_test basis rem _ op sub moving fixed).increase
    dsimp only [price,read]
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl (fun i _ ↦ by ring))
  · intro v
    apply ForcingJet.congr op sub (series v j).2
    intro y hy
    exact (registered_projection_error (A y) B (idem y hy) v j).symm

#print axioms ForcingJet.registered_series_tests

/-- At each later step the profile solver takes the negative of the preceding
kernel error. The carrier and the initial half row enter at the first step. -/
theorem registered_harmonic_feedback {L : ℕ}
    (A B : S →L[ℝ] S) (idem : ∀ u, A (A u) = A u) (back : S →L[ℝ] K)
    (p : ℂ) (row : S →L[ℝ] ℂ) (hom : Fin (L+1) → S →L[ℝ] ℂ)
    (rem : Fin (L+1) → K →ₗ[ℝ] ℂ)
    (first : ∀ u, hom 0 (A (B u)) = p * (row (A (B u))/2 + rem 0 (back u)))
    (nextStep : ∀ i : Fin L, ∀ u, hom i.succ (A (B u)) =
      p * (-rem i.castSucc (back u) + rem i.succ (back u))) (v : S) (j : ℕ) :
    let q := registeredProjectionSeries (A-B) v j
    let drift := -(A ((⇑(A-B))^[j+1] v))
    p * (row v - row (A v)) + 2 * (∑ i, hom i (A v)) - p * row v =
      2*p*rem (Fin.last L) (back q) + p*row drift - 2*((∑ i, hom i) drift) := by
  intro q drift
  let input : Fin (L+1) → S → ℂ := Fin.cases
    (fun u ↦ row (A (B u))/2) (fun i u ↦ -rem i.castSucc (back u))
  have solve (i : Fin (L+1)) (u : S) :
      hom i (A (B u)) = p * (input i u + rem i (back u)) := by
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · simpa only [input,Fin.cases_zero] using first u
    · simpa only [input,Fin.cases_succ] using nextStep a u
  rw [ContinuousLinearMap.sum_apply]
  exact registered_harmonic_telescope A B idem v j p row.toLinearMap
    (fun i ↦ (hom i).toLinearMap) input (fun i u ↦ rem i (back u))
    (fun _ ↦ by simp only [input,Fin.cases_zero]) solve
    (fun i u ↦ by simp only [input,Fin.cases_succ])

#print axioms registered_harmonic_feedback

/-- Price the strain defect of the whole finite return from the individual
homogeneous rows and the last fixed kernel readings. Intermediate kernel
errors cancel before any absolute values or derivatives are taken. -/
theorem ForcingJet.registered_harmonic_residual [FiniteDimensional ℝ K]
    {J L : ℕ} {d : Pos} {U Z : Set X}
    (op : IsOpen U) (sub : Z ⊆ U) (A : X → S →L[ℝ] S) (B : S →L[ℝ] S)
    (idem : ∀ y ∈ U, ∀ v, A y (A y v) = A y v)
    (back : S →L[ℝ] K) (basis : Module.Basis I ℝ K)
    (phase : X → ℂ) (row : X → S →L[ℝ] ℂ)
    (hom : Fin (L+1) → X → S →L[ℝ] ℂ) (rem : Fin (L+1) → X → K →ₗ[ℝ] ℂ)
    (fee : I → ℝ) (C Δ P R : ℝ) (H : Fin (L+1) → ℝ) (j : ℕ)
    (first : ∀ y ∈ U, ∀ u, hom 0 y (A y (B u)) =
      phase y * (row y (A y (B u))/2 + rem 0 y (back u)))
    (nextStep : ∀ y ∈ U, ∀ i : Fin L, ∀ u, hom i.succ y (A y (B u)) =
      phase y * (-rem i.castSucc y (back u) + rem i.succ y (back u)))
    (fixed : ∀ i, ForcingJet J d U Z (fun y ↦ rem (Fin.last L) y (basis i)) (fee i))
    (proj : ForcingJet J d U Z A C) (diff : ForcingJet J d U Z (fun y ↦ A y-B) Δ)
    (small : (2:ℝ)^J*Δ ≤ 1/2) (carrier : ForcingJet J d U Z phase P)
    (forcing : ForcingJet J d U Z row R) (stress : ∀ i, ForcingJet J d U Z (hom i) (H i)) :
    let read := fun i ↦ Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * 2)) * fee i
    let drift := (2:ℝ)^J*C*((2:ℝ)^J*Δ)^(j+1)
    ∀ v, ForcingJet J d U Z
      (fun y ↦ phase y * (row y v - row y (A y v)) +
        2 * (∑ i, hom i y (A y v)) - phase y * row y v)
      (doubleReturnResidualFee J P price R (∑ i, H i) drift * ‖v‖) := by
  intro read price drift v
  obtain ⟨_,_,kernel,slide⟩ := ForcingJet.registered_series_tests op sub A B idem back basis
    (rem (Fin.last L)) fee C Δ j fixed proj diff small
  have total := ForcingJet.sum op sub Finset.univ hom H (fun i _ ↦ stress i)
  have paid := double_return_residual_jet op sub phase
    (fun y ↦ rem (Fin.last L) y (back (registeredProjectionSeries (A y-B) v j)))
    row (fun y ↦ ∑ i, hom i y) (fun y ↦ -(A y ((⇑(A y-B))^[j+1] v)))
    P price R (∑ i, H i) drift ‖v‖ carrier (kernel v) forcing total (slide v)
  apply ForcingJet.congr op sub paid
  intro y hy
  exact registered_harmonic_feedback (A y) B (idem y hy) back (phase y) (row y)
    (fun i ↦ hom i y) (fun i ↦ rem i y) (first y hy) (nextStep y hy) v j

#print axioms ForcingJet.registered_harmonic_residual

theorem registered_harmonic_support_compact (c : X) {d : ℝ} (hd : 0 < d)
    (χ : X → ℝ) (compact : HasCompactSupport χ) :
    IsCompact {y : X | c+d • y ∈ tsupport χ} := by
  have eq : {y : X | c+d • y ∈ tsupport χ} = (fun x : X => d⁻¹ • (x-c)) '' tsupport χ := by
    ext y
    constructor
    · intro h
      exact ⟨c+d • y,h,by simp only [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]⟩
    · rintro ⟨x,hx,rfl⟩
      change c+d • (d⁻¹ • (x-c)) ∈ tsupport χ
      rwa [smul_smul,mul_inv_cancel₀ hd.ne',one_smul,add_comm c,sub_add_cancel]
  rw [eq]
  exact (show IsCompact (tsupport χ) from compact).image
    ((continuous_id.sub continuous_const).const_smul d⁻¹)

#print axioms registered_harmonic_support_compact

open scoped ContDiff

-- Work in the offset variable. No dilation factor is included in these
-- estimates, since the next physical row solver uses Schwartz seminorms.
theorem registered_weighted_extension {U Z : Set X}
    (op : IsOpen U) (compact : IsCompact Z) (sub : Z ⊆ U)
    (u : X → ℂ) (smooth : ContDiffOn ℝ ∞ u U) (zero : ∀ y ∈ U, y ∉ Z → u y = 0) :
    ∃ f : SchwartzMap X ℂ, EqOn (f : X → ℂ) u U ∧ tsupport (f : X → ℂ) ⊆ Z ∧
      ∀ (k l : ℕ) {C : ℝ}, 0 ≤ C →
        (∀ y ∈ Z, ‖y‖^k * ‖iteratedFDeriv ℝ l u y‖ ≤ C) →
        SchwartzMap.seminorm ℝ k l f ≤ C := by
  classical
  let g := U.indicator u
  have agrees (y : X) (hy : y ∈ U) : g =ᶠ[𝓝 y] u := by
    filter_upwards [op.mem_nhds hy] with z hz
    exact Set.indicator_of_mem hz _
  have small : tsupport g ⊆ Z := by
    apply closure_minimal _ compact.isClosed
    intro y h
    by_contra hz
    by_cases hy : y ∈ U
    · exact h ((agrees y hy).eq_of_nhds.trans (zero y hy hz))
    · exact h (Set.indicator_of_notMem hy _)
  have regular : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport g
    · have hit := sub (small hy)
      exact (smooth.contDiffAt (op.mem_nhds hit)).congr_of_eventuallyEq (agrees y hit)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)
  have fin : HasCompactSupport g := compact.of_isClosed_subset (isClosed_tsupport _) small
  refine ⟨fin.toSchwartzMap regular, fun y hy => (agrees y hy).eq_of_nhds, small, ?_⟩
  intro k l C hC bound
  apply SchwartzMap.seminorm_le_bound ℝ k l _ hC
  intro y
  change ‖y‖^k * ‖iteratedFDeriv ℝ l g y‖ ≤ C
  by_cases hy : y ∈ Z
  · rw [((agrees y (sub hy)).iteratedFDeriv ℝ l).eq_of_nhds]
    exact bound y hy
  · have off : g =ᶠ[𝓝 y] (fun _ : X => (0:ℂ)) :=
      notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport g from fun h => hy (small h))
    rw [(off.iteratedFDeriv ℝ l).eq_of_nhds]
    cases l with
    | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using hC
    | succ l =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℂ),Pi.zero_apply,norm_zero,mul_zero]
      exact hC

theorem registered_postcomp_rectangle {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T : E₁ →L[ℝ] E₂) (f : SchwartzMap X E₁) (s : Finset (ℕ × ℕ)) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ k l, (k,l) ∈ s → SchwartzMap.seminorm ℝ k l f ≤ C) :
    (s.sup (schwartzSeminormFamily ℝ X E₂)) (SchwartzMap.postcompCLM T f) ≤ ‖T‖ * C := by
  apply Seminorm.finset_sup_apply_le (mul_nonneg (norm_nonneg _) hC)
  intro i hi
  exact (CriticalEmbedding.SignedPencils.P04.schwartz_seminorm_postcompCLM_le T f i.1 i.2).trans
    (mul_le_mul_of_nonneg_left (bound i.1 i.2 hi) (norm_nonneg T))

/-- A compactly supported kernel remainder can be fed back into the same
two-column solver. The scalar tests and both complementary rows come from
one negative source. Its price is valid for every finite input rectangle
chosen by the solver, including a different rectangle at each step. -/
theorem registered_harmonic_next_input [FiniteDimensional ℝ K] {U Z : Set X}
    (op : IsOpen U) (compact : IsCompact Z) (sub : Z ⊆ U)
    (basis : Module.Basis I ℝ K) (tests : Fin 2 → K) (rem : X → K →ₗ[ℝ] ℂ)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (fun y => rem y (basis i)) U)
    (zero : ∀ y ∈ U, y ∉ Z → ∀ i, rem y (basis i) = 0) :
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ K ℂ (basis.coord i).toContinuousLinearMap
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
    ∃ F : SchwartzMap X (K →L[ℝ] ℂ),
      let input := fun j => SchwartzMap.postcompCLM (evaluate j) F
      let r := SchwartzMap.postcompCLM re F
      let s := SchwartzMap.postcompCLM im F
      tsupport (F : X → K →L[ℝ] ℂ) ⊆ Z ∧
      (∀ y ∈ U, ∀ q, F y q = -rem y q) ∧
      (∀ j y, input j y = (r y (tests j) : ℂ) + Complex.I * (s y (tests j) : ℂ)) ∧
      (∀ χ : X → ℝ, (∀ y ∈ Z, χ y = 1) → ∀ y ∈ U, ∀ q,
        (χ y : ℂ) * ((r y q : ℂ) + Complex.I * (s y q : ℂ)) = -rem y q) ∧
      ∀ (ids : Finset (ℕ × ℕ)) (fee : I → ℝ), (∀ i, 0 ≤ fee i) →
        (∀ i k l, (k,l) ∈ ids → ∀ y ∈ Z,
          ‖y‖^k * ‖iteratedFDeriv ℝ l (fun z => rem z (basis i)) y‖ ≤ fee i) →
        let price := ∑ i, ‖attach i‖ * fee i
        (∀ j, (ids.sup (schwartzSeminormFamily ℂ X ℂ)) (input j) ≤ ‖evaluate j‖ * price) ∧
        (ids.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ K))) r ≤ ‖re‖ * price ∧
        (ids.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ K))) s ≤ ‖im‖ * price := by
  classical
  intro attach evaluate re im
  choose f agrees support prices using fun i =>
    registered_weighted_extension op compact sub (fun y => rem y (basis i))
      (smooth i) (fun y hy hz => zero y hy hz i)
  let part := fun i => SchwartzMap.postcompCLM (attach i) (f i)
  let F := -(∑ i, part i)
  have sum (y : X) (q : K) : F y q = -∑ i, (basis.repr q i) • (f i y) := by
    change -((∑ i, part i) y q) = _
    rw [SchwartzMap.sum_apply, ContinuousLinearMap.sum_apply] <;> rfl
  have supp : tsupport (F : X → K →L[ℝ] ℂ) ⊆ Z := by
    apply closure_minimal _ compact.isClosed
    intro y hy
    by_contra hz
    apply hy
    apply ContinuousLinearMap.ext
    intro q
    rw [sum]
    have off (i : I) : f i y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (support i h))
    simp only [off,smul_zero,Finset.sum_const_zero,neg_zero,ContinuousLinearMap.zero_apply]
  have answer (y : X) (hy : y ∈ U) (q : K) : F y q = -rem y q := by
    rw [sum]
    have eq := congrArg (rem y) (basis.sum_repr q)
    rw [map_sum] at eq
    simp only [map_smul] at eq
    simp only [fun i => agrees i hy, eq]
  refine ⟨F, ?_⟩
  intro input r s
  have rows (y : X) (q : K) : (r y q : ℂ) + Complex.I * (s y q : ℂ) = F y q := by
    change ((F y q).re : ℂ) + Complex.I * ((F y q).im : ℂ) = F y q
    rw [mul_comm Complex.I, Complex.re_add_im]
  refine ⟨supp,answer,fun j y => (rows y (tests j)).symm,?_,?_⟩
  · intro χ one y hy q
    rw [rows, ← answer y hy q]
    by_cases hz : y ∈ Z
    · rw [one y hz,Complex.ofReal_one,one_mul]
    · have off : F y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (supp h))
      rw [off,ContinuousLinearMap.zero_apply,mul_zero]
  · intro ids fee nonneg paid price
    have hprice : 0 ≤ price := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg (attach i)) (nonneg i)
    have bound (k l : ℕ) (h : (k,l) ∈ ids) : SchwartzMap.seminorm ℝ k l F ≤ price := by
      dsimp only [F]
      rw [map_neg_eq_map]
      calc
        _ ≤ ∑ i, SchwartzMap.seminorm ℝ k l (part i) :=
          Finset.map_sum_le_sum (SchwartzMap.seminorm ℝ k l) _ _
        _ ≤ price := Finset.sum_le_sum fun i _ =>
          (CriticalEmbedding.SignedPencils.P04.schwartz_seminorm_postcompCLM_le (attach i) (f i) k l).trans
            (mul_le_mul_of_nonneg_left (prices i k l (nonneg i) (paid i k l h)) (norm_nonneg _))
    refine ⟨?_,registered_postcomp_rectangle re F ids hprice bound,
      registered_postcomp_rectangle im F ids hprice bound⟩
    intro j
    have eq : (ids.sup (schwartzSeminormFamily ℝ X ℂ)) (input j) =
        (ids.sup (schwartzSeminormFamily ℂ X ℂ)) (input j) := by
      rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]
      rfl
    rw [← eq]
    exact registered_postcomp_rectangle (evaluate j) F ids hprice bound

#print axioms registered_weighted_extension
#print axioms registered_postcomp_rectangle
#print axioms registered_harmonic_next_input

/-- Use the same gain for the terminal kernel tests and the projection drift.
The prices at earlier steps may refer to larger derivative rectangles. -/
private theorem registered_return_geometric {J L : ℕ} (x : Fin (L+1) → ℝ)
    {g M P R H C Δ : ℝ} (hg : 0 ≤ g) (hp : 0 ≤ P) (hr : 0 ≤ R)
    (hh : 0 ≤ H) (hc : 0 ≤ C) (hd : 0 ≤ Δ) (slide : (2:ℝ)^J*Δ ≤ g)
    (start : x 0 ≤ M*g) (step : ∀ i : Fin L, x i.succ ≤ x i.castSucc*g) :
    doubleReturnResidualFee J P (x (Fin.last L)) R H ((2:ℝ)^J*C*((2:ℝ)^J*Δ)^(L+1)) ≤
      doubleReturnResidualFee J P M R H ((2:ℝ)^J*C)*g^(L+1) := by
  have bound (i : Fin (L+1)) : x i ≤ M*g^(i.val+1) := by
    induction i using Fin.induction with
    | zero => simpa using start
    | succ i ih =>
      refine (step i).trans ((mul_le_mul_of_nonneg_right ih hg).trans_eq ?_)
      change M*g^(i.val+1)*g = M*g^(i.val+1+1)
      rw [pow_succ g (i.val+1),mul_assoc]
  have terminal : x (Fin.last L) ≤ M*g^(L+1) := bound (Fin.last L)
  have drift := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) slide (L+1))
    (show 0 ≤ (2:ℝ)^J*C by positivity)
  have left := mul_le_mul_of_nonneg_left terminal (show 0 ≤ (2:ℝ)^J*P by positivity)
  have middle := mul_le_mul_of_nonneg_left drift (show 0 ≤ (2:ℝ)^J*R by positivity)
  have right := mul_le_mul_of_nonneg_left drift (show 0 ≤ (2:ℝ)^J*H by positivity)
  unfold doubleReturnResidualFee
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left left (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left middle (show 0 ≤ (2:ℝ)^J*P by positivity)))
    (mul_le_mul_of_nonneg_left right (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  ring

/-- The fixed price remains outside the power of the amplitude. -/
private theorem registered_return_depth (n r : ℕ) {h K : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (hk : 0 ≤ K) :
    (K*h^(physicalFeedbackGain r))^(nativeGridFeedbackDepth n r+1) ≤
      K^(nativeGridFeedbackDepth n r+1)*h^(3:ℝ) := by
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp small (nativeGridFeedbackDepth_spec n r).2)
    (pow_nonneg hk _)

/-- The inverse spectral gap and the change of harmonic scale are charged once.
The window bound uses the determinant reserve truncated at one. -/
private theorem registered_harmonic_gap_gain {W b h gap C : ℝ} {r : ℕ} {m : ℤ}
    (lo : 1 ≤ m) (hi : m ≤ 4) (positive : 0 < W)
    (tiny : Real.sqrt W ≤ 1/2) (fit : Real.sqrt W ≤ b) (one : b ≤ 1)
    (pg : 0 < gap)
    (window : Real.sqrt W/(b*min 1 gap) ≤ C*h^(physicalFeedbackGain r)) :
    registeredHarmonicScale W m/min 1 (2*b)*(1+gap⁻¹) ≤ 4*C*h^(physicalFeedbackGain r) := by
  have scale := (registered_harmonic_scale lo hi positive tiny fit one).2.2.2.2.2.2.2.2.1
  have bp : 0 < b := (Real.sqrt_pos.2 positive).trans_le fit
  have mp : 0 < min 1 gap := lt_min zero_lt_one pg
  have upper : 1+gap⁻¹ ≤ 2*(min 1 gap)⁻¹ := by
    have a := one_div_le_one_div_of_le mp (min_le_left 1 gap)
    have b' := one_div_le_one_div_of_le mp (min_le_right 1 gap)
    simp only [one_div,inv_one] at a b'
    linarith only [a,b']
  calc
    _ ≤ 2*Real.sqrt W/b*(2*(min 1 gap)⁻¹) :=
      mul_le_mul scale upper (by positivity) (by positivity)
    _ = 4*(Real.sqrt W/(b*min 1 gap)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ 4*(C*h^(physicalFeedbackGain r)) := mul_le_mul_of_nonneg_left window (by norm_num)
    _ = _ := by ring

#print axioms registered_return_geometric
#print axioms registered_return_depth
#print axioms registered_harmonic_gap_gain

set_option maxHeartbeats 2800000 in
/-- Charge the full harmonic return from the one-step prices, including
the projection drift. The leading constant stays outside the power of h. -/
theorem ForcingJet.registered_harmonic_high_gain [FiniteDimensional ℝ K]
    {J L r : ℕ} {d : Pos} {U Z : Set X} {h W b gap κ D₀ : ℝ} {m : ℤ}
    (depth : L = nativeGridFeedbackDepth n r)
    (hp : 0 < h) (hs : h ≤ 1) (lo : 1 ≤ m) (hi : m ≤ 4) (positive : 0 < W)
    (tiny : Real.sqrt W ≤ 1/2) (fit : Real.sqrt W ≤ b) (one : b ≤ 1)
    (pg : 0 < gap) (nk : 0 ≤ κ) (nd : 0 ≤ D₀)
    (window : Real.sqrt W/(b*min 1 gap) ≤ D₀*h^(physicalFeedbackGain r))
    (op : IsOpen U) (sub : Z ⊆ U) (A : X → S →L[ℝ] S) (B : S →L[ℝ] S)
    (idem : ∀ y ∈ U, ∀ v, A y (A y v) = A y v)
    (back : S →L[ℝ] K) (basis : Module.Basis I ℝ K)
    (phase : X → ℂ) (row : X → S →L[ℝ] ℂ)
    (hom : Fin (L+1) → X → S →L[ℝ] ℂ) (rem : Fin (L+1) → X → K →ₗ[ℝ] ℂ)
    (fee : Fin (L+1) → I → ℝ) (C Δ P R M₀ : ℝ) (H : Fin (L+1) → ℝ)
    (first : ∀ y ∈ U, ∀ u, hom 0 y (A y (B u)) =
      phase y * (row y (A y (B u))/2 + rem 0 y (back u)))
    (nextStep : ∀ y ∈ U, ∀ i : Fin L, ∀ u, hom i.succ y (A y (B u)) =
      phase y * (-rem i.castSucc y (back u) + rem i.succ y (back u)))
    (fixed : ∀ a i, ForcingJet J d U Z (fun y ↦ rem a y (basis i)) (fee a i))
    (proj : ForcingJet J d U Z A C) (diff : ForcingJet J d U Z (fun y ↦ A y-B) Δ)
    (small : (2:ℝ)^J*Δ ≤ 1/2) (carrier : ForcingJet J d U Z phase P)
    (forcing : ForcingJet J d U Z row R) (stress : ∀ i, ForcingJet J d U Z (hom i) (H i)) :
    let read := fun i ↦ Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := fun a => ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * 2)) * fee a i
    let g := κ*(registeredHarmonicScale W m/min 1 (2*b)*(1+gap⁻¹))
    let bill := doubleReturnResidualFee J P M₀ R (∑ i, H i) ((2:ℝ)^J*C)
    0 ≤ M₀ → (2:ℝ)^J*Δ ≤ g → price 0 ≤ M₀*g →
    (∀ i : Fin L, price i.succ ≤ price i.castSucc*g) →
    ∀ v, ForcingJet J d U Z
      (fun y ↦ phase y * (row y v - row y (A y v)) +
        2 * (∑ i, hom i y (A y v)) - phase y * row y v)
      (bill * (κ*(4*D₀))^(L+1) * h^(3:ℝ) * ‖v‖) := by
  intro read price g bill nm slide start step v
  have cp := proj.budget.2.1
  have dp := diff.budget.2.1
  have pp := carrier.budget.2.1
  have rp := forcing.budget.2.1
  have sump : 0 ≤ ∑ i, H i := Finset.sum_nonneg fun i _ => (stress i).budget.2.1
  have bp : 0 ≤ bill := by
    dsimp only [bill,doubleReturnResidualFee]
    positivity
  have gp : 0 ≤ g := le_trans (mul_nonneg (by positivity) dp) slide
  have bound : g ≤ κ*(4*D₀)*h^(physicalFeedbackGain r) := by
    rw [mul_assoc κ]
    exact mul_le_mul_of_nonneg_left (registered_harmonic_gap_gain lo hi positive tiny fit one pg window) nk
  have terminal : g^(L+1) ≤ (κ*(4*D₀))^(L+1)*h^(3:ℝ) := by
    rw [depth]
    exact (pow_le_pow_left₀ gp bound _).trans (registered_return_depth n r hp hs (by positivity))
  have last := registered_return_geometric price gp pp rp sump cp dp slide start step
  have raw := ForcingJet.registered_harmonic_residual op sub A B idem back basis phase row
    hom rem (fee (Fin.last L)) C Δ P R H L first nextStep (fixed (Fin.last L))
    proj diff small carrier forcing stress v
  apply raw.increase
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  rw [mul_assoc bill]
  exact last.trans (mul_le_mul_of_nonneg_left terminal bp)

#print axioms ForcingJet.registered_harmonic_high_gain

section HarmonicRectangles
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped ContDiff

/-- Pull back the exact weight and derivative rectangle required by a Taylor
remainder through the two-row solver. All input indices are fixed by its
order table, independently of the input fields and the spectral gap. -/
theorem registered_profile_rectangle (J : ℕ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ) (A B : SchwartzMap X ℂ)
    {U V gap : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*U*V*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) :
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i ↦ ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*U*V
    ordinarySchwartzRectangle n J A + ordinarySchwartzRectangle n J B ≤ price*(1+gap⁻¹)*size := by
  classical
  intro out req size price
  let p := schwartzSeminormFamily ℂ X ℂ
  let bill := ∑ i ∈ out, fee i.1 i.2
  have hb : 0 ≤ bill := Finset.sum_nonneg fun i _ ↦ hfee i.1 i.2
  have hs : 0 ≤ size := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have each (i : ℕ × ℕ) (hi : i ∈ out) : p i A + p i B ≤ bill*U*V*(1+gap⁻¹)*size := by
    have one : fee i.1 i.2 ≤ bill := Finset.single_le_sum (fun j _ ↦ hfee j.1 j.2) hi
    have inc : (ids i.1 i.2).sup p ≤ req.sup p :=
      Finset.sup_mono (Finset.subset_biUnion_of_mem (fun i : ℕ × ℕ ↦ ids i.1 i.2) hi)
    exact (cost i.1 i.2).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right one hu) hv) (by positivity))
      (Finset.sum_le_sum fun j _ ↦ inc (input j))
      (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) (by positivity))
  have nn : 0 ≤ bill*U*V*(1+gap⁻¹)*size := by positivity
  have left := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=A) nn
    (fun i hi ↦ (le_add_of_nonneg_right (apply_nonneg (p i) B)).trans (each i hi))
  have right := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=B) nn
    (fun i hi ↦ (le_add_of_nonneg_left (apply_nonneg (p i) A)).trans (each i hi))
  unfold ordinarySchwartzRectangle
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add left right)
    (by positivity : (0:ℝ) ≤ 2^(J+2))).trans_eq ?_
  change _ = ((2:ℝ)^(J+2)*(2*bill)*U*V)*(1+gap⁻¹)*size
  ring

/-- The two offset errors gain one harmonic factor on every requested
derivative and polynomial weight. The cutoff and the complementary
displacement are separate terms of the full kernel remainder. -/
private theorem registered_offset_rectangle_gain
    (J : ℕ) (c : X) (d b K : ℝ) (hd : 0 < d) (fit : d ≤ b) (small : b ≤ 1) (hk : 0 ≤ K)
    (pos neg : (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ))
    (sp : ContDiff ℝ ∞ pos.1) (dp : ∀ i, ContDiff ℝ ∞ (pos.2.1 i)) (gp : ContDiff ℝ ∞ pos.2.2)
    (sn : ContDiff ℝ ∞ neg.1) (dn : ∀ i, ContDiff ℝ ∞ (neg.2.1 i)) (gn : ContDiff ℝ ∞ neg.2.2)
    (cp : OrdinaryOffsetCoefficientPrice b J K pos.1 pos.2.1 pos.2.2)
    (cn : OrdinaryOffsetCoefficientPrice b J K neg.1 neg.2.1 neg.2.2)
    (A B : SchwartzMap X ℂ) {price gap size G : ℝ}
    (hp : 0 ≤ price) (hs : 0 ≤ size) (pg : 0 < gap)
    (priced : ordinarySchwartzRectangle n J A + ordinarySchwartzRectangle n J B ≤ price*(1+gap⁻¹)*size)
    (gain : d/b*(1+gap⁻¹) ≤ G) {k l : ℕ} (hw : k ≤ J) (hl : l ≤ J) (y : X) :
    let remP := ordinaryOffsetRemainder d 2 c pos.1 pos.2.1 pos.2.2 A
    let remN := ordinaryOffsetRemainder d 2 c neg.1 neg.2.1 neg.2.2 B
    (1+‖y‖)^k*(‖iteratedFDeriv ℝ l remP y‖+‖iteratedFDeriv ℝ l remN y‖) ≤
      size * ((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*G) := by
  intro remP remN
  have plus := ordinaryOffsetRemainder_rectangle c d b 2 hd fit small J K hk
    pos.1 pos.2.1 pos.2.2 sp dp gp cp A hw hl y
  have minus := ordinaryOffsetRemainder_rectangle c d b 2 hd fit small J K hk
    neg.1 neg.2.1 neg.2.2 sn dn gn cn B hw hl y
  have bp := hd.trans_le fit
  let rate := ((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price
  have rn : 0 ≤ rate := by dsimp only [rate]; positivity
  calc
    _ ≤ (d/b)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^l*K*
          (ordinarySchwartzRectangle n J A+ordinarySchwartzRectangle n J B) := by
      simpa only [mul_add] using add_le_add plus minus
    _ ≤ (d/b)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^l*K*(price*(1+gap⁻¹)*size) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = size*(rate*(2:ℝ)^l*(d/b*(1+gap⁻¹))) := by dsimp only [rate]; ring
    _ ≤ size*(rate*(2:ℝ)^J*G) := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl) rn)
        gain (by positivity) (by positivity)) hs

#print axioms registered_profile_rectangle
#print axioms registered_offset_rectangle_gain
end HarmonicRectangles

section RegisteredDisplacement
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.Phase1
open Endpoint.PrimaryGaussianTransport
open scoped ContDiff Classical

theorem registered_affine_jet_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (d : Pos) (l : ℕ) (y : X) :
    ‖iteratedFDeriv ℝ l (fun z ↦ f (c+(d:ℝ) • z)) y‖ =
      (d:ℝ)^l * ‖iteratedFDeriv ℝ l f (c+(d:ℝ) • y)‖ := by
  let shift := fun z : X ↦ f (c+z)
  change ‖iteratedFDeriv ℝ l (shift ∘ GlobalEmbedding.Continuation.slowDilation (d:ℝ) d.property.ne') y‖ = _
  have step : iteratedFDeriv ℝ l shift ((d:ℝ) • y) = iteratedFDeriv ℝ l f (c+(d:ℝ) • y) :=
    iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) l c ((d:ℝ) • y)
  rw [GlobalEmbedding.Continuation.norm_iteratedFDeriv_slowDilation shift (d:ℝ) d.property l y,step]

theorem registered_at_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {d : Pos} {U Z : Set X} {x : X} {f : X → V} {C : ℝ}
    (jet : ForcingJet J d U Z f C) (here : x ∈ Z) :
    ForcingJet J d U {x} f C := by
  refine ⟨jet.smooth,jet.budget.1,jet.budget.2.1,?_⟩
  intro l hl y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact jet.budget.2.2 l hl x here

theorem registered_lower_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {d : Pos} {U Z : Set X} {f : X → V} {C : ℝ}
    (jet : ForcingJet (J+1) d U Z f C) : ForcingJet J d U Z f C :=
  ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
    fun l hl ↦ jet.budget.2.2 l (hl.trans (Nat.le_succ _))⟩

private theorem registered_scaled_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {d : Pos} {U Z : Set X} {f : X → V} {C : ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (jet : ForcingJet (J+1) d U Z f C) :
    ForcingJet J d U Z ((d:ℝ) • fderiv ℝ f) C := by
  have raw : ForcingJet J d U Z (fderiv ℝ f) (C/(d:ℝ)) := by
    apply ForcingJet.derivative op jet.smooth (div_nonneg jet.budget.2.1 d.property.le)
    intro l hl x hx
    rw [le_div_iff₀ d.property]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
      jet.budget.2.2 (l+1) (Nat.succ_le_succ hl) x hx
  apply (ForcingJet.scale op sub (d:ℝ) raw).increase
  rw [abs_of_pos d.property,mul_div_cancel₀ _ d.property.ne']

-- Measure the actual profile in physical coordinates at width d. Multiplication
-- by the offset weight takes place after the jet estimate, also at y = 0.
theorem registered_profile_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J p : ℕ) (U : Set X) (c y : X) (d : Pos) (h : SchwartzMap X V) :
    ∃ A : ℝ, ForcingJet J d U {c+(d:ℝ) • y} (fun u ↦ h ((d:ℝ)⁻¹ • (u-c))) A ∧
      ‖y‖^p*A ≤ ∑ i ∈ Finset.range (J+1), SchwartzMap.seminorm ℝ p i h := by
  let f := fun u : X ↦ h ((d:ℝ)⁻¹ • (u-c))
  have sm : ContDiff ℝ ∞ f := h.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have same : (fun z : X ↦ f (c+(d:ℝ) • z)) = (h : X → V) := by
    funext z
    simp only [f,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ d.property.ne',one_smul]
  let cost := fun i ↦ ‖iteratedFDeriv ℝ i (h : X → V) y‖
  refine ⟨∑ i ∈ Finset.range (J+1), cost i,?_,?_⟩
  · refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _),?_⟩
    intro i hi x hx
    rw [Set.mem_singleton_iff.mp hx]
    change (d:ℝ)^i * ‖iteratedFDeriv ℝ i f (c+(d:ℝ) • y)‖ ≤ _
    rw [← registered_affine_jet_norm f c d i y,same]
    exact Finset.single_le_sum (f := cost) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ SchwartzMap.le_seminorm ℝ p i h y

variable {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
local notation "Target₁" => E (criticalDim n)
local notation "axes₁" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "ev₁" => (fun i : Fin n ↦ ContinuousLinearMap.apply ℝ ℝ (axes₁ i))
local notation "dual₁" => (fun i : Fin n ↦ InnerProductSpace.toDual ℝ X (axes₁ i))

-- H is the charge of d times the actual connection reading on each fixed
-- covector. The other summands contain only the moving kernel test.
def registeredDisplacementCost (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (cut projected : ℝ) (H : Fin n → ℝ) : ℝ :=
  let slot := fun i ↦ (2:ℝ)^(J+1)*cut*‖ev₁ i‖
  ∑ i, ((2:ℝ)^J*slot i*H i +
    ∑ l, (2:ℝ)^J*(‖ev₁ l‖*slot i)*(‖mixedStressCovector j (dual₁ l) (dual₁ i)‖*projected))

theorem registered_coordinate_stress
    (j : Vg ≃ₗ[ℝ] SymmetricSquare X) (G : X → Target₁) (k : X → Vg)
    {J : ℕ} {d : Pos} {U Z : Set X} (op : IsOpen U) (sub : Z ⊆ U)
    {C T A : ℝ} {H : Fin n → ℝ}
    (test : ForcingJet J d U Z k T)
    (connection : ∀ i, ForcingJet J d U Z
      (fun x ↦ (d:ℝ)*homogeneousStress j G (fun _ ↦ axes₁ i) x (k x)) (H i))
    (a : Fin n → X → ℝ) (paid : ∀ i, ForcingJet (J+1) d U Z (a i) ((2:ℝ)^(J+1)*C*‖ev₁ i‖*A)) :
    ForcingJet J d U Z
      (fun x ↦ (d:ℝ)*homogeneousStress j G (primaryRealCovector (fun u i ↦ a i u)) x (k x))
      (registeredDisplacementCost j J C T H*A) := by
  let fee := fun i ↦ (2:ℝ)^(J+1)*C*‖ev₁ i‖
  let M := fun i l ↦ mixedStressCovector j (dual₁ l) (dual₁ i)
  let price := fun i l ↦ (2:ℝ)^J*(‖ev₁ l‖*fee i)*(‖M i l‖*T)
  let term := fun i l x ↦ ((d:ℝ)*fderiv ℝ (a i) x (axes₁ l))*M i l (k x)
  have deriv (i l : Fin n) : ForcingJet J d U Z (term i l) (price i l*A) := by
    have left := ForcingJet.linear op sub (ev₁ l) (registered_scaled_derivative op sub (paid i))
    have right := ForcingJet.linear op sub (M i l) test
    apply (ForcingJet.product op sub left right).increase
    dsimp only [price,fee]
    exact le_of_eq (by ring)
  let part := fun i x ↦ a i x * ((d:ℝ)*homogeneousStress j G (fun _ ↦ axes₁ i) x (k x)) +
    ∑ l, term i l x
  let cost := fun i ↦ (2:ℝ)^J*fee i*H i + ∑ l, price i l
  have per (i : Fin n) : ForcingJet J d U Z (part i) (cost i*A) := by
    have left := ForcingJet.product op sub (registered_lower_jet (paid i)) (connection i)
    have right := ForcingJet.sum op sub Finset.univ (term i) (fun l ↦ price i l*A) (fun l _ ↦ deriv i l)
    apply (ForcingJet.add op sub left right).increase
    dsimp only [cost,fee]
    rw [add_mul,Finset.sum_mul]
    exact le_of_eq (by ring)
  have total := ForcingJet.sum op sub Finset.univ part (fun i ↦ cost i*A) (fun i _ ↦ per i)
  rw [← Finset.sum_mul] at total
  apply ForcingJet.congr op sub total
  intro z hz
  have regular (i : Fin n) : DifferentiableAt ℝ (a i) z :=
    ((paid i).smooth.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
  dsimp only
  rw [homogeneousStress_coordinates j G (fun u i ↦ a i u) z regular (k z),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [part,term,M]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem registered_displacement_cost_nonneg
    (j : Vg ≃ₗ[ℝ] SymmetricSquare X) {J : ℕ} {C T : ℝ} {H : Fin n → ℝ}
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hh : ∀ i, 0 ≤ H i) :
    0 ≤ registeredDisplacementCost j J C T H := by
  unfold registeredDisplacementCost
  apply Finset.sum_nonneg
  intro i _
  apply add_nonneg
  · exact mul_nonneg (by positivity) (hh i)
  · exact Finset.sum_nonneg fun l _ ↦ by positivity

-- Recombine the derivative of the cutoff with the homogeneous stress before
-- passing to coordinates. No estimate of a derivative of the inverse row
-- enters this calculation.
theorem registered_cut_stress
    (j : Vg ≃ₗ[ℝ] SymmetricSquare X) (G : X → Target₁) (k : X → Vg)
    (h : X → StrongDual ℝ X) (χ : X → ℝ) (x : X)
    (sh : DifferentiableAt ℝ h x) (sc : DifferentiableAt ℝ χ x) :
    let a := fun z i ↦ χ z*h z (axes₁ i)
    let e := fun z ↦ (InnerProductSpace.toDual ℝ X).symm (h z)
    homogeneousStress j G (primaryRealCovector a) x (k x) =
      χ x * homogeneousStress j G e x (k x) + mixedStressCovector j (fderiv ℝ χ x) (h x) (k x) := by
  intro a e
  have field : primaryRealCovector a = fun z ↦ χ z • e z := by
    funext z
    apply (InnerProductSpace.toDual ℝ X).injective
    rw [map_smul]
    change _ = χ z • InnerProductSpace.toDual ℝ X ((InnerProductSpace.toDual ℝ X).symm (h z))
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hcoord := congrArg (fun g : StrongDual ℝ X ↦ χ z • g) (primaryDerivative_coordinates (h z))
    simp only [primaryRealCovector,a,map_sum,map_smul,mul_smul,Finset.smul_sum] at hcoord ⊢
    exact hcoord.symm
  have se : DifferentiableAt ℝ e x :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x sh
  rw [field,homogeneousStress_cutoff j G χ e sc se,cutoffStress_eq_mixed]
  simp only [e,LinearIsometryEquiv.apply_symm_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- The physical d² complementary displacement retains a factor d after
all requested derivatives in offset coordinates. The price uses exactly
one more derivative of the original cutoff and of the complementary profile. -/
theorem registered_complement_displacement_rectangle
    (j : Vg ≃ₗ[ℝ] SymmetricSquare X) (G : X → Target₁) (k : X → Vg)
    (c : X) (d : Pos) (χ : X → ℝ) (h : SchwartzMap X (StrongDual ℝ X))
    {J : ℕ} {U Z : Set X} (op : IsOpen U) (sub : Z ⊆ U)
    {C T : ℝ} {H : Fin n → ℝ}
    (cut : ForcingJet (J+1) d U Z χ C) (test : ForcingJet J d U Z k T)
    (connection : ∀ i, ForcingJet J d U Z
      (fun x ↦ (d:ℝ)*homogeneousStress j G (fun _ ↦ axes₁ i) x (k x)) (H i))
    (p l : ℕ) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ Z) :
    let x := fun z ↦ c+(d:ℝ) • z
    let e := fun u ↦ (InnerProductSpace.toDual ℝ X).symm (h ((d:ℝ)⁻¹ • (u-c)))
    let rem := fun z ↦ (d:ℝ)^2*(χ (x z)*homogeneousStress j G e (x z) (k (x z)) +
      mixedStressCovector j (fderiv ℝ χ (x z)) (h z) (k (x z)))
    ‖y‖^p * ‖iteratedFDeriv ℝ l rem y‖ ≤ (d:ℝ)*registeredDisplacementCost j J C T H *
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i h := by
  intro x e rem
  let w := fun u : X ↦ h ((d:ℝ)⁻¹ • (u-c))
  let a := fun i u ↦ χ u*w u (axes₁ i)
  have here : {x y} ⊆ U := Set.singleton_subset_iff.mpr (sub hy)
  obtain ⟨A,profile,bound⟩ := registered_profile_at (J+1) p U c y d h
  have slot (i : Fin n) : ForcingJet (J+1) d U {x y} (a i) ((2:ℝ)^(J+1)*C*‖ev₁ i‖*A) := by
    apply (ForcingJet.product op here (registered_at_point cut hy)
      (ForcingJet.linear op here (ev₁ i) profile)).increase
    exact le_of_eq (by ring)
  let form := fun u ↦ (d:ℝ)*homogeneousStress j G (primaryRealCovector (fun z i ↦ a i z)) u (k u)
  let cost := registeredDisplacementCost j J C T H
  have nn : 0 ≤ cost := registered_displacement_cost_nonneg j cut.budget.2.1
    test.budget.2.1 (fun i ↦ (connection i).budget.2.1)
  have charge : ForcingJet J d U {x y} form (cost*A) :=
    registered_coordinate_stress j G k op here (registered_at_point test hy)
      (fun i ↦ registered_at_point (connection i) hy) a slot
  have total : ForcingJet J d U {x y} ((d:ℝ) • form) ((d:ℝ)*(cost*A)) := by
    simpa only [abs_of_pos d.property] using ForcingJet.scale op here (d:ℝ) charge
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  have same : rem =ᶠ[𝓝 y] (fun z ↦ ((d:ℝ) • form) (c+(d:ℝ) • z)) := by
    filter_upwards [(sx.continuousAt (x := y)).preimage_mem_nhds (op.mem_nhds (sub hy))] with z hz
    change x z ∈ U at hz
    have hw : DifferentiableAt ℝ w (x z) :=
      (profile.smooth.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
    have hχ := (cut.smooth.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
    have eq := registered_cut_stress j G k w χ (x z) hw hχ
    change homogeneousStress j G (primaryRealCovector (fun u i ↦ a i u)) (x z) (k (x z)) =
      χ (x z)*homogeneousStress j G e (x z) (k (x z)) +
        mixedStressCovector j (fderiv ℝ χ (x z)) (w (x z)) (k (x z)) at eq
    have inv : w (x z) = h z := by simp [w,x,smul_smul,d.property.ne']
    rw [inv] at eq
    change rem z = (d:ℝ)*((d:ℝ)*homogeneousStress j G
      (primaryRealCovector (fun u i ↦ a i u)) (x z) (k (x z)))
    rw [eq,← mul_assoc,← sq] <;> rfl
  rw [(same.iteratedFDeriv ℝ l).eq_of_nhds,registered_affine_jet_norm]
  calc
    _ ≤ ‖y‖^p*((d:ℝ)*(cost*A)) :=
      mul_le_mul_of_nonneg_left (total.budget.2.2 l hl (x y) (Set.mem_singleton _)) (by positivity)
    _ = (d:ℝ)*cost*(‖y‖^p*A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (mul_nonneg d.property.le nn)

#print axioms registered_affine_jet_norm
#print axioms registered_at_point
#print axioms registered_lower_jet
#print axioms registered_scaled_derivative
#print axioms registered_profile_at
#print axioms registeredDisplacementCost
#print axioms registered_coordinate_stress
#print axioms registered_displacement_cost_nonneg
#print axioms registered_cut_stress
#print axioms registered_complement_displacement_rectangle

section RegisteredConnection
set_option synthInstance.maxSize 640
set_option backward.isDefEq.respectTransparency false

open Installation Correction.Phase1 Smoothing


private def registeredAxisCost {A B H P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (read : A →L[ℝ] B) (out : H →L[ℝ] P) (J : ℕ) (r h : ℝ) : ℝ :=
  ‖out‖ * ((2:ℝ)^J * (‖read‖ * r) * h)

private theorem registered_connection_pair {A B H P V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (read : A →L[ℝ] B →L[ℝ] H) (out : (V →L[ℝ] H) →L[ℝ] P)
    {J : ℕ} {d : Pos} {U Z : Set X} (op : IsOpen U) (sub : Z ⊆ U)
    {f : X → A} {v : X → V →L[ℝ] B} {r h : ℝ}
    (jet : ForcingJet J d U Z f r) (hess : ForcingJet J d U Z v h) :
    ForcingJet J d U Z (fun x ↦ -out ((read (f x)).comp (v x))) (registeredAxisCost read out J r h) :=
  ForcingJet.neg op sub (ForcingJet.linear op sub out
    (ForcingJet.bilinear (V := B →L[ℝ] H) (P := V →L[ℝ] B) (Q := V →L[ℝ] H) op sub
      (ContinuousLinearMap.compL ℝ V B H) (ContinuousLinearMap.norm_compL_le ℝ V B H)
      (ForcingJet.linear op sub read jet) hess))

-- Pair the raw Hessian with the tangent lift of a fixed vector.
def registeredGramReader (a : X) :
    (X →L[ℝ] Target₁) →L[ℝ] (X →L[ℝ] Target₁) →L[ℝ] (X →L[ℝ] ℝ) :=
  let read : (X →L[ℝ] Target₁) →L[ℝ] Target₁ := ContinuousLinearMap.apply ℝ Target₁ a
  let dual : Target₁ →L[ℝ] StrongDual ℝ Target₁ := innerSL ℝ
  (ContinuousLinearMap.compL ℝ X Target₁ ℝ).comp (dual.comp read)

theorem registered_connection_read (j : Vg ≃ₗ[ℝ] SymmetricSquare X) (G : X → Target₁)
    (x a : X) (imm : Injective (fderiv ℝ G x)) :
    homogeneousStress j G (fun _ ↦ a) x = -integerFeedbackStressRead j
      ((registeredGramReader a (freeGramRightInverse (fderiv ℝ G x))).comp (ShapeResponse.rawHessian G x)) := by
  let T := freeGramRightInverse (fderiv ℝ G x)
  have form : packetLeviCivitaForm G (fun _ ↦ a) x =
      (-2:ℝ) • ((registeredGramReader a T).comp (ShapeResponse.rawHessian G x)) := by
    ext u w
    have read := increments_hessian_pairing_gram_normal G x u w a (0:Target₁) imm (by simp)
    change inner ℝ (ShapeResponse.rawHessian G x u w) (T a+0) =
      inner ℝ (primaryChristoffel G x u w) a+inner ℝ (primaryNormalHessian G x u w) 0 at read
    simp only [add_zero,inner_zero_right] at read
    change inner ℝ (fderiv ℝ (fun _ : X ↦ a) x u) w + inner ℝ (fderiv ℝ (fun _ : X ↦ a) x w) u -
      2*inner ℝ (primaryChristoffel G x u w) a = (-2)*inner ℝ (T a) (ShapeResponse.rawHessian G x u w)
    have dc : fderiv ℝ (fun _ : X ↦ a) x = 0 := (hasFDerivAt_const (𝕜:=ℝ) a x).fderiv
    simp only [dc,ContinuousLinearMap.zero_apply,inner_zero_left,zero_add,zero_sub,← read]
    rw [real_inner_comm (T a)]
    ring
  unfold homogeneousStress
  rw [form,map_smul,smul_smul]
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,neg_apply,smul_eq_mul]
  ring


private def registeredAxisPrice (j : Vg ≃ₗ[ℝ] SymmetricSquare X) (a : X) (J : ℕ) (R H : ℝ) : ℝ :=
  registeredAxisCost (A := X →L[ℝ] Target₁)
    (B := (X →L[ℝ] Target₁) →L[ℝ] StrongDual ℝ X) (H := ChartForm X) (P := StrongDual ℝ Vg)
    (registeredGramReader a) (integerFeedbackStressRead j) J R H

-- Put d on the raw Hessian, before composing with the tangent inverse.
-- Its price will follow from the J+1 position table at width d.
private theorem registered_scaled_connection (j : Vg ≃ₗ[ℝ] SymmetricSquare X) (G : X → Target₁)
    {J : ℕ} {d : Pos} {U Z : Set X} (op : IsOpen U) (sub : Z ⊆ U)
    (imm : ∀ x ∈ U, Injective (fderiv ℝ G x)) {R H : ℝ}
    (tangent : ForcingJet J d U Z (fun x ↦ freeGramRightInverse (fderiv ℝ G x)) R)
    (hess : ForcingJet J d U Z ((d:ℝ) • ShapeResponse.rawHessian G) H) (a : X) :
    ForcingJet J d U Z ((d:ℝ) • homogeneousStress j G (fun _ ↦ a))
      (registeredAxisPrice j a J R H) := by
  have pair := registered_connection_pair (A := X →L[ℝ] Target₁)
    (B := X →L[ℝ] Target₁) (H := StrongDual ℝ X) (P := StrongDual ℝ Vg) (V := X)
    (registeredGramReader a) (integerFeedbackStressRead j) op sub tangent hess
  apply ForcingJet.congr op sub pair
  intro x hx
  change (d:ℝ) • homogeneousStress j G (fun _ ↦ a) x =
    -integerFeedbackStressRead j ((registeredGramReader a (freeGramRightInverse (fderiv ℝ G x))).comp
      ((d:ℝ) • ShapeResponse.rawHessian G x))
  rw [registered_connection_read j G x a (imm x hx),ContinuousLinearMap.comp_smul,map_smul,smul_neg]

private abbrev registeredTangentCost (J : ℕ) (cG G₀ : ℝ) : ℝ :=
  (2:ℝ)^J*G₀*GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^J*G₀^2) J

def registeredConnectionCost (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (cG G₀ T : ℝ) (i : Fin n) : ℝ :=
  (2:ℝ)^J*(registeredAxisPrice j (axes₁ i) J (registeredTangentCost J cG G₀) G₀)*T

/-- The physical table also pays the first harmonic, whose width can
exceed the base scale. The enlargement costs a fixed factor at each order. -/
theorem registered_connection_from_geometry (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    {q N J : ℕ} {G : X → Target₁} {frame : X → E q →L[ℝ] Target₁}
    {strength : X → E q →L[ℝ] E q} {U Z : Set X} {d : Pos}
    {μ ell Δ cG G₀ R₀ R_B F₀ E₀ T : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength U Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (sub : Z ⊆ U) (hc : 0 < cG) (hg : 0 ≤ G₀)
    (order : J+1 ≤ N) (width : (d:ℝ) ≤ 2*ell)
    (k : X → Vg) (test : ForcingJet J d U Z k T) (i : Fin n) :
    ForcingJet J d U Z (fun x ↦ (d:ℝ)*homogeneousStress j G (fun _ ↦ axes₁ i) x (k x))
      (registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T i) := by
  let L := (2:ℝ)^(J+1)*G₀
  have hp : 0 ≤ L := mul_nonneg (by positivity) hg
  have he : 0 ≤ ell := by linarith only [width,d.property]
  have regular : ContDiffOn ℝ ∞ (fderiv ℝ G) U := geo.smooth.fderiv_of_isOpen op (by simp)
  have position : ForcingJet (J+1) d U Z (fderiv ℝ G) L := by
    refine ⟨regular,regular.of_le (by simp),hp,?_⟩
    intro r hr z hz
    rw [norm_iteratedFDeriv_fderiv]
    calc
      _ ≤ (2*ell)^r*‖iteratedFDeriv ℝ (r+1) G z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le width r) (norm_nonneg _)
      _ = (2:ℝ)^r*(ell^r*‖iteratedFDeriv ℝ (r+1) G z‖) := by rw [mul_pow,mul_assoc]
      _ ≤ L := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
        (geo.position r (hr.trans order) z hz) (by positivity) (by positivity)
  have hess := registered_scaled_derivative op sub position
  obtain ⟨smooth,bound⟩ := GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) U Z op sub regular geo.immersion J d cG L d.property hc hp geo.gram
    (registered_lower_jet position).budget.2.2
  have nn : 0 ≤ registeredTangentCost J cG L := mul_nonneg (mul_nonneg (by positivity) hp)
    (GlobalEmbedding.Continuation.slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) _)
  have tangent : ForcingJet J d U Z (fun x ↦ freeGramRightInverse (fderiv ℝ G x))
      (registeredTangentCost J cG L) := ⟨smooth,smooth.of_le (by simp),nn,bound⟩
  have axis := registered_scaled_connection j G op sub geo.immersion tangent hess (axes₁ i)
  exact ForcingJet.bilinear (V := Vg →L[ℝ] ℝ) (P := Vg) (Q := ℝ) op sub
    (ContinuousLinearMap.id ℝ (Vg →L[ℝ] ℝ))
    (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Vg →L[ℝ] ℝ)) axis test

#print axioms registered_connection_pair
#print axioms registeredAxisPrice
#print axioms registeredGramReader
#print axioms registered_connection_read
#print axioms registered_scaled_connection
#print axioms registeredTangentCost
#print axioms registeredConnectionCost
#print axioms registered_connection_from_geometry

section RegisteredOffsetRead
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option maxHeartbeats 6400000
set_option synthInstance.maxSize 4096

private theorem registered_offset_sign {J : ℕ} {b : Pos} {O : Set X}
    {C : ℝ} (op : IsOpen O) (s : ℝ) (hs : |s| = 1) (f : Fin 2 → X → ℂ)
    (paid : ∀ i, ForcingJet J b O O (f i) C) :
    ForcingJet J b O O (fun z => f 0 z + Complex.I*(s:ℂ)*f 1 z) (C+(2:ℝ)^J*C) := by
  have sum := ForcingJet.add op Subset.rfl (paid 0)
    (ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (ForcingJet.const (Complex.I*(s:ℂ))) (paid 1))
  rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,hs,one_mul,mul_one] at sum
  exact sum

/-- The full principal and directional differences use the same
coefficient for the two signs and every allowed covector. -/
theorem registered_offset_columns (j : Vg ≃ₗ[ℝ] SymmetricSquare X) (J : ℕ)
    (cap P : ℝ) (nc : 0 ≤ cap) (np : 0 ≤ P) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Pos) (O : Set X) (u : X) (k : X → Vg), IsOpen O →
    ForcingJet J b O O (fun z => k z - k u) ((b:ℝ)*P) →
    ∀ (ζ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X) (s : ℝ),
    ‖ζ‖ ≤ cap → ‖β‖ ≤ cap → |s| = 1 →
    let f := fun z => (mixedStressCovector j ζ (β 0) (k z) : ℂ) +
      Complex.I*(s:ℂ)*(mixedStressCovector j ζ (β 1) (k z) : ℂ)
    ForcingJet J b O O (fun z => f z - f u) ((b:ℝ)*A) := by
  let L := contractionKernelCovectorOperator j.toLinearMap
  let C := ‖Complex.ofRealCLM‖*(cap*((‖L‖*cap)*P))
  have nn : 0 ≤ C := by unfold C; positivity
  refine ⟨C+(2:ℝ)^J*C,by positivity,?_⟩
  intro b O u k op jet ζ β s freq right hs f
  let v := fun i : Fin 2 => fun z => (mixedStressCovector j ζ (β i) (k z - k u) : ℂ)
  have each (i : Fin 2) : ForcingJet J b O O (v i) ((b:ℝ)*C) := by
    have hi : ‖β i‖ ≤ cap := (norm_le_pi_norm β i).trans right
    have bound := (L.le_opNorm (β i)).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
    have r := ForcingJet.linear op Subset.rfl Complex.ofRealCLM
      (ForcingJet.linear op Subset.rfl ζ (ForcingJet.linear op Subset.rfl (L (β i)) jet))
    apply r.increase
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul freq (mul_le_mul_of_nonneg_right bound jet.budget.2.1)
        (mul_nonneg (norm_nonneg _) jet.budget.2.1) nc) (norm_nonneg _)).trans_eq
    unfold C
    ring
  have both := registered_offset_sign op s hs v each
  rw [show (b:ℝ)*C + (2:ℝ)^J*((b:ℝ)*C) = (b:ℝ)*(C+(2:ℝ)^J*C) by ring] at both
  apply ForcingJet.congr op Subset.rfl both
  intro z _
  let g := fun i z => (ζ (L (β i) (k z)) : ℂ)
  change (g 0 z + Complex.I*(s:ℂ)*g 1 z) - (g 0 u + Complex.I*(s:ℂ)*g 1 u) =
    (ζ (L (β 0) (k z-k u)) : ℂ) + Complex.I*(s:ℂ)*(ζ (L (β 1) (k z-k u)) : ℂ)
  simp only [g,map_sub,Complex.ofReal_sub]
  ring

private theorem registered_offset_reader_norm (a : X) : ‖registeredGramReader a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro L
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro M₁
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖inner ℝ (L a) (M₁ v)‖ ≤ ‖a‖*‖L‖*‖M₁‖*‖v‖
  exact (norm_inner_le_norm (L a) (M₁ v)).trans
    ((mul_le_mul (L.le_opNorm a) (M₁.le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq (by ring))

set_option maxHeartbeats 7000000 in
/-- The connection reading uses only the position jets and Gram lower
bound on the same ball. The Hessian carries its material width. -/
theorem registered_offset_connection (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (cG G₀ cap T : ℝ) (hc : 0 < cG) (hg : 0 ≤ G₀) (nc : 0 ≤ cap) (nt : 0 ≤ T) :
    ∃ G₁ : ℝ, 0 ≤ G₁ ∧ ∀ (b : Pos) (O : Set X) (G : X → Target₁) (k : X → Vg), IsOpen O →
    ContDiffOn ℝ ∞ G O → (∀ z ∈ O, Injective (fderiv ℝ G z)) →
    (∀ z ∈ O, ∀ w : X, cG*‖w‖^2 ≤ ‖fderiv ℝ G z w‖^2) →
    (∀ l ≤ J+1, ∀ z ∈ O, (b:ℝ)^l*‖iteratedFDeriv ℝ (l+1) G z‖ ≤ G₀) →
    ForcingJet J b O O k T → ∀ (β : Fin 2 → StrongDual ℝ X) (s : ℝ), ‖β‖ ≤ cap → |s| = 1 →
    let f := fun i z => (homogeneousStress j G
      (fun _ => (InnerProductSpace.toDual ℝ X).symm (β i)) z (k z) : ℂ)
    ForcingJet J b O O ((b:ℝ) • (fun z => f 0 z + Complex.I*(s:ℂ)*f 1 z)) G₁ := by
  let R := registeredTangentCost J cG G₀
  have nr : 0 ≤ R := mul_nonneg (mul_nonneg (by positivity) hg)
    (GlobalEmbedding.Continuation.slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) _)
  let E₀ := ‖integerFeedbackStressRead j‖*((2:ℝ)^J*(cap*R)*G₀)
  let C := ‖Complex.ofRealCLM‖*((2:ℝ)^J*E₀*T)
  have ne : 0 ≤ E₀ := by unfold E₀; positivity
  have nn : 0 ≤ C := by unfold C; positivity
  refine ⟨C+(2:ℝ)^J*C,by positivity,?_⟩
  intro b O G k op smooth imm gram paid test β s right hs f
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) O := smooth.fderiv_of_isOpen op (by simp)
  have position : ForcingJet (J+1) b O O (fderiv ℝ G) G₀ := by
    refine ⟨reg,reg.of_le (by simp),hg,?_⟩
    intro l hl z hz
    rw [norm_iteratedFDeriv_fderiv]
    exact paid l hl z hz
  have hess := registered_scaled_derivative op Subset.rfl position
  obtain ⟨regular,bound⟩ := GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) O O op Subset.rfl reg imm J b cG G₀ b.2 hc hg gram
    (registered_lower_jet position).budget.2.2
  have tangent : ForcingJet J b O O (fun z => freeGramRightInverse (fderiv ℝ G z)) R :=
    ⟨regular,regular.of_le (by simp),nr,bound⟩
  let v := fun i : Fin 2 => fun z => ((b:ℝ):ℂ)*f i z
  have each (i : Fin 2) : ForcingJet J b O O (v i) C := by
    let a := (InnerProductSpace.toDual ℝ X).symm (β i)
    have ha : ‖registeredGramReader a‖ ≤ cap :=
      (registered_offset_reader_norm a).trans
        (((InnerProductSpace.toDual ℝ X).symm.norm_map (β i)).le.trans
          ((norm_le_pi_norm β i).trans right))
    have axis : ForcingJet J b O O ((b:ℝ) • homogeneousStress j G (fun _ => a)) E₀ := by
      apply (registered_scaled_connection j G op Subset.rfl imm tangent hess a).increase
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha nr) (by positivity : (0:ℝ) ≤ 2^J)) hg) (norm_nonneg _)
    have value := ForcingJet.bilinear (V:=Vg →L[ℝ] ℝ) (P:=Vg) (Q:=ℝ) op Subset.rfl
      (ContinuousLinearMap.id ℝ (Vg →L[ℝ] ℝ))
      (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=Vg →L[ℝ] ℝ)) axis test
    apply ForcingJet.congr op Subset.rfl (ForcingJet.linear op Subset.rfl Complex.ofRealCLM value)
    intro z _
    change ((b:ℝ):ℂ)*f i z = (((b:ℝ)*homogeneousStress j G (fun _ => a) z (k z) : ℝ):ℂ)
    rw [Complex.ofReal_mul] <;> rfl
  apply ForcingJet.congr op Subset.rfl (registered_offset_sign op s hs v each)
  intro z _
  change (b:ℝ) • (f 0 z + Complex.I*(s:ℂ)*f 1 z) =
    ((b:ℝ):ℂ)*f 0 z + Complex.I*(s:ℂ)*(((b:ℝ):ℂ)*f 1 z)
  rw [Complex.real_smul]
  ring

#print axioms registered_offset_columns
#print axioms registered_offset_connection

end RegisteredOffsetRead

end RegisteredConnection

section RegisteredSectionPrice

open Manifold MeasureTheory SignedPencils.P04
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- One price for the actual mixed section on a compact sheet. Both the
row and the angle vary over the product of centers and material draws. -/
theorem registered_section_on_sheet {V₀ : Type} [NormedAddCommGroup V₀]
    [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F : M → Target₁}
    {chart : OpenPartialHomeomorph M X} {σ : ℝ} {q : ℕ}
    {N : NormalMeanChart V₀ q F chart σ} {yc : X}
    (P : MaterialHaarRoom law body N yc) (j : Fin P.count)
    {Z : Set X} (ck : IsCompact Z) (sub : Z ⊆ P.window)
    (cb : IsCompact (body (P.sheet j) (P.arity j)))
    (ordinary : ∀ c ∈ Z, ∀ t : body (P.sheet j) (P.arity j),
      let field := P.original j
      let ξ := field.frequency (c,field.offset c + P.samplingRadius • t.val)
      Module.finrank ℝ (mixedStressPencil N.stress (N.row c) ξ).ker = 2) :
    ∃ C > (0:ℝ), ∀ c ∈ Z, ∀ t : body (P.sheet j) (P.arity j),
      let field := P.original j
      let ξ := field.frequency (c,field.offset c + P.samplingRadius • t.val)
      ContinuousLinearMap.opNorm (E := StrongDual ℝ (N.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ)
          (mixedStressRangeSection N.stress (N.row c) ξ) ≤ C := by
  let A := NativeMarkSource 96 (P.arity j)
  let field := P.original j
  let Ω := Z ×ˢ body (P.sheet j) (P.arity j)
  let Φ := fun p : X × A ↦ (p.1,field.offset p.1 + P.samplingRadius • p.2)
  have center : MapsTo Prod.fst Ω P.window := fun _ hp ↦ sub hp.1
  have row : ContinuousOn (fun p : X × A ↦ N.row p.1) Ω :=
    N.rowSmooth.continuousOn.comp continuous_fst.continuousOn
      (fun _ hp ↦ P.inDomain (sub hp.1))
  have off : ContDiffOn ℝ ∞ (fun p : X × A ↦ field.offset p.1) Ω :=
    field.offsetSmooth.comp contDiffOn_fst center
  have angle : ContDiffOn ℝ ∞ Φ Ω :=
    contDiffOn_fst.prodMk (off.add (contDiffOn_snd.const_smul P.samplingRadius))
  have lands : MapsTo Φ Ω field.angular.guard :=
    fun p hp ↦ field.inside p.1 (sub hp.1) ⟨p.2,hp.2⟩
  obtain ⟨C,positive,paid⟩ := exists_uniform_mixedStressRangeSection_bound (k := 2)
    (ck.prod cb) N.stress (fun p ↦ N.row p.1) (fun p ↦ field.frequency (Φ p))
    row (field.angular.face.continuousOn.comp angle.continuousOn lands)
    (fun p hp ↦ N.onto p.1 (P.inDomain (sub hp.1)))
    (fun p hp ↦ ordinary p.1 hp.1 ⟨p.2,hp.2⟩)
  exact ⟨C,positive,fun c hc t ↦ paid (c,t.val) ⟨hc,t.property⟩⟩

-- The bounds in exists_priced_registered_feedback_profiles use opposite
-- imaginary and real sources. Neither application increases the jet order.
theorem registered_section_rectangle {«D» : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    (a b : SchwartzMap X (StrongDual ℝ X)) (er ei : SchwartzMap X «D»)
    {price cap : ℝ} (uniform : price ≤ cap)
    (paid : ∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er)
    (p J : ℕ) :
    (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i a) +
      (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i b) ≤
    |(2:ℝ)|⁻¹ * cap * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i er) := by
  have h := mul_le_mul_of_nonneg_left uniform (by positivity : (0:ℝ) ≤ |(2:ℝ)|⁻¹)
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦
    (paid p i).1.trans (mul_le_mul_of_nonneg_right h (apply_nonneg _ _)))
    (Finset.sum_le_sum fun i _ ↦
      (paid p i).2.trans (mul_le_mul_of_nonneg_right h (apply_nonneg _ _)))

/-- A single cutoff and a single displacement, with the analytic gain
shared by the offset rows. The feedback scale assumption can be supplied
by registered_harmonic_gap_gain. -/
private theorem registered_displacement_gain (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    {q N J : ℕ} {G : X → Target₁} {frame : X → E q →L[ℝ] Target₁}
    {strength : X → E q →L[ℝ] E q} {U Z : Set X} {d : Pos}
    {μ ell Δ cG G₀ R₀ R_B F₀ E₀ T C : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength U Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (sub : Z ⊆ U) (hc : 0 < cG) (hg : 0 ≤ G₀)
    (order : J+1 ≤ N) (width : (d:ℝ) ≤ min 1 (2*ell))
    (k : X → Vg) (test : ForcingJet J d U Z k T) (c : X) (χ : X → ℝ)
    (cut : ForcingJet (J+1) d U Z χ C) (h : SchwartzMap X (StrongDual ℝ X))
    (p l : ℕ) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ Z)
    {gap price size gain : ℝ} (pg : 0 < gap) (hp : 0 ≤ price) (hs : 0 ≤ size)
    (paid : (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i h) ≤ price*(1+gap⁻¹)*size)
    (small : (d:ℝ)/min 1 (2*ell)*(1+gap⁻¹) ≤ gain) :
    let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
    let x := fun z ↦ c+(d:ℝ) • z
    let e := fun u ↦ (InnerProductSpace.toDual ℝ X).symm (h ((d:ℝ)⁻¹ • (u-c)))
    let rem := fun z ↦ (d:ℝ)^2*(χ (x z)*homogeneousStress j G e (x z) (k (x z)) +
      mixedStressCovector j (fderiv ℝ χ (x z)) (h z) (k (x z)))
    ‖y‖^p * ‖iteratedFDeriv ℝ l rem y‖ ≤
      size*(registeredDisplacementCost j J C T H*price*gain) := by
  intro H x e rem
  have conn := registered_connection_from_geometry j geo op sub hc hg order
    (width.trans (min_le_right _ _)) k test
  let cost := registeredDisplacementCost j J C T H
  have nn : 0 ≤ cost := registered_displacement_cost_nonneg j cut.budget.2.1
    test.budget.2.1 (fun i ↦ (conn i).budget.2.1)
  have clip : (d:ℝ) ≤ (d:ℝ)/min 1 (2*ell) :=
    (le_div_iff₀ (d.property.trans_le width)).mpr
      (mul_le_of_le_one_right d.property.le (min_le_left _ _))
  have rate := (mul_le_mul_of_nonneg_right clip (by positivity : (0:ℝ) ≤ 1+gap⁻¹)).trans small
  calc
    _ ≤ (d:ℝ)*cost*(∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i h) :=
      registered_complement_displacement_rectangle j G k c d χ h op sub cut test conn p l hl y hy
    _ ≤ (d:ℝ)*cost*(price*(1+gap⁻¹)*size) :=
      mul_le_mul_of_nonneg_left paid (mul_nonneg d.property.le nn)
    _ = size*(cost*price*((d:ℝ)*(1+gap⁻¹))) := by ring
    _ ≤ size*(cost*price*gain) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rate (mul_nonneg nn hp)) hs

#print axioms registered_section_on_sheet
#print axioms registered_section_rectangle
#print axioms registered_displacement_gain

end RegisteredSectionPrice

section RegisteredCutoff
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

theorem registered_smaller_width {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {d b : Pos} {U Z : Set X} {f : X → V} {C : ℝ}
    (fit : (d:ℝ) ≤ (b:ℝ)) (jet : ForcingJet J b U Z f C) : ForcingJet J d U Z f C := by
  refine ⟨jet.smooth,jet.budget.1,jet.budget.2.1,?_⟩
  intro i hi x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le fit i) (norm_nonneg _)).trans
    (jet.budget.2.2 i hi x hx)

-- The scalar product is priced at one point of the offset chart. Taking
-- the maximum there avoids dividing by the weight at the origin.
private theorem registered_weighted_product {J : ℕ} {U Z : Set X}
    (op : IsOpen U) (sub : Z ⊆ U) (c : X) (d : Pos)
    (g f : X → ℂ) {C M : ℝ} (jet : ForcingJet J d U Z g C) (sm : ContDiff ℝ ∞ f)
    (p l : ℕ) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ Z)
    (paid : ∀ i ≤ J, ‖y‖^p * ‖iteratedFDeriv ℝ i f y‖ ≤ M) :
    ‖y‖^p * ‖iteratedFDeriv ℝ l (fun z ↦ g (c+(d:ℝ) • z)*f z) y‖ ≤ (2:ℝ)^J*C*M := by
  let x := fun z : X ↦ c+(d:ℝ) • z
  let O := x ⁻¹' U
  let one : Pos := ⟨1,zero_lt_one⟩
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
  have oo : IsOpen O := op.preimage sx.continuous
  have seen : {y} ⊆ O := Set.singleton_subset_iff.mpr (show y ∈ O from sub hy)
  have sg : ContDiffOn ℝ ∞ (g ∘ x) O := jet.smooth.comp sx.contDiffOn (fun _ h ↦ h)
  have live : ForcingJet J one O {y} (g ∘ x) C := by
    refine ⟨sg,sg.of_le (by simp),jet.budget.2.1,?_⟩
    intro i hi v hv
    rw [Set.mem_singleton_iff.mp hv]
    change (1:ℝ)^i*‖iteratedFDeriv ℝ i (fun z ↦ g (c+(d:ℝ) • z)) y‖ ≤ _
    rw [one_pow,one_mul,registered_affine_jet_norm g c d i y]
    exact jet.budget.2.2 i hi (x y) hy
  let size := fun i ↦ ‖iteratedFDeriv ℝ i f y‖
  obtain ⟨r,hr,big⟩ := Finset.exists_max_image (Finset.range (J+1)) size ⟨0,by simp⟩
  have fixed : ForcingJet J one O {y} f (size r) := by
    refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),norm_nonneg _,?_⟩
    intro i hi v hv
    rw [Set.mem_singleton_iff.mp hv]
    change (1:ℝ)^i*size i ≤ size r
    rw [one_pow,one_mul]
    exact big i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have total := ForcingJet.bilinear oo seen (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) live fixed
  have bound := total.budget.2.2 l hl y (Set.mem_singleton _)
  change (1:ℝ)^l*‖iteratedFDeriv ℝ l (fun z ↦ g (c+(d:ℝ) • z)*f z) y‖ ≤ (2:ℝ)^J*C*size r at bound
  rw [one_pow,one_mul] at bound
  calc
    _ ≤ ‖y‖^p*((2:ℝ)^J*C*size r) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (2:ℝ)^J*C*(‖y‖^p*size r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paid r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
      (mul_nonneg (by positivity) jet.budget.2.1)

abbrev registeredCutRead (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    (β : Fin 2 → StrongDual ℝ X) (k : X → Vg) (χ : X → ℝ) (s : ℝ) (x : X) : ℂ :=
  (mixedStressCovector j (fderiv ℝ χ x) (β 0) (k x) : ℂ) +
    Complex.I*(s:ℂ)*(mixedStressCovector j (fderiv ℝ χ x) (β 1) (k x) : ℂ)

def registeredCutCost (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    (β : Fin 2 → StrongDual ℝ X) (J : ℕ) (C T : ℝ) : ℝ :=
  let fee := fun i ↦ ‖Complex.ofRealCLM‖*((2:ℝ)^J*C*
    (‖contractionKernelCovectorOperator j.toLinearMap (β i)‖*T))
  fee 0 + (2:ℝ)^J * fee 1

-- The two signs share the same charge. First scale the physical gradient
-- by the width b of this cutoff, then pass to the packet width d.
theorem registered_cut_read_jet (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    (β : Fin 2 → StrongDual ℝ X) (k : X → Vg) (χ : X → ℝ) (s : ℝ) (hs : |s| = 1)
    {J : ℕ} {U Z : Set X} {d b : Pos} {C T : ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (fit : (d:ℝ) ≤ (b:ℝ))
    (cut : ForcingJet (J+1) b U Z χ C) (test : ForcingJet J d U Z k T) :
    ForcingJet J d U Z (fun x ↦ ((d:ℝ):ℂ)*registeredCutRead j β k χ s x)
      ((d:ℝ)/(b:ℝ)*registeredCutCost j β J C T) := by
  let L := fun i ↦ contractionKernelCovectorOperator j.toLinearMap (β i)
  let fee := fun i ↦ ‖Complex.ofRealCLM‖*((2:ℝ)^J*C*(‖L i‖*T))
  let read := fun i x ↦ (mixedStressCovector j (fderiv ℝ χ x) (β i) (k x) : ℂ)
  have grad := registered_smaller_width fit (registered_scaled_derivative op sub cut)
  have bound (i : Fin 2) : ForcingJet J d U Z (fun x ↦ ((b:ℝ):ℂ)*read i x) (fee i) := by
    have value := ForcingJet.bilinear (V := StrongDual ℝ X) (P := X) (Q := ℝ) op sub
      (ContinuousLinearMap.id ℝ (StrongDual ℝ X))
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ X))
      grad (ForcingJet.linear op sub (L i) test)
    apply ForcingJet.congr op sub (ForcingJet.linear op sub Complex.ofRealCLM value)
    intro x _
    change ((b:ℝ):ℂ)*read i x = (((b:ℝ)*fderiv ℝ χ x (L i (k x)) : ℝ):ℂ)
    rw [Complex.ofReal_mul] <;> rfl
  have sum := ForcingJet.add op sub (bound 0)
    (ForcingJet.bilinear op sub (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (ForcingJet.const (Complex.I*(s:ℂ))) (bound 1))
  have total := ForcingJet.scale op sub ((d:ℝ)/(b:ℝ)) sum
  rw [abs_of_pos (div_pos d.property b.property),norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,hs,one_mul,mul_one] at total
  apply ForcingJet.congr op sub total
  intro x _
  change ((d:ℝ):ℂ)*(read 0 x + Complex.I*(s:ℂ)*read 1 x) =
    ((d:ℝ)/(b:ℝ)) • (((b:ℝ):ℂ)*read 0 x + Complex.I*(s:ℂ)*(((b:ℝ):ℂ)*read 1 x))
  rw [Complex.real_smul]
  calc
    _ = ((((d:ℝ)/(b:ℝ) : ℝ) : ℂ)*((b:ℝ):ℂ))*(read 0 x + Complex.I*(s:ℂ)*read 1 x) := by
      rw [← Complex.ofReal_mul,div_mul_cancel₀ _ b.property.ne']
    _ = _ := by ring

/-- Both cutoff-gradient columns of the physical double kernel have a
single d/b gain. The tested field k is allowed to move with the point. -/
theorem registered_cut_columns_rectangle (j : Vg ≃ₗ[ℝ] SymmetricSquare X)
    (β : Fin 2 → StrongDual ℝ X) (k : X → Vg) (χ : X → ℝ) (c : X)
    {J : ℕ} {U Z : Set X} {d b : Pos} {C T : ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (fit : (d:ℝ) ≤ (b:ℝ))
    (cut : ForcingJet (J+1) b U Z χ C) (test : ForcingJet J d U Z k T)
    (A B : SchwartzMap X ℂ) {price gap size G : ℝ} (hp : 0 ≤ price) (hs : 0 ≤ size)
    (priced : ordinarySchwartzRectangle n J A + ordinarySchwartzRectangle n J B ≤ price*(1+gap⁻¹)*size)
    (gain : (d:ℝ)/(b:ℝ)*(1+gap⁻¹) ≤ G)
    (p l : ℕ) (hw : p ≤ J) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ Z) :
    let x := fun z ↦ c+(d:ℝ) • z
    let read := fun (s : ℝ) z ↦ (mixedStressCovector j (fderiv ℝ χ (x z)) (β 0) (k (x z)) : ℂ) +
      Complex.I*(s:ℂ)*(mixedStressCovector j (fderiv ℝ χ (x z)) (β 1) (k (x z)) : ℂ)
    let rem := fun z ↦ ((d:ℝ):ℂ)*(A z*read 1 z+B z*read (-1) z)
    ‖y‖^p * ‖iteratedFDeriv ℝ l rem y‖ ≤
      size*((2:ℝ)^J*registeredCutCost j β J C T*price*G) := by
  intro x read rem
  let R := registeredCutCost j β J C T
  let u := (d:ℝ)/(b:ℝ)
  let col := fun (s : ℝ) (f : SchwartzMap X ℂ) z ↦ (((d:ℝ):ℂ)*read s z)*f z
  have jet (s : ℝ) (signEq : |s| = 1) := registered_cut_read_jet j β k χ s signEq op sub fit cut test
  have nn : 0 ≤ R := by
    have c₀ := cut.budget.2.1
    have t₀ := test.budget.2.1
    dsimp only [R,registeredCutCost]
    positivity
  have nu : 0 ≤ u := div_nonneg d.property.le b.property.le
  have regular (s : ℝ) (signEq : |s| = 1) (f : SchwartzMap X ℂ) : ContDiffAt ℝ l (col s f) y := by
    have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
    have reg := (jet s signEq).smooth.contDiffAt (op.mem_nhds (sub hy))
    have pull : ContDiffAt ℝ ∞ (fun z ↦ ((d:ℝ):ℂ)*registeredCutRead j β k χ s (x z)) y := by
      exact ContDiffAt.comp y (g := fun t => ((d:ℝ):ℂ)*registeredCutRead j β k χ s t)
        (f := x) reg sx.contDiffAt
    have aux : ContDiffAt ℝ ∞ (col s f) y := pull.mul f.smooth'.contDiffAt
    exact aux.of_le (by simp)
  have paid (s : ℝ) (signEq : |s| = 1) (f : SchwartzMap X ℂ) :
      ‖y‖^p * ‖iteratedFDeriv ℝ l (col s f) y‖ ≤ (2:ℝ)^J*(u*R)*ordinarySchwartzRectangle n J f := by
    apply registered_weighted_product op sub c d _ _ (jet s signEq) f.smooth' p l hl y hy
    intro i hi
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg y) (le_add_of_nonneg_left zero_le_one) p) (norm_nonneg _)).trans
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (J+2,J+1)) (by omega) (by omega) f y
  have same : rem = col 1 A + col (-1) B := by
    funext z
    simp only [Pi.add_apply,rem,col]
    ring
  rw [same,iteratedFDeriv_add_apply (regular 1 (by norm_num) A) (regular (-1) (by norm_num) B)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg y) p)).trans
  rw [mul_add]
  apply (add_le_add (paid 1 (by norm_num) A) (paid (-1) (by norm_num) B)).trans
  rw [← mul_add]
  calc
    _ ≤ (2:ℝ)^J*(u*R)*(price*(1+gap⁻¹)*size) := mul_le_mul_of_nonneg_left priced (by positivity)
    _ = size*((2:ℝ)^J*R*price*(u*(1+gap⁻¹))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gain (by positivity)) hs

theorem registered_offset_smooth (d : ℝ) (c : X) (A : X → ℂ)
    (dir : Fin n → X → ℂ) (Γ : X → ℂ) (f : SchwartzMap X ℂ)
    (sa : ContDiff ℝ ∞ A) (sd : ∀ i, ContDiff ℝ ∞ (dir i)) (sg : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (ordinaryOffsetRemainder d 2 c A dir Γ f) := by
  have second : ContDiff ℝ ∞ (materialSecondDifference d c A) := by
    unfold materialSecondDifference
    fun_prop
  have first (i : Fin n) : ContDiff ℝ ∞ (materialFirstDifference d c (dir i)) := by
    unfold materialFirstDifference
    fun_prop
  unfold ordinaryOffsetRemainder
  apply contDiff_const.mul
  apply ContDiff.add
  · apply ContDiff.add
    · exact (contDiff_const.mul second).mul f.smooth'
    · apply ContDiff.sum
      intro i _
      exact (first i).mul ((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const)
  · exact (sg.comp (contDiff_const.add (contDiff_id.const_smul d))).mul f.smooth'

/-- The offset error uses only the cutoff of this step. Its width bχ
may differ from the width b used for the two Taylor estimates. -/
theorem registered_cut_offset_rectangle
    (J : ℕ) (c : X) (d b bχ : Pos) (K : ℝ)
    (fit : (d:ℝ) ≤ (b:ℝ)) (small : (b:ℝ) ≤ 1) (hk : 0 ≤ K)
    (χ : X → ℝ) {U Z : Set X} {C : ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (fits : (d:ℝ) ≤ (bχ:ℝ))
    (cut : ForcingJet J bχ U Z χ C)
    (pos neg : (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ))
    (sp : ContDiff ℝ ∞ pos.1) (dp : ∀ i, ContDiff ℝ ∞ (pos.2.1 i)) (gp : ContDiff ℝ ∞ pos.2.2)
    (sn : ContDiff ℝ ∞ neg.1) (dn : ∀ i, ContDiff ℝ ∞ (neg.2.1 i)) (gn : ContDiff ℝ ∞ neg.2.2)
    (cp : OrdinaryOffsetCoefficientPrice b J K pos.1 pos.2.1 pos.2.2)
    (cn : OrdinaryOffsetCoefficientPrice b J K neg.1 neg.2.1 neg.2.2)
    (A B : SchwartzMap X ℂ) {price gap size G : ℝ}
    (hp : 0 ≤ price) (hs : 0 ≤ size) (pg : 0 < gap)
    (priced : ordinarySchwartzRectangle n J A + ordinarySchwartzRectangle n J B ≤ price*(1+gap⁻¹)*size)
    (gain : (d:ℝ)/(b:ℝ)*(1+gap⁻¹) ≤ G)
    (p l : ℕ) (hw : p ≤ J) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ Z) :
    let remP := ordinaryOffsetRemainder d 2 c pos.1 pos.2.1 pos.2.2 A
    let remN := ordinaryOffsetRemainder d 2 c neg.1 neg.2.1 neg.2.2 B
    let rem := fun z ↦ (χ (c+(d:ℝ) • z):ℂ)*(remP z+remN z)
    ‖y‖^p * ‖iteratedFDeriv ℝ l rem y‖ ≤ (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*
      (size*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*G)) := by
  intro remP remN rem
  have srP : ContDiff ℝ ∞ remP := registered_offset_smooth d c _ _ _ A sp dp gp
  have srN : ContDiff ℝ ∞ remN := registered_offset_smooth d c _ _ _ B sn dn gn
  have fixed := ForcingJet.linear op sub Complex.ofRealCLM (registered_smaller_width fits cut)
  apply registered_weighted_product op sub c d _ (remP+remN) fixed (srP.add srN) p l hl y hy
  intro i hi
  have one := registered_offset_rectangle_gain J c d b K d.property fit small hk pos neg
    sp dp gp sn dn gn cp cn A B hp hs pg priced gain hw hi y
  have hereP : ContDiffAt ℝ i remP y := srP.contDiffAt.of_le (by simp)
  have hereN : ContDiffAt ℝ i remN y := srN.contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_add_apply hereP hereN]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) (le_add_of_nonneg_left zero_le_one) p)
    (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans one

#print axioms registered_smaller_width
#print axioms registered_weighted_product
#print axioms registeredCutRead
#print axioms registeredCutCost
#print axioms registered_cut_read_jet
#print axioms registered_cut_columns_rectangle
#print axioms registered_offset_smooth
#print axioms registered_cut_offset_rectangle

/-- Enlarge a cutoff table by a factor of at most two. In particular the
physical cutoff is unchanged when the harmonic clock selects a wider chart. -/
theorem registered_double_width_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {U Z : Set X} {b B : Pos} {f : X → V} {C : ℝ}
    (width : (B:ℝ) ≤ 2*(b:ℝ)) (jet : ForcingJet J b U Z f C) :
    ForcingJet J B U Z f ((2:ℝ)^J*C) := by
  apply (jet.change_width (v := B) (k := J) le_rfl Subset.rfl Subset.rfl).increase
  have small : max 1 ((B:ℝ)/(b:ℝ)) ≤ 2 :=
    max_le (by norm_num) ((div_le_iff₀ b.property).mpr width)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) small J) jet.budget.2.1

-- The extra factor two pays the inverse width in the zeroth and second
-- coefficient tables. No loss of derivative or Taylor order occurs.
theorem registered_double_offset_width {J : ℕ} {b B : Pos} {K : ℝ}
    {A : X → ℂ} {dir : Fin n → X → ℂ} {Γ : X → ℂ}
    (width : (B:ℝ) ≤ 2*(b:ℝ)) (nn : 0 ≤ K)
    (table : OrdinaryOffsetCoefficientPrice b J K A dir Γ) :
    OrdinaryOffsetCoefficientPrice B J ((2:ℝ)^(J+1)*K) A dir Γ := by
  have lift₀ {i : ℕ} (hi : i ≤ J) {r P : ℝ} (nr : 0 ≤ r) (paid : (b:ℝ)^i*r ≤ P) :
      (B:ℝ)^i*r ≤ (2:ℝ)^J*P := by
    calc
      _ ≤ (2*(b:ℝ))^i*r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ B.property.le width i) nr
      _ = (2:ℝ)^i*((b:ℝ)^i*r) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) paid
        (mul_nonneg (pow_nonneg b.property.le _) nr) (by positivity)
  have bound : (2:ℝ)^J*(K/(b:ℝ)) ≤ (2:ℝ)^(J+1)*K/(B:ℝ) := by
    apply (le_div_iff₀ B.property).mpr
    calc
      _ ≤ (2:ℝ)^J*(K/(b:ℝ))*(2*(b:ℝ)) :=
        mul_le_mul_of_nonneg_left width (mul_nonneg (by positivity) (div_nonneg nn b.property.le))
      _ = (2:ℝ)^(J+1)*K := by
        rw [pow_succ,show (2:ℝ)^J*(K/(b:ℝ))*(2*(b:ℝ)) =
          (2:ℝ)^J*2*(K/(b:ℝ)*(b:ℝ)) from by ring,div_mul_cancel₀ _ b.property.ne']
  refine ⟨fun i hi x ↦ (lift₀ hi (norm_nonneg _) (table.1 i hi x)).trans bound,
    fun a i hi x ↦ ?_,fun i hi x ↦ (lift₀ hi (norm_nonneg _) (table.2.2 i hi x)).trans bound⟩
  exact (lift₀ hi (norm_nonneg _) (table.2.1 a i hi x)).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ J)) nn)

/-- The same widened cutoff table can be used in the two angular columns
and in the product with the Taylor error. For d ≤ 1 the chosen width is
exactly the denominator in registered_harmonic_gap_gain. -/
theorem registered_harmonic_cutoff_width {J : ℕ} {U Z : Set X}
    {d b : Pos} {χ : X → ℝ} {C : ℝ}
    (small : (d:ℝ) ≤ 1) (fit : (d:ℝ) ≤ 2*(b:ℝ))
    (cut : ForcingJet (J+1) b U Z χ C) :
    ∃ B : Pos, (B:ℝ) = min 1 (2*(b:ℝ)) ∧ (d:ℝ) ≤ (B:ℝ) ∧ (B:ℝ) ≤ 1 ∧
      ForcingJet (J+1) B U Z χ ((2:ℝ)^(J+1)*C) ∧
      ForcingJet J B U Z χ ((2:ℝ)^J*C) ∧
      ∀ (A : X → ℂ) (dir : Fin n → X → ℂ) (Γ : X → ℂ) (K : ℝ), 0 ≤ K →
        OrdinaryOffsetCoefficientPrice b J K A dir Γ →
        OrdinaryOffsetCoefficientPrice B J ((2:ℝ)^(J+1)*K) A dir Γ := by
  let B : Pos := ⟨min 1 (2*(b:ℝ)),lt_min zero_lt_one (mul_pos (by norm_num) b.property)⟩
  have width : (B:ℝ) ≤ 2*(b:ℝ) := min_le_right _ _
  exact ⟨B,rfl,le_min small fit,min_le_left _ _,registered_double_width_jet width cut,
    registered_double_width_jet width (registered_lower_jet cut),
    fun _ _ _ _ nn paid ↦ registered_double_offset_width width nn paid⟩

#print axioms registered_double_width_jet
#print axioms registered_double_offset_width
#print axioms registered_harmonic_cutoff_width

end RegisteredCutoff

end RegisteredDisplacement
end CriticalEmbedding.Convergence
end
