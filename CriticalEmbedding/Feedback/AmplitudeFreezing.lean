import CriticalEmbedding.Feedback.EvenLattice
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-! Spatial amplitude freezing on the same physical table. -/

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ContDiff ENat
namespace CriticalEmbedding.Feedback
open Endpoint Convergence Installation Installation.NativeAccelerationJets
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000

universe uPacket
variable {n : ℕ} {B : Type uPacket} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Pos" => {r : ℝ // 0 < r}

/-- A single additional row controls continuity of the highest observer jet. -/
theorem integralRows_contDiff {Θ A Y : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {μ : Measure Θ}
    {f : Θ → A → Y} {J : ℕ} (T : MaterialIntegralRows (J+1) ⟨1,one_pos⟩ univ μ f) :
    ContDiff ℝ J (fun x => ∫ y, f y x ∂μ) := by
  apply contDiff_of_differentiable_iteratedFDeriv (n := (J : ℕ∞))
  intro k hk
  have hk₀ : k ≤ J := by exact_mod_cast hk
  have hk₁ : k+1 ≤ J+1 := Nat.succ_le_succ hk₀
  have eq : iteratedFDeriv ℝ k (fun x => ∫ y, f y x ∂μ) =
      fun x => ∫ y, iteratedFDeriv ℝ k (f y) x ∂μ :=
    funext fun x => T.integral_jet (by omega) (mem_univ x)
  rw [eq]
  intro x
  let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => A) Y
  have step : HasFDerivAt (fun z => ∫ y, iteratedFDeriv ℝ k (f y) z ∂μ)
      (∫ y, fderiv ℝ (iteratedFDeriv ℝ k (f y)) x ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := univ)
      (F := fun z y => iteratedFDeriv ℝ k (f y) z)
      (F' := fun z y => fderiv ℝ (iteratedFDeriv ℝ k (f y)) z)
      (bound := T.envelope (k+1)) (T.openDomain.mem_nhds (mem_univ x))
    · exact Eventually.of_forall fun z => T.measurable k (by omega) z (mem_univ z)
    · exact T.jet_integrable (by omega) (mem_univ x)
    · exact c.continuous.comp_aestronglyMeasurable (T.measurable (k+1) hk₁ x (mem_univ x))
    · filter_upwards [T.bound (k+1) hk₁] with y h
      intro z hz
      rw [norm_fderiv_iteratedFDeriv]
      simpa only [one_pow, one_mul] using h z hz
    · exact T.integrable _ hk₁
    · filter_upwards [T.regular] with y hy
      intro z hz
      apply DifferentiableAt.hasFDerivAt
      apply (hy.contDiffAt (isOpen_univ.mem_nhds hz)).differentiableAt_iteratedFDeriv
      exact lt_of_lt_of_le (show (k : ℕ∞ω) < ↑(k+1) by exact_mod_cast Nat.lt_succ_self k) (by simp)
  exact step.differentiableAt

omit [CompleteSpace B] in
/-- Spatial fields sampled on a fixed, finite list of physical nodes. -/
theorem packetLattice_smooth (S : Finset (Fin n → ℤ)) (r d : ℝ)
    {H : X × X → B} (sm : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (packetLattice S r d H) := by
  unfold packetLattice
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro m _
  exact sm.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul _))

def packetPrice (n N J : ℕ) (C r d v : ℝ) (g : E n → ℝ) : ℝ :=
  (max 1 (v/d))^J * (C*(r/d)^N) * ((N+n+1+1:ℕ):ℝ) * (∫ y, g y) +
    (max 1 v)^J * (d^2 / 2 * ∫ y, g y * ‖y‖^2)

def packetMoment (H : X × X → B) (x : X) : B := ∫ y : X, H (x,y)

theorem packetMoment_contDiff (H : X × X → B) (sm : ContDiff ℝ ∞ H)
    (J : ℕ) (g : X → ℝ) (hg : Integrable g)
    (bound : ∀ z y, ∀ k ≤ J+1, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) :
    ContDiff ℝ J (packetMoment H) := by
  change ContDiff ℝ J (fun x : X => ∫ y : X, H (x,y))
  simpa only [zero_smul, sub_zero] using
    integralRows_contDiff (J:=J) (centreIntegralRows H sm (J+1) g hg bound 0)

theorem even_packet_deviation (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set X) (compact : IsCompact K) (r : Pos),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uPacket) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, H (z,-y) = H (z,y)) →
        ∀ (J : ℕ) (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖^2) →
        (∀ z y, ∀ k ≤ J+N+n+2, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) →
        ∀ d : Pos, (r:ℝ) ≤ d → (d:ℝ) ≤ 1 → ∀ v : Pos,
          JetBudget J v univ univ (packetLattice S r d H - packetMoment H)
            (packetPrice n N J C r d v g) := by
  obtain ⟨C,hC,price⟩ := even_packet_lattice_price.{uPacket} (n:=n) N
  refine ⟨C,hC,?_⟩
  intro K compact r S V instN instS instC H sm off even J g hg moment bound d fine unit v
  have hp : 0 ≤ ∫ y, g y := integral_nonneg (fun y =>
    (norm_nonneg _).trans (bound 0 y 0 (Nat.zero_le _)))
  have hq : 0 ≤ ∫ y, g y * ‖y‖^2 :=
    integral_nonneg (fun y => mul_nonneg ((norm_nonneg _).trans
      (bound 0 y 0 (Nat.zero_le _))) (sq_nonneg _))
  have tab : ContDiff ℝ J (packetLattice S r d H) :=
    (packetLattice_smooth S _ _ sm).of_le (by simp)
  have cont : ContDiff ℝ J (packetMoment H) :=
    packetMoment_contDiff H sm J g hg (fun z y k hk => bound z y k (by omega))
  have rv : 0 < (v:ℝ) := v.property
  have rd : 0 < (d:ℝ) := d.property
  have rr : 0 < (r:ℝ) := r.property
  refine ⟨(tab.sub cont).contDiffOn, ?_, ?_⟩
  · unfold packetPrice
    positivity
  intro k hk x _
  have le : (k : ℕ∞ω) ≤ J := by exact_mod_cast hk
  rw [iteratedFDeriv_sub_apply (tab.of_le le).contDiffAt (cont.of_le le).contDiffAt]
  apply (price K compact r V H sm off even J g hg moment bound d fine unit v rv.le k hk x).trans
  have raise (t : ℝ) (ht : 0 ≤ t) : t^k ≤ (max 1 t)^J :=
    (pow_le_pow_left₀ ht (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left ..) hk)
  unfold packetPrice
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (raise _ (div_nonneg rv.le rd.le)) (by positivity))
      (by positivity)) hp)
    (mul_le_mul_of_nonneg_right (raise _ rv.le) (mul_nonneg (by positivity) hq))

/-- Weighting a centre leaves the offset untouched. This bound only
uses the centre derivatives, at the same grades as the joint kernel. -/
def centreWeighted (A : X → ℝ) (H : X × X → B) (p : X × X) : B :=
  A p.1 • H p

theorem centreWeighted_moment (A : X → ℝ) (H : X × X → B) (x : X) :
    packetMoment (centreWeighted A H) x = A x • packetMoment H x :=
  integral_smul (A x) (fun y => H (x,y))

theorem centreWeight_lift (A : X → ℝ) (sa : ContDiff ℝ ∞ A)
    {m : ℕ} {P : ℝ} (paid : WeightedJetBound m ⟨1,one_pos⟩ univ A P) :
    JetBudget m ⟨1,one_pos⟩ univ univ (fun p : X × X => A p.1) P := by
  refine ⟨(sa.comp contDiff_fst).contDiffOn.of_le (by simp), paid.1, ?_⟩
  intro k hk p _
  let L := ContinuousLinearMap.fst ℝ X X
  have eq := material_affine_slice_jet A sa (0:X) L p k
  have one : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa [L, Prod.norm_def] using le_max_left ‖z.1‖ ‖z.2‖
  simp only [zero_add] at eq
  simp only [one_pow,one_mul]
  change ‖iteratedFDeriv ℝ k (fun z => A (L z)) p‖ ≤ _
  rw [eq]
  apply ((iteratedFDeriv ℝ k A (L p)).norm_compContinuousLinearMap_le _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) one)).trans
  simpa only [one_pow,one_mul] using paid.2 k hk (L p) (mem_univ (L p))

theorem centreWeighted_bound (A : X → ℝ) (sa : ContDiff ℝ ∞ A)
    {m : ℕ} {P : ℝ} (paid : WeightedJetBound m ⟨1,one_pos⟩ univ A P)
    (H : X × X → B) (sm : ContDiff ℝ ∞ H) (g : X → ℝ)
    (bound : ∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) :
    ∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k (centreWeighted A H) (z,y)‖ ≤ (2:ℝ)^m * P * g y := by
  intro z y k hk
  let S := ({(z,y)} : Set (X × X))
  have lhs : JetBudget m ⟨1,one_pos⟩ univ S (fun p : X × X => A p.1) P := by
    have lift := centreWeight_lift A sa paid
    exact ⟨lift.1,lift.2.1,fun i hi p _ => lift.2.2 i hi p (mem_univ p)⟩
  have rhs : JetBudget m ⟨1,one_pos⟩ univ S H (g y) := by
    refine ⟨sm.contDiffOn.of_le (by simp), (norm_nonneg _).trans (bound z y 0 (Nat.zero_le _)), ?_⟩
    intro i hi p hp
    rw [Set.mem_singleton_iff.mp hp]
    simpa only [one_pow,one_mul] using bound z y i hi
  have out := JetBudget.smul isOpen_univ (subset_univ _) lhs rhs
  unfold centreWeighted
  simpa only [one_pow,one_mul] using out.2.2 k hk (z,y) rfl

/-- The amplitude is read at the observer in the first table, and at the
sampled centre in the second. These are the same nodes with the same weights. -/
def freezeDifference (S : Finset (Fin n → ℤ)) (r d : ℝ) (A : X → ℝ) (H : X × X → B)
    (x : X) : B :=
  A x • packetLattice S r d H x - packetLattice S r d (centreWeighted A H) x

/-- Contract the centre discretization error with the original spatial
weight. The zero-order integral cancels as a function before derivatives
are taken. -/
theorem even_amplitude_freezing (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set X) (compact : IsCompact K) (r : Pos),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uPacket) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, H (z,-y) = H (z,y)) →
        ∀ (J : ℕ) (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖^2) →
        let m := J+N+n+2
        (∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) →
        ∀ (A : X → ℝ) (P : ℝ), ContDiff ℝ ∞ A →
        WeightedJetBound m ⟨1,one_pos⟩ univ A P →
        ∀ d : Pos, (r:ℝ) ≤ d → (d:ℝ) ≤ 1 → ∀ v : Pos, (v:ℝ) ≤ 1 →
          ForcingJet J v univ univ (freezeDifference S r d A H)
            ((2:ℝ)^J * P * packetPrice n N J C r d v g +
              packetPrice n N J C r d v (fun y => (2:ℝ)^m * P * g y)) := by
  obtain ⟨C,hC,dev⟩ := even_packet_deviation.{uPacket} (n:=n) N
  refine ⟨C,hC,?_⟩
  intro K compact r S V instN instS instC H sm off even J g hg moment m bound A P sa paid
    d fine unit v small
  have priced : JetBudget J v univ univ A P := by
    refine ⟨sa.contDiffOn.of_le (by simp), paid.1, ?_⟩
    intro k hk x hx
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le small)).trans
    simpa only [one_pow,one_mul] using paid.2 k (by unfold m; omega) x hx
  have part := dev K compact r V H sm off even J g hg moment bound d fine unit v
  have base := JetBudget.smul isOpen_univ (subset_univ _) priced part
  let H' := centreWeighted A H
  let g' := fun y => (2:ℝ)^m * P * g y
  have sh : ContDiff ℝ ∞ H' := (sa.comp contDiff_fst).smul sm
  have away : ∀ z ∉ K, ∀ y, H' (z,y) = 0 := by
    intro z hz y
    simp only [H', centreWeighted, off z hz y, smul_zero]
  have parity : ∀ z y, H' (z,-y) = H' (z,y) := by
    intro z y
    simp only [H', centreWeighted, even z y]
  have moment' : Integrable (fun y => g' y * ‖y‖^2) := by
    simpa only [g', mul_assoc] using moment.const_mul ((2:ℝ)^m * P)
  have pull := dev K compact r V H' sh away parity J g' (hg.const_mul _) moment'
    (centreWeighted_bound A sa paid H sm g bound) d fine unit v
  have minus := JetBudget.const_smul isOpen_univ (subset_univ _) (-1) pull
  rw [abs_neg, abs_one, one_mul, neg_one_smul] at minus
  have both := JetBudget.add isOpen_univ (subset_univ _) base minus
  have cancel : freezeDifference S r d A H =
      (fun x => A x • (packetLattice S r d H - packetMoment H) x) +
        -(packetLattice S r d H' - packetMoment H') := by
    funext x
    simp only [freezeDifference, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_sub, H',
      centreWeighted_moment]
    abel
  have left := sa.smul (packetLattice_smooth S (r:ℝ) (d:ℝ) sm)
  have right := packetLattice_smooth S (r:ℝ) (d:ℝ) sh
  refine ⟨(left.sub right).contDiffOn, ?_⟩
  rw [cancel]
  exact both

#print axioms even_amplitude_freezing

#print axioms centreWeighted_bound
#print axioms integralRows_contDiff
#print axioms packetLattice_smooth
#print axioms packetMoment_contDiff
#print axioms even_packet_deviation

end CriticalEmbedding.Feedback
