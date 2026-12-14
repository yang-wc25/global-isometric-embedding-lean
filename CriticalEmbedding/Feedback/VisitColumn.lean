import CriticalEmbedding.Feedback.FineVelocity
import CriticalEmbedding.Feedback.VisitPositionJets

/-! Pass from the individual Hermite bills to both derivatives of
the actual installed slot. The same unweighted visits supply the
value discrepancy and the demodulated derivative rows. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 26000

section VisitPayoff
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

variable {ℓ : ℕ}

theorem visit_difference_range {V : Type*} [AddCommGroup V] (f : ℕ → V) (ℓ : ℕ) :
    (∑ i ∈ Finset.range (ℓ+1), f i) - f 0 =
      ∑ i : Fin (ℓ+1) with 0 < i.val, f i.val := by
  have matchSet : (Finset.univ.filter (fun i : Fin (ℓ+1) => 0 < i.val)) =
      Finset.univ.erase 0 := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
    rw [Nat.pos_iff_ne_zero]
    constructor
    · intro ne eq
      subst i
      exact ne rfl
    · exact fun ne h => ne (Fin.ext h)
  rw [matchSet,Finset.sum_erase_eq_sub (Finset.mem_univ _),Fin.sum_univ_eq_sum_range]
  rfl

theorem charge_position_visits (ob : OpenPartialHomeomorph M X)
    (F : ℕ → M → Y) (bill : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ bill i)
    {a b P : ℝ} (np : 0 ≤ P)
    (head : (∑ i, bill i) ≤ a)
    (tail : (∑ i : Fin (ℓ+1) with 0 < i.val, bill i) ≤ b)
    (ell : Pos) (rows : ∀ i : Fin (ℓ+1), ForcingJet 1 ell ob.target ob.target
      (F i.val ∘ (ob.symm : X → M)) ((ell:ℝ)*(P*bill i))) :
    ForcingJet 1 ell ob.target ob.target
      (F 0 ∘ (ob.symm : X → M)) ((ell:ℝ)*(P*a)) ∧
    ForcingJet 1 ell ob.target ob.target
      (((∑ i ∈ Finset.range (ℓ+1), F i) - F 0) ∘ (ob.symm : X → M)) ((ell:ℝ)*(P*b)) := by
  have first := (Finset.single_le_sum (f:=bill) (fun i _ => nn i) (Finset.mem_univ 0)).trans head
  refine ⟨(rows 0).increase (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left first np) ell.property.le),?_⟩
  let idx := Finset.univ.filter (fun i : Fin (ℓ+1) => 0 < i.val)
  have jets := ForcingJet.sum ob.open_target Subset.rfl idx
    (fun i => F i.val ∘ (ob.symm : X → M)) (fun i => (ell:ℝ)*(P*bill i)) (fun i _ => rows i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at jets
  refine ForcingJet.congr ob.open_target Subset.rfl (jets.increase (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left tail np) ell.property.le)) ?_
  intro x _
  rw [visit_difference_range F]
  simp only [Function.comp_apply,Finset.sum_apply,idx]

#print axioms visit_difference_range
#print axioms charge_position_visits

/-- The very same per-visit bills produce the two unrotated
value prices and both demodulated derivative prices. -/
theorem column_visit_prices {k : ℕ} (par : PhysicalFeedbackParameters n k)
    (smallAngle : par.η < blockExponent k/400000)
    (J : ℕ) (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial P freq : ℝ) (start : 0 ≤ initial) (np : 0 ≤ P) (fq : 0 ≤ freq) :
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ i : Fin (ℓ+1), solution i*unit i.val
    let K := (1+(2:ℝ)^(J+1)*(2*freq))*(P*base)
    ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas IM ∞ M →
    ∀ (F H : ℕ → M → Y) (d : Pos), (d:ℝ) ≤ 1 →
    ∀ (c : X) (ξ : StrongDual ℝ X), ‖ξ‖ ≤ freq →
    ∀ {O : Set X}, IsOpen O → O ⊆ e.target →
    let vals := registeredFineValues fee h par.η gain initial
    let bill := fun i => solution i*h^(-par.η)*vals i.val
    let φ := fun _ : Unit => fun y => ξ (y-c)
    let wave := fun _ : Unit => (d:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    let ell : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
    (∀ i : Fin (ℓ+1),
      let price := P*(d:ℝ)^2*bill i
      ForcingJet 1 ell e.target e.target (F i.val ∘ (e.symm : X → M)) price ∧
      ForcingJet 1 ell e.target e.target (H i.val ∘ (e.symm : X → M)) price ∧
      ∃ re im : X → Y, ForcingJet (J+1) d O O re price ∧ ForcingJet (J+1) d O O im price ∧
        ∀ x ∈ O,
          F i.val (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
          H i.val (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) →
    ∀ {W U : QuarticWeight n M} (early : WeightCarrierTable W) (late : WeightCarrierTable U)
      (j : Fin W.count) (l : Fin U.count),
      W.realField j = F 0 → W.imagField j = H 0 →
      U.realField l = (∑ i ∈ Finset.range (ℓ+1), F i) →
      U.imagField l = (∑ i ∈ Finset.range (ℓ+1), H i) →
      EqOn (early.phase j) carrier O → EqOn (late.phase l) carrier O →
      (∀ x ∈ e.target,
        registeredPackSize (bandVelocity W j e x) ≤ K*h^(-par.η) ∧
        registeredPackSize (bandVelocity U l e x - bandVelocity W j e x) ≤ K*h^(blockExponent k/1024)) ∧
      RegisteredClockJet J d O (fun x => fullIntegerVelocityOperators early e x (some j)) (K*h^(-par.η)) ∧
      RegisteredClockJet J d O (fun x => fullIntegerVelocityOperators late e x (some l)) (K*h^(-par.η)) := by
  intro gain unit base K h hp small e he F H d short c ξ lim O op inside vals bill φ wave carrier ell
    purchase W U early late j l fr fi ar ai firstClock lastClock
  obtain ⟨nn,bn,all,rest⟩ := registered_fine_tail_sharp par smallAngle fee solution nf ns h initial hp small start
  have upper : P*base ≤ K := le_mul_of_one_le_left (mul_nonneg np bn)
    (le_add_of_nonneg_right (by positivity))
  have total := registered_fine_slow_velocity_sharp (J:=J+1) par fee solution nf ns initial start
    P freq np h hp small e he F H d short c ξ lim op inside (fun i => (purchase i).2.2)
  refine ⟨?_,?_,total.2.2 late l ar ai op Subset.rfl lastClock J le_rfl⟩
  · have convert (G : ℕ → M → Y) (paid : ∀ i : Fin (ℓ+1), ForcingJet 1 ell e.target e.target
          (G i.val ∘ (e.symm : X → M)) (P*(d:ℝ)^2*bill i)) :
        ForcingJet 1 ell e.target e.target (G 0 ∘ (e.symm : X → M)) ((ell:ℝ)*(K*h^(-par.η))) ∧
        ForcingJet 1 ell e.target e.target
          (((∑ i ∈ Finset.range (ℓ+1), G i) - G 0) ∘ (e.symm : X → M))
          ((ell:ℝ)*(K*h^(blockExponent k/1024))) := by
      have eq (i) : (ell:ℝ)*(P*bill i) = P*(d:ℝ)^2*bill i := by unfold ell; dsimp; ring
      have rows := charge_position_visits e G bill nn np all rest ell
        (fun i => by rw [eq]; exact paid i)
      have price (t : ℝ) : (ell:ℝ)*(P*(base*h^t)) ≤ (ell:ℝ)*(K*h^t) := by
        rw [← mul_assoc P]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right upper (Real.rpow_nonneg hp.le _))
          ell.property.le
      exact ⟨rows.1.increase (price _),rows.2.increase (price _)⟩
    have left := convert F (fun i => (purchase i).1)
    have right := convert H (fun i => (purchase i).2.1)
    apply registered_velocity_pair_prices (ell:=ell) (J:=1) e he j l le_rfl
    · rw [fr,fi]
      exact ⟨left.1,right.1⟩
    · rw [ar,ai,fr,fi]
      exact ⟨left.2,right.2⟩
  · obtain ⟨re,im,real,imag,rotate⟩ := (purchase 0).2.2
    have eq : P*(d:ℝ)^2*bill 0 = (d:ℝ)^2*(P*bill 0) := by ring
    rw [eq] at real imag
    have first := registered_fine_slow_table early e he j c d ξ lim (mul_nonneg np (nn 0)) short
      op inside re im real imag firstClock (by rw [fr,fi];exact rotate)
    have hbill : bill 0 ≤ base*h^(-par.η) :=
      (Finset.single_le_sum (f:=bill) (fun i _ => nn i) (Finset.mem_univ _)).trans all
    have need : (1+(2:ℝ)^J*(2*freq))*(P*bill 0) ≤ K*h^(-par.η) := by
      unfold K
      rw [mul_assoc (1+_),mul_assoc P]
      exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)) (by positivity)))
        (mul_le_mul_of_nonneg_left hbill np) (mul_nonneg np (nn _)) (by positivity)
    exact ⟨first.1.increase need,first.2.increase need⟩

#print axioms column_visit_prices

end VisitPayoff

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
