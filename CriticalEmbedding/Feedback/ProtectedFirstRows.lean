import CriticalEmbedding.Endpoint.ImmersedWeightEndpoint
import CriticalEmbedding.Convergence.PhysicalCorrectionOrderBudget
import CriticalEmbedding.Feedback.FirstAdvanceBudget

/-!
# Analytic and reference prices preserving the first advance

Set the comparison and metric caps before the reference is installed.
Two finite high tables suffice for the zeroth and first grades. All
prices which depend on the actual smooth map may tighten only the
remaining stages. Both the installed amplitude and its first exit cap
are therefore retained by exactly the schedule used for later solves.
-/

noncomputable section
open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) protectedRowsFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M] [Fintype idx]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {a : ℝ // 0 < a}
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- Request the paid allowance through an existing metric clamp. No
second clamping changes the already elected advance budget. -/
theorem protected_advance_request
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (request : ℕ → ℝ) (mc ρ : ℝ) (hρ : 0 < ρ) :
    let initial := weightInitialAllowance request mc
    let paid := firstAdvanceBudget A B initial ρ hρ
    weightInitialAllowance paid mc = paid := by
  intro initial paid
  funext r
  exact min_eq_left ((firstAdvanceBudget_le A B initial ρ hρ r).trans (min_le_right _ _))

/-- Prepay the two early perturbation estimates. All subsequent source
charges may depend on the installed reference. The final budget shares
slots zero and one with the original advance purchase. Each required
demand order gets the exit gain for that order itself. -/
theorem exists_protected_advance_tables
    (A : BufferedScalarAtlas idx n M) (unit : ∀ i y, |A.cutoff i y| ≤ 1)
    (g : Reference.Draft.Metric n M) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
    ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ ≤ radius →
    ∀ (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ),
      (∀ r, (B.block r).grade ≤ (B.block (r+1)).grade) →
      (∀ r, (B.block (r+1)).grade ≤ orders r) →
      (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) →
      ∃ limit : ℝ, 0 < limit ∧ limit ≤ 1 ∧
      ∀ (initial : ℕ → ℝ), (∀ r, 0 < initial r) → (∀ r, initial r ≤ limit) →
      let paid := firstAdvanceBudget A B initial ρ hρ
      let h := installedQuarticAmplitude A B paid ρ hρ
      ∀ (F : M → CriticalEmbedding.E (criticalDim n)) (c : idx → CriticalEmbedding.E n)
        (s : Pos) (small : (s:ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 →
        ContMDiff IM IY ∞ F → CurrentPhysicalEllipticity g F →
        NativeReferenceSecondThird A c s (1/2) F →
        (∀ r, r ≤ 1 → ∀ i j, 2 ≤ j → j ≤ orders r →
          ∀ y ∈ A.observationSet c s i,
            ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F i)) y‖ ≤ 1/2) →
        ∃ base : ℕ → ℝ, (∀ r, 0 < base r ∧ base r ≤ initial r) ∧
          (∀ r, r ≤ 1 → base r = initial r) ∧
          let tail := firstAdvanceBudget A B base ρ hρ
          (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧ tail 0 = paid 0 ∧ tail 1 = paid 1 ∧
          installedQuarticAmplitude A B tail ρ hρ = h ∧
          h^(65/32:ℝ) ≤ finiteExitCap A B tail ρ hρ 1 ∧
          EndpointReferenceTable A B c s F tail ρ hρ ∧
          ∀ r (p : State), PhysicalIterationStandard A c s small B.block g F ((s:ℝ)*μ) r p →
            p.amplitude ≤ finiteExitCap A B tail ρ hρ r → ‖p.low A c s‖ ≤ ρ →
            ∀ N, (B.block (r+1)).grade ≤ N → N ≤ orders r →
              PhysicalCorrectionOrderAt A c s B.block g F μ L α ρ r N p := by
  obtain ⟨metric,hm,_,elliptic,book⟩ := exists_prepaid_weight_geometry g A
  obtain ⟨L,α,radius,hL,hα,hr,one,lowJets⟩ := book (1/2)
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro ρ hρ safe B orders increase enough observe
  choose coeff gate nonnegative pos narrow perturb using fun r : ℕ =>
    exists_physicalComparisonFirstArray_perturbation_cap A (B.block r).grade
      (orders r) (B.block r).ε_pos hρ.le
  let limit := min 1 (min metric (min (gate 0) (gate 1)))
  have limitPos : 0 < limit := lt_min zero_lt_one (lt_min hm (lt_min (pos 0) (pos 1)))
  have limitOne : limit ≤ 1 := min_le_left _ _
  have early (r : ℕ) (hr : r ≤ 1) : limit ≤ gate r := by
    have both : limit ≤ min (gate 0) (gate 1) := (min_le_right _ _).trans (min_le_right _ _)
    rcases Nat.eq_zero_or_pos r with zero | positive
    · subst r
      exact both.trans (min_le_left _ _)
    · have eq : r = 1 := by omega
      rw [eq]
      exact both.trans (min_le_right _ _)
  refine ⟨limit,limitPos,limitOne,?_⟩
  intro initial valid smallInitial paid h F c s small μ hμ hμ₁ smooth reference source raw
  obtain ⟨ref,_,refPos,table⟩ := exists_reference_tail_caps A c s F smooth
    (fun r ↦ (B.block (r+1)).grade) (fun r ↦ (B.block r).ε)
    (fun r ↦ (B.block r).ε_pos) (initial 0) (valid 0)
  choose later laterPos laterOne laterRows using fun r : ℕ =>
    exists_physicalComparisonFirstArray_cap A c s small F smooth
      (B.block r).grade (orders r) (B.block r).ε_pos hρ.le
  let base := fun r : ℕ => if r ≤ 1 then initial r else min (initial r) (min (ref r) (later r))
  have earlier (r : ℕ) (hr : r ≤ 1) : base r = initial r := if_pos hr
  have bounds (r : ℕ) : 0 < base r ∧ base r ≤ initial r := by
    by_cases hr : r ≤ 1
    · rw [earlier r hr]
      exact ⟨valid r,le_rfl⟩
    · simp only [base,if_neg hr]
      exact ⟨lt_min (valid r) (lt_min (refPos r) (laterPos r)),min_le_left _ _⟩
  have basePos := fun r => (bounds r).1
  refine ⟨base,bounds,earlier,?_⟩
  intro tail
  have preserved := finiteExitCap_congr_at A B base initial ρ hρ 1 (earlier 1 le_rfl)
  have zero : tail 0 = paid 0 := by
    change min (base 0) (finiteExitCap A B base ρ hρ 1) =
      min (initial 0) (finiteExitCap A B initial ρ hρ 1)
    rw [preserved,earlier 0 (Nat.zero_le _)]
  have first : tail 1 = paid 1 := earlier 1 le_rfl
  have tailPos := firstAdvanceBudget_positive A B base basePos ρ hρ
  have below (r : ℕ) : tail r ≤ paid r := by
    cases r with
    | zero => exact zero.le
    | succ k =>
      rw [firstAdvanceBudget_succ A B base ρ hρ k,firstAdvanceBudget_succ A B initial ρ hρ k]
      exact (bounds (k+1)).2
  have same : installedQuarticAmplitude A B tail ρ hρ = h :=
    installedQuarticAmplitude_initial_congr A B tail paid ρ hρ zero
  have next : h^(65/32:ℝ) ≤ finiteExitCap A B tail ρ hρ 1 := by
    rw [← same]
    exact (firstAdvanceBudget_next A B base basePos ρ hρ).2
  have fees := finiteExitCap_spec A B c s small tail tailPos ρ hρ
  have capBase (r : ℕ) : finiteExitCap A B tail ρ hρ r ≤ base r :=
    (fees r).2.1.trans (firstAdvanceBudget_le A B base ρ hρ r)
  have capLimit (r : ℕ) : finiteExitCap A B tail ρ hρ r ≤ limit :=
    ((capBase r).trans (bounds r).2).trans (smallInitial r)
  have late (r : ℕ) (hr : ¬ r ≤ 1) : base r ≤ min (ref r) (later r) := by
    simp only [base,if_neg hr]
    exact min_le_right _ _
  have referencePaid (r : ℕ) (hr : r ≤ 1) (a u : ℝ) (ha : 0 < a)
      (entry : a ≤ finiteExitCap A B tail ρ hρ r) (hu : 0 < u) (hu₁ : u ≤ 1)
      (i : idx) (j : ℕ) (hj : 2 ≤ j) (hi : j ≤ orders r)
      (y : CriticalEmbedding.E n) (hy : y ∈ A.observationSet c s i) :
      (u*a^(B.block r).ε)^(j-1) *
        ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F i)) y‖ ≤ 1/2 := by
    have smallA : a ≤ 1 := entry.trans ((capLimit r).trans limitOne)
    have wh : u*a^(B.block r).ε ≤ 1 :=
      mul_le_one₀ hu₁ (Real.rpow_nonneg ha.le _)
        (Real.rpow_le_one ha.le smallA (B.block r).ε_pos.le)
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
      (mul_nonneg hu.le (Real.rpow_nonneg ha.le _)) wh)).trans (raw r hr i j hj hi y hy)
  refine ⟨fun r => ⟨tailPos r,below r⟩,zero,first,same,next,?_,?_⟩
  · intro r a u ha entry hu hu₁ i j hj hi y hy
    by_cases protect : r+1 ≤ 1
    · exact (referencePaid (r+1) protect a u ha entry hu hu₁ i j hj
        (hi.trans (enough (r+1))) y hy).trans (by norm_num)
    · have paidRef := ((entry.trans (capBase (r+1))).trans (late (r+1) protect)).trans
        (min_le_left _ _)
      exact table r a u ha paidRef hu hu₁ i j hj hi y hy
  intro r p std entry low
  have within := entry.trans (capLimit r)
  have live := elliptic c s small B.block F μ hμ hμ₁ r p std
    (within.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have lowPaid := lowJets.at_state F smooth reference.relative c s small source B.block tail
    ρ hρ safe r p μ hμ hμ₁ (entry.trans (finiteExitCap_le_uniform A B tail ρ hρ r)) low
  let demand := originalTransferDemand g (installedPosition F p.position ((s:ℝ)*μ)) ((s:ℝ)*μ) p.amplitude
  let w := p.width*p.amplitude^(B.block r).ε
  have firstArray (i : idx) (y : CriticalEmbedding.E n) (hy : y ∈ A.observationSet c s i)
      (j : ℕ) (hj : 2 ≤ j) (hi : j ≤ orders r) :
      w^(j-1) * ‖iteratedFDeriv ℝ j
        (physicalComparisonFirstArray A c s (B.block r).grade w μ F p.position demand i) y‖ ≤ 1 := by
    by_cases protect : r ≤ 1
    · obtain ⟨_,_,_,read⟩ := perturb r p.amplitude p.width p.positive
        (within.trans (early r protect)) p.width_pos p.width_le_one
      exact (read c s small μ hμ.le hμ₁ p.position p.smooth low).2 F smooth demand i j hj hi y hy
        (referencePaid r protect p.amplitude p.width p.positive entry p.width_pos p.width_le_one
          i j hj hi y hy)
    · have charge := ((entry.trans (capBase r)).trans (late r protect)).trans (min_le_right _ _)
      exact laterRows r p.amplitude p.width p.positive charge p.width_pos p.width_le_one μ hμ.le hμ₁
        p.position p.smooth low demand j hj hi i y hy
  intro N above belowOrder
  refine ⟨⟨live,lowPaid,?_⟩,?_⟩
  · intro i y hy
    exact ⟨nativeComparisonDemand_high_jets A unit c s small (B.block r) (B.block (r+1)).grade
      (increase r) g F p.position smooth p.smooth μ p.amplitude p.width ρ p.positive p.width_pos
      p.width_le_one hρ.le (entry.trans (fees r).2.2.2) std.1 low i y hy
      ((observe r c s small i y hy).lower_grade (enough r)),
      fun j hj hi => firstArray i y hy j hj (hi.trans (enough r))⟩
  · intro i y hy
    exact ⟨fun j hj hi => firstArray i y hy j hj (hi.trans belowOrder),
      nativeComparisonDemand_high_jets A unit c s small (B.block r) N
      ((increase r).trans above) g F p.position smooth p.smooth μ p.amplitude p.width ρ
      p.positive p.width_pos p.width_le_one hρ.le (entry.trans (fees r).2.2.2) std.1 low
      i y hy ((observe r c s small i y hy).lower_grade belowOrder)⟩

end CriticalEmbedding.Endpoint
end
