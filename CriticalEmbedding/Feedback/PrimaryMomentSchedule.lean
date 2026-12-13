import CriticalEmbedding.Feedback.OriginalRegisterReading
import CriticalEmbedding.Feedback.PrimaryScale

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

local notation "Pos" => {s : ℝ // 0 < s}

variable [DecidableEq L]

/-- Pay for all spatial moments before choosing the degrees. Later
node counts, coefficient prices and measured inverse rates give the
same parameter, including after the first movement is repriced. -/
theorem registered_primary_prepaid_schedule
    (m N J ℓ : ℕ → ℕ) (ids : ℕ → ℕ → ℕ → Finset (ℕ × ℕ))
    (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → Pos)
    (d : ℕ) (power : Pos) (required : ℕ → ℝ) :
    let rect := fun k => registeredPrimaryRectangles (ids k) (N k) (J k) (ℓ k)
    let K := fun k => registeredPrimaryReserve (ids k) (N k) (J k) (ℓ k)
    let need := fun k => registeredPrimaryOrder (ids k) (registeredPrimarySectionSlots (ids k))
      (N k) (J k) (ℓ k+1)
    let base := fun k => registeredReservedSeed (det k) (K k)
    let P := fun k => registeredCalibratedStart (q:=q) tensor dual basis geometry k (m k)
      (early k) (base k) d power
    ∃ degree : ℕ → ℕ, ∀ k, 0 < degree k ∧
      required k < ((degree k+1:ℕ):ℝ)*(P k).β ∧
      (9/8:ℝ) < ((degree k+1:ℕ):ℝ)*(P k).β ∧ need k ≤ degree k ∧
      (∀ i, ∀ z ∈ rect k i, z.1 + N k ≤ degree k ∧ z.2 ≤ degree k) ∧
      (K k:ℝ)*(P k).β < (P k).η ∧
      (∀ h R H : ℝ, 0 < h → h ≤ 1 → 0 ≤ H →
        (∀ i : ℕ, R^i ≤ H^i*h^(-((i:ℝ)*(P k).β))) →
        ∀ s : ℕ, (∏ j, R^((rect k j).sup Prod.fst))*(h^(-(P k).η))^s ≤
          H^(K k)*h^(-(((s+1:ℕ):ℝ)*(P k).η))) ∧
      ∀ count slots pre mass intensity shape frequency rates,
        let raw := registeredPhysicalAtomsFrom geometry k (m k) count slots (base k) d power pre
          mass intensity shape frequency
        let select := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k (m k) rates
        select raw = P k ∧ select (registeredFirstMovement raw) = P k ∧
          spatialPrimaryLoss n (P k).β (P k).β ≤ 1/160 := by
  intro rect K need base P
  obtain ⟨degree,large⟩ := registered_degree_schedule P
    (fun k => max (required k) ((need k:ℝ)*(P k).β))
  refine ⟨degree,?_⟩
  intro k
  have fit : need k ≤ degree k := by
    have hi : (need k:ℝ)*(P k).β < ((degree k+1:ℕ):ℝ)*(P k).β :=
      (le_max_right _ _).trans_lt (large k).2.1
    have hi' : (need k:ℝ) < ((degree k+1:ℕ):ℝ) :=
      lt_of_mul_lt_mul_right hi (P k).beta_pos.le
    have lt : need k < degree k + 1 := by exact_mod_cast hi'
    exact Nat.le_of_lt_succ lt
  have paid := registered_reserved_spatial_loss (q:=q) tensor dual basis geometry
    k (m k) (early k) (det k) d power (K k)
  refine ⟨(large k).1,(le_max_left _ _).trans_lt (large k).2.1,(large k).2.2,
    fit,?_,paid.1,paid.2 (ℓ k) (rect k) le_rfl,?_⟩
  · intro i z hz
    have each := ((registered_primary_rectangles_fit (ids k) (N k) (J k) (ℓ k)).2 i).2.2.2.2 z hz
    exact ⟨each.1.trans fit,each.2.trans fit⟩
  · intro count slots pre mass intensity shape frequency rates
    exact registered_physical_election_from (q:=q) tensor dual basis geometry k (m k) count slots
      (base k) d power pre mass intensity shape frequency (early k) rates

#print axioms registered_primary_prepaid_schedule

/-- Price the actual collared chart contact with the same parameter
chosen before the angular nodes. The second estimate spends only the
count growth of the selected order, thus avoiding a second charge for
a gain that has already been used. -/
theorem registered_elected_slot_moments
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (k m N J ℓ : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (early rates : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (count slots : ℕ) (pre : ℝ) (mass intensity shape frequency : ℝ≥0)
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (mask : M → ℝ)
    {B : Set (CriticalEmbedding.E n)} (inside : B ⊆ e.target)
    (contact : (tsupport mask ∩ (e.symm '' B)).Nonempty) (c z : CriticalEmbedding.E n) :
    let rect := registeredPrimaryRectangles ids N J ℓ
    let K := registeredPrimaryReserve ids N J ℓ
    let base := registeredReservedSeed det K
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := registeredCalibratedStart (q:=q) tensor dual basis geo k m early base d power
    let raw := registeredPhysicalAtomsFrom geo k m count slots base d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let costs := actual.physicalAtlasPrices site.atlas site.window site.closed site.inside k m
    let growth := fun i : Fin 2 => ((i.val+1:ℕ):ℝ≥0)*costs.primaryCount.loss
    let h₀ := site.amplitude
    let A := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let radius := 2*(A*((2*((n:ℝ)+1))*Real.sqrt (h₀^(blockExponent k))))
    let H := 1+8*A*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    ∀ x : ℝ, x = blockExponent k ∨ x = blockExponent k+2*P.β →
      let width := Real.sqrt (h₀^x)
      let R := max 1 ((radius+dist z c)/width)
      B ⊆ Metric.closedBall c (Real.sqrt (n:ℝ)*(width*(2/h₀^P.β))) →
      tsupport (e.target.indicator (mask ∘ (e.symm : CriticalEmbedding.E n → M))) ⊆
        Metric.ball z radius →
      ∀ s : ℕ, (∏ j, R^((rect j).sup Prod.fst))*(h₀^(-P.η))^s ≤
        H^K*h₀^(-(((s+1:ℕ):ℝ)*P.η)) ∧
      ∀ i, ((s+1:ℕ):ℝ) ≤ (growth i:ℝ) →
        (∏ j, R^((rect j).sup Prod.fst))*(h₀^(-P.η))^s ≤ H^K*h₀^(-(growth i:ℝ)*(P.β+P.η)) := by
  intro rect K base geo P raw actual costs growth h₀ A radius H x band width R reach held
  have bound := (registered_slot_moment_price site P band e mask inside contact c z reach held).2.2
  have elected : nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis k m (fun i => (rates i).buffered) costs (nativeGridCountRate L n) = P :=
    (registered_physical_election_from (q:=q) tensor dual basis geo k m count slots
      base d power pre mass intensity shape frequency early rates).2.1
  have amount : ((costs.mean 1).loss:ℝ) = (K:ℝ) := by
    exact (congrArg (fun x : ℝ≥0 => (x:ℝ)) (registered_reserved_seed_loss det K)).trans
      (NNReal.coe_natCast K)
  have pay := original_prepaid_second_mean_loss (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q)
    (Manifold₁:=M) tensor dual basis k m (fun i => (rates i).buffered) costs (nativeGridCountRate L n)
  simp only [elected] at pay
  have one : 1 ≤ A := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose_spec.1
  have nonneg : 0 ≤ H := by
    have : 0 ≤ A := zero_le_one.trans one
    unfold H
    positivity
  exact pay.2 ℓ rect amount.ge h₀ R H site.positive site.small nonneg bound

#print axioms registered_elected_slot_moments

/-- Count growth in the actual purchased atlas dominates two
spatial powers per dimension for every order of the mean. -/
theorem registered_reserved_count_growth
    (k m count slots : ℕ) (det : Fin 3 → Pos) (reserve d : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) :
    let base := registeredReservedSeed det reserve
    let raw := registeredPhysicalAtomsFrom geometry k m count slots base d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let costs := actual.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside k m
    ∀ i : Fin 2, ∀ s : ℕ, s+1 ≤ (i.val+1)*(2*n) →
      ((s+1:ℕ):ℝ) ≤ (((i.val+1:ℕ):ℝ≥0)*costs.primaryCount.loss:ℝ≥0) := by
  intro base raw actual costs i s small
  have paid : 2*(n:ℝ) ≤ (costs.primaryCount.loss:ℝ) :=
    (registered_reserved_atoms_paid geometry k m count slots reserve det d power pre
      mass intensity shape frequency).2.2.2.2.2.1
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  apply le_trans _ (mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg _))
  exact_mod_cast small

#print axioms registered_reserved_count_growth

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
